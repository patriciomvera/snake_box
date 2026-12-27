import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s30198 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326229) (lf 891789699013197836) (lf 90117)) (node (lf 4362346513) (lf 963849490866536464) (lf 4362346513) (lf 4362346513)) (node (lf 5704884293) (lf 131948912050220) (lf 5704884293) (lf 5704884293)) (node (lf 16577781927) (lf 90166329376804) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174032212100) (lf 3293509) (lf 9002983966861419020308) (lf 79174032212100)) (node (lf 1053937981793255562) (lf 5637668888) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7315496973) (lf 1135006070466052148) (lf 7315496973) (lf 7315496973)) (node (lf 16175194347) (lf 129755190755388) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 3375485) (lf 91266444918822) (lf 79724190736521)) (node (lf 64325524332597) (lf 9150404801462079504412) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632900) (lf 1080983764853276736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 6567707497755597504520) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 138546787147820) (lf 111055641018428) (lf 3959660571)) (node (lf 136351858475188) (lf 100061195714600) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353243) (lf 860278797419986952) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 972852293282758664) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1204363) (lf 3227941) (lf 9002749779680795328532) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 981870486713761816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 729159) (lf 136347495596076) (lf 729159) (lf 729159)) (node (lf 7315742795) (lf 945860936248999974) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 3342675) (lf 7305676355290286866468) (lf 13624254603)) (node (lf 61026049810471) (lf 1135020364117164056) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 1080963973643763766) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952557) (lf 134153237332036) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013707411) (lf 783715955024183312) (lf 8707691958588081111082) (lf 12013707411)) (node (lf 134702591025301) (lf 7896125283639350624284) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270018969750) (lf 9298122895628379537484) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 113643491687329514818043960) (lf 6272640657369000624136) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537319477269) (lf 102265520816186) (lf 1062958370958917700) (lf 33537319477269)) (node (lf 855786745484361882) (lf 1080976068271767592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14765719712) (lf 860278797688422412) (lf 14765719712) (lf 14765719712)) (node (lf 1007711) (lf 9002677717688710758412) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 8117369114535909539860) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 100059182366744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 9297978763947629002798) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722712141) (lf 105014769811498) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 86321394720907) (lf 3162467) (lf 972867685371576356) (lf 86321394720907)) (node (lf 1466419) (lf 85766202261532) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 102260219052090) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 115455701016658) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371454885892) (lf 927831143905607708) (lf 1062942977796407338) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 9150566931048665137180) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 9298276019115222040654) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 801715507442368520) (lf 2056315) (lf 2056315))) (node (node (lf 121506572181645) (lf 1080983768276009050) (lf 1062970465587003460) (lf 121506572181645)) (node (lf 35738221977629) (lf 819750793317302316) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892547) (lf 105012756545548) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 747674508521160716) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 972858889278619668) (lf 11208351879)) (node (lf 57728185999397) (lf 1116991671687872536) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 981883680853590068) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057873101) (lf 105015709040696) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3154239495) (lf 3539313) (lf 972867686445547556) (lf 3154239495)) (node (lf 8929043885775664726162) (lf 1080949679992438812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995625029) (lf 927853678659469376) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 5460866824533992112136) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 98966985670700) (lf 945857082321043512) (lf 14429642887)) (node (lf 31339772715033) (lf 837765192095219752) (lf 31339772715033) (lf 31339772715033)) (node (lf 1126020867820241098) (lf 9298276025712291807322) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727732084797) (lf 1098953083654209544) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319067) (lf 79167790317584) (lf 1098997064119681112) (lf 1319067)) (node (lf 516143) (lf 100061195714604) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 909808494965243924) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 828739304229896204) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3473689) (lf 8707773006888699510796) (lf 155659)) (node (lf 303139) (lf 8043744265628499492880) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 112155823800364) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584161895) (lf 972882533879054372) (lf 7584161895) (lf 7584161895))) (node (node (lf 1138699) (lf 3162443) (lf 1062930883168501780) (lf 1138699)) (node (lf 24741897609229) (lf 138546787123224) (lf 24741897609229) (lf 24741897609229)) (node (lf 59929625468941) (lf 9298239976024551850036) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943823) (lf 111063492804676) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 3473789) (lf 945847186716393510) (lf 9731940489)) (node (lf 33538661720085) (lf 8855274910680699322396) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 7896134317226884448332) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 7748299118475156291592) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 927837191689322542) (lf 134148203774012) (lf 10537361555)) (node (lf 1531963) (lf 1135007169977434152) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 74773166522376) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 1062924286098735112) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 747678908983590932) (lf 7158066364012550996100)) (node (lf 125356406513826) (lf 98959536488472) (lf 125356406513826) (lf 125356406513826)) (node (lf 729157) (lf 1135024762163740716) (lf 729157) (lf 729157)) (node (lf 7181262891) (lf 1062954526560845862) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3359063) (lf 9002776810074652622884) (lf 13624369291)) (node (lf 11745452175) (lf 136347495596056) (lf 11745452175) (lf 11745452175)) (node (lf 113813011087502) (lf 9150503894947532996662) (lf 113813011087502) (lf 113813011087502)) (node (lf 7852679219) (lf 108864469794886) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 927831143100301328) (lf 1062942977796046890) (lf 12013756563)) (node (lf 1098979476296319124) (lf 927827290783072284) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882133) (lf 9298239989218691383372) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554745) (lf 8117315064743311228936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51131384569877) (lf 113260637044800) (lf 111057654333508) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 981897974504865832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 105012756185100) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 738667308729532428) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11074183301) (lf 3162419) (lf 828743699860488212) (lf 11074183301)) (node (lf 819750800901554310) (lf 113254932512792) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233316286277107722) (lf 1135002771931004974) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722662957) (lf 860288695843356722) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 112709673787525) (lf 3342691) (lf 1098968476816998436) (lf 112709673787525)) (node (lf 92484965266054652776169490) (lf 1116978477548240924) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438002440724053245970) (lf 1135009369000771642) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 118760074444888) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85771907383428) (lf 10939105320) (lf 97863514751026) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 98959536521256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 1135024762163740756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 7305739390291907379208) (lf 16980599027) (lf 16980599027))) (node (node (lf 990879889489084556) (lf 1135026963804553306) (lf 1099008059235991620) (lf 990879889489084556)) (node (lf 68723839311901) (lf 1080959575597105196) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 1098983321835044876) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 765688906493804556) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 1098959680724041748) (lf 13356032135)) (node (lf 10920940896786378424328) (lf 927841584031383576) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7315497035) (lf 918833285667848244) (lf 7315497035) (lf 7315497035)) (node (lf 139104127590605) (lf 105015709335608) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956875) (lf 3277173) (lf 1098968476817358884) (lf 9731956875)) (node (lf 33538930286643) (lf 783712101364776988) (lf 33538930286643) (lf 33538930286643)) (node (lf 46734814781461) (lf 1080976068271767616) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748852) (lf 6789032397843495747592) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 31337759301653) (lf 102259078152236) (lf 1098979471933341752) (lf 31337759301653)) (node (lf 35737953542169) (lf 837768490630152232) (lf 35737953542169) (lf 35737953542169)) (node (lf 1126020317460381850) (lf 105014501302310) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 70926889492541) (lf 972852292208853000) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1269911) (lf 927820693310373904) (lf 1269911) (lf 1269911)) (node (lf 11806208975238779568160) (lf 102258876825644) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676901) (lf 990896931314827284) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 76972793757708) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 8707836057283482812428) (lf 1138821)) (node (lf 1351843) (lf 9150566924451595370512) (lf 1351843) (lf 1351843)) (node (lf 1035945575865442498) (lf 1135019264605519916) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121098345) (lf 1098983323445657636) (lf 8121098345) (lf 8121098345))) (node (node (lf 5033271307) (lf 3178833) (lf 747687702123823140) (lf 5033271307)) (node (lf 59926403964941) (lf 981896874993221656) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629901) (lf 837769591886659638) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040714415) (lf 118753631862852) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3383707) (lf 891803992664358950) (lf 1204243)) (node (lf 101716973740197) (lf 927827290380304412) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 963882476215369804) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621122665) (lf 6125057697579801018376) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550627475) (lf 1135002774548742190) (lf 1062968266563715132) (lf 12550627475)) (node (lf 32439015923739) (lf 112155286831144) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135028616763637916) (lf 891787499385962504) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1153060609606910172) (lf 6567707499954620760076) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 7453250299084138692628) (lf 4630585349)) (node (lf 1368103) (lf 112155286634520) (lf 1368103) (lf 1368103)) (node (lf 5973254153) (lf 1135039055815114796) (lf 5973254153) (lf 5973254153)) (node (lf 15906726059) (lf 105014769451050) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 3359067) (lf 828752495416639524) (lf 24740957921293)) (node (lf 131403384971431) (lf 1117010363385823256) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583948877) (lf 1080963973643927606) (lf 7583948877) (lf 7583948877)) (node (lf 16577896691) (lf 990902975072010314) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 85764860043292) (lf 972870983906525226) (lf 1220629)) (node (lf 31339772796967) (lf 963856087936303132) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 1117005965339295822) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641107641) (lf 765686707470549000) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127663780156267462668) (lf 119857706909760) (lf 115455700910148) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 131948912214056) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 891817738975625228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 7748371178268217606156) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 9002839851673342902292) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 138546786959384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455051) (lf 819754093865517108) (lf 113813212455051) (lf 113813212455051)) (node (lf 68726792233005) (lf 945860937054306354) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7526974222789667537028) (lf 3260781) (lf 90166933356580) (lf 7526974222789667537028)) (node (lf 102816619602099) (lf 819740897712635932) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 927843783457488954) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676543674628493180980) (lf 120953259155548) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 98966516703364) (lf 10939269160) (lf 8707836078174203740210) (lf 98966516703364)) (node (lf 1515577) (lf 112155286667304) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 1135039055815114836) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 8707691939896383438856) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 79170474541072) (lf 1062958370959196230) (lf 270359)) (node (lf 68723570745373) (lf 98960341893164) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 860285395295158292) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 7969759128750899150860) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13745036271621) (lf 3440961) (lf 8707773011286746021908) (lf 13745036271621)) (node (lf 58827831894059) (lf 1116992771199516696) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 9298077846437966217268) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399416012) (lf 6375899196) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 11745222795) (lf 3375481) (lf 801731997163995174) (lf 11745222795)) (node (lf 33538661834789) (lf 810733700471226396) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133264076821) (lf 963883575726948416) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147447) (lf 7453115184498247565320) (lf 8121147447) (lf 8121147447))) (node (node (lf 48932092846089) (lf 113260637044780) (lf 945857083797553208) (lf 48932092846089)) (node (lf 66524279119897) (lf 963869282075574312) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605901) (lf 12818571324) (lf 68725718605901) (lf 68725718605901)) (node (lf 68726792364093) (lf 1098953083654275080) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564823) (lf 7527109330774125920272) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705568800) (lf 1080966172666970156) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 1062954525352886292) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 909804095509397516) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 738671706776043540) (lf 1138823)) (node (lf 1351717) (lf 918820090991050776) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1135020364117164076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820840) (lf 105014501015590) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5033517067) (lf 3162451) (lf 747687705076613156) (lf 5033517067)) (node (lf 59927477723149) (lf 113255335444504) (lf 59927477723149) (lf 59927477723149)) (node (lf 129757137707148) (lf 918834384642506806) (lf 129757137707148) (lf 129757137707148)) (node (lf 7584194665) (lf 12818645060) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422773267) (lf 3539327) (lf 1062940778773151782) (lf 3422773267)) (node (lf 134702322573477) (lf 1116978477548437532) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 1135019264605585484) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 738665110243147784) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 1135007172595253302) (lf 134148204068924) (lf 14698373275)) (node (lf 102816351084699) (lf 136347495432232) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248788697) (lf 74773770788872) (lf 17248788697) (lf 17248788697)) (node (lf 1056887) (lf 7748299120674179547148) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 7305712375291212873748) (lf 2483200005)) (node (lf 56628003266567) (lf 131948911853592) (lf 56628003266567) (lf 56628003266567)) (node (lf 860169) (lf 810743594733699118) (lf 860169) (lf 860169)) (node (lf 16846250155) (lf 909832139498405930) (lf 16846250155) (lf 16846250155))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 8707691955289546227748) (lf 80999653353768227677749252)) (node (lf 1966254) (lf 1117024657037197336) (lf 1966254) (lf 1966254)) (node (lf 925773) (lf 9150566945342316298294) (lf 925773) (lf 925773)) (node (lf 16577880275) (lf 972892981051457618) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801155093) (lf 819744752848519196) (lf 891806191687614506) (lf 46732801155093)) (node (lf 101717107957927) (lf 8043744272225569259548) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901657) (lf 9150548944137946316878) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 8707628889501600137224) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506572230797) (lf 1080976071694614604) (lf 118754235842628) (lf 121506572230797)) (node (lf 33539064438813) (lf 1117024657037197352) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 945860934504169484) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 9002749775282748817420) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 1098959680723976212) (lf 9597689991)) (node (lf 31338833174537) (lf 918833285130780696) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478226456770) (lf 9297996781644673400884) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630434348) (lf 97863514972210) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 918820095555379332) (lf 3408241) (lf 891802893152731172) (lf 918820095555379332)) (node (lf 133603213615283) (lf 927827290380140572) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206034056095482002) (lf 8043744288718243676218) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 129749620686943) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838921751) (lf 131952334995496) (lf 1062950674377441336) (lf 5838921751)) (node (lf 66524279136309) (lf 119852807585832) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 9298140915524447191126) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 909801896486076424) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 702640709660016656) (lf 9003002015344788996178) (lf 221199)) (node (lf 1564735) (lf 1116991671687872556) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 81368424374292) (lf 7047258149) (lf 7047258149)) (node (lf 2105585) (lf 801717704049704972) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2751668233) (lf 3547567) (lf 9002956945263654748180) (lf 2751668233)) (node (lf 90068884532266470469812234) (lf 102260219002904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315497029) (lf 963869282075836468) (lf 7315497029) (lf 7315497029)) (node (lf 7584211051) (lf 120959097602108) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892968591) (lf 3506553) (lf 828753597881057318) (lf 13892968591)) (node (lf 64324987412517) (lf 9297969746852769595420) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045637) (lf 131948912214080) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 630578721601978376) (lf 16712130803) (lf 16712130803))) (node (node (lf 84628054252196339615170568) (lf 131952334995500) (lf 1062950674377801784) (lf 84628054252196339615170568)) (node (lf 66524279021593) (lf 837769590141796392) (lf 66524279021593) (lf 66524279021593)) (node (lf 51132995575837) (lf 12818645087) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672121417788) (lf 8707773004689676255240) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214830097) (lf 8043699229632225706000) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 113254932676652) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 860285396368900132) (lf 6912794663) (lf 6912794663)) (node (lf 3244303) (lf 76972793823244) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 8707754992490189996044) (lf 155653)) (node (lf 10805813393) (lf 1080943082922999824) (lf 10805813393) (lf 10805813393)) (node (lf 97926681115943859833552900) (lf 136347495432236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 891817740586237988) (lf 15503777959) (lf 15503777959))) (node (node (lf 9195012228) (lf 3342661) (lf 990873288862040084) (lf 9195012228)) (node (lf 1053944578863022218) (lf 119852807749656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625468997) (lf 9150566944242804670516) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194343) (lf 134153237332028) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 3391869) (lf 1062940778772791334) (lf 9731956877)) (node (lf 31339638464533) (lf 837755296893321244) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 1117012562409111616) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 837765199141748782) (lf 118753161936956) (lf 6107144219)) (node (lf 136351858475188) (lf 981884780365135912) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832853149) (lf 860288693024784392) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180253) (lf 9002983960264349253640) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335435) (lf 3260709) (lf 6789149498030877360148) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 1080949679992307736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 860231) (lf 138546787287084) (lf 860231) (lf 860231)) (node (lf 7315742763) (lf 972882534013272102) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3391829) (lf 7748398213060121411620) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 117653516222488) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717199) (lf 1116992771199598646) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541484) (lf 134148203995204) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161191059) (lf 837759150552727568) (lf 93463052255274) (lf 14161191059)) (node (lf 134702322458773) (lf 8855355975473992138780) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 8855419052257054507084) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643749955258445145505848) (lf 6789149491433807593480) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537319477261) (lf 981886984287633466) (lf 1098987168514752580) (lf 33537319477261)) (node (lf 1126004372998078634) (lf 1117004865827602472) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140752254075040) (lf 860280996711710732) (lf 140752254075040) (lf 140752254075040)) (node (lf 974959) (lf 6125057699778824273932) (lf 974959) (lf 974959)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 801722104512135188) (lf 11074084997)) (node (lf 100617059360903) (lf 102258474057752) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385855918146) (lf 9150422825756193669166) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722712109) (lf 93465468461098) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 112709673787531) (lf 3195235) (lf 990882084149493796) (lf 112709673787531)) (node (lf 32439284441139) (lf 918820090991149084) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 963872580610555962) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 1062964973599031378) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 981874339434151964) (lf 828760192534904882) (lf 99516339626131)) (node (lf 100617327796375) (lf 9298239962830412316700) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 981902372551442516) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 8707664918298619166728) (lf 8389615707) (lf 8389615707))) (node (node (lf 720662262378037388) (lf 1117012562409111587) (lf 1098999263142838340) (lf 720662262378037388)) (node (lf 68723839311925) (lf 837765192095219756) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892515) (lf 76972794044428) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 7453232280287582666764) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 990873288056537108) (lf 13355835527)) (node (lf 57727112224777) (lf 837769590141796376) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1080962874132135988) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 909832140437930040) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301723143) (lf 3178869) (lf 8707836070477622345764) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 1116978477548273692) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045651) (lf 112155823800384) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863540) (lf 6051162634893771505672) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14429905047) (lf 98960543219756) (lf 972878680487919672) (lf 14429905047)) (node (lf 66524279136297) (lf 95661806960680) (lf 66524279136297) (lf 66524279136297)) (node (lf 990912328639266970) (lf 105012488036360) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727732019261) (lf 891787497708224520) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319063) (lf 918813493921382416) (lf 9003074076237361938520) (lf 1319063)) (node (lf 1564859) (lf 1080963973643681836) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 945860935041040404) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 8707691942095406694412) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3490073) (lf 9002920912068589207564) (lf 548875)) (node (lf 319523) (lf 9150548910053085855760) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 963882476215304236) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 990896932388569124) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1006739467) (lf 3195211) (lf 1098959680724336660) (lf 1006739467)) (node (lf 59926403964965) (lf 927853678659469336) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629963) (lf 9298276004821570879540) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943791) (lf 111057050353732) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 3506557) (lf 91266444984358) (lf 10805715085)) (node (lf 64325524299813) (lf 9150422815860589019164) (lf 64325524299813) (lf 64325524299813)) (node (lf 103366625961301253300994070) (lf 8855365009061525962828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9150697582724241866934) (lf 8117233999950018412552) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 95668451049518) (lf 108858631045180) (lf 10537361547)) (node (lf 33539064487979) (lf 102258876825640) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353229) (lf 105012487815176) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527069) (lf 1098953083654569992) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1089541) (lf 3211559) (lf 9002758786880050085908) (lf 1089541)) (node (lf 125355399856260) (lf 100059182333976) (lf 125355399856260) (lf 125355399856260)) (node (lf 860229) (lf 1080983764853276716) (lf 860229) (lf 860229)) (node (lf 16040960235) (lf 1098983323579875366) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3408215) (lf 801730897652367396) (lf 13624500363)) (node (lf 16040452267) (lf 138546787287064) (lf 16040452267) (lf 16040452267)) (node (lf 130855776895118) (lf 9298077847537477845046) (lf 130855776895118) (lf 130855776895118)) (node (lf 7986896947) (lf 108858631249990) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 1134996725959720976) (lf 891806189405896746) (lf 14161240211)) (node (lf 1098977826827436180) (lf 7896134290838605381660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603545) (lf 9298276018015710412876) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775325369) (lf 747672311913824264) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51131384569869) (lf 5637693504) (lf 1062960569982206020) (lf 51131384569869)) (node (lf 35738222026805) (lf 1080977167783411752) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 76970377863180) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 738667309266403340) (lf 2105595) (lf 2105595)))) (node (node (node (lf 738671712145571973) (lf 3227955) (lf 7748461254658811691028) (lf 738671712145571973)) (node (lf 1035927981531652258) (lf 5637505048) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 9150566940944269787182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 105015306321970) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479126669) (lf 3211625) (lf 891802890871013412) (lf 112710479126669)) (node (lf 92487031319406406334308386) (lf 1134992876326158364) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020455122562727954) (lf 7896125300132025040954) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 118754235899992) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 98966516703378) (lf 4496654376) (lf 1062947375842623538) (lf 98966516703378)) (node (lf 9076653869361651925142) (lf 100059182366760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 1117012562409111636) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599019) (lf 7748461248061741924360) (lf 16980599019) (lf 16980599019))) (node (node (lf 990878240020267148) (lf 1135039058432458864) (lf 7748542346939895201862) (lf 990878240020267148)) (node (lf 33538661785629) (lf 1116988373152940076) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990851) (lf 860277698713649172) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 765688907030675468) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 891794097059708948) (lf 7305658333200028598407)) (node (lf 1400875) (lf 100061195714584) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 7896125296833490157620) (lf 5167996941) (lf 5167996941)) (node (lf 9298240007368016167116) (lf 1062954527768805432) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731956871) (lf 3309941) (lf 765703200144965670) (lf 9731956871)) (node (lf 31339638579237) (lf 6715425576528734748700) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 1117004865827602496) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 630578718649188360) (lf 8121147507) (lf 8121147507))) (node (node (lf 18143619751945) (lf 10939269164) (lf 891813888269008952) (lf 18143619751945)) (node (lf 66524816023605) (lf 98960341893160) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 105014769737770) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 990866690986770440) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269903) (lf 1080943082922672144) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601592) (lf 918836583665713196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547813) (lf 990873288258060308) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 1062926485121630220) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 8707854071681992327180) (lf 1204357)) (node (lf 1368227) (lf 85764591550488) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 113255335444524) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 860280998456541222) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885804043) (lf 3211601) (lf 747687702660694052) (lf 2885804043)) (node (lf 33538124849165) (lf 1080976068271767576) (lf 33538124849165) (lf 33538124849165)) (node (lf 129757137707210) (lf 8855274924974350483510) (lf 129757137707210) (lf 129757137707210)) (node (lf 8855513644349823500462) (lf 120959097602116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3408255) (lf 9002956955159259398182) (lf 1812111379)) (node (lf 101716973740181) (lf 85767544635420) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415315) (lf 981896874993287244) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 6272631650169745866760) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111123) (lf 837768497676632116) (lf 1062970465587003452) (lf 14698111123)) (node (lf 67623924949035) (lf 113254932676648) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 945830694914506760) (lf 778331) (lf 778331)) (node (lf 1139548161054703836) (lf 666609714691473420) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409392645) (lf 3522857) (lf 7748398204264028389396) (lf 1409392645)) (node (lf 30239724216359) (lf 113254932480024) (lf 30239724216359) (lf 30239724216359)) (node (lf 7046995977) (lf 1135043453861691436) (lf 7046995977) (lf 7046995977)) (node (lf 16040943819) (lf 105014769516586) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 3391835) (lf 828752495953510436) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 1080983764853276696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 925775) (lf 1116992771199762486) (lf 925775) (lf 925775)) (node (lf 16846332147) (lf 111057654505546) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004497941) (lf 89620667007004) (lf 990885382684442666) (lf 29139004497941)) (node (lf 30239992635415) (lf 981870486714220572) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 1135020364117213262) (lf 8120901717) (lf 8120901717)) (node (lf 141303956054201) (lf 765686708007419912) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127663781805736230924) (lf 131952334995520) (lf 1062964968028782660) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 136347495596072) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892581) (lf 891789698409218060) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 7969732107153134878732) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 81368424349716) (lf 4764803079)) (node (lf 31338833174565) (lf 95661806960664) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314784459) (lf 9297978767246163886132) (lf 129207314784459) (lf 129207314784459)) (node (lf 110016824881924623630630988) (lf 972882534818578482) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918813498284261508) (lf 3309933) (lf 1062939679261229092) (lf 918813498284261508)) (node (lf 100617462112403) (lf 837755296490553372) (lf 100617462112403) (lf 100617462112403)) (node (lf 981902380672499858) (lf 981886979388637242) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 1062970465587028060) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 112161125400616) (lf 1098976173398753330) (lf 1237015)) (node (lf 35737953558581) (lf 113254932512808) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 1135043453861691476) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 9002839845076273135624) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 963849490866044944) (lf 1098987168515031110) (lf 270351)) (node (lf 95507501207548606221221916) (lf 918833285130780716) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7315726437) (lf 860288693830090772) (lf 7315726437) (lf 7315726437)) (node (lf 2105597) (lf 765688909446594572) (lf 2105597) (lf 2105597)))) (node (node (node (lf 22541666230281) (lf 3473729) (lf 7969939277134040809492) (lf 22541666230281)) (node (lf 90067113590792198824411146) (lf 1135007169977434136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59929625469003) (lf 927840484922605620) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135037413930598604) (lf 111063492804668) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13892706443) (lf 3408249) (lf 828753594928267302) (lf 13892706443)) (node (lf 33538661834773) (lf 8043591149838238384156) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610181) (lf 1117005965339246656) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986798679) (lf 7748263089678137262088) (lf 7986798679) (lf 7986798679))) (node (node (lf 84626873552489231146975240) (lf 10939433004) (lf 9002956965054864048184) (lf 84626873552489231146975240)) (node (lf 35737953443865) (lf 1080962874132037672) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398229021) (lf 12818571332) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419804) (lf 891787499989942280) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564815) (lf 79170474868752) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 1116994970222805036) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1062930883168428052) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 945832893065232396) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 738671707312914452) (lf 1204359)) (node (lf 29140078370853) (lf 927827290380009496) (lf 29140078370853) (lf 29140078370853)) (node (lf 581701) (lf 117653516222508) (lf 581701) (lf 581701)) (node (lf 1925227) (lf 105014501081126) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3227987) (lf 8707610890496253411364) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 963883575726948376) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1695823) (lf 927841584031465526) (lf 1695823) (lf 1695823)) (node (lf 8657969261) (lf 6980100164) (lf 8657969261) (lf 8657969261))) (node (node (lf 5570453523) (lf 734172510832263184) (lf 828755793951522858) (lf 5570453523)) (node (lf 134702322573461) (lf 1134992876326354972) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 8043744298613848326220) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943320) (lf 8117306057544056471560) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8043618171440365453450) (lf 102265520652346) (lf 909835981346619460) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 138546787123240) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832836769) (lf 1098983321566609416) (lf 14832836769) (lf 14832836769)) (node (lf 1056863) (lf 8117234002149041668108) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 7453286327881157722132) (lf 4630683653)) (node (lf 56628540137479) (lf 136347495235608) (lf 56628540137479) (lf 56628540137479)) (node (lf 7047159817) (lf 810743596075876398) (lf 7047159817) (lf 7047159817)) (node (lf 15772246187) (lf 945860936517435434) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017446539126980612) (lf 3244381) (lf 9002839860469435924516) (lf 81000834017446539126980612)) (node (lf 16107552912) (lf 85764860084252) (lf 16107552912) (lf 16107552912)) (node (lf 630801) (lf 9150666024534118629430) (lf 630801) (lf 630801)) (node (lf 16577880243) (lf 990907379560972370) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 837759151358033948) (lf 8707755008982864412714) (lf 46732801187861)) (node (lf 101717107957911) (lf 8855401011470265925660) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 9298122896727891165262) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521802424) (lf 9002776794681489833992) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223348365) (lf 1080976073842098252) (lf 1062968266563715140) (lf 88521223348365)) (node (lf 68723570860077) (lf 1135039055815114792) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876131) (lf 972882532268441612) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 6272640659568023879692) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 891794094777991188) (lf 10134560903)) (node (lf 57728185999399) (lf 98961684070424) (lf 57728185999399) (lf 57728185999399)) (node (lf 8043708269824413548682) (lf 918833285130879028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016824868412175078228012) (lf 1062954527366152242) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3154255887) (lf 3441009) (lf 8707755005684329529380) (lf 3154255887)) (node (lf 133603213631667) (lf 85767544471580) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972369477) (lf 8855419042361449857082) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028021) (lf 134153237332072) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159251) (lf 136350381572136) (lf 1098979471933276216) (lf 12282159251)) (node (lf 35737953558569) (lf 131948911886376) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410684874907) (lf 9298239994716249522262) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 990866690986704904) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778267) (lf 7526974222785304559632) (lf 1098993765584797778) (lf 778267)) (node (lf 532543) (lf 1135006070465789996) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 105013293121556) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 828739301277106188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 8117540251321749930004) (lf 79790579942186610048679940)) (node (lf 102816082649227) (lf 981886979388424216) (lf 102816082649227) (lf 102816082649227)) (node (lf 5167947789) (lf 981883680853753908) (lf 5167947789) (lf 5167947789)) (node (lf 7584211047) (lf 120952655151164) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 3539321) (lf 91264028999718) (lf 1187857)) (node (lf 64324987412501) (lf 6863008536317934354460) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995510293) (lf 136347495596096) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 8707493781512778776584) (lf 16712130791) (lf 16712130791))) (node (node (lf 84628054252200188107210760) (lf 131948912074796) (lf 1098979471933636664) (lf 84628054252200188107210760)) (node (lf 94300641405253634983526424) (lf 100059853537320) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725718556701) (lf 129755190755423) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852565098911132447113276) (lf 9002920909869565952008) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4362346525) (lf 9150503874056812068880) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 5637668908) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 860288694903832612) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 1062926485121695756) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 8117477196528920117260) (lf 286725)) (node (lf 1319069) (lf 1116971880478834704) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 138546787123244) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 909832139095752740) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9664798854) (lf 3424585) (lf 8707854076080038838292) (lf 9664798854)) (node (lf 8633913991695749628042) (lf 131948912050200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458639373) (lf 9298140896832749518900) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194319) (lf 108864469516356) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956873) (lf 3416479) (lf 1098969576328626214) (lf 9731956873)) (node (lf 64325255864357) (lf 7527109337371195686940) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 1117024657037197376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781975) (lf 666607515668217864) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 95668450885678) (lf 6979878972) (lf 6107389979)) (node (lf 16644513974) (lf 1080963973643681832) (lf 16644513974) (lf 16644513974)) (node (lf 139103053766861) (lf 74771019038728) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224719085) (lf 990866691792273416) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3309861) (lf 747678906567671828) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1134992876326060056) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581641) (lf 981902372551442476) (lf 581641) (lf 581641)) (node (lf 7449960491) (lf 990896932522786854) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 3424597) (lf 7969759141945038684196) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 119852807913496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532684431) (lf 1135007169977516086) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 945864779774967878) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 89619861864464) (lf 990885382684377130) (lf 12013723795)) (node (lf 828761849185206420) (lf 9150503880653881835548) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777753) (lf 9150566957436944203852) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 747672308961034248) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 972888576092618820) (lf 33537050976269)) (node (lf 1126004372998078618) (lf 1135019264605519912) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17181671584) (lf 860285394758287372) (lf 17181671584) (lf 17181671584)) (node (lf 974943) (lf 6272631652368769122316) (lf 974943) (lf 974943)))) (node (node (node (lf 10000375941) (lf 3440943) (lf 9002812830075578630164) (lf 10000375941)) (node (lf 127005875364007) (lf 4295327768) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 9297996778346138517550) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930564993069) (lf 1062954526829281322) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112710479093899) (lf 3260771) (lf 90166933291044) (lf 112710479093899)) (node (lf 32439284424723) (lf 927827290380107804) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033618214931) (lf 1080966172667019322) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867093) (lf 1098993770618060882) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99516339626117) (lf 1080953531236483100) (lf 97861098766386) (lf 99516339626117)) (node (lf 135801968418983) (lf 9298275991627431346204) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961290) (lf 1080981565829988436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615675) (lf 828737102253850632) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117288054694580748428) (lf 1117012565295038554) (lf 129749620686916) (lf 8117288054694580748428)) (node (lf 35738221912093) (lf 95661806960684) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 1062954524816015372) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 747674510937079820) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 81370840334356) (lf 11208417415)) (node (lf 57728185999369) (lf 100059853537304) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996997) (lf 1116991671687970868) (lf 5167996997) (lf 5167996997)) (node (lf 132507057823949) (lf 945860937456959544) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301985295) (lf 3195253) (lf 990882084955062308) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 1134992876326191132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995624981) (lf 963882476215304256) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498612) (lf 6124949611188743929864) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 963870385950048390) (lf 100066497314860) (lf 101162049634360) (lf 963870385950048390)) (node (lf 66524279136281) (lf 95663149137960) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020867820241050) (lf 105012756471820) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 70926889558125) (lf 909801896486141960) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319055) (lf 1116971880478474256) (lf 1098999263142936668) (lf 1319055)) (node (lf 1564855) (lf 1116992771199516716) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 945837291984273428) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 76970377838604) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277083) (lf 9002956940865608237068) (lf 77978150488493595035746308)) (node (lf 352291) (lf 9298122862643030704144) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 1080976068271767596) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121032807) (lf 105014367158308) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812045835) (lf 3244363) (lf 6272640672762163413028) (lf 1812045835)) (node (lf 33538124898317) (lf 112155823800344) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 837769590544482358) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 115461539381316) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 3539325) (lf 1062940778772856870) (lf 10805715081)) (node (lf 64325524299797) (lf 9297996768450533867548) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151126) (lf 9150512914241415659596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 666607518621007880) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 981880387217866798) (lf 945866977925742652) (lf 12550643867)) (node (lf 33539064487963) (lf 918836583665713192) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832738461) (lf 74773166587912) (lf 14832738461) (lf 14832738461)) (node (lf 1153060609606975724) (lf 9003074032256896827400) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 872488965) (lf 3260711) (lf 6567806583544469602324) (lf 872488965)) (node (lf 1026919682161262724) (lf 102258474024984) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565257) (lf 1117012562409111596) (lf 565257) (lf 565257)) (node (lf 16846266603) (lf 860285396771553322) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 801730898189238308) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 981902372551442456) (lf 11745419407) (lf 11745419407)) (node (lf 130855776862350) (lf 963870381587464246) (lf 130855776862350) (lf 130855776862350)) (node (lf 8255332403) (lf 945866978798223434) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161436819) (lf 89620666875928) (lf 909820588183814186) (lf 14161436819)) (node (lf 1098979476296204436) (lf 8855364982673246896156) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120901719) (lf 963883575726997582) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283609) (lf 8707610875103090622472) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736280084) (lf 117658683621440) (lf 972892974139195460) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 1117005965339246632) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 105012756250636) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 7305649320498383061004) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1105927) (lf 3277107) (lf 8117396136133673811988) (lf 1105927)) (node (lf 1035923583015338118) (lf 131948911886360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 6863008549512073887796) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 105015306387506) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093893) (lf 3178861) (lf 909817289648930852) (lf 112710479093893)) (node (lf 92487031301390908245950482) (lf 783712100156801052) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222074355730) (lf 9150503897146556252218) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389300) (lf 1062968272133914712) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 98966046916740) (lf 95668450738216) (lf 1098976173398458418) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 102258474057768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 1135026961187029076) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 7969822176946659196936) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489035404) (lf 79167790186512) (lf 909835983359918150) (lf 990879889489035404)) (node (lf 68723570810925) (lf 819754091852234796) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990819) (lf 860278798225293332) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 7305676342096147333132) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122313) (lf 3375425) (lf 8117477200926966628372) (lf 1122313)) (node (lf 32438747504683) (lf 981884780365135896) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688581) (lf 8855355988668131672116) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416036) (lf 1098983324787834936) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745239183) (lf 3342709) (lf 765703200681836582) (lf 11745239183)) (node (lf 31339638579221) (lf 6862999529118679597084) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076869) (lf 1135019264605519936) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 630578719186059272) (lf 8121147495) (lf 8121147495))) (node (node (lf 31337759285257) (lf 112161125400620) (lf 909828286778523704) (lf 31337759285257)) (node (lf 31339638497305) (lf 918833285130780712) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605909) (lf 105015306608690) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 74773770567688) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564827) (lf 810727103401459728) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 102260219002924) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134156258156708) (lf 105013293416468) (lf 134156258156708) (lf 134156258156708)) (node (lf 3293449) (lf 1098955282677465100) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1062926485121990668) (lf 1335429)) (node (lf 1400995) (lf 85764859985944) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 1080977167783411756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161833) (lf 860285396503117862) (lf 7584161833) (lf 7584161833))) (node (node (lf 5033287691) (lf 3260753) (lf 7969741127546529169444) (lf 5033287691)) (node (lf 59927477723173) (lf 1117004865827602456) (lf 59927477723173) (lf 59927477723173)) (node (lf 120960038027404) (lf 9150422830154240180278) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584211053) (lf 120952655151172) (lf 7584211053) (lf 7584211053))) (node (node (lf 3422724115) (lf 3441023) (lf 972868785957175334) (lf 3422724115)) (node (lf 134702591025331) (lf 981870486714056732) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748119) (lf 1080976068271833164) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077753) (lf 6789140484234552836104) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 100066497396790) (lf 1098999263142838332) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 5637668904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 972882532000006152) (lf 778327) (lf 778327)) (node (lf 1153060609204256988) (lf 666609715228344332) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 765693307493105684) (lf 2483134469)) (node (lf 30239724199943) (lf 5637472280) (lf 30239724199943) (lf 30239724199943)) (node (lf 860249) (lf 6715425586424339398702) (lf 860249) (lf 860249)) (node (lf 16040943787) (lf 93464864260138) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217707533) (lf 3440987) (lf 8117396144929766834212) (lf 42334217707533)) (node (lf 16174669969) (lf 1117012562409111576) (lf 16174669969) (lf 16174669969)) (node (lf 647185) (lf 1135007169977679926) (lf 647185) (lf 647185)) (node (lf 16443662547) (lf 1062960569982378058) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 85766403620892) (lf 93465468239914) (lf 46731190542357)) (node (lf 65424633258023) (lf 1080949679992766492) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385241) (lf 8043744299713359953998) (lf 5973385241) (lf 5973385241)) (node (lf 1153058410315284696) (lf 7305676339897124077576) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86322065875085) (lf 138549404860480) (lf 1098993765584617540) (lf 86322065875085)) (node (lf 33539064504349) (lf 138546787287080) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 909832137485139980) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 738667311682322444) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 891794094777925652) (lf 2617368583)) (node (lf 22542605918217) (lf 819754091852234776) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 837768491032854580) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 990896933328093234) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 918820095555379338) (lf 3342701) (lf 1098968476817063972) (lf 918820095555379338)) (node (lf 133602945179827) (lf 85766202294300) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089988771729391762) (lf 1080966172667183162) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641320629) (lf 1098999268176199772) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691192343) (lf 113260637044776) (lf 101159633649720) (lf 3691192343)) (node (lf 31339772813353) (lf 5637505064) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733373595) (lf 8855419057754612645974) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 74771354583048) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 981863889643962384) (lf 9002984000946279481426) (lf 778273)) (node (lf 95509714830349899919687724) (lf 98961684070444) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7852597349) (lf 105013293056020) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 9002776796880513089548) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1677860873) (lf 3506497) (lf 8117513229723985657876) (lf 1677860873)) (node (lf 90068884532267570048622626) (lf 102258876825624) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928551710733) (lf 7896134304032744914996) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399366860) (lf 115461539381308) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11745222791) (lf 3424633) (lf 828753595465138214) (lf 11745222791)) (node (lf 64325524299827) (lf 8855247889082935050268) (lf 64325524299827) (lf 64325524299827)) (node (lf 48933972254741) (lf 1135020364117164096) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 7969624018563054534664) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054144109948558278664) (lf 117658683621420) (lf 972878681561825336) (lf 84628054144109948558278664)) (node (lf 66524816023593) (lf 1116991671687872552) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 115461539487826) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 8707754990291166740488) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 855771900466610318) (lf 963849490866372624) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 581699) (lf 1135009369000722476) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 860278799299035172) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 972854491232108556) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 7748371182666264117268) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 85767544340504) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047012421) (lf 119852807913516) (lf 7047012421) (lf 7047012421)) (node (lf 7449976939) (lf 891817740720455718) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3277139) (lf 765702100633337892) (lf 10403029131)) (node (lf 1433647) (lf 981897974504865816) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 100061195796534) (lf 5302214727) (lf 5302214727)) (node (lf 13577380161132323242088) (lf 129755190755396) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 89619861667856) (lf 828755794488393770) (lf 10134659219)) (node (lf 101716973625493) (lf 7600977378459460927516) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 8855401037858544992332) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 113643749955258445950943288) (lf 738665112659066888) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 918836589504331834) (lf 972886377069330500) (lf 1286173)) (node (lf 138001260109979) (lf 927853678659469352) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248755873) (lf 860268902083624972) (lf 17248755873) (lf 17248755873)) (node (lf 1007735) (lf 666609717644263436) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 7748434233061047418900) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 138546786926616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101532535097922191368) (lf 9297969756748374245422) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1941613) (lf 972882534281707562) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136196747268) (lf 3318163) (lf 90164517371940) (lf 81000834017453136196747268)) (node (lf 16107552912) (lf 810733698323644444) (lf 16107552912) (lf 16107552912)) (node (lf 925713) (lf 918836583665762362) (lf 925713) (lf 925713)) (node (lf 16846315731) (lf 990907373118521426) (lf 16846315731) (lf 16846315731))) (node (node (lf 83417800140907063963435012) (lf 89620667170844) (lf 972870984980430890) (lf 83417800140907063963435012)) (node (lf 135802102669491) (lf 9298122869240100470812) (lf 135802102669491) (lf 135802102669491)) (node (lf 16644776150) (lf 9150566958536455831630) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410315055288) (lf 6789203534629336137736) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121506840682645) (lf 963883580894396494) (lf 1098997064119550020) (lf 121506840682645)) (node (lf 68723570860061) (lf 1135043453861691432) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 990896930777956364) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 6789149493632830849036) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 909808493555908628) (lf 11208302727)) (node (lf 57727112241161) (lf 981883680853491736) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 927840484519837748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623227781164) (lf 1098983324385181746) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3154239499) (lf 3457393) (lf 7969903257133114802212) (lf 3154239499)) (node (lf 6863008549520194945170) (lf 963856087935975452) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327403610195) (lf 9150566947541339553850) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641205941) (lf 134148204068959) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642899) (lf 138549404860456) (lf 891813885987291192) (lf 14429642899)) (node (lf 35737953558553) (lf 136347495268392) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855771) (lf 9150666044325327929434) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 74773770502152) (lf 2072701) (lf 2072701))) (node (node (lf 778263) (lf 702640712344371216) (lf 9003002018643323879512) (lf 778263)) (node (lf 516155) (lf 837769590141796396) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 81370236354580) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 828739301813977100) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79174032212100) (lf 3227973) (lf 972858890352525332) (lf 79174032212100)) (node (lf 837765199679471754) (lf 112155286831128) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315628109) (lf 1080962874132299828) (lf 7315628109) (lf 7315628109)) (node (lf 7584210991) (lf 12818645052) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973577) (lf 3187075) (lf 909818389160493094) (lf 1140973577)) (node (lf 33538930286629) (lf 819740898383806492) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672045589) (lf 138546787287104) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 9002641686692668473352) (lf 16712130775) (lf 16712130775))) (node (node (lf 84628054252200188107194376) (lf 138546786959395) (lf 9003074058645175894072) (lf 84628054252200188107194376)) (node (lf 136901614297269) (lf 918834384642424872) (lf 136901614297269) (lf 136901614297269)) (node (lf 12839492372788973043788) (lf 860268901815189512) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 114852675792886373586534460) (lf 8117513223126915891208) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214797329) (lf 927820693713305616) (lf 2214797329) (lf 2214797329)) (node (lf 1663171) (lf 117653516058668) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 105014366797860) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 1098955282677530636) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3424537) (lf 909804097522712588) (lf 548869)) (node (lf 1319057) (lf 1134986279256752144) (lf 1319057) (lf 1319057)) (node (lf 5839118407) (lf 927853678659469356) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642343) (lf 945860936114782244) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9664798852) (lf 3457353) (lf 9003001981259928535060) (lf 9664798852)) (node (lf 33538124898341) (lf 136347495432216) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551661581) (lf 9150666023434607001652) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 108858027065412) (lf 16175194287) (lf 16175194287))) (node (node (lf 88520417976457) (lf 3441021) (lf 909818389160558630) (lf 88520417976457)) (node (lf 64325255864341) (lf 837755298235498524) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 927853679062138956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 666607516205088776) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957988797898440714) (lf 918829992434565166) (lf 129749620391996) (lf 85232590957988797898440714)) (node (lf 16644513972) (lf 1116992771199516712) (lf 16644513972) (lf 16644513972)) (node (lf 121510733389981) (lf 105012487749640) (lf 121510733389981) (lf 121510733389981)) (node (lf 141304224719069) (lf 9003001974662858768392) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335443) (lf 3326245) (lf 7748380189865518874644) (lf 1335443)) (node (lf 98967120789636) (lf 2953117720) (lf 98967120789636) (lf 98967120789636)) (node (lf 7047012361) (lf 1080981565829988396) (lf 7047012361) (lf 7047012361)) (node (lf 8255266859) (lf 105014501376038) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476885643) (lf 3490133) (lf 765702103586127908) (lf 11476885643)) (node (lf 11745452199) (lf 131948912214040) (lf 11745452199) (lf 11745452199)) (node (lf 130855776895174) (lf 918834385179476022) (lf 130855776895174) (lf 130855776895174)) (node (lf 7852679251) (lf 972886383981690950) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 918823943845543952) (lf 93465468174378) (lf 14161207443)) (node (lf 1098979476296319140) (lf 9298077833243826683932) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973401685) (lf 9150666036628746534988) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 747672309497905160) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51129237020685) (lf 1135009371618508858) (lf 990902974870536260) (lf 51129237020685)) (node (lf 1126004372998013082) (lf 113255335444520) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17181638816) (lf 860288693293219852) (lf 17181638816) (lf 17181638816)) (node (lf 909407) (lf 6789140486433576091660) (lf 909407) (lf 909407)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 828743699323617300) (lf 11074117765)) (node (lf 127005338427527) (lf 112155286667288) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291179273090748661770) (lf 95663149285422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930661) (lf 1098983323848310826) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 86321394720901) (lf 3309923) (lf 1062939679261163556) (lf 86321394720901)) (node (lf 63225878470707) (lf 85767544438812) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020456222141603906) (lf 1116994970222854202) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 990910678095855704) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 810733704834072708) (lf 1134996726765027356) (lf 990889780730888242) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 95660598984744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 1117010363385823316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 828737102790721544) (lf 8255135803) (lf 8255135803))) (node (node (lf 990879889489084564) (lf 1117012562409111619) (lf 134148204068932) (lf 990879889489084564)) (node (lf 68723839311917) (lf 95663149137964) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 1062926485121916940) (lf 1925315) (lf 1925315)) (node (lf 8658067521) (lf 6789167508031340363788) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3178813) (lf 1062930883168206868) (lf 13355901063)) (node (lf 10920940896786378440712) (lf 918834384642424856) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6241755211) (lf 1135006070465888308) (lf 6241755211) (lf 6241755211)) (node (lf 139104396091597) (lf 972882535221231672) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81605370723237347941498886) (lf 3228021) (lf 1062939679261524004) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 6862972507520915324956) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 981896874993221696) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980596) (lf 6272523563778688778248) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13745439023113) (lf 102265520603180) (lf 1062950674377506872) (lf 13745439023113)) (node (lf 35737953542185) (lf 819754091852234792) (lf 35737953542185) (lf 35737953542185)) (node (lf 1126020867820175514) (lf 105013293342740) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 70926889558077) (lf 945830694041976840) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1564833) (lf 837748699420786704) (lf 1099008059235991656) (lf 1564833)) (node (lf 1564847) (lf 1135007169977434156) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 972882532805312532) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 990868890009960460) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 972854492306014220) (lf 1106053)) (node (lf 417827) (lf 8855419019271705673744) (lf 417827) (lf 417827)) (node (lf 127007486173319) (lf 1117004865827602476) (lf 127007486173319) (lf 127007486173319)) (node (lf 66527500754985) (lf 1062954526426628132) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2885787659) (lf 3293515) (lf 6789149506826970382372) (lf 2885787659)) (node (lf 59927477723179) (lf 963882476215304216) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886871693) (lf 7527109351664846848054) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 115455096930372) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3359103) (lf 1098969576328691750) (lf 720655664502898824)) (node (lf 64324987297813) (lf 918820090991345692) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 9298086866831360507980) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 9002677715489687502856) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127515) (lf 1080959579020197934) (lf 118754235842620) (lf 14698127515)) (node (lf 67624059232307) (lf 1116994970222805032) (lf 67624059232307) (lf 67624059232307)) (node (lf 16980353181) (lf 891817738707189768) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975708) (lf 6272559594774731063308) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 765693305077186580) (lf 1409359877)) (node (lf 1026919682161262724) (lf 4295295000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047159877) (lf 1117024657037197356) (lf 7047159877) (lf 7047159877)) (node (lf 15906726091) (lf 860288695306485802) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3490135) (lf 801730900605157412) (lf 1155085)) (node (lf 16040452263) (lf 1080981565829988376) (lf 16040452263) (lf 16040452263)) (node (lf 647245) (lf 981884780365381686) (lf 647245) (lf 647245)) (node (lf 7718199347) (lf 972888583004946506) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 89620666974236) (lf 945849385739649066) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9150512887853136592924) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 981897974504915022) (lf 5973401625) (lf 5973401625)) (node (lf 141303956283577) (lf 6789167505832317108232) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663781805736280076) (lf 117660831105088) (lf 990907372917112900) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 119852807913512) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 76972189843468) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 7453223273088327909388) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1006706695) (lf 3309875) (lf 828743702276407316) (lf 1006706695)) (node (lf 1035927981061849222) (lf 136347495268376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 819754092523339828) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722466349) (lf 97862910771250) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 702640716170477700) (lf 3244397) (lf 945846087204765732) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 810733698323677212) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410953375891) (lf 9298077849736501100602) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 1098997069152944216) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 810733704834072708) (lf 102265520603176) (lf 9002956961756329164850) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 4295327784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 1117024657037197396) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 828737105206640648) (lf 16980598971) (lf 16980598971))) (node (node (lf 270363) (lf 918813493921251344) (lf 972886378143219782) (lf 270363)) (node (lf 68723570810909) (lf 837768490630152236) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 860280997248581652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 7748398199865981878284) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13745036271623) (lf 3408193) (lf 909808495569223700) (lf 13745036271623)) (node (lf 32438747488267) (lf 1080963973643681816) (lf 32438747488267) (lf 32438747488267)) (node (lf 59928551710789) (lf 9150503893848021368884) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218402152652) (lf 12818350140) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13892722831) (lf 3252619) (lf 765703203097755686) (lf 13892722831)) (node (lf 64325255864371) (lf 810733699129049116) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672078421) (lf 113255335444544) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147479) (lf 7305541231908302716936) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945329673) (lf 112163272884268) (lf 8707773031077955321912) (lf 48929945329673)) (node (lf 66524279119913) (lf 98961684070440) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398294557) (lf 105015709261880) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 1062924286098440200) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237135) (lf 9150395787665754980368) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601568) (lf 981886979388424236) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 81370840555540) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 891789696731480076) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 6789140490831622602772) (lf 1597573)) (node (lf 1466531) (lf 85766202163224) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 1117005965339246636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032745) (lf 860288695038050342) (lf 8121032745) (lf 8121032745))) (node (node (lf 2885902347) (lf 3293521) (lf 8117315080136474017828) (lf 2885902347)) (node (lf 59926403915789) (lf 1135019264605519896) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756131049612) (lf 9297996782744185028662) (lf 129756131049612) (lf 129756131049612)) (node (lf 70926084186217) (lf 6979878975) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570207763) (lf 3506559) (lf 990883184466690086) (lf 5570207763)) (node (lf 99517816152213) (lf 1080949679992602652) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 1117004865827668044) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305946681) (lf 738665109706276872) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 981884785264377910) (lf 129749620686908) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 131948912050216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 105012488110088) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 7453151215494289850380) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 801722102096216084) (lf 4630618117)) (node (lf 56628540203047) (lf 119852807553048) (lf 56628540203047) (lf 56628540203047)) (node (lf 729097) (lf 6862999539014284247086) (lf 729097) (lf 729097)) (node (lf 16846250187) (lf 891817740988891178) (lf 16846250187) (lf 16846250187))) (node (node (lf 42334217805837) (lf 3490139) (lf 828752498369429540) (lf 42334217805837)) (node (lf 1425552) (lf 1135026961187029016) (lf 1425552) (lf 1425552)) (node (lf 7583948817) (lf 8855419040162426601526) (lf 7583948817) (lf 7583948817)) (node (lf 16443662515) (lf 1098989372571549770) (lf 16443662515) (lf 16443662515))) (node (node (lf 46730922074117) (lf 783715955829489692) (lf 1062942977796112426) (lf 46730922074117)) (node (lf 93696104730989123407757334) (lf 1134992876326518812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426865689) (lf 8855401038958056620110) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315284664) (lf 765686710423339016) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230805) (lf 927853684363739212) (lf 990910671452045380) (lf 121506572230805)) (node (lf 68723570860085) (lf 1117012562409111592) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 909804096918732812) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 8707601870102859120652) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 81370840268820) (lf 4765048839)) (node (lf 57727112241189) (lf 98960341893144) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 837768492375031860) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016382146554406048989228) (lf 105015306682418) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918820095354028164) (lf 3285391) (lf 7969885242734605287460) (lf 918820095354028164)) (node (lf 102816485367955) (lf 918820090991181852) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970752647314) (lf 1135009369000935482) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664576181) (lf 129755190755432) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838675991) (lf 119857706909736) (lf 101162049568824) (lf 5838675991)) (node (lf 31339772813337) (lf 117653515894824) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139035) (lf 9150566962934502342742) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 891787497708158984) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 702640709391581200) (lf 990907373722501202) (lf 221207)) (node (lf 95509714816837451367415836) (lf 1080962874132037676) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047258181) (lf 81370236289044) (lf 7047258181) (lf 7047258181)) (node (lf 2105593) (lf 801717703512834060) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2751602697) (lf 3522881) (lf 945837292588253204) (lf 2751602697)) (node (lf 90068884478223274941366282) (lf 918836583665713176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241755205) (lf 9150512901047276126260) (lf 6241755205) (lf 6241755205)) (node (lf 1957999) (lf 118760074313788) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3449251) (lf 8117396146029278461990) (lf 13892706439)) (node (lf 29140480991253) (lf 9150395794262824747036) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 119852807913536) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 8117197971152999383048) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210772) (lf 119857706909740) (lf 990893080071340088) (lf 84628054252200188107210772)) (node (lf 66524816023577) (lf 1135006070465789992) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556749) (lf 118760074371160) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658288700) (lf 9002902895471056437256) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214830105) (lf 981863889644290064) (lf 2214830105) (lf 2214830105)) (node (lf 614467) (lf 112155286831148) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 860280998322323492) (lf 7449927719) (lf 7449927719)) (node (lf 3326221) (lf 990868890010025996) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 738671709728833556) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 963856087935844376) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4765294601) (lf 131948912214060) (lf 4765294601) (lf 4765294601)) (node (lf 8255283307) (lf 909832139229970470) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476770955) (lf 3293523) (lf 765702101170208804) (lf 11476770955)) (node (lf 25841409253391) (lf 1117005965339246616) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 981884780365217846) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194349) (lf 129749620613188) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403094675) (lf 89619861700624) (lf 828755796904312874) (lf 10403094675)) (node (lf 134702591025317) (lf 918820091528314908) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068054) (lf 9150548943038434689100) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113643749955258445950812216) (lf 8707601867903835865096) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 927843788759089210) (lf 108858631045188) (lf 15944730714125)) (node (lf 138001260044443) (lf 112155823800360) (lf 138001260044443) (lf 138001260044443)) (node (lf 17181671640) (lf 860277698176778252) (lf 17181671640) (lf 17181671640)) (node (lf 1007727) (lf 8707529812508821061644) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 7969795161945964691476) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 98959536521240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 819750793988456494) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 990896932791222314) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 81000834017453136398098436) (lf 3514795) (lf 945846087204700196) (lf 81000834017453136398098436)) (node (lf 1966224) (lf 837755296490520604) (lf 1966224) (lf 1966224)) (node (lf 1513271052682756112) (lf 927843783054721082) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16846315699) (lf 115461539561554) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840614172431630340) (lf 918823944650850332) (lf 8707836073776157229098) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 8855419025868775440412) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 9298140911126400680014) (lf 1794139) (lf 1794139)) (node (lf 1153058410180837560) (lf 801715505026449416) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 121506840682637) (lf 963883583041880142) (lf 120953259130948) (lf 121506840682637)) (node (lf 35738221977645) (lf 810743593928343596) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990887) (lf 990868890211549196) (lf 1990887) (lf 1990887)) (node (lf 1153058960071049406) (lf 747674507984289804) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 945837291111743508) (lf 13355786375)) (node (lf 31338833158153) (lf 1080962874132037656) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058123378647646346) (lf 98961684168756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091627) (lf 105015708975160) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723147) (lf 3482023) (lf 9002956954059747770404) (lf 5301723147)) (node (lf 8929061901273753084066) (lf 981870486713892892) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972369429) (lf 9298276008120105762874) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461493) (lf 1099008064269221996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159239) (lf 95668450738220) (lf 909828284765208632) (lf 12282159239)) (node (lf 66524816023607) (lf 138546786959400) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407790235) (lf 9298239996915272777818) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 1062924286098374664) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614215221262) (lf 7895909104260166680592) (lf 1062968266563846232) (lf 86441664369572614215221262)) (node (lf 516151) (lf 100059853537324) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 909832138022010900) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 7453313345080875483148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79174032212100) (lf 3260741) (lf 8707836061681529323540) (lf 79174032212100)) (node (lf 1053944579064422562) (lf 113254932676632) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241755149) (lf 1116991671688134708) (lf 6241755149) (lf 6241755149)) (node (lf 7449731119) (lf 6980100156) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 3219847) (lf 972868784883204134) (lf 1140957193)) (node (lf 33538930286613) (lf 7527091322972686172188) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 981902372551442496) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 6272559592575707807752) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 138549404860460) (lf 108856349327420) (lf 1269787)) (node (lf 12416630964) (lf 927841584031383592) (lf 12416630964) (lf 12416630964)) (node (lf 14832853197) (lf 860277697908342792) (lf 14832853197) (lf 14832853197)) (node (lf 139105067245805) (lf 9002956938666584981512) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 4362346521) (lf 7896134284241535614992) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 119852807749676) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 105014366863396) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 7969885229540465754124) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p30198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a213ec21504f90a0610a828084ff085413f446187fa118222dc3fd08b511661fe845886930f941a4434d87ca0d321a7c3e5069d13461ff84d087530f8c1d443a387c60e8a1d0c3e30741093e109824e8497084c125425184260942141c21505050b7610b82dc85c3085c17044d987fe1362269c3ff09a509261098248882f0fec20b434787ca0d1a1a5c3e506950b9610b82e485bf085c16f42e3842e0b8a142c215050910661fd8418882b0fec20a441187f61042209c3fb082511761fe845c88bf0ff422f44d787fe135a8f9c68523e547be1fe91eea5830fec96052cf8bd2495294cc215253108b62f5822ca44f0f9491352cd826a31fa403c8f7100d0936301824c906323dc41848af917e22ba42ac8f710a94b2e0c681c2a5930f1c5ec502b910223aa813d02720550aa615480a305014b1e3ff88eaa58b197c33185cea587065c0a552c180d2180c20c51ad842e1d3c3a482e481e303d40788028a0e7005c2dc822a89bb41cc26e84f709e6417a839d07309d6139c8305073a0e613fc8d644d587fe1352813d2c1204e13fc88452c189d6139c81252bf83f60ebc95ec181035946be27591aea57713fc27591b0902f21e440b4f5b8e9e0e8a785c6830d02173a47ac8f711e93bde77b8f0b145e0d7c5154f0b86ee0d945bd4ef786f20d8c1ba8a649dc33d7477c81a51e19069e0d38ef7035206ac7704ef79e16069477b41a79e0a3bac0d38f5aa3b3010403e5113909221ea26fd069237a137c8da510fa10e470c27491d889ab1b0426a4a71a57629c258ccbf316322c2c1d68ae2a05740ac88984e9221d135609684d4998f0ff431d85ce97e7331c60183af17e50e961f183a4907b21ac41e52bba5760dcc1ae8b86a5772e641b08ca294e329c451d835b150d4ae609184d6a56f4ac495952b585ca00a413d8195074d4ace02e824ea56318042fe87be859b083c1664cc787720f1466352af87fe048c26a52ad8e9e0e92955cceb164a0ebc66652a987fe1352953c5e904551fb645e87eca54b010404152a3869a4a860af8082a53f036c15243a787c60e9a94ec3e30e9e0e9a94dc18d03914a6631d80ab05054a5e106808f04e54a56347868b0b9d4a4e106808f04f14a463ec85a6a34f11fc23d846b234d4a3e3d987ab0e794a363e28776a40b0fdc314920525114a2e01b9286a513083404c8278845f084411752878bba100a440c8bd11011ffe45e87fe844f011c113422f808e08ba942c883100321ac4005283840a1eac940c58d0b493df67be8f8709ce3daa93fc5bd0b7e1d6a8fac60323e949f609d81aca4f71edc3da87b3048a0d3c0f782b2a4f31edc3da8247056549de07784aa91b3240c48288d8a4eb1f1c1f6422d84220c8c11652738bb61db432d5271a41a2072937c0d90f9e1efa936c16f09ee04fa935c2b3014a03e422e5269813209da8f8c6a909ee045436891f1059d212647e8848a4cf084418e822d809208b2932c0ef021d09361098069055e0932931c18f0316116a930c161005206240fa48419222210292fc1e703e6043a408c905102103663a587490b9d035606a801101b14976109824ca4b7028422e51f5842647d292cc1830a911e5607c8794a4af028422f5255808e08aa929c04523fe00a2928c3e30eae1a043df41cd87c61d643df41cb839607840e652398b6248e432d524f85f613fc08a8140a49b0dcc1b08c98a49717641115249821201f2923c30b052a0892922c4690cb51cfe3a787be8e771cfc3d6873aa487070406b5241919e208291fc8a91222200a244c76b0912196a91ec02d090203fc05d523b8b6248e646688fd118148de3b584fd0da148d61048035052e0892919c03f0212034a918c20906160a1c112522f8c460a4432b48cf91de233a916c5bb0b6a0a02915c30b24531db43685163a44a458a3f1c7e311d21b42913c70902c60d2a912c42b22e9488e0e08148a443178401d84ff0805487e35f875905c5487627581170281486e2f1830f0449486638481630a3d485e0a088230ffb235c3fe5215834e122405f521382ae1bbc908c17b10a71c8c32ec80b117e23e20a8c3df02aa1bc419b872310a62444478414b8e9a1592043c1510026052a042c087001e021232cc3fd242116a632e85a90cb1051e8ff8146a42318ec055845ca41f027c1538280a417051c01091ff0216033a8ffc11f023a07d28f8c84911fa238a3cac69109551e4e3c987ab0f2920be10b831b23e11fae3f5882e906b47fc41a488991fa2222002c00500060bd4905520d91fa20d2465c6230c4244b244ec7e311391f7e3ef88caa4170e2c35482ce909b1f8c426520984220c741135207911a23bc44d5205888e1f9c41d52038cb6480644491ff91fa2332415c8ff105547f62f491c4911f084411347e78fce223a115c211045520a647e8828a3f7212c41bc8ef106d19d6108822e82c305740b080288ce319d42da8670a3f3057c0ad8028a3ef063c2b251f580d2093a8f9c44d09551ba642e891112010fbe1ed83ee8dc71ba42db86e286b347cc8fa837106b229928fad1f319460d5c54351f386d60d4c1b48a70a3e3048435b82e0a3df062c0c7845ea2df47bc8b7848722bd47be23a847122cd06f60db81bd03e947b60f281eb0391088610482209faf3f5c7d482f91fd947ae3d887ab031a0e92030c06100ca07d28f4c045029d) (ReplayFast.packedGroup 6 0x27be5308b7513de2f66102930c93df321c25e89ef17b231dc0778a6104062dd42d287af095a12e463780cb24ca072c632c05f25492f66530820316ea12c463792a301961ec40e591ed23fe4cec0874b7594c22f645ba8c6497b329845ec8c65a516322a5ecca6118fe31bc63287c717b219442b5858319061d0c96f4c7f8b1a29825bad2c918c92bde0209247005129867cd8a61040e16943e98b75191529866328af726262bdc6328f9b14c23f9c6438c7f015e16046418183260231bc2b581fb264e06bc3cb880f095e22c463b88e90d0a10fc93b4c7fa62631fc9808c6f08022f6405b8fe49fcf3f9c99f52cd900e21c41f84fe78b1629862b58af718ca07ec64583c925d621d440a8fe718de29840579340a4d718ec2554f938bfe105a530caf718ca0f24530808718fe04d47c980b717b13f9e57b8c6503f6322c1e493329f372bdc4f78fe724d64b3463780b314c231fc0438579026a03547cd52cd93de12f4643929f8fa2199c998526b9fce162c06a8c6515ee4c4c7f389ef0b1631bc63f8af70166298404381351f253f9e64589ef25d22bdc63281fb25d621d440a83c914c249ac7f380af259a06ca7f3c9ef253e3f9a974caf718ca07ec975886f11ae21d440a886b0f8e0f242b592e918de02cc9a0c1b3259a298299fc4b918dd4cf633386a2a67701040a652dfa5be4c1a99cc18f0b06072299bc19907494cd62f58228a6674bac3e3887510de21ac40a88d725d14cc63c887b50d454cbe2c585a4a65b12442d2532b840a1634986532989861512993c3ef035e4c9640a8874a5171f4c9455261818e4982987c181261d06260c4818b00514c3e1de930ea64705540bd53218d6a4aba1a1c1f506860aca98fc65b263b1fdc46a531b8e021efa35dc6bb0f7d4c6633f82a2a62f012433a53158e9a16043c852eb87924baa989c3c517b14c460c0930f8e8a0e5a986c7d90b494c2e318827ea6131f1c983c3ef260b1de4981c8d710dd4c063e9858b25454bfe4138882a5fb0fb4943817aa5f747e41a652f98eb215a297bc13502ed4bd637b81590a1d205e40b890ca5e706143a383969fa33f4414b913ea5e306142a452ef80ba4972976c15702f54bae3e383eea5d315ac2bf8c8318fe060c3a18547035a13ac3bb52e78bd208a2972c603082d4b8e0f5810ea5c3060c2ba904d8e8615225bacaf718ca2dd45308387010e31fc1b981350af6413296fc1ff14c1242e435890aa4830a5c91a92410cb54a061029280a5bb06643ac8566a5b704d40d652d983f64b5e3e683eea5ab160c2d252d38d0e1a8a968c67705454a2e2c7928aa57321bc1f752b781de47ca95ac0a101ad238643b88e0a547081c2d2529f81622f62945c2050b494a1e4058874a4eb060c3a1926d8986151a935c57b18fd0a9633f82a4a4d31d0c2a35259840a169a927c8810ff120f641e880ca497028c05584aaa48f016402d81f4a46f15ac2d2523183be2312915c6850959486e00c807ca42b1a1435152138086223a907c2172569482e022920aa40b0f9495151f184264ada538c20f23e124661fe926a922f14c490944df89ba137a48ac02f24d9244e019921482a30d940a849118bb648da487c5e3245512262ed8488920b121c94549038132481247fc3e1253d23f677b8a7087b70f6c93a48f787e64a1a477c62924d123a62c9925891bf00e490d48bf8bc648c245ec209249522de01d924e90f3085490742c9841e0b2210ec20904390fc61ed83f085470f841514275841a09d213cc20d04f109de106827688970fdc225433787be0cda120c20b048108f6105823c847f082c11f42a587c20a92223c3f7088d088e1048222843f082410f4273841a09ca112c20904490b3e10782ce8597083c16543ed87b60fb21f5c3db07d50fa61ed83e888070fcc20144c987f21322263c3f9098d13361fc84cc8a93164c2a445458b26151243bc87910ed216643c8858906721e441941df917e077a453c8bf114d205645f881490d722fc45b480b917e202a006c86b0019209e43588268fef21ac3fb485190d621423f2c8bd0fc9225e45e88968feb22f43fa489f917a227a46ec8df11b9221e46f8886908f237c42348a591ee2292456c8f71159221647b888491af241448148b3920a22ca451c9051145217e482885e907f241441f48c1922223023f4c9110fd122c648888b091532444454485d922221720c3c8d7030d232646b88e890d3235c434485b91ae216a073c8ef01cd22ee47788ba911b23bc44647f191de1fc2449c8ff1125206647e88188fb723f43ed489991fa22623d4c9190f51231e48987a8918b245c3d448c3922a1ea2460c90f0f5116c646285b09037230c2d84819918216c2406c8c90b611fe646385b083bf206c0ef47e99032077a0c3c80d030d039e3fc80e6801b1fa400647e58fca00323f0c7e100191f763ee800c8fb71f6c00643dd8412176c923439587ba0e521cbc3dd072d152e2c9854a8a8f164c2a3450d8b2a1432285c5950a15143e2ca850e888b0fdc222444987ee1122221c3f70885132e1fc84ca855308541544f5b87c63d6a959c2132565331e10a8cc6a55b0f8c956528987fe4ae2113c211044d49e6314928881eb03d493c526387fa498a92bc3fd24ad48861f99220a46b177c91a521f842e487a92dc3fd24b54826024920885670f9c15942298422)) (q (ReplayFast.packedGroup 6 0xf8c1f28ea1271a3932128c2511b1e3a647549371083e365a742c09f050938ae04780ba9b1f38ac6c793711b15363e128841d26e2363a715c251084e10cc7424e2987c60f9c713c63b01560a12457c8af1189389631188189c471ffc0a04da18c52111a48acda1258e24526d0c5d505f63682710c59701ca077a6d0c6a91b41387e3f2882484a30f941f3860300d2094270ec62f24ad386e03f8dcd803203426c0c3e7056d0bb61768dcd1b02386a70cc05f0105360620d842d1c3a31946c04e17a64a06b242bc7f501790bb642b82ed1c5613fc70d4e158a9a495a709c5111beb017c20b4d69812248f2176c85705da388c27a8e1a85db0bb41f2873107090bb642b813127320bb470d84e91c424eb41924857a75e385441188c905da0b9c9cc8df5007220943ff8141270e385c7158d691c52384c41088cf22fa215c70c83c90cb611e470d4e1790ae0bb41738e1f0da20f2470c4d69a73237d401c93af05da0b9c6b48e251c2a20943ff814110ae0f8c3c58e19075e0f2466b4d69a75e4e646fa803905da0b9c70a8d69104938569cc8df5007238542ec8e269c2b4e646fa82ed05ce45f41124d698ffe35a242bc8571c3135a66b481409b431c4c27b86ce90af45f49ba813103ce07b442b8da10386069456a485790ae4e9470a4857a75a388470b93991bea389c2ec82ed05ce45f49ba8039044a20943ff93af10ae4ecc0a04857a76238ac9cc8df51c4e176417682e722fa4dd401c8225104a0ef442b93b389d2386a70bc3e3276238ac9cc8df51c4e0bb418a8e1704c22e2a9d8d3991bea389c2ec82ed05ce45f49ba8039044a208c46488250ffe04c41f186c31c3e0cac9d68e21243a13ac3689397877a2fa29bacdcd05da4e5c1898e151c321ef43d883e726ea30fe35182b894a70f941f38c3f06ca294a9cbce17273237d47138261169e45f69cb8e189ad306a470c49ab88f2196a42bc7ff275e4e646fa803904120bb41738d6907c60f641f283e7027e05040fb8cfd1982311c64e89ab0db606040aa8cfb22fa215c0ef80e101ba1f9270fc6a91c3e38529d7c117022a388470a93ad87c60f949d5c12d0d820b929d4c62f0cd5387e1f183e50d4a1a9c172812d1c41384e3118e1f1c254e969cb93a48fe31fc405d40018002000c13c91fb059d4dd69cb83e317d24e449ba5397a73237d414a8287272d4e9e682836519414e961f18be9273e4dd29ccd39527314e8e2f5822aa743042415b539f87c60f9c957539d84fe09f42da801104554e6e3d887bb0e6d4e666d093991c2e0bb41f181e703da0f9470c939d27360c8c6e681c3034a2b445698ad506be0ec458c86db15c94e6e70c8e2b1b424e749cc8e170f621eec71387370e2a4e6c527539d85320a349cb539b87ca2f96601835d17c94e66176831f06220c7470c8e2b1c2a37349ca8da11c360694354811505da0b9c1f984ff116e1fec3fe884910fe0b3c482838b272f38a49c88e12a72b1ef43d883e705724e4e96786a2a7230f8c1f3930aa71f0d7c1ae813f258e1b3a9c6c6b705bd4e2e1d78c58a713023c05e4e1f87c60f9c30d8621050a02ac70f53838716188c94947f18fe220829bdc3e507071cc41c15379838247a29bbc6b50f161b9a9b9caef15da0ec457c52af813e09f261ac511255d0bbe357811b09910bb61778e1526e60bb2177c2ef1bea0f949bb82ed87ca0f9c1768c3507c631341778df5179a09b4709827f04fa18c404f8e29052e3682177d33505dd4dd61c58e1285df19d470a8e1b270e0bb41f28e2b05de37349c1803b09fe4de462786a9059a213c42487ff11c604fc367837726e919d61f183e505be0b742db80130ce94de69b982fb1c290bbe71583e307ca3f9c9bd8e1505de385c1c0d37907014e1e71385d71c350bb61f2837f05d94e1635486cea7070f8c1f28111022a0b7470a42ed85da4dfc70b53818d6a4a229bfd37f06b60d8452b537f94520d745b5537d87ca0dfa9bdce2b07ca389c9bc89ef07021c5470b53798f620f943dd837f0e6d0bb69b98e1507ca0bb46fa937785d64dd2176d3731c2a0f941768e2b05de4dd2176d3731c2a0f941168dcd05da4dd61bf8e16a6e70f8c1f282df05ba3f9c2db86b70026373433a8e2b061e37d29b8c3e507ce4dbe02e8248a6ab14c49aa4221a5fe088235dc6bf0d754db63a28778a6d71f649515369840e4a429b3c7db0ff604fa9b2c0cb040607229b1c1990eb215929b0c0e901d600a29afc7d70b454cbe3e9932ea6bb06043a28394a6b71c1c1a745a3840a168a9acc2070b4d4d5e37b8159066d4c461e8826d26214d560ab86ef0a194d4e361832a85a747e401482d30695494e04f821524a545f61b281550de20cda38bd17d22f21c5c8f3517d8e261c648be53518c9a1df29a7c1630a454d36095812703e94d2e0e4929b03160a0a9a4d1ff268f01040a445718f8e1d0c2b89306a68b0f8c0c681f4a68706341d3534180ea4c8a935c2810d1249aa99fc69101f212b2979c3ad04da4bca999c39707de4cc642f886ea627027c978c63105014ba63a392f0a5bf0634956424180a20902964c07502f547b63a187789fcf048416e485982c614823d4c8590f513f961ff83fd0ac53e6e0c681c699171134643c7ab0f5e159c641c1eb095531fe40b81ae98ef205c3bb4c6f808a033a5bac0bb0fee220a530c7e51075) (ReplayFast.packedGroup 6 0x19d46ff8d9f1c0e239417385411c220c6c35b8dcb05ca35f4274801300421ff40678109085a35fa3fecc410bce372c01d81e703da06740e381410f1612443fe887f080619cc31784651c0931066e58dfd273e37dc7078623051e11e45f9c03b07c6100c441887d1002233c0a0865b07920ef4660490fa73e37da2a0c07b275a19d47368d9f11ca0b9c6ff8541274a372c1f183e505ca004c08880211c0e139c353890f26ea1b3a487c03b09ce23ac3ff8881028248840ce846301ad15069d68e0709ce1a9c17383f30b8a3a146fb890f1c1e31042a08d810da2238c44c84cb0a7e495c702862917e536069d68e070d4e139c2e28e851bee36042a0c4630922123c7058e05013218a42a084cb240e1122620c90f1c1e4eb470384e70d4e0b9c00193b91b9637f4620887f11921b443ae876f1c1612447624c418b8a381c27386a705ce0fcc201846318821b446c0c75d1d89310647180451d0a37dc3db81ed17e618a470280a11c3a490c2b24bf384a2082c40c85f51c19243e2e28e851bee4eb470384e70c46243c0018dfd0eda0a3c5f9888108f2100a487c5c51d0a37dc31193ad1c0e139c35382e71bfa1db414786d117e6239c44f88cf099649cc29f8463121d23969d683e307ca0b747f382df0026044401086b711c92fce46989aa921f11bc92b8e0491cb38447038dff1b9613a401d86a503ce07b46fe830d11ca243c7078ec50922382c0e3876f03522be2472c7b70f621d743c6878f0da2124447580d70ffe067490e467591ca19d2487c4ff00760f8c186876d1b06316463388eb075e388a472cbf3277639b49d682e7062236044728e611ba639949148e5e91cb360418882e717e63b549dd8e6d275a094410588e51b5a3a346ed8e6f273e0fe43538d831c66238c31188190bea3a62472c2e704a2082c1f988e51bc636746ea86a709ce4e7c3b68dcf0da2188c47188190bea37b2472c3f30f6218f43db878d05ce0f943dd803b09fe239475f86a7022e4e3c9cf87371c8239f4147876d1b0631044718c33121e0d7c5f3538f9b5248a66c18edb91d6220476bc479244131061f283e718924e3c62048e58f6218f43db878d05ce094410587bb0bea096c38a873711ca1a9c73a876d1779239627f83f30d9e238c47588e5103222043ef92210c8218626c0ced500f60f9c6c08dc91db610cc9d08d9a97e73b545f98dc9259e3b7a76ac3e307ca1adc18c82de97e74eec73693ad07c61ec43dd86c31daa48a46f88ec3007613fc08b86a7277e39ac1838e810e6e2fcc76b5229a7764b3c9148da7277f0c4433a53bb87c60f9418b8fe6a453079c0f68da903860d4436183e30f621eec6e087370e2a2c625f9c71517e61b3c96381409dab4efc6d64e6d9cda17542f08e989cdb01ec6c085d71db6175c1f183e50d6e0b7c18c8e0c9b030b046ff8d8f06323a8203dc21905da01ec6c04e1b802600840694d978c46195a5c5c01901a5245e01f8e1a905f004c01080d08fdb0f245c5407b905e4f0c6f689171cda4f0c6e08251007a03ec1298303044620943f6807b1b2d35f608893ba922f39b401e882f27864eb49148d7d1aca36e46ce8da7122e3b546e44d7d9afa39a401e93ad1daa35e475f8edb122f0c3c48b82229afb04242168d7ca4533aec6e04ed587c60f9435b831505bd3aee12882551b2f04246cb4e6d905e4f0c9d682c104a235cc6d68e8d1bb600e47368d8124523b5448b822304aa3aea48bc6a709d6045c1fc825104160f6440e8825104622643ff88c90992132c90e813f0d9e1b4429886ef02ae1d0c2ba818303ee1f0c391891711f2014443581df0fb602542a44ed581f600e46d68ed504a148a607d82c11cda00e41288d8f1d420c547308ed584a6088c41287ed00f63aee0848d8a80f701440b6807a9cdb0b9c1878d8e9b0713ac3539228905f4f0c4178e98921f094410583e307ca2f7c5f48271846e09c440c482f87ca0f8c7f3831305ce09441f3803d105e23b4413822304a6360c9d08da6905f37041f283e31fce0c4c17393a50b8a1a94090882f275a011475d8e6d1d0a3b6c368890f1c621dbc9118e3e921f1c341f2890f11fa397a487c6a505ce1b443ae803d117e243c41288810806118c76b8ec58b6e17143394e8587c60f9c7424e6da75a0f9441781211d7600f41f18fe705ce4e942e286a504a21edc0f68e6d04a6088c412888108061b3c2318ec50aca3b5492b846d1d6d3b1602292229d770114762804509ce13e49118eba9d8b3b1427092231da939b61f283e31fce0c4c17393a50d4a0b0473693c90d9d360e128825304aa360a9e4c3e507c63f9c18993ad058239b42738e64a78f139c36753c388564f0a9e2c48f1c394f0e6d684391b160f9c9d053c187c60f9c3188e84a77f4b3c74e4db59b4638a46da5389a70620ec3fa9388a6eb1c349ba53bd8d6a4aa2736c3e51cda20bc72453bb822e0f8c1f293ad05ca1adc76253b9822a045c6fc93ad1c0d4ede04780911c6638a4744483d8c5220f493c53b586ca0ddc5ef53b38b7a19ca176c2ed0bb2175c6ff42ed9d321794706425184a20bb29d8c5e70dc2171433553af8b6616f433753a587c60f949ccc12105c94e3632e8176a70f1dbc368537f8bce1e2c370537587ca23f41c28dfaa47b15342684b67a6fe2d9a8bece03083a3832754c2e91bf90e061f283809b1f))) (q (q (ReplayFast.packedGroup 6 0x1ab474e85df052a1b9440e88251046208490688490ffe233c174818790d20d4408a825107b20e2c31181a1059e0b2413a82790ed21d8c355833304660a8414f8097118a30dc0ef81f7030d1ab608a803904a2082c1f183e507ce4f04719828707162fcc4b48bdd17863a2411a809914c249e22a5cddb07c6079c0f6875d0a963a749e0878b1c663a4c0e38287071606a4569454b80720bc46b985df052a1b9440e8823104248344248869119e0684174d39f1c65068608a825107b20e2c311827504f20b3c1ea83d705921954150829f012e1aac35687cd03420ccc918427385d20cac139842b1cad09ce01e85e505ce1b9441088cf104621a440e8849241a209c4878273050e20ea139c83b0716152c13a82730b5e1fb600482ce8a970e2c93c8ddf07e61fb46f886230a9609e400482c88fdb0f8c2478bf317d61e2c23b8de88a97094411b833506660a7c150838b1ace082c1ec862304f2203404b86ad0a9619541ea83d70f9a07ec918454b84a208cc1c587ed0a960f4a5f9c5e7091e2fbe31786728a971f1c1288237066a0a841c592791bbe359c10583e307b2188c3b8876304f220346f488c5012e1abc4358de30a9615345f747ed87c61fb20c3c38b10d20f4c0ff87c707e221d443681df1182046404b8743030d243e01e85e505ce1b9440e8849241a0454487828707160b2416785af17e609d261bc2e707c61fb409e4bf384a208cc1f18b4c921f4e7c2158e408dcb09441f3822304ae3aec15b42e987c60ba43728dd105e2315c1c5883a8dcb0f8c1848c5718be0eb45ea42e987ca0ba46e884ff09ea397472986e507063922372cdd109fe39742748e510d6a13ec72a83090bca00f412882530446208440f88cf0fbe1b94143890f0eba1e2c72d8b078c4626aa487c2510dc61b9c38685e71cae396c2fa86990c311b969cf8e2c85d309441f183e505e20ba441d84e909fe13ec27a86e5066232ca372cb070bca00f41f186e5121e0a54310846f044a2084467865b179e2da61d88bd0960f4f047238e3b1c7e2bee2f39376921f3b7c7358ec31d9a391435a8731121e3a12372cafb1c523a1475b8eaf1cc616d42e287310dc92bee7238e3b1c5e38fc71e8e390d6a328c398890f8b6a1b9241dd39f1b9d0ba6178825107c60f941f38584829f21dc47d405780f637e46ff8d9f05d2015c0a78dcb1bfa0bcc12883e307ca0f9c9cf8df70b0b0e2c61b85851899053e03d8dff1b3e0ba402b8dfd1bf637e41f2883b05ea38449bd8e09029e243c16183ab1939243e6ff8dfd05ea38449bd8e09029e37f41f18cc1077e2fb20a7c04509b613b47038e0b024607040a7483b87c637f403d8df91bfe367c1748057273e37dc1c583e5189a09443b7c3e7186e16161198b688127094410587b70f620f941f386c30eda1e3461e9239046e314a02bcdf900ae372c049890e8a83232446840939bf60c8470885410bc201141738dfd0f6e0f8c3d8838b012604442c2814903821e3c66b458587c61dbc70581c1160e0f24660409387161aa4167884f1096212444f883711c6024a2a0c0451921024e368875d0eda1dbc7078e0b0382150493c8e05278a14fc2a684cb1c0d015e1738dfd1bf637e40f381ed02620cac049819d038e015c2148e0880af1cc402b939f1bee0a3c707878b17e5015e2c2875d191e2fcc70785dd007604541f9825104160e2c3118afb0dc216cc2da8e0d0bea325c3578e0719463814237809924f2240c41d849b0fca013402b84151c05328e2468e14992f0b3c428880c95f700ec08a8afa97e700ec08a93c10bce37dc370838b15f71a9435a82cf1c0e213c2748e228b0b04542c28e0f2782179c3c58df70dc20e2c35283d7059e239642488668b0b045423c85850c36188c47245858bba2fcc2748afb1c0d024e6fe809309f616147054afb8a7a14448be4abf95f608cc55f4c958f96323638f88fb10ee0fc2580c7cb07e1161612883e307ca0f9c9cf8df7071616145ee8675978608cc5a64585851e15043c58e0e812737f41f1939f1bee0e2c0498b07078a33022a0c3e30a822c341e38b028a830f8c1e283d11991024e1f18bec80ab0f245fa400d8416024c02a800c85d3367c2a082e91bf2094419883e307ca37f49cf8df70716323464b83c717b90ba633a8df904a20cc41a883e307ca37f41748325064e161436d8e07192a328c27083af1c16070458042e985d2094419883e307ca32ce6268c4f075a2f322c2cdfd1bf20f8c1f28325064e1b6c64a858507164f046fb4c93808a294e09181488ceb37e412883310cea0ddc52983e507c632349cf8bdf04da37da33acdf904a20cc433a4c9189ce13e47038e0b0246488a647cdf71d0a16d4620c5c50dc12bae1f183e5191a325c1e48afa8ceb0f8c1f28dfd273e19d46fb4a6387c60f946268c4f075e2baa2c2ce0f0f6e1ec40f681230d6a135c2c28e0b0ace38a46fb879107c60f946fe87710716325a2c2c6b50246135c70783e30f7a1ec41f281c10a9a38142378dfd14c6161437085b51d0a38343518df70d320e2c6494a6387c60f9457f8c99075e323a472ce851bed1ff676286e08ceb0e2c53145419bf2094419883e307ca3aa42a08c51193a32441bb8cb30cea1b6c6fe83b1196919d66fc8ea907ca09441988c5106a20c9a2a0c25106620f94535407b87c60f949d6807b1cda) (ReplayFast.packedGroup 6 0x39722d5c5e50b55088e01c82228e7f0f8c39f42098412315a921c32126f9371601b8dc4870717741c1522b851e4e0a914c56f24e909de148827687030c741c05223878a4b6290bc3bd26b9480e190937aa2fb081496a515383f64baa865c205267124161f9890491bf082446f4f7381de48aa76fcedf1ee6269c1d789469ee70ec41e4893a9dbf266c4da83bd12793b0e211842b21953afe00a80171e153aee2f284fb0b5509de047862304ed3ade2a6845e90b31c2442c4ea98b062f62749c2050b413a1603384129d0718cc2304e818bf6105273cc06303e939d610180eb03e9399627c84ff2105398e7328e751cc6108c7b64e759cea39962168e649ceb398c7b14e73883610ac8e94e6d8bea08fa735ce6b22a60c3c8214e6b85f20bdc8454e65887210948cf4e638856106c7b94e5f84a2095c1298e68870308b41c04e5d83da396e35d82e29caf03bc0fa4e5583fe05da728c21307f6180c06c48bb9176226a725ce4b1ca2317c0998a809ca304ec09a8a569c97285c57781391625392634485ce991715fc2268c8b1c8f16940f081e50ace1ed42554e458d6e1b8271fc0a90aaa117a2d5c03d0b5538ee04f82829c731d3c16883a503d20d1a717c20301964992685c469093a342a716c6a90599088e18182229c4b17ac711c0430455323e424820f10320b3c30d8c8e9c43027c14048798c6221e270ec03f2491385631088189c2308342e98e249c1f05dc94383ec9c17008400881489c0f0a340d580bc9c0b046c1674e0390920b2a305c60b103137e62fa805104ba08fa6fbc6af06620b326f8c6310505131623d84028813131420487da9bdb17a49334de98082378e02e80829bbf18c43364dd58bb200d411241218d6e048418d82e29ba71c6c461c8f511852e065ca835d17011f8644e87e08fc71f8c43f4dd18b664eca6e7c29d01f60ada2d5c40325fe16aa6e5c5c509b123be47788829b9302ac31d846081c7006406740df81be038c3ed422f8bd608ba110c03d0442100a6e2c4850805370609f8dbda58e1b426dcc0e5263136d698187769b4f0ce41bf4da580864a9a6d1c5e9262d367e02f84129b3b1bbc0ab87cb06ee0fc44388807115a23d40bd850f084e1c8a6c0c75903320e9a53ac3c9077a29d26bfc7c70e864c1a66bc06925c933063ea873c8e7f1f4439f4cb5a69a4aa2659c1e125c532463eb92a2991f0e241414c57852e237a629c2891e71314616791fb14c130e61498c38989b22643fd489f913e213a624c7b90d45310e1858293044930f6318866e98771c142e74c398612069490b8224986f18bc22e40ff8c76117a05fc48101fe02fa5f9c01105012f0e2cc87be970f1f2c9184afb8f520cda574c5550942166c0fa4969812218844b44ad3833a164245ec8bd0c2e1b3a531c30d1b06069447587ff243929863118291252526ae19c824e8fbb20ac3ee496988ea111a487c33905c123be400813e90771b7c3c6476f8e124d3a2d5c03d0449087e048862108ea480c223400982360bc416785850449000600085ab043e20749068849001100061658001109a208c10e47698042035a3b1c6b50a9a4a22004c2cb059216bc00482788d5b0b3c45b83bd0da11aae1f6814f0e3d1616424881c8543094413ac2571d3109ce0fd9326834323d4409418782361abc265416980ae01ec0c38e4b1cde37546d4803d0bca0bdc372882511020684740816908f223da0b4c169273e38c20b4cdd509fe3a0c2748e750d6a13d473b81a11d0200f42f28e4b05ee1b9441088cf103a483441383f304a2082c1f2828b0c4626ac3ae8169064a1cc437085b504e639f473982570bea49e4237880d0cae0b1c3088b8682d3188c14584ff1d0613a473a86b509ea39dc01e85e505ee1b9441088cf1046216c40e8889241a209c1f98d7104a2082c1ec83e50dce1b8c2da870d0e6209cc73e8e5f1ce6095c2fa8331013223bc93c846f07062034627837b05420e441c984470f8e1aac0ff81691c4223120d0c03d0bca392c6ea82f70dca20741f993c11c62068413a84e909f613fc73a8e7915f63a0a2a5c78b050b179c373427584a2082c1f183e507ce314462b8c3b058e09c20d0c3e5064a0cac0d0838484e713a427d8e75194639e20d0c7311cee10bc73e418780ae01ec0f381ed034236b46d28d9d038600f42f282f1022a09cc112881d104a208c410882710921ffc4408869119e09d4192832b0a960b3c35281871b8a0a143988dbb085e3702142c5e726fe1b846de875d03520f5a0c3c849022a0b3c35285af059248341f98d6504a2082c1f183e7030e368c6da846f0706100c32b875d09ea36ec39886e10b6a0a146e080890c221f6c11a8c428a9704541f983e507ce0e2c6d18db50b0a050427484fb09ea36e46de8dbb0d6a1cc49bf8dc507060ec4574854b15f916161c58db51b4604541f983e507ce06a41de83af1b7a0e0c6e2878b194a31242a5c2c705d10e0e23786210cb50ba6128820b07c60f9c1744275822a0fcc1288a630662369c13a854b07160e0c6d1454b84a20f8c3b7438384a2082c1f183e7058e0ebc61c82e9846e08d440687db0c360224142427587ca2bc445b84f51b920e0c6dd4273850e0a546d193911b89068602b807b04e6068403d8e4d05e209441f183e507ce4e7c2c28e328343376c01c8e4d05e235cc192832b0a96)) (q (ReplayFast.packedGroup 6 0x171a63fc7bd18fd171e3de86890d1a495c9fa84a901ae4f3400985c6a0eb41d42739062a9731f341f854b786be0ddc53354b5883e4002a59c42d2269337e66f94b3042e3922a59c2d919bd52c646e869ca95f124408754ad8f9a1a72a55c7af0f7252a636d8736a94f1f3434e88e125ad52961e283af17e1514e06180c923f1337e7ad945325592d160f181ef021d049609282e496172d141d883c916152d165a283af19bd528e3658e728a0311bc280414f829e1c82a50c5910b494b6e2bd92daa8e751cc987549f8082047c0a443b5876a0edc58d549d8c5619aaa4dc1390d961412a4cc12d09ad51f6168947d0749525e01f807ea92b07842d2549387924e9a6e6c00f1b9938163548e04a7f714f49b441258f7a04949fd54918f9a0fb2a47c7cb07d917061fd85c0a91b17ec20c53d388e2419a2e0c3fd0b824f4607784a8a74f1f2c9e8533994de0d7c5424cbb99764e9a6a3c7cb27a52ac6558852f0a7214d46a34ab1a6722aa42938ab0a9170084171415f8bf61042035c0eb02be01aa2e3c19b1cad0eae1d583c107862c322e0c5c10b8d5226319845ca90f027404d81f4a90b018c20a54838c6a0a02053c0a703e952062e684d6a8ff0b44956947d83d20d2aa3dc00f0032035a77ac4331de951e602280d700420522a3bccef095e338aa3ac58f26d551c61bb94708fd31fa440154738dd24db2a38c53728b951be00c8414a8db18d413f538da71a1c8aa35c7c328d531c6326864f18e151ae0fb8537026a1b14a2d5469896612e4687535185b24d421ffc7b902c60ffc3b783fb252a084c10b834e87ff1a2c34787b907fe50c494a8213069d48a69148bfea8cf007420a43db83f60f241ed814f28811fa60c187e8a8cb163c3c846938b7e1714349546382660f049efc1f727be0fb2a30cbf917ee11045ff545f982630242208c1ca8bb04d40ff83c90af60f6c9efc87110ea201c40a93dea8b70554378941ca8b30da44f7545783c6147a472c8e507ad4cde16c9336a8ab0e8c933d2670749514e0ca8280902f15ec40b54518a7621622e3c5c70d25513e315866ca89b063416883a4a897084c10b8348a89318d471053dfa7be05daa23c7b50f5e1e32a22c62b0cdd39263468e48a8872b841e48c30a8831f0c362871ea86b058ca1a876e804b005c01280d6a87f1634951543d8f7a50ee8ff81489c1f0da47075439879e2b5232ec65d1ca950dea1b8a4f0a6a3082a1bc5390a66292a707c1ff1c1d50d6360834ea8571844a154e0f82660f047075433808a052228ec3ff07f614725f2d3b517c950c610b83ff0d82173aa17c00f003250b60dc80d6a8570d7c9ae47478e8e06142a347258c22185c5ad47218e4a1e6439046c98d8a1dda363c6c90d8e2ed2a14c0a30501509e0f48522902f1ddc40b81aca84b055c97e541f8f86507c39254239a2e12bc6984a49949212bc5234e739ce6471c21191a282fb04d4362817ca843032c24c541f91e61df2a0ed38d0e3d50161689226a6e3058c1a7415982b2143257ad40526e22bd2a02c133026a31f29b8c139166942be8579371159d42be099813517a939ae7359405215e43a2a0dd08b085641a2857c2fb061e42ba9abc41b21a11ea61ef86f70f524d5aa0cc5a503c21592a0bc4c30a19502e29c85351a9d32ee1bb835d197548fe0ab940b247e05ea603c4b30972301aa05c53902ae502aa0ac2d12559504e16892ad282307a41a7540f8ace15840c992a8a81b4a1c72a540b880e5026377850e91e7235c479540782aa05daa02ce6b203d500e2c08566a80300f420153ff873207d29fec6f106ca1c8a9fdc12903e94fd607793f4a7f3106c8e253f78de2055490853f5813a028472b93cd095145be8b78fe31fba11bc7ef53f38872449a9f8c46f11ed06460cc819109ad4fbe0bd865d0e3d4fb60b1834ca7d714ec39e53e9885a3e229f3d141226e107489d53e5a02a3fec20e9002a7c714cc362872493d312f425989e882a314e40a853e183f60f241ed4c7fa69a135a41dc18318fe47b20d9c13302e506c60d881cf036507463da87af107505f639288f9101605e60be81d102f14f7e0eb81aca7bb0c3c9edc4ff0b554f663e592fca7af0de45424b8594722e5c1ae8b84a67314b42998aa2a5fb07fc97e4fb7a672434c23d8fb6a7ab34543268d18a70701a492e406580ca4e0a8f8c64d0c9e2e92429c6f110a647c29e9c1ff27a30fb49e7c14f0e453dde7bb8f8b083a3dc29e6c0670a32105a9e5d0651cca422a9e4c281278700449e0c01901054ee63e193b38de2055491853a18e6217b29c7c05d00b60d3a071c00f01c54e2687390db083a434a9c1c33f049d4df61af8a40a6f72f6c3258bd2a6ef101c28753758042033a9b8c13915b54d763788722a49f493c9105351831a0e929a7c48d24b54d069a083c307562fd29a0cbe9076e301299cc47909023eaa993c09f01a54c6610181c297772d6c5d0865117754c5e14e8df8a60f017c20a52ffa532125a975c6a9022a0b3a560cb9b07a22b02972c31107494b8e08a8e2ca5ab2d7c55d83c9169d4b1e92e927580320a02933c0a7050100263578008907b0fdc41e4e0785324e226cec08f1c0d360e2968d9c98730c346c14a63806a30e205fc5db14c500b601680bea4931f149a851f183fa4d0272ed37123e129c617d8a7092330f9c48c4c578252) (ReplayFast.packedGroup 6 0x173a84cc6df201344fc80446dfa13242d436f8ceaa16b0dd41bc8a7ca12f45942ee8fe1223e52648b25011a02211e42408fdca023459c23d8fe293773e9485c496f8572532c84b916f137640444b7896d2529425e34883fd29fa5222808d0b90d32532275fc25b04c2425a650d0f722ee095c85a46df86e62a521ffc3ff004a1a1c7d887b920221b7c36b86db1d7e3282950c0130036020a650cca125420e127f5cfa51fd54046a23869f07ff1ebc9ac9501004a1b6c808853d0db61b5c36f838502c60ffc7d8940e97c32f841198bc6a56b123495a55018f5e4044a1d509faa020a5c148909eaa033f2c1458faaa9f7099c41888709f4b3e94a7d54ff97ee52f456b54c9a9920a4414b90a6a99353241458fd2937726ec4dc9294a98f439ca639014a0134024235847b235540267fd8465201153f601192949f4b0a6414782951f4953ee8528fa905163f22852c2972149463e00a801d0105460e8c7842b230553c612b94f4a9d3017c74044db89be137427a84db20f143fe8628fe90512449a860d18f21fe095c860545fa5321252808c7af20221e2c9515011804a369480851cda39a409a808d01105714736a78842b203a53d2808c0250d1e1a4498380ed0f6a1ebc3c793c3202218ac10393010b1e160461b82af055619bc2db8c7f286239cca7d8b2d173a53a420d842b21b244448e68fbb203a517aa7dd4f921f62e72a18c0412879509e3da87b91eb60e9ca189426a9f3106c215918aa50f05ec7e7d28707d13ee62fd849f260d3ec602e85fc9eff428c7e78f7f051a3ec42738fb89f9f0a4c1438fcf09ce3f52a74d4dd034a53a2a7bc4eb1fe53ebe2328faea9e7338c1e28b1e9f770a4c1438fbb04ae3f4a851d4f3214553d68ed84e9211553ce14382931f95407627384ff203a095c83b54f1a04e433c8ccd4e904ae4aec8e350dfa03a437c810501d89ce13fc80e5105a332441412b90c8a1f743ec85e8257230953a680d902504ae4192a6ecfc11f56095c7fc5011821200927d9cfb32021009601294dd0d0a1a0c103810f290a398aa07c37d29d14b0ea078c3700424aa496154e786220d3aa6cc20724c93c6e78d94d904c6095488b4ca1a9ce0e12470c8e129712a166508361150953be63f8522a9db0b447ad54eba16e0a2c88f54e98f6a1ebc3dc83850f1a539e18a834e96fb28c45c8835d16f94f7e09a93dea9cb2e8c5c8835f16f9538e5a78a2706ee2d7212cc2591f12096c796425984ca096488c54cb85560ae285cd0b91fc60a2489050a585220a6484e4fd1a9c6532a7d9cfd1214a0a447d954e385220a5c789513f88d2120423c8ff0a02344fc808828921c5423e847911921ce09547c4508fa11e3c7c12b8f2ca11f098c8474b979e9a10e48ba48e191c252b251ccbb9172e0ddc51c54e180f205ea777ceef083a3be28e9c433083e474aa6fc6170c2a353a6c1c1ff1b05368604c8da0a1532c2460050a3a13e0a347d54bed97f62b6c1d78bec9f770a4c1438fba9dcf0a1c7734f7fa152427c27390a29e5313e42708f7e9e373ca478d82571f093f167da82551f89537601294d705713c867908ee329b70a347894f219dca0a247904ee59dca095c77c4fa39f6a09747d154d9a1ca097484b501fa04e095480f54d781da43e6103810e9e473c8c1c2509994622e8c1bb8b90a11f426c12e90e6a097412482884e720953cae1968f2386720caa788d08f1e463c74788825b1e293c8e791826104a63caa791cf231e9d423e847826504b2097c84c508fa1f2423c12e90b6a1f3098c12a90f8a9a7119423c8f78a9a317742eb90e68bb317642ef85e5238917f62fe925ca8771ed43c6542f8bfa0abc92e4f2384ae3c8a8b9d42f09fe13a48b9542fa2d213ac8b04f0f808a50ea784d42f1e0e3c242738f0ea85f50bc27f84e91efd50be7b884eb1ecd437e27490de8ed3004c3b44f219e6e095c79050e98d4e1b42792d0e91eba3c5c12b8f24a1d343a4862825d212143a612a82632201407e813825d21d24aec80f50cfa19e406c27590d4a7a3184c0a74025a60200920e8c68507f63a0400e81d08b831b7c9e840258b82534ca3a9465004a07463da87af0f1a07449e8c6d71e154df61d7937c8b8f1a2492b93d08b831ebc08585a526b2040c2e0868f0d2253422e0c5c10f5e042c2d2858129a64d6466f81031cc617ec0e885c7285d2e76a6b84b909662e72a6bcba1175712bc5d554d3a602534ca6ac7af26b1534e34f862b0cde1b7c2d9810b02060ae434887b50f5e1e3ca68ce63285f1ef49e68e81285e07d2a67c6170c2a349a877d065085a3c32846d0ef04ba098c84650efa14e095487754b3a9663ccc2158f36a96710e4a5954cda99a3d742158f54a99b10e42169184a9973b9c1458ee2a9931a647da54c785124502629cefb18a63c7a7e8c28b1fa10ac61589482a93300dc98f46c18d82526298fc6230522023c98f80ba9e5f3cbc1458f149a171a6468554c58dbe17b2596cb2d097212cc58e4b2d964612bc596537d830209ca5f2cbe526fa293aa61d179052e42da8aec42b08464572a60cceb19c62c3c53e8ce919321f2409a81f706ca516aa5fcfe9052e43127f5cfeb22520a2486354bd875e0f145f5414f8f96053c1f854bb877232f2a52d34d09a52c26a528ae1075a2c22a32c0150046035a66fc7b50f5e51922e3c68919be)))) (q (q (q (ReplayFast.packedGroup 6 0x206a9d8ea3024e10ac08384391b1a02047118e00810310ac21c8d8d00be54a421584391b1a30d434c85970412209444b8080986b0a5c2158699008237741048821119e16a43b68e708afb54eca9a8ea3024e10ac34c863d0baa165474a847d0afa1dac74792010a223a2c21c8d8d1c263ee42df8c352a6e3484a658d1caa7710aca9d553f8b261654246854d1a3554f602380ceaa77108c743553988723632a9bc5930b2a14446cf844d1a8554d621a842b1d213ac63eb859e9d5b18bc2e74db78d3e1efa262cdb71d621314756444b8b2e164c04c8629089554ce3388c4d8fa64d6245ec68524ed049e751842b084610e421a8e9f1d0e36347488da51c02049c74788bd09d63132093c05f1ae6384c28885bf1b3e134495481930026049c03f82071cad22f6221889911c6228441386a70baa22f462655318a223aaa900c6212a46480432948bd807222f2a95c47d0af916b62d68652aa4f1f54351521d8dfa1cd276ec01b029138663ec86a29bc3010c70c4c938b321a8a61ac4e309fa3a3c61a8ddc922f028402280d2820f041c751482f8b2a34422dcc51109a1131e022882f029113166498de0888b165c2c984448887164c2ca86a7098d041e2dd85b90b6a17442d985930b2a110c216842b0852106c6cc8d791d963aac98393cd00be37d42888ec109ce1a9c263889d10fe131407781070806488401580371bde370ca938edc820f35e4231847b08ee11946e18ed11d66041c2aa9256898b525c03f8dc300561312221ce9b087236340428e9b08463a1c21c8d8d086a3a4422185b31bea1444747930700be4f342e880ef122e04346d7805f1ae654847008035243a13ac9a48ddca43b1a9c2c98595098e228444c882711c622f4626cc651bb922f618788bc922f1a9c6b985bb0b72164c2ca819d040607d40c4802b0082010c6ee8e0109d60c3c2638c4d2439110e2d98df5260e017c6b985bb0b72110ca4b80ef0182080c93044438b6637d42888e8f260e54ac74a89170b2a1a9c2c984e3098e226c44685b50b2e118c2be8e9f091e3a2c3ca8e21088618a471a552b807e16cc6fa85111d1e1a9c02f8597122e118c2488e9f0d3254ac44884bf2a5f03eca4b49178212245a083c1071cad034601f9257094202842aa81f5020e034245dc1c11bba30e4738457d8b26165435384e30afa22ec263552da54205222bec5930ed6138c2be552b8b7616e42c9859511122264a9184cd1d1604440508028aa534a946ee5527a90e041ca4b4edd8052041c8ff4ea39dba3a8aa92c09b014212aaa91c5970b26188422144458122111276ec42b1db954860218082810312fc07d8080aa3f1f642cf46af8fb24852166c6af0599547627085aaaa371884224524b8d0a492c9784e038eda176c32a400184a60cc410e8001103a16bc701546da8da389c255551987ca1bfc3df48538a72214a9fec53927f903fe05580feaa2f01a485655158dfa1cdaa89c7d90d0a16940f284acaa23005401180d2a037406c18782f9206d49c68959135084e3cca7ffcff51ffe107480750ad8c061052842d2710449406e80d82fb215911b6842906708da41c2a87c6bd0d721efa374c7010f7e1af429143978dd20e5aa86c6b30d621efaa85c1f907a202c40d75509913e1322a83c7430ada1dcaa82c3c707dd53d60a1814501e10a9607282a49ccf399c0fa4b8d8df61be42e749f194ee14944f88b8d06e614ec665815729e9540e3188e3aaa031f5496286f90da61cdaa7ec4050a1d53d6964880710e208041f883e90f8e333c94594bd16094d560ab86ef0f960fc44388807115a23d472a935509d61c7aa04c1570a625022964c1fd259153be3cc83f0a9cb4a9498c54d58046117aa68c3e5070a23f472f8dfaa9971f4435154c98bc222dc3548dbca98b051406681caa95710440af94998bfe1efaa3fc49508c218bc24c46c78d8e51fa8edc4e109f2476aa3fc9ef17661b2c5de4b738c222dcaa33c2130565511e2c68e9280c7018c209543584020fba620c5e7188219b2a13c6110e45503ea7a91c6a807170ca3353ed81e20af29e8c5b30b7a19b29e7d0a7051e43129c1c28305652f3e208841700c612aa5b4cbcf16d22f6a040c05f01014d465d9861117614cce3088615176d4b5e1ba93d08cfb4f3c1f841518c2e05420ecc7b50f561a8a0e9c3ad04da1f3433e88430546074c0ec93329087210c420885f10da0e5c0e792d6a66f1f5c2d34e1f9c3e087285ac3fb216945de5888cbf077a33d28b5c1d122bb45748b2841b22d530e62ed8c38817f00cc05f516f8bca5342649c1c1192544563a69402a12f1c24a1a50738eb24cda66fc75326a1325e38493ec92df180c9c140938bb6024a204c3f508110ffe1078c9686870f9c1a14025804a5352092c6910d0a0ae2012c7af004a4a8c2c09301222a337c086810502120ffc07d812483a353940e8916f19d507461ad837519510496a5587b92786463c95094310a7a0494021822b20e6020c2db816100be53ba092d4ab0a7a1d743dc8325298a0494a3f82d911fa25bc34086830d0e0744a419426824b14f43de819b03ea14640b188fd024a40442e2915d0506425c8bc516f86c6326289fc61b0505445601283ff1b4a1ebc082810d25164a8ca1890f78f160cb284ad0f704c2096c84a50f7a1c2094c88a50b986e60dd455450b58bf6) (ReplayFast.packedGroup 6 0x27d244ec13503b607540ee92db1127204c4038175085a39c2227c4a301a2164c0ed81d50f3616546a18aad113a346c227858d0b162ce46ac8cff07924b6c40892b890131f4c40444c79d66119474d41278946034475185970b2a224c4ee857f0b022ba42638d2d097e049c93b44c794163a8c36284c69417165c2ca8d39024e12ec93b8a0a898f3a8c2cb85951a7612ec0939277098d2ba668f8d210d8a34424eec5930b2a355c44e8d1b0b16350c3628d58913b16542c985971a6a12e425d8d55117a2822449c4a3089e03444498c871c8d224e25180811d46165c2ca889c90131604a4a91148947128c0408ea31d36139c760841b2a61131623b84e708f6119427f84c48ea31d443aa85ce8947128c29d80d10a4a02043d2859703aa19f42bf85810b06202450389dd19de2a6469988931651281e3d281d5151a338c68c8893163d27762cb80d10a76128c040867d0afe20242c185810a4a1e940ea84bb024e49dc4f989d1140e2774449c3772925049e04081070d0a52740938ed8901334c468b84b90976353c45e8a04894714ec04085970cfa128c6988c8b1666345a251c0810a4a14ec068867d25ba1e942cb81d51012322c6778a9919a20ddc25193a700ea0ec44fe93011a652026040852516662a344498ce288871a1425540d18a4a03442218ae90a7602047518b330cba3a6c6718d17151a0ddc4044b3381023b4423b8e9a95d3110c0688ae9105e165425c8b33254612fa599c5950fb23512574c0d1010219747514a538b2a12ec20089df0af23a523c7c74d0f1d1ba62ca85970fae4a8c25d89fe888703440408ea30b2e1654374844d0886227632e8d2c91270ddc74d8809885a128a221c4430dd2113406880811d46165c29d865d1a61110e374844d01a214940408ea30b2e3b4432e8cef1532110c404489186e62eda443c7a503aa07743cd938c8cfb14943d2859303aa1e6c6a58aa519ee0ddc33e46e981a2113c374852501023a8c2c98ed10cba352c2218aa519ee202676083770a22128c2128eaa88870204751952b08863b6444e848f10fe3a6c6e185e11b89116603c84588f4f03bc25646e981a214ec227465d9da213e474d444f8a4a020475185970b2607540ee85951a6a113c6aa936b17b2544c34287d914122ce420285a503ce2ab46a18075026a05d44048887087a139c27c8ebd0afb543c268444f8b2a164c67f852501023a8c2278d571a86164c2ca87a503ba1e6c3628d5925162ab459c813506ee1974391444f8b26165464884bd1411034629280811d461e9c2cb859303b607540ee879b0b2a15ac068844f091a122c2bf8d350b3216342c58d431672356455681350afa355425e8a0929b201b40ba88051012204446e81ad0eda1a722bec5930b2a165c90a8d3488b30de4251444f889e1162263ca0d0d8a282a25fc4bb1401116604084539d56106c74d444f81a2164c2ca844f08a6346a227c44f08a715542a980d10102166c2cc84530942127c22c93cd1bea07d42be8d7288b317fc6bc87be88a735e4a55444f81a2165c2c985951a6a127c25c84bb1412113c3178890889f16542c985971a6a020492b845f29b200846fa8c650b7e13642298e9a81a3224c040841b1d563a8c068844f0b361164054845f085a16340408511097e1ba422944bf89fe139c6f2949f1b25128e3d281d503ba1e6c908445981a2113c75185970b2612fc28a84a308c211646978011014a163427f8a531ace07d2251c4bf0a22128c0f987bd0959128e06884bf0a2a07d472b84a301ee14442cc950f09ae004c03f841b085a364225fc0d1089e3a8c2c984bf24ae116426384e71a2611ec6b2841b117636ca263cd751176106c75244bf898e03440408ea3097e1ba245dc519094207d2374c1310ad614943d2859303b607540ee879b0a7616342c58aa5010e352c5998d4d085a05d4402880b102223e40d693fd0e460ef46578351280a334a263c44f01a2114e0408ea31d8237bc2738443113a21fc910846308f6495c6e140d1889e0204751854d0aaa224c2bf84c708ae166c2cc85831af23b042738443113a21fc06880811af20ff40838453117605840fa84a10946148c3748c3a917702040208897885a36622bec42d1ac503466f7922108f6106c2168dc31d56366428c80d0898f3a8c040844f112615fc92d857d08f6370a229c015004e0522227c0811d4618bc227845308aa131c093857c9127020474d457d8b2e160429d8d071a1e1b14686444f8c5e113c263c0811db1113e751844f0c6618dc263444f8b2e164c227853b0b1634bc69e86c51a7d131e0408ea30b2616646bc8e9b0f7e11e42898d13097f139c760412788f23a6a040cea3024e1a6421595352a7615f46b9808108c611a42408e8b1b5e12fc26385171126225631b86331785224e28c8d73269e2ba492b44c79d1602844458e8f0c7a224c9a79257093e16542cc8583098e1a8c6ee84eb1a89224e2de86331122115420c85831b9922462c9859519263552445c5110a9a3adc2e284d0897f10ac21c81091b1902062be953b2a6a3a8c093842b0b2616540408daf11163a2c25f8891112a226446488931d1e1a9c22184cd117613ac08894331bb9224e288953e897f10ac34c8597097e10e407d8d8d00be525a445c42b0d32165ca91888b0872224c6c684bf00be54ba104c2a712dd)) (q (ReplayFast.packedGroup 6 0x1a8c59c8667020d224e03f80810d861e842c981db03aa1e6c2ca81e501de169450484bb1a364a042c5871b9672041e6ac888d07a2309203fc0810b2601fc0f281f301de041c38d85a70a76169450884bd1aba1a14a86937f0d451f862f386a28e371c6c03f80ef0fc2224c20d80851b21224e0428d8c8fc310b42128e868e3701fc0f285a50e1a041c07b80ef03e602042c984a5094254349bf86a31126125ca4b835986b2225c74d410780fe03bc0f981e501021b0c3d287a103b607540ee879b0fc2543464585a722fa14ec2d285810a4a15ac9bf86e10d4623cc25389f50a2e0734083871b1142276c25e8b2291e712841b1489b88f6371a3f0c07f094a0d8a1acc42b2a7109be2dd85cd0dc1049e44d8e9508f23b4a03fc07f13f20204645853b04de049c09b8445095a144428b83590daf226c36b84a39ae611e46bd4137895627544fa8685293a2772093c9f9010209bc09b807f22fa322c29286c30f4a1e840ed81d503ba1e6c3f084ab09521a1428884a3024e15ac38d88a11646184422c8ac28e372a5c53b8a1915260ef4308928d11e61c6a3f0c9f904de04dc03f8c8b22fa14943d28445095a145c3f089c5152e286453e857b07b652dc1f286d6938b020436187a50f42076c0ea81dd0f3622845938b05161e0ddc1d889c3a7de10e46a348a18d8604d4a0e837719da22341de8cbc911b15ec63b92da84df01fc4fc8581111a202209bc07f13f245f409b826f0b0222362d281e102961444446426f93f201fc8be81370102322c29d826f0ad6169495181e7088a543437085e70d46226c69384bd13f5226e23b847d1d3d09be4fc807f22fa04dc13787e1111b111425647e18a2e127c0e6426f93f201fc8be81370102322c29d8445095a145c288826f06b3179c370950d1aea35cc274835884df09bc36bc7bf0aa63b442158e9484df35cc6bd8479255635c209bc081191614ec29284ab0952202434285112762128c093856b13be041e54a8b251a56041c666407f88a627e40408593026e09bc25584a90d121a141fd8511081a14ec03f89c5156a357485a84b9097a179c6928a1109264a0424b858b040e0324a1e8b411ac230b409a864d1be501fe2c9807f13ea12e44e085ce80ff164c36b842b087218447478d8d1566348c03f928128622cfc09a8ddc8daf149404086c30f4a164c0ea81dd0f363a6c38d8ec1085a23e427484e11b32202c6f78ed102ea01042cd8a91250250f232ec6111cfd09be4fc826f099b14441b144538d1a102c256426f84de111624f8363aa76114a137c9f9095a0d8c1f284451d363b04216826e888b27e4256851707ca1efc31b840d0a3204dc29d80810b2610ac21c8e8f1b1a01fc2d288bb26fe1e0405486a31d3e1b843ad845f0d3217ac9a2839f091a2acc6ae8b3f1abe3e94a388c0086c712b420689f90a76111421584391d1e36341b1807f8b36081c74a807f09ca01046ee436393f212b428b842b1ae61efc31b8519026e02042c985a511764dfc3c086a31d3e1d6c34c9345073a2acc6ae8b3f196e357c1b1946a888b3a6c4fc84ad085a35e4760826f9b3213a42708def1da201042cd88bb23fe05260db8148826f27e4222853b0b26020435a86b70d4a165432e89c3138e2ad436b950d07ce0f941f182511c5235d46b68d6b06b2312c65c8cdd046a046c266813704de1f8236bc5930d0a127c6ae933308a519763cd81dd03aa164c3d280810d6a1adc29286c30cba0d64a868685093e1dbc1b1941d15661844229436386c60de41b28b8286b31ad435b86a50b2616541f282511aea35b46b3811b099a480c4508d6f10a20d646fb465d8b26020435b85c50a4a22341b186d724ae117c32e80110032020ca6c46d781021e942c99281144204ec52e86d7156e0f6c541436386a2489c5368363146d22362c984c706a20ddc1b29227193d131e04086c30f4a07540ee879b08971c7c47c880b02f610e42168e9a888b1e5422280810d6a1adc35284c71119111604086b50d6e1714352842b1d16393c225844508d636ba222c5930b2a3a2c7478daf0236133490384448897164c2ca8e211d163a3c71a811b099a481c225488d8b2616547598e591d82046c266889b111a548c22584451db2390c9898dc294170ff42f38eac93f327e474884351d3527e621584291d9527d604085e713bf27544eeceb508ca3a7a4eac46908f23a2a4d7c4b91a0d064e0c980288ad307ac2508568935b080c932485386ca214a44ed3370dfa515a1f6d30507d9221ea6a85ce8cbb2a4425d89d481a30ddc29c888681030344040865c9127224c50784b913f1224e25d84bd1a45197676584291d35148e0f78522894715842b187b51905113e2bd8107826a041a093c19925f1041e0ed81d503ba0ef444981ac81a303442cb85950946113c09381071a5a322c68884b9097e22f46a241279012165c2ca8d3b1916348425c84bb1ab622f4506410781023a8c083859b0cb9041e22781270fae128c06885970b2a16942bf8107151e2a6c25c84bb155e22f44e9410781a2128c09387d7089e45f42d2857f020e13162cb859516422cac25c84bb167622f44ef4107824e113c2bf8ea30d961f5c8be84a301a2165409a810718d6021c2628ddc820f041c227857f0946034429285970b2a22741de83c9198626b467889af19ca41cc25d8e4924ee) (ReplayFast.packedGroup 6 0x50620cbc9f900fe165c2ca853b0dd2342209bc9f900fe04dc29d83631b3e0d6209bc59700fe27e42c18525026e286c5978459158904de4fc85830b02065c04085970f4a01fc29281371c8a12fc54c8aa1153e29fc1ed880506a2489c53444bf810216043cd81dd03aa076c2cb87a10f4a1b0c03f8583026e1b84371856b094612fca3b942307920ddc29144bf8e3622348399176894734cc6a08cf509430ddc222444b93f2149403f8597112e27f20cbc0810b2a1e6c0ea81db0b2e1e8403f8b2b089633c209bc07f01021b0c3d0859703b607543cd857f032e02042f385b500fe27d49a7813688af160c749444b9a7634b4361844a88ab065c58e444b8e362a6a0cbcce11a1e2a2c38d8d06829716040a54137826e226c74f4193832e064a222c1350a6e507209bc48108f236ba083c1070ee9034673d8e7109f6375a03fc0d100fe02043ec87d3191627e42cc8c8708aa04dc09380d100fe27e42cc8c8708ae16742928c8b0fa61f643eb84bf0f621eac04086c30f42076c0ea879b088a112c1b1851126c6131c25184a11a5233a459194711525131e6958a9519d6345c585888d1649128630884a31d363b442708ec0889727e4040807f0f561ec425f80d10fae1f4c2cc859d190e115c222818f11760d8a222cc8b0b2a347c68884450a0e063c8fb9321255232d40e2801301de034a222c5950dad034603f87d30fb2112c1a884c70e1a12fc3d787ad0102164c37086e30bce27e42cc8127102211143359227280a1b04250840d06b203446738e1d093103462c9837701a22adc55983b10cb9112e26380810d861e942c981d503ba1e6c4fc85250e3e23ec43b85cb08962a0a2e5c1d50f360fc2263c07f098e164c3eb8d0311222ad2263c07f098e164c2ca87d71aad131e03f85930fae2ad468184c713f115a610385a0898f01fc3eb85930fb235743e98d61097e02042928599088a1b8425c84bd28ba179c6928a1128422d0225fc07f0f621ebc3d680810d86164c2e585cd0d6e1ad425f87d70fb21f4c4fc85250b3216742b484a1081a146422286e3098e35846ae8ab51a0612e425e88911a4a2844a2e8e57168253140c444c793f20204361807f0d6e12fc3eb87d30a4a15a42c984c706a2489c335c66b06ee0d7c536466b95060d9464f44c780fe1f4c3eb808113f21b0c35b84bf0a4a15a422287d90f4a164c0ea81dd0f361c7c47c880b098e2a0c680941d27de4b2425c813500da27dc6738e2f162903462c98a7b19b618440688ec109ca3b422b4c7a50b2607543cd85951ab233fc6ab856910221aaa2b4c5930b2a0f241d88b3923d63362291c7772606523a263c6c30f4a07543cd8c8c897f01fc3d587af01021ad4291844d097e4d8c8fb856503c216dc3d281d50fae1f643e985a12752149409384c7164e2c8c50c8b05161e2c94308837707624e9a263c0810a4a15a435b866b244e0d4433e84c71a2e2a54a2e8cea898f149404086c30f4a07543cd871f11f621dc2638a9314fa29d4a4844c78a4a131a33eca971a5611645d2466b8a4a020436181d50f3653043358d19152e34ac655813506ee516a335c0810d861e840ed81d50f360f24335867d1a2e223454a467d8a4a1e9440284a28cd7329c654947114cd15a62ca8d111a3e1b5c5904523894e15a425544bf80fe16644fc44a18a4612b209bc5e70cd501fe09b807f0b2616546a18c8b1a22128425c8d44894304dc417807f0102165425f84a1140112fe2ca807f026e164c6a18c8b1a2203ec25f413780fe27e409b8c8b088904de09b89f90a76149403f8896826f27e403f85930a4a14ec09b8aa51a9611645d744458b2614ec6a58aa50a4a020436187a503aa07743cd8cf7088a19f209bc53b1916149403f8137151a345c5cf84598c2e1162251ca8d01021b0c3d281d503ba1e6c6718a07088b0ddc21c93ee826f0204645882f0b0214ec03f84b9026e11143f086e10ffa128ca8644458102322c2c0853b0b36280c9d880ef24ee128c2568555117504de25c8685088a280c07781368ffb1ff4040482f80fe020436187a503aa07743cd859f25461494417853b1146274450289f306ee112a451c82f0b3e14ec292807f01021b0c3d2859303aa07743cd88a31916225e04086c30f4a07540ee879b09762a3467188971a2d228e67b8aa51a96225e03a88a2905f01fc2c985951a8601fc6458897105d228e1bb93ee912f01fc9518595097d20462c9859519fe0ddc556480586be0f6a36bcce51a4251c454745078b26165459c8c8b1641131635986b523ed113e0cc87590749041e486887707dd01fe0838c8b22fa113c03f80810b2a2a3c50f8401097612e42bc8e9513a62abc250c0ef112d113e03f8081191627e48be85950a7a1c9c1b183591bea16cc34688a1089e2cf42628b210aee128436b84012752225c74a444f81021c9c45081cd06b201b4292917d0d8607540ee8595026a05d440288a3102215ac28384011a42113c665481183ba14940ea835900da04d40ba8805102216549518a5319ca27c4690857b257d22863a685810f7e224e0f385a48e370f2444641078b2601fc2ca8aad01021b0c3d081db03aa1e6c449810714124a8c44b8d550972346c94093010e35225e34286a30956179c3c5848b17dd041e03f80810d861e842c981db03aa1e6c2ca84bb097a346c6aa92810d0a))) (q (q (ReplayFast.packedGroup 6 0x33b46748a7d06ca19343628537237610aca0f44bf897e349c6928a951a5607fc266c64d1afd12fea5b83eb10de235c25f8a93152e1b1492444cb97ee303c6048a4717ca12fe29b92fc894719c41a587171a2d0bb628e851f0a42017c176812b29020622250c51f0942173494444a18a3a147c0fa812326c10bde10c901b229a0bdc83444598bba175c2f091e68897533c5d18611174111161ba93d687a72ae41b98d04870323f4808434ba7aa3022176c10503e90b1e0848e930b1a0b0c10285a70f5e115c16380ff05da4f0422d42eda6d203bc2568cd705660ae2163d3691d2616349458671040a169c3d7933724ee402416382ed07020d2c8c18d29078e33a21c0c5270a66347a1a5d18328d212cc1e38ce0858f34542598d06858b0854a3342c3840a169c3d78e930b1a4da422b93372516003c0088013018e010402182c501da19c41638ab105864cfc22d90091ffe0d2c86e90e121c6342c86b434b9562460c14982ed980e3032163c2050b4e1eb4163852105d307a40e142c7840a169c3d78e930b1a115c1638795215a4c1c15985bd25960a0a163c45f01fe171415984d7243247d2162d36905710b0e209841724ee16f422f42a187ce1f6434387be84eb1bfc1a542718312070a11fd09f226e434c1448ffa846b1f7411f40b987ae02e41e98767040248c210ec3811bfe0f9422c844b043a09c49db80350586376c11a8e4d1b1e0c3c13a8bcc846b09441f282f7054208d45e642c3870237fc1388035276e112c10e845904a20f8c1f28fe71c9a0a8411a8bcd05f20bac75092431cc108d610582c5058608cc11a89631c3d0a861f283e7177e0b0c5e0427188b236b403d939f0542393210ec459043a39341388dad273e0a861508e3284e30b9c1c08dff006a09c4176822484e34edc1f2827117be0f9c5e082e708b20e046ff83e3103a208444488cf058e38cc94c939104fe3a2474e861b088a177c4b492412a36195c6dc83b10e86210a163c21d1c9a1164150c38b1cdd09c610e8e4d05ce39bc22c82c7058a0e046ff83e307ce0e2c719929927224e7c13f8e891d3a36b430d83f7088a177c91a80352482207441383b105d22f1210ec2e708b20e046ff825104160f8c1f283e7275601ec746803507f20a846ed8313274a0c6c7308e6f0d4a1714750825304fe178c10e8e33103a208c46484a1094609c45e244a387620d7c36644a185ce0f945ef83b10d9a4ed452042a187ca0b9c13a8b4b07020a846ff4275870237fc128827507ca0f8c9d58e8d07f20e046ff825100f600d49db811704160f9c10e881d0fb608d45a3445988b209441f183e7089619d222cc3e507c62f74225ce6f070237fc14a82871d3a4e4471943818896393412883811cc20cc41f183e508b22de45bd84a316950e063de87b107ce0ae49c9844b1c9a0e046ed84bf063e3a8473784a10f6e0f8c3d881e703da36b40e181a5098e0e2c719939125323a743c684970eda0a642228c10898f09441f183e5157d131617981a515d912fe1f382b72426089c92f444b88964efc73044a18f7a1ec41f384a11b16369461f44a184a20f8c1f384bf09422d8225fc25107ce3a6412e8b63168e128e1d68e6e8943097474c445984a2096c74c444b84a20f8c1f293ab00f63b549dd8e8d276e3a846ed83f9022e13ac019830708b2362c6d28e9d089639ba22cc20b00a205b49b344558066069405e444b87c60f949d58ed527763a3475080bf1bb511161f19299273e3a2423a8dac87fb11ec23b901287b747fc99d4363873a315a1acc6230cb509be106808f0fb5077608b84eb03b71a9c26541d583aa4114273903c83ab13fc274914e832f0814948417792de03e4a8b414b8eea1e7c34e4137831e08142c181c6824f1e643cb84c30a1a151c45988aa81a31fa40bb408187ce1a3c3df407f8b2e020403f859313f2165469a85250a7634f454e8459175102064fc807f01021b0c3d2859703aa07743cd81270a7604dc53f8cf319de03445888445026a0d441b8836518ba326c9139405063632fc6eb83b917f10346068857f13f2049c8be818f0f5613342b2413793f2049c29d80d10afe020409b82051d524a2c8be818f098a09bc3d587b11fca159437084cf0a2a179c0fa8499019a032c9f6413793f2049c29d807f01021b0c3d287a10b2e076c0ea81dd0f3604dc0cb8d31165e052c54f419793f203442bf852500fe020436187a50b2e07540ee879b032e286c1bb93ef0872053a0cbc9f90a76149403f80810d861e942cb81d503ba1e6c0cb8a991a660ddc1e489c2832f1b0c3d287a10b2e076c0ea81dd0f36052c55083c90af639ea0a5c71b094504de09389f901a24cbc0f084cd0295049e068857f13f2149403f80810d861e842cb81db03aa07743cd8595137e26f46968cf10a7a1f5c6489281153627fc59584bd1c1e1c6c69b8c751a76170499e40d1826e065c03f808101a24a2c8be818f098a1eac2b386e10b6a496c86540d1826e065c4fc807f01021b0c3d2859703aa07743cd83590fa61d3440485a525460ff40f085650d6a0d8c1ed81270bce4b0c61b862f0a26008c05085cf089622840688683165a15e46f581a51b7d0f6e7058c370f210d8e58e8a8b1a0e33842508d0c86b304dc0cb807f01021b0c3d0859703b607543cd8359024e11521acc5e727621b843ec86b30d6a) (ReplayFast.packedGroup 6 0xf64047838b05964a4c94b9279059e0ccc19a86250c4e0a7c75781190172122c38d8ad2812713e46e2407b9c1236ec73b80051d9a0f9c9898e3d001a394c35482f9007a179414388bf071620744118009241a232475c92791d5e18bc9e28ca30e364e1c763400d87c60f940068ecf00f60b9c1878fe71bcd01ee9d68eb9001a3b3c273807b1cee0a4c026c47b0b5500369d68eb900f617941f186c30242379c6be84e914c639da002c3e307ca0014767800d1ca63b549d6807b02421adc7048eb9090e379c16f829709d20b9c2d5400d800a3b3c0068e3d009a02ec41c884d0126382405e82e7045d02f673b838b04a207c40f981e703da08bc191831f1bce399c08a83310591024e05d920d103a003471e85dd007a0a2c04982248177013405d93951c1102ee0068e3d0516177401e8093044a2084467804d015e08640b480051d9e2c1c1458e7707161dc400492791d8e3ae43b18eae81270134057821902d2001476781f103e6079c0f682eb2486399a026c00d1c7a36ec0268e091cee48ac178920d103a48d2026cdbb006e121c0068e3d000a3b3c0268e77034a08b46f3404d9c0e39da006c00d006e4e7c6dd400d9cee0f9c1f18e271d5e11bc0028ecf0bba00349cf8dbb009a08b4704404d81220a6431082f1246a490440e882511121fd422480bd0a7e0ef49c080091d71003673b83e707c6389c7578de7022a0bcc9cf846f0bba0fcc128820b1b760a6404881a5017a1fbc3fa87db104a013402882251b2a548470440059cee024c704803d000a139c75c93ad1ca6003435486c30bba18f41f9825104161edc1f187b107ce1db414a83dd0f1a20744108849119e0e0c7578e291c7a188c1c582cb103208dc6224093800a139c75c93ad1ca613fc6f3812309f23b1c361863d04a207c43db81f30f62079c0f6878d1cee024c6dd939f26f2070471e831d0716399c1988aea812700142738eb91cee1db49d68e530bba121c14c80931d5e38a471e8359106a48aa049c00509fe379c2738eb91cee0a6401b84870eda1edc31e87b10d861e349d68e53001a1aa42ee83f304a2082c0f881f303ce07b41f2862101220e0c10f80932472234c24d831d0bde17e43fa8e671d4e4c1c05d83311b2a01d4539400d85ea39da002c5dd07e60f8c1f380051c7a389c757862108de4e7c6dd8037120a024443d888310fe222440088c9089225a40068de7027e0c3473b413f91321884128820b1aee0f6411c8e53275a3ae43538117099243a42a1840910321b3c09f86ef28121d942fb88ae8473212410586a9022a20643ed823b1c59003641382510416003470493bb1ca61aa43d2400d87c60f9491a82e705f21e6a002c00d000a3ae423c8790801b188c2ee8d7704a20f646f387c1090e24143d0800d1c1208e472947c19bce188c2ee8d7704a20f6403d8e531dae003617d81150d5200ec1f9820b10f6220c43f88491032200400688c91c5a0b3c2fb88b7027e1b3c3688181072607dc9dc400582460014243846f090636ec7578ec70a9a328c2e284d6800b4eb472986a90c4617741f9825104163b242fa8e110b6221ec4268403000a39da3c8c7a11c1208e472986a909821e443e0890524aa36ea3e0c6230bba0fcc128820b10f61e9640c85f51d9108e631185dd07e6094410593bb275a01ec6f38eb9006e023c48281170d4e21ec3ed920d103208e413b47a187c60f9414585ab05ce0c3c17c8de70f373f9c729479183e21eec28f85b31d9210cc6ca841d1bea3a9a38dc4e709f23ae42a68ec68e2f1aec17246e9816e09ca36bc5e318851aae10380a124ee1ebc3de868d27ea4d62347c203038d19f665d8ab88ceb1884922466b83d20e9232ec7c7030615d413945df8e060d341a782d5070d175e24587948b97098c7e245c18ad64a8a2cecc490e6d165e2d985bf0dcd092612582490b7a49d2053c48f122d028e05180a685971aa41c582ca8af31bfc39e45658a9e1342293d17320950d2ea7c834a82a308cc0a845239f4a148611f842b298d1476360876e8a27184c133450d8a1a516454a450d86d60ddc52c450782f2132e0ff92cc897f1c2429e44a388fe11f47fd42cd82360b32250c4651f85115e235847b21990ff623d848123890f6e317845e870307fc9aa434ba30a108c8bf431b883636c218bc5c90b7619ca174c2e91fba11947ef42e988f611ac8af42c791fa4572161c47907f905761028e930b4e115c3d687b105860b1c17481b70942058c74982e90382081422b85a70f5a1ec416182c7036e12840f783db02a64da42c6928b0ce21f042b5933700da0e140ae822d062e23f48f5901122c6128c18d82ed097e132a18dc50719d5057622b8e9305d20814945933726d215ac2c685a70f820b0c3d682c703821ec40db84a102a607bc1ed834b070a0574923851d0f560c6c3708327241e0ae218dc20525164cdc2d393691d26163416187ad058e115c17481c10f6206dc25081ef07b615ac3e081530a1a19c43d58381074a0c6c2f6450d870a19c447e901122c633ac67185078a6e29f21a5c3850ce201b466f838111fa40441a58ced17ee0eec65e4381870a19c4036838106960bb61768c11099f0ec45f542ed878e0eb466742e988ae08142d387ad05860b1c3d882ed02120ba21a5c6710996133c1a58ce3151a344c68c81ff1afd133e25f8ceb1932)) (q (ReplayFast.packedGroup 6 0x1f600e801500f912c603d877d114612c425784bb1251245e2e58ee51dc522fe3eb85a4896317243be802308ba16ec15a866f117e5194084928b096223cc48b89790ca2272a48bc64f0c9625fa479c2110426423a258c9590962255245fc5c90b7619bc80448a380f61df44db88a3056a12cc4dc48a380f6249c3be84b5136d1df607c8691058901ee011801511e601ec067877d28c901ee4c288f3126e07ec45f863d1146257c48b82bd124202c44a6866713221f1c03d898d096a322c4c4494d922e248425d8986922f23cc49b88a312be08443be8987016e3ea4476894c8efb2614479893703f622fc31e88a30b7617243be9301132219b46bf936b0afe2632479c8bf0b924a2c2dd866d26560c5a476c21311da3efc12b8fe891db084c10a828921d6236612b9126917f0adc46c88a3042222fc863821512be3fac06589870c9e19444c7947513212366451821512be08447f580150046033c08482131e4a253245fc2b70426228c4af88d90516440c10a82111fd6042445f8f5e91b30854451895f04223fac15b88a3042a084c87581091e6222fe12a894c9147257c4c283ad078e260c4518990917701cc0bc48af842e08448ca90c305f2451a36bc7c50dad0ea60cc83a89147085c10a8f5a8efb4c044c8857b13151dee3be87970ef522862888cd691370e941d086391c411dc615382b88e5b1c9c39687be89bf1ee43d7873489bb1bec30244db89ba137c26d8770912f1f1c6da83ea8753085c10a87590751224644883c307822cda448cc8107922bc2446c88d1eaa109c8c2488d883e10747ae4811a6020afa1fdd01f1e1105667978f50803f1bdc0ac4017803e005c1fd881090871e2c339483b8f9e52a241ac3511e2120be7e88c52904f10cc89c471f8dfe0d32068c593026a0342374c47b09ce402a1afc6f106be1c7a2b9c1830ae60f143744397839e0e5a412c1e10f561692410c1ff2971205e3e5837727bd056626181589023020c731480b86da0de44f7480985a20ca2402c3bd25791ff60848e628fdb10d48cf47e99c2e50d23edc7c707d51f063a187c70eed1ede2f086a9059a214447693c68f4b1bfc1a447a187160b3c8fd92788f3706341d04791883610ac8e743ab8922035a110c5e50441002600483aa8caf188423786568ee70b441a483470f6619aa3b8d08109d2475226dc52509b51d8e2c8936a8e370f2c93e46e58682093a2e5c5cb1f451b5e326936c8d9f3bac7738ee28d8f04ec36588168d3b0b4413a44d18d7a1342004c3c900110eae00483ab2715189e1be94048c4b1e243c187be8bb3122c2554567a09e459427491708a870b441c3452d8bfe1c246fa44ef87624db2263c0a908c113162ff86fd1be9126e34294e8845f406c1174485840e4cda1abc36906ae2dea224c62b0c5a1efa204c37116d50ff65cc8b8f07622ef21eecaf5144604ec52f432186420e1a1ecc1c11d250f563eb9258876b1ee43d7873c866b17648b790d30ba64342199c6d30db2173a198d06909de418a0c3c53f030d0bde1fe82f720290bce23c82f28647241401b8b7485ef0ff423c8ff885e711a48d442f185e20bdc179831f22ea13d482742f789e613fc83e42f3a11613d48f042f1863a0c8c8ba84f322f50bae1c587ed04f10b2e342948c85931f5c29d9358853f1dcc46c869c847708ec4f08079139908ee03b8075144d08de3849370845f0bdc86a422d8a9a1b020f9c6370aa6117a0f8c0ab0c760a020d1d50f09ad04fe35a81238a9a135a090c2e70d8d0466377852d284d02f6147865b106a49e205dc181077a06ba03dc5751075013613e80f328d900361ae93228003000410e4009a6e60eac1da8b02800b316463383ad17b500060008e53001a379c00480af000a3b349c88e3d07c6079c0f683e71cee070c0d2838b098e2b9a000c04d000207c40f987b103ce07b41f287bb1daa0c44733873911f901360068de7001202bc00081e703da39dc0e1804d034a394c76a93ad1d9e13741868af0809b00147668e77272238f41c5800d1bce002405783e303ce07b473b81c3098900360028ecd0002368c00480051d9a00049c88e3d1cee0a349dd8e53071609440f883e303e6079c0f683e5063a399c1988bdc801300147668001259e36ea000c04d1c120034729803d0bca00147668e77000201ec05d82f10526089440e8849241a023c1c58279001249e42d78eb91d5e0b3c35a854d0173044426b4001817238240068e531cee0bc40028ecd009a179c01e85e504a207c40f981e703da0f9c6dd8169262638f41c582870012000475c8e670d6a0c8437340b99c1200347298e7705e2013401e85e5000a3b3412881f103e6079c0f683e70eba1e2c03d8dbb02d24c4c3728e3d10460e2c1438869001200041eb8eb91cce0674091832123d101ee7638e09001a394c178804d007a17943db81ed05261214112951d1d76209475c8de70fea4e046ce85671c5238f2026ce09001a394c01e85e5000a3b346bb825107b23b3c17c86a900f639dc14986d7103a208c9068849119221a4026875d0d9a02ec354838b05964a4c94b82cf07ae0f5419983350c4a189c14f811903462e1a026c293001a394c17c804d000a3b3405c80bba72238f205cc5e5007a1b5c412888101263b1c41188690fea2074424920d0526003472986a905f200147668d7704a2) (q (ReplayFast.packedGroup 6 0x6147ad825485771f4c98a41b184da06c214dc29b075e0ee44b5429b842e08540c28f5b04e7257c4cd425591da253a0e9d46512a602dc7e441b1830a01ec14e8211042a0ee47f58fc9016202dc49386670575061603d829d056e06c40c2856b07520b1417c807b26d6074c13688971275074e2dd85c905f219b40d883a90a8e0b1410a91290c9a26944a289b3261e4cc48a941b18b7617240e9807b05f2095413685470422085418b8feb225206c4a884255830a0ea41628255133a15dc4d042558b7617240e9c25505f201ec2a3829d0422085414d8fea830b0ea416282f900f60a741088215030a074c1398fa50ca2267414dc0cb056d09ce17c85470422008c10a8273062e3fac9198f5f085a461a139c1850a8e16ec2e4858d23260956995866c83a7151c17c807b042a09b4891842b224d06c610a821105f2151c03d826d058a19447d28109019623cc49b8952830b0ea42a382c505f201ec1088023042a00540c2893d127609b40d88fa5019e04244798937125d06c63a287c709de0e5c9844185830a0ea42a382c505f201ec10a81b1133609b40c09311224a2194431885d102a211c480950b0dae24944d982730b8106c60c28547058a0be403d8211042a454c436886f1082217441f931103a606c47d2828b28ca15fc86141b185f201ec162915310da2104437883f10ba4c440e988d710ea20541d48547042e084401180150ef61b0c14d8255019e24840d88fd713250a6e2a382c50ef61b0c1d482f90422430c45782890362264a12ac18505f20ea42a382550afe0c5a139c54705f2084410a801501de22f48f992b51145074e0c283a90a8e0be403d85bb0b9208548928db9133e074c894829b0cda0c5c95b892083a70ea416282f90422008c10a80150c9a3e944d280cf256a22f20c2c2f9058a151c1d4827300f624f44a1893b0e8609b4979818503a62194431885d128a21ac423886d0a9236e4234843f117a2502139c3a90a8e0b1417c807b0422085413989b113461f1c136947326fa0a5c84e42738752151c16282f900f61d0c0c18273133609b4988886510c6217440a886b108e2404a8585490dae249421f89b3117a17066dc89a884e7060c2a382c505f2084410a87c703f61de413943a98a8e0b1417c8217042208541d483a112b2063446c85c1132e24e40fd85750cba1de68528d7e8b83246c10b821507461eac2e08217042a0e840c682f90ef202bc03d88d9058a1f1c0bf83a30e82151c108821304e6243449782331305243698481ff12591de617c88d9058a1f1c10b8215074207841d187ab0e8206342a382111f4a48dc984877903f62434497887706b61f6a48dc2f911b20b143e38217042a0e840f083a30f561d040c685470422008c00a80cf08d23e9443788d7246e1de246cc21512b226542a382f90422084c46c891b12ae01ec11989509237085c10a83a1031a51940f083a30f564cb246cc54705f201ec108821312a208cc47690908a8f0b1417c8217042a0f1c1e8894d0f3624f2162c2f9042e08544da82c5075a0f144d3879b128d0b1617c807b042208544ae82c5046626644ac89a704da2362162c95d0a8e24ac17c82110426085484890eb05120b147df45479b9e01ea234c7c7286a454c48d41b1842e08440d8877b02624d4a17cc96508d20be4499819d1dbe25fc4c2896b12ce1f1c8a981fb0e8a06049b5887510de15ac2bf881510d6235c4b98777035a25dc2758546926711a403d829d05724cac499446988d2258421f807b053a259415c896d12ee22f4220897092cb01ec14e82b688d325ac4b082f912fe259c18b896d0f8e0ec4233846b08d24df48c98583126525864b082f912d625fc49989670762085c109807b1292261c1198965046e25d414e82b9002e173401385bb0b92170c3ec932b22fa25cc26b888712ee130c8c64987802e01ec14e85cd0b76172410985c321fa0ae49958ea9110d25864bf82f9033a3b7c03d829d042e08444b589670f8e454c3a2887510da21bc40a885d11ae485c4c282b726d615ac95f877702620bec361832b12c1261603d829d0571225e2bd89a085f325fc10b82150742063449982f9079225aa17cc07b112e0be41198948912f25644b242f984260844848821721e2085487583a1031a0e8c3a083a9071225ac4a4897712660d6c2ba81fb0cba225c6bf803505f2178c8428a60930743ac145909092f30844109821521d6236646c909c84ab01ec1088213042a3fac88190c7225204241368f5f04aa253a4acc217042608541d183a10f6650424abd0eb21220a2c88146c783021b1a49bc2110426085487582552139248649d80b1124523ce03d8215077609b479848a3862e3faa3bec8ed1f51133610882131e4912c63e8933c858b0424792407b80f61df42dd80230b9212c449088a32602081c076866d058a1ebc95192810ad615fc49b8461099a255c08788f3015e25644d9896b0c9a26d24acc959128a272c32e89c092b31f344ac89471392060c13949598c9a24cc32e897692af042424b44cd925e25644a8894912ba255c0fd84cc926f24dc4b1c95f12d624f41dc899a92bf257c49983af12cd257e1d683c51275255611b853c929b25ac4da83bb133524de10b821507420e8c0f587b50589228e451807a925315fc23048a38efa228a490c77d056a228e03e94031cc5) (ReplayFast.packedGroup 6 0x1aa4a848e04822f3d1c7818f3d1e963d4c44f811694d3221c39a4a638fa228843df4a6188ca401244ec0c111392976224875a94a73b0c9ab90d8946f521c06b49c38032270a511c9010831288619984170e021de250fd50f2551114622884aa9437240420b4a118e061efa507c37d12421cda4ffc9ff1dde10cca5a4993818e264a26fc4df076a24841bf4a0d8dfe0df441d4a098f9e5462503c687053a01ec1f387d5110e1efa502c35d1711280e958824e94031efc9588703049d27fe7f78ff9084e3bb24fec3410f7d27ee27d84e093f3138427f910e93ef18b44fac7530b9d27ce98d87050b9d08be735842b045d27c6023932693bf1a1c14e807b07ce198c4bc49dd8a9a3722274c4e909fe40324eacf951f42139c7cc49d3a7a641c24e8cf951f3e11bc7cb44f589fe13f48db44f189ea13dc27891c2939b0ccc20a47038e0e1c0c2e749cb8a2e4b024e4c6370f7d271e2da8e3a8e5f1ca439787be913f227c70249c589fe13f48e049c3804205924e0c72b0e661efa4dfce21137b16d492a49b987a22a2228dc0670a35265e224866d004a265a4dbcb170772331238ac715231126d610e8d87086639f24d9cdbd028126c60b08e84904f4474215911e883b49c420e88271e69107620e841f1e6d26a633987490b9d269e8ab84391e8925fe4438736911b22344bf917e934b403c77a8ff4934712aca8b8e62934311243128672933f1964804499d932a1ecc41d499b8dfe1cda4ccc5e91bbd1b9630086e492e725cc7f4499792f219b21a2c23104a21aec1a284490b9d027604e942c932b1b6c3e7878c9327093c0c4869d03e9264678f843921cd071e0f581e5038d263e3d987ab0e6d26364c68f19087243424c6c42b085a3c724c5c1bf037207d24c4c989078e0f1459b498999fa0f4458949879e460e1a4c2cac1078a0f1c565498382ca07d2421c5e7108525fe8c584331ead0c3e8ad830f208d25e644386d692ef1e14a8649758a32104a183c307219125ce38a8fec92e3521c069496d99821cec2f3888692d7042c08181f4825f07ac0f7812e89b3006c26c467d99764ce433e493b852e24ea4b3c6bb05c1257e4af896720060a2489d496785160a5c7e644618c6e11822aec55d08d125961cf8282817b188c05e49638abe11824b0c0911275257e7d690db05224282119c2330361146e28d8f9292bb02a422f495982b604ba3edc7db021d255e0868dc90106491c0cc9298921747b448592688bcb1794a0040f181e20aca4a9c1eb24c647bc34484ac822f1a9c08b495184ae440a4a7c2fb25c513864a784e120f213e482f44e189c2138c834494fa0ea421a4a6c53725ed252630983790e4106ce0fd83690365251e3dc85ff24ee1052364c7c30d91051e0da8146928b1e549354943920210524a0c7d70a76487235cc5bf0d724bbc1a747f18fe2375249ec03f0212486c069493ba46a00d43f8493980420a0a49bcdcb08c123be17d94c88a1b488401d88ee829b0044010814c86e314346758a7d06e2316a499c5c50b6e19ba497c00f171524b61f187d30e9e0cca495c58d26bd249e2c092a28a8f397c2a349258d4236da491c6610cca173a490c6dd0daa173a264c6a90bb61db431186d111c6483442482ea822f045c27484c88fc7178427c84830ed61f8c47b491f9b020b9248ec4171cc51ce637e8738923714c4a1249138fae4a02486c1350a0d24060338e7889ab06643ac936309aa0e920e2c77b038923ce07b802891db031c98c46c78e8a1b1a46cc96f0f2a545a457c7b90f5e1cda451c13906d214ac0ab940d07d10cce2fd9498802f005c1994751802e1d420c9c017032509c600b8270913b005c9304189802e062244bc0172a01221e00b8b8c90c7005ca7a4847802e4bea41fc01728a520f600b8e488fb7005c9b042d3802e0b4a3d4c01724a51df600b92948ef7005c57b4779802e4b12374c0171e151b5e00b926e81b3005c06c469d802e47e20b0c01702c100a600b80288b9f005c2e7465d9f1e0c3c7ea45d98d7a153c26c448992261dac3f987f71192235436885af0911173623a8487220d17261da95268b8f085c109837d0f49170e3d693588b83413c12b90168b77045435483fe8acb07fc943454784a2383412d8dfa89df3ef412b8fe0899b1a7c350846983da1efa220c20107e10f7e1e387da875303bc2ec41198f9204621cbc37d0d390c5e35e85648127178404942f98a762272078c017053a01ec07842c587be4eca14dc52f247d09ce2e387a684db07dc96d42558f9650aa0e9c36928c506c62ca87a8830b1f0c9f140cf86ee4f6203ec6b51969009e106883c804717743294015802a4a2c0c24015802a008c1088213231e3c944974023842e08540c28f5b12c5005600b81850b9a009c2dd85c90b8600549809465004625b4067898526d625cc2c0888712ee135c45e900900fa25c2067c217042a06147ad895f12d5008e0c28015260251940118217042a3d6c067899d016e09cc108877c819f01ec13683b912f101f63c5844123021ba48c6402380fa085c10a81851eb601ec4a8894f129224744af826d2602074a00ac07d042e08540c28f5b00f6008c00a891f1246033c0d8407d8046005407d829b04aa033c03e8949036201ea03ec07d0999095614d80fb042e08540c28f5b0422008c00a80cf12ce02c47d48217042a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b2c0c78b1107b622f498393fb09ae1dba588c38505ca0c92250c45705261284a6e482f9622115e22b882f1f552c4612b82931ff21196232900686374a2c0268ec502120434350869f25422c4418d83e50dfe54642248b15031a2c5e99d81c2962b0f9472d875b271e063c95281c286372c4415a804d1ba204249e192f11d8a1a8434f801506fe2c542f38a0b0ce622f4316930708420c6c3964b158e6e1314529834b050e2b4c14984231f992c460268dd10d42005458882b5009a374408493c325e23b1434f8015162a282c49088bd0c5a4c1c18d827f8e5a09fa58ac04d02124f0c9508ec5021a2c54020808300be0c6c9238a23836e4daa18dc04d056a4bc410e8a2306352c5619592cb05c92c461f28b0d8dfe11245074aeb97360d84652440b88163dca569cad3083640041449138957f05542b2447f88922482233c47f08ce11dc7f84a8788562afa4c1d2471305288e10e8a530512106c71b488f907e2d123f6d50d0dc11e461038cb329b2288a210c4210f22467421191b8884310a421087ec84ff294c13f8aeb051210a4210912a9017447c7f08289216d0dbe405888f06ce0dbc543488f911e27ba569d13505123fe2559c42924491c163828604937743d4859825722c9264612d82612125223e1bc837514ad20be22b8fae89df13bc7d34291a23a3f7414490b28517055c2b2427f94a61e445758289226105661c282c6809b0ad41488b41009a042408582cb02b21f5490a86a30f6a1a0ca24827f044e495402393a31286009439b8311074620bca668a9d0196498c54d8b0d0872223a13fc04d056a05643ea86a32892042413f804d056a04240ac87d50d465124145427f84fe2cba447c42d23f920bea66828f29651ec690a94aa85971ec43de86a282b301345a082b5052225bc165806702b2089c41794e7070920be02682cb001e007400c810916820ad4148896f108e1ff647e8521963610e421691648517264458884391665056670c8159070e2d0414882cb00ce0ad44b78385069e0c542ef801d0bda1ba213fc27f08724f3a13fc28b052a4fca0acc2cb003a0064007827f009a04245a082b5052225bc42388fd02b2148421c91788a430134084827f0596007415a829112de003c5a08019108e23f40ac843929d50b2e35782911d02386213fc04d056a38845a092af0fb24942026c291009a1f54351849b009a1f5435186830d0248545598b41056a0a4413f82cb167e1cdc7408cb3168a1ef40078e75111e0c4401283a116c10b2ea638439105d09fea4180191d0101365a082b5052225bc026827f070a0e1c18882cb069d09fe13f804d15662d0415a829112de2ca447e834d05972d14033952084ff013415a829103e22cec59e88bd08290136559852105960e143fe8b45056a0a444b78b410a86013413f42cb96820ad4148896f1376325c1a68067059638624ddcab3137623f48bc87fd08722b4a559c291162e2c5459c8ab30faa485435186830f6a32cc92f8b45082a003c73a888f004a0e9c5b0ca9d29992cfe10885eb124208a2559cb15168a2c5c5a082b5052225bc59f8ab296831eb46244b3f869a0d3c188838695672ce45594b3d801e0064916822a967716cc2de8bf304552ce615a81f1117a2c5492f8291040e2c4a58dcf4708563d3a58acb171bc20a42559c38511fa2acc58a4b179f4a2c5c15a8e190d02109258bce1909360a422a1c34d0a860d3a589ccb3021e250c2de82a895a723f41c28ad28ffb0a4415a81f1117a4c1c2de93c885231ff41488e62884b50a487c4291852210948e8842b23411096148842327f10a4658b82b50fb21a8c34087bd0f6a1ee47b98b131c4a484c0128425115e0c4458d829096270ad43ec86a30d022c4a58bc7d90d461a0415a8b16884b2c4c10c8424962f4f2458b4b1394a60a2c14b93c916252cce8a08287232d2c465888f38965f2cbc789828f1e2d2cbe14a828b1e612cae6f1920496532acc7f14b1ba4ce4e7258acfc7051e3f6a4abc5b30b7e1b82212c957084a4e249f28e230b6616d49778b1503e24f9c146834a92af398c5298e23008616cc2da92ef162a255c58b8291963610ac89582911fdd2c6e800829122712c5e211841b226a0a447fc4b158086484c24b9009162a0c441a5945515352c56902916a884b10948e884391ee9109621184251f112c4e4af84231fa52c461438f5e961b534c7b742cda2260b32585c96b0d3a0e12583c417082251ec581c48d11792bde47e8aed992e14f211fc41b047d2bae7ff842108523fba54eca83153a2c0c1dd8b1a95d30a3c7e549bb91fa0e144dd4ae78c721efa569cee91e2a0a5c7a84ac5852e459a560c5cb1dc92afe70682891c8125d6480897503e92ae64c7951529552ad6384816315692ade9319318955f4e7490480490ee608ac2d98aae956b0d34188823695672acc14c828d22412ace8ac829122352abe2da92c6955b0f940b1870903ea0e7c3df4aa187ca2a821b5ca29145e0dac51d4aa182c64ffc9134a9f82c61c24168834e953b0eb41e38b0c95370bb465e83bb19d92a0e1e283d10772332213fc27f04fa16f4a37478d8fa21e3253fc3bf07960f3458d40d98cbe198c06c8a1094f712642bf8dc894eb1c0c1a7450d89fe1432536c7c90e4527d62789086913f0f8c3df925113e9045e08b842d228641248b09169022a) (ReplayFast.packedGroup 6 0x4bc46e8823712c6155c05682d10335137e45e82db03e50d8ea6687d5056a137c1be936906c648543518fb1107520be24b892909310d8e9b484df06fa0ad444b869f07ca20bc37f89250faa0d2c1f28105021a017c451841312ea0d8c11b48a385b64daa417d3c3056a20bc45e883b112f25bc1a5483ba42643ec29d8d9f29f120be4178a871ba1137e08482110faa012400a82b506fe4dbc26f883b0d46126c1a5483b8e620b9c6d29105069643ec632842b1fd2431482b847b27b5137e3ea84df218236943514681924a11242f3877f0ce5137e340868309bd1e4602482b5168e08c44b782a51ee62d4a1c0c37707010dd61ba8c0306e6293a1bac37506f229123b1cbcb054a305a1c0cb4f16ba289c5ab838116a9161e020952c8ac72d3c513835d1695133644b86fb10750e9e3408683124222ba1cec25125610c6e9b58b0329b10c661998a1a85b71a141d4921485b3291403c8b4e8453017c24d84171ba21a8a108c52526d1015e0ff88a2809b291c6058157148e15945fb404980ae0134953800f259e369434f821124be0124731876314c5012602680571b4a4b3c65992a700220ad497886a10bd208a4024821105b24c6454e83a1074e0c4418c82d10c5a14844bf88fc85b3013402b8da5299906268d38ff682b30b6416d837e80af013402b85630312398c15a896f009a062492f815900ae199c1fd924b1626080c3c889848313013402b8661056a4f240ac90a30312294c2158ad2831304140868159009a015c33086670d3e0ad402f896f063626140c4848b0752251c05684cd29c90c6e7dd842b214e0a347da415982b2533212bd0f304ae455a0acc159069507261ce81f482b305649b54189802a07240e580410311056615a896f00be0414086804d0636015c33386a10d3e0ea49838d9f139a05640b1823703ea0e742ab927e82b3015c02686610d3e0ea415a8d9f27924da429d8158815b4c1c2df80150b0e1d6c0c69345015a4c6402089b08ac712449b541938326158a397c2891e61172e53f8aef078e2be218dd3911445056647e83850635015e02b83e5009a1a7c00a81590cbe198c381872e88ff0eb41e28b04884b0304063880a82b3056402682b508fe01340ac8cb31ba2015c1f284250b96261410189ad1286398a560c2d10741172e0ac94cc884b056415a842512de398a212c04d02b20ad42e58631084926d6a9284188b973c94790908d051a172a02bc04d02b20ad423f80568ec71e0c9b540578ec6015c0ac804d002a497c13f87fc8ec701340ac82b500ae1a7c32f80150cc60e14443873f26160fea02bc04d02b20ad402b847fa6260fea02bc04d02b20ad46e8824b00ae3c4492f94cd1cc60fec4c2924b04062c4a1fdd4cd08fe263202bc159009a0fec9c8925f015e015c4da847f850e52ca1fdc04d002a1a846e8838506fe11fc15a824b0ec64da439583fb28f207049b543fb8a76042c0268dd102b24dac1fd94cd158226121fdc10b009a37440ac86a10d3e0fec560c1b91436398a3b1c04d070a37449b481590a761d8a3c8c98d05262b023b1c7911cc50fee1958f25153a262416b81cd03460fea23fc72908fd1b861ce812905c90c6e7ed90b10512446a13fc6630cbe1a84443897f0efe24920b4c5e70dc1056602686a10d3e00540b483e5161a05643b18387009a0ad49e192f1063605a40848dd125de325c6fa827e8ec74a849e1816907ca0c6c082810d009a1a8434f80150dfe5464224876301b21cfc3bf874d03361cdc22f81f5117a058c742833f09b91d8e0b483e5009a1a8437f8449056a4f0c978831b0212374433992ef0bce1d8c39a4b0d8cbe198c38189a126d5202e1f2869d005207d4094834e82d30564084804d056a0dfc9e192f102d223f4405842b05212a1e3508c3707b620bc7b9874d06651d8e3b1882f820a043461b83db1ee637d49e6851703ea157c492416982b20dfc02686a1002a05a432f866312fe210c9b54169856a4dbc084804d27864bc40ac837f063600546e88ec502d21d8e45e930704fd05a63508c3714163dcc262873682b305640b483e5009a197c33180150e061a7c397c62526d512867bf94f282d3013418d84a127224a8410e8a87268e05a2250c04d02b2198c32f831b021a1a8434f93c3254212841c2936b268e43da250c0150db629a4443897f13821cfc3a691ad03361dec195415986360414084810d009a2c449a48158867720bc250427f94a60d2c7dd898482b30134084831b16223744350869f002a05645868b17009a00543508dd102120c6c5888159161a1a7c58a804d02120c6c588815925424f0c082810d06560cec19e82d103ea24940cd855726d5056602682b527864bc49508ec51ba22ca445e930702b201346e88ec527864a8415a92f1165222f4983810906362c4434f80150e5e0cb4490862d04fd1cbe026810906362c446e8869f002a1d8c490862d0e5d1d8e0268ec527864a8415a92f106360cac48f8762965f3dfc4c44b29802a282c1ed8b1b923e0caa58bc32d162b179c3f64b1187c64e4454e8a239bfa36a41448e3086374a2c511831b021204349508b1727860e1c02682b51ba24bbc350869f03d2063462b818f068e0f6c45e930702b1288e18d810d002a4f0c9508b110082020c02f815907ca288c3bd4b11809a04249e192a11d8a374418d810d2632)) (q (ReplayFast.packedGroup 6 0x4a6c9a288bd16ae2d540988aaf0ad6054c5a984c30a5636e44228807114a395428283510d860c9a068c00900922d2c15a8b4707c22d3c0568a2703fe0d740aa936b26d21f6429280e916be249c2c78b5915762d541d783c101a204d45a68b4901ca39540128b5310061cfc7b988a90a2e007c5ab40e9a6d214943ec820702aa01240048b4f06ba07fc056801507921f1c1d88abb07e22d348be887107c606345aa8b59100e22b400f8e5516ae04c496588ed018205844b54055875e0152067c3c9159d00260048049019e03a456a80eb17f205146029301095e2fda0a2c049148a07dc16c82b5178a02b41e783bd17a22fa40a2837518061f0c14d815117fa50145ef414583ee4da4292936b009214ec5fd8bfd026a055c0ba84af10062fdc458857f245103ae3ec936b001222f4176921505b6249c07540e98092033c995822917ee12bc5fc40cf801201249b593690fb203a41ba80cf124e163c980853d04a21484056804902124f0c22d915d05d2126c28b8ad70e7e52f2067c04901d20dd49b48525001202b415a823304c61ec40ff83f110e221b440388f510820bb403c850702f605540ab814502fa42bc1d58617280a053c5f386c5019d0bb63ec820726d24dac45e8f73242a0b6c31786731ba238fc2f493cd0a8e395a131c04901d208cc1ba93690a4a081c00480ad265608a452481ff07e221c440380790a0e05ec09881530a4204240828ab7268a0ba417642298fb245f499588bd242a03ae13193c307b503a63ec8009015a012400a80e901d60dcc1b3835b0f620c6c51f8a4126560f8c1d386ff0d461a0439b40eba6d214ec0248015015a0024074852501d61ec40a281ff00f2055c0bd8803100e22a443883f10f321f1c9bb850f183210147b940eba6d214ec0248015001203a43ec932b0452292403c840101d63d3c2118f488803367c8ae42298fb245f49958f730452098a128c7d1015a0054342840b242a1de433187490e02227c98d8b190c2e39a20e1c1091e9d03a63ea80e903861cdc36986d9266a1ba42a3827f0d45070e3dd827f168105f626f8c2081d313344ce400980120e1c1c28351009200540e18c03148a084403c861704a230143e180e915aa05f45fd40e981d24fea1f5c1f71299070e0048387070a0d440568049002a0ad40e1870902c60844128823301d21ec403c81ff0a0e0fc4438886d106223d442083ab0a8608c44b782671ee6185c3b143ab96322fb430b8135030a2b92074c015070a0e1c12887d9040e4dac0b1870907ca0ad48be80e9020a4a840fa83ab0ede1b0435c84d6875725bc24d85df0b3a1a8a18dca510762290a0e1c00927f5051656e83c9185103a618d8b451966043c0e18e7501d2050e0a1814500510c6e06080c703722c2a131c7d9117a1a14a6c92152a4a0f6a128c7d926d60f9401286a301b21c1c31242338f961f1c61940098faa4da429d80091cc603ae103936b04c60c6c2088413001e0064075810f09220eaa004c00900924da429d8bfd17f61cc415a8bc50faa02b49e192a107d63dcc5fc867f080e39cc1198c05124e4c0422d8bff28c2134c26191ca84670d443b086cb0ece2f441be823317bd00262b285571cc6155c7b987d5015a0ad408493c326d21cc49b5800903b21a8c3c6948304a215fc741849684a3522480482ed1b024d0c2c8400980920ad405682110aae4da49b587310e564a849e18105021204343ea8351002a1a7c6d28e7314a60c2c3c884010cca4cac2bf85870f62002444f84dd26de3cac567889128ba2f6a004c4d300122fb40cd837d04a2260a3d8ca51079228523c8cda50d3e4dac95080ad0092249c2c7873f0c4a134c2c38bed04a3094480e821c88034f0c9788da525423b1420085870b223604004837d16351006762917d0b3a070c99d877b06fa0f8c128821d05da10045f0459d83da11a40c68a5c8aaf155c2b2c53b26d1155e3ea82630aae15942088413001e006407583ab26d6081ca5743ab9ba24dac103858f0756043a2b2c7d506370c6c45e936b29b24f14493917d1ba22c1a2abc7d527860fae6fa85bd1b3e22f49b582db0452249c22f42cb8406032c08742a5a6ca032c6594263859607643d841c987860f0457240cf978e304c5f082a4815b533402480ad144e033c0e48b5c819f033c0368049015a2d3c1bb82110f960fac48d8abf10da2d5c5a588410f22325a0e4c049015a2d3c51381ff019e00543ea855706d20d745a48b4b074e283437f95190d462d7c39b87410c7a1f1c3618106819f01b40e480ad00922d3c1a88a2703fe0fa443688410f2221745ae8385070e08443e580cf07ca246c0a981d716ae1c2411b854305820c545a683950e821d14492878d16bd07260568049169e0d4451381ff07d221b44208791020a043403687d525420d2c10884c50936159455f815316960d3c1f2837d2a32072472d40ad815a012413183750aaf455c215915484c7533405682b50aae225c12b425f84c61674862825f1eb9167613082651e2d098e8ab90b104c63d122abc7d51b4a38942ce425784ae42c4848825b2189095e12b826104a64402056c0ad29990fae3e583ea89bf300c5278ae328ba30ca1b1c08f127502b61a58105021204341b182b512de017c9b49521070a0e1c9e192a129a2126c296936b0fb21efc26f86a30c5a1e0c6cf930712ea) (ReplayFast.packedGroup 6 0xae4086810502124f0c1a885e3267e163c98084672516108c3128c37294a0abc25085c50696115c19d8f7f05260a1c32e8b6e8b8b17148e686c68b8b12e460f44a1810a0424004806d112a12841a5458f810a1f5c242852525424cec00483510ce213d435f928109ae17143b8834b0b1e26248e689848b8b0214084835106962cbc2c7c0eb17b602b45ea8bd128ba2b3a251c757092d117609294e8884737c4155874f1411056621a84291ff2434414b91c4806b0df4042810d020a4a8401a84850fae14ec951898309460214086810506fa4a84242853b13064e842928009057204249e1918f06a201b42c7840b13820aac34581250efa148c417845d02b24024026403586fa0b9c386808500120ae4086810502124a849e1918f06a218f42e293d10ce213d4959846319221afc24584850fae14ec2f1858d09ae1cac2c3899713060cac2e8840b033627041c483990cee00d4597834a806b021400482b90f2a04245298035103e1f7c2118c130966307a211d1cd08462d3c5ad8abb0c1207ec47045c586fa0214086810525424f0c8c780250b8a0cac3bd8de90b0e0acc0c68df08b8b1f3c8d687171cba1efc15986fd0732260a27ac5c509e90f763f48416851701b45148b6b05162dc2046c7b707ba1d244ea8619011a1fc447747b7a81e4aec82190650f6e41da3a4c3dd02f228a430a8a5e8c33200c40388b110e215245798c6127c232121eece4b07ba18545148b7728ba2af22f1c05f254614ec1b78417091607cc19944a3865606dc2c3442394a639cc2f184a30e9210ac2118619233644ac25989028f2300243c848a38d0e0054330845b0e0609143024895981a2fdc5238ad718121f34486455794f6125a263c49709322254263413b8276155a251d0271146237a161c2c30945246e53c92e91549128e25191c109023fda150cb4103b20a82477d0df219d0e062cc83810b2123b63be82b291bf466481348bd82aa32b22abcd11151a0a2c67144cfa3c641fc87191510aae237a026cc1117ee133c02648a3a03a53c244bc6c106551b9e37386d68277338c68c83c318d104e609d81391431224615b92d3057d211e00482b888cb11ec23248459312308c41dcbfb07922b6a166d0c721563ea485f90bd059a241216ac5ed06560b546634817844a3fdc0d48f94844b06ac0d29062806b00d4112480b92a2465a3f4d27f06651eee07f87948f630494a46466b85a219ac2a147919682076415082b68f1b37c41594507970a12cc283475189521e9c3448e3e85b70d4438f82da89c32c244db90a88993132433843818ea21efa0e4c1c909c213f41c045798fae15e21b6c38706fe1f5c37f873486a728ac1a98a2e86af0db41ab477993a2274c23a848720b919b62f384490efe19b2373c24509b915763738778831315740c4477994b20dcc62d476793de185c5b947638c66117a1aac36d06ce0d5453247618f9e1cda35fc57f192113969e586bf09c91b9e1b6836714f91a4e37386932a1918ce31989c88eaf11847419518891313f424446378c6618dc4e044d38a9a134a3a4d2bb20ca102620d906a86df367c6fa868d24ed0dae1b7836b08120ddca2c440988122e62383ca0906fd1c06a8c8a028dc30f441e28c66807b0f9437f8448806b00f401a45cd8b9a3f02363c4b917551afe9e58e6509f6479235cc7cf12fd1a061f28a108cff0dcc1ad8a72877b4cfc1de4613889e03fa2ecc0250c49173e95484da8b3b52242b1c1f30f7d098e131829a809301242b14445949a0dcc5ad43d395260dcc674422da44e08b43b74233947211141e9404980922f7c1b08a44807318e41198282806b00d401c8f948b1f46b44ca4585949a309c2958c1e8acb125c4ee84988aaf16144a745418afe49fa283ca3316fe0d745c942db85b60ad464e83611501141670983330a22176216cc2d916f903a63e780e889eb16dc33644f194161252276c83d095913968e384fd237d137e5918613164913262f38785089219ba17ac2f509910ede1db86c684e3005413844cd98e24dea075ca7f01d512be27b84f48937197c4ef435f8f960d7a238c4ff11dd119e3e9892688b70054491440b8d7e1b82200c6630cbe00542e7439d84620e720fcc1f90fd10a7e3e2829e846b082c11a43ed8a6e205a169d44b05a50f3e3ca896e86170c241859050877b118c4cf437586ea538a1d7c4ed075d0cc61de84f106610ef68db91bd09fa41821d7c4f313e90b6692682d887574e3c405417588ce05d21d3c5410ca90e0627289fb23690c6e5d98b9506ee28d2176d44b108d0b6e5c08a3485b329f41ad8a66856b0dcc1ad8a6a85372bac5444263940a28f2128c1fb0f8e0fb2119c39b065508a623a896084230844778846f1df5084624384711ef1072688789f9235e13820c4d34d034505d60c491a714c105461e18b5e829f27cc3df40cf97b6033c5e84145a6822da2075c1c928723012000c00101d3221c534877f0f7d0396054845a81a31ad419540ad8f622912024c37306b62902004c0d1009200245a780ad144e03945af87d101d22aec1d783c1169a2d24a76874f282a00940f081eb14122ab45ae8211070103a6004804901ca51d45af40e581a201240048b4f056a2d1c05683c307920ec45a48abb169a080c0c6944d05a21eac3da87590eae0e8444d8b59055209ac0f88aad2596))) (q (q (ReplayFast.packedGroup 6 0x1e4414280151d8a1a7c6e886730c5e05742088e62807b00f42f387370dfe098a01ec673007a098a1b0c6fd27d50a1629687910cca00543ec866112fe199c1b083e50f4a1c7c35b81e308b61ba414285a509ba0ccc3b9854086c31e44333932b04c61482132c36104ca285a1b0c3c51371098e0248263299a0f1c1e88985142e0d8457e43ab8a2e0eaa296c17115ee148228fc9a50a3e3be42178eec8a3f10c421d8ff88a0b162c94f44a18a6a14cc54a415189422d240a88b4e82bb12ac0ae80f7082d041e3e3810684cb0f1c51240b587360992058c0b5158602c44f144cfa73e2b9c71d40a5814a117a263c0a503e910064bb877f06661002250c4a117360efc5bb44a38c0a227a250c3cd078e2daa230c7a505990c6e18d90b915020de467d445d88f23d52229c32727320cb2187c06905d90b36166830f16cd0a6e8fa824502c626d434e417185360afc2428171286e0dd45cb444b8c2a30ba14dc00902e208ec14d857900923d3c7a3842f1e990a6e0b8800905350ed65ad8b5f0c962d4214dc23b06ea50dc7a6417182e20a6c39d87d70e7a1bf437d86b1076a4cdc00a81e5141612ac2088420853705c43eb829b26b20afa14dc5c902e1098e14d867f04c5099631c875a832f530c7f04171832e081c0be80ed02e2043a05bd517016d05c60cb817d01da081c0c480150b4205c406380c1037207d434e87fc82e3065c10385a70f561eb46268009089619c4290836b11fa08cc36f947d0c9e2a748c891971ebe09940b8444b832e081c2d387af0f5a16840be80ed0192030c246852111fa268c17641978896065c15f444b88961f4c44882bf02fa1a1c22587d30312005432f86630b3e1e0c340814f11fa2ac45cb41718e3205c451d444b8a420dac47e94cd1cc62a74a028cd70ee5108e121817c816f325c2088e850bfe0d3205ac0b7016a275a1dec69107790f3e1e78f8108563da21e7c439085a46e21dec0f905650ebe153817c84930a9c12443ab8f7e0ccc3854381801e3b721b1c17d057e03b4159435783120476a198e0b023e04744b58c6e86ab027c06b4353879e4b0219dc10324150c863268bb4861f0d5c1a942d58556520a166c355059a295c1ad8a54859b0dcc1b08c4e857303b4a1442b78faa0afa145c30f216106668f88bba82bb20f4253404d806a484c188804d02ba0e140429521021a4e3c3d685a682bb01342428084809b00d49098043009a0e146f18ab50a79013601a8de102fa4cfc29283e7242636941a8806d0e661cac1be889125a60424082810d051614ec95193c32542260c2ce90090696013444a819908ce05744ca41998b22066454e404da516063454d804c851700d43998da5112204246f0817d267e388c2da819ba78620ba01ac03503130f9c0bec847056d05661d78330806b0214086810525424f0c1a88035070a0e1c0ac8321062a05f4012819b189a02120bec085021a0414950895702fa0624384816310b2147c11b81f511b21ad42ad84d6831337d4210417d810a002462086c3057204340828109254201b4292853d0e12058c11b81f504620abc3b88523031223640be84990586072c44a417d887e05fc292808500124f0c036856b0b3215543df874103e64a0c0be87250e4223e447d886b106615241338b588313058c0fa87090a4a4cfc3b782cd0d6a062426b8599031e0b0c44a4159806a0e1c1c28085021a041495093c302b20094626819b8a7a1f4c233928b0e12058c3df81f502bb1d3c0cd4159806a0e1c1738385065e021400482b9021a041408480fb25420d44145805f0a5a020c02082d50676058c28f81f507021e542ad815d0ad2164426b86c10916118c2ef877106c60564a1b43639f6605f42678725201e43841b1913c8677017c041804108ba021400482b9020a0dbc66b82b325320b4419542d58516017c041804108ba00d41c28387010a002415c81050a7a146419d83810f2a114c79582d505650e0622e852d010a002415c810527864c1ca8b85bd0a864e0a19dc05f0106010422e852d010a002415c810527863cac2a1878c8517108401a8387070a021408681052786463c29e8709051601041898de907550a2e042810900120ae499f803505160e1429e8709020a04340b181f5059a1dbc292838706a201b419d83810ee20ef42a1844b112a2a74a5f9196870302140048105006a0e1c15c828b070a14f42f6918f1e56425c476433b83ea063c44b42cd8932125c2aa84c6851702140048385021a041408492a10ce213d4145853d08410a2e0b1876f03ea135c09dc5510ab6125201ac085006a1cc4242408d8932125c2a98460806b021400482b92786463c01a837f0dfe12143eb853b25460cec9d0808d260250ec50486e703e60dba046c33b010a1f5c951856b090a149429d803506fe0cbc950933b0e1a002415c8105021203ec9e1835100da04ec02f845d1bea335c1b7850501065464159843f00561d042a9927f03e60e6c2319281045e023414591cd13120b346408c7d0c9a202a145c985051502360468bd482770214242833b27421f5c95185250a7600d41bf86ff25424cec00482b902124f0c8c7835100da4cfc211859d201204ec25085230ee20aac26e9519070218e44b2931889432f4ca518c1088471f5c35f84a2867702143eb92a3090a149429d803506fe1bfc950933b0012) (ReplayFast.packedGroup 6 0x5fe06e800913b212ec2588ad682b32b543e581ff06ee0fc443888f5030a185c55d40dd82b22b8c3de87af0cee24d4498807f089a2b64342869115c22b3425e84b90f9218441f089d915ae081c9ac92a3260214f42bf852515b615ac5728adf0d8a1d0c6e9829f0dda1bc4375863f0c8e2b443fc81630fce395c0bf82bd11f223c44358841209a368422380dd25a10af60ac8ae30f5e113456c868515c212e456b84bd13b22b6c9808ae50d8a4d6429282bd142905663de87af142a113456c86850d1a2b8425e84b913b22b5c103935905924a8c07793010d7e05642928add15b615ac5728adf0952055c26184051436142c0bf88ab116649a2226c4b50966175a15ec9491575056634886850f5e056495182bc82b31a14570858b15ca1f142268adf0e8615ac56d8a150a6a164c24f8691159a0f84344868d0f5e19dc3408421116a21ac29d88a5118a2b7437b84c315a2526c0ac8ace8d032b6c2c5842115ca14ec56e843f089a2b7c3a193288baf2b8400489d88b7f284c51683b9144d168e0e0811c8abb2d6c2598b52894742cc5628fdc88c315745c88a3106d22db213cc62304f10f8e230836a847f08fc4af439f8c4a17f217dc6070d990aa60428170827f4d3409f42498b06168a0a7c2fb25d5004e1f380150bd218c46f692e7259e4a9c6d2831f062200440098df1089e1a04343814f0faa0df4534888707c6281c124873f094616fc1cf82a90ce6175c0fa859b0b02135c0e486c1908a53322ebc5190e91053e6d292a7002237c434083e70d0e003c00a814f0e7e1d3c3608e62829f4b9c95380111be21a0431882a70d4217a46d283e70d0e003c00a86730bae0e7c0a784171cc5175e34383110bd24b943d989f709460e149ad8a9f03c63a142eb85a48d034a9c00892e7062217a46f88ddf255a07849978c3c8c531444382424b8682092a1dac6cf0d020a4c397425184a208ec299419983320ed2075c0eb239246ac833914b226e0fdc314838b0b751e3e68b853915191e3649684148edf1b243aac79d28811d2603381648abf510c60045158a2a32d205ac6bb016a1efa2a0d397180913660d28ffa8833136420c44698f3a1c7220bc333082d08461088540815302a42af84688e7b45741298a528e77537c9a8451d8a3a489a267c469073e133a392c21300d200a238cc5e91879157e2af845e845342dc7f09179045245b220ec88d083a0a344ff4717855e27f238ac45901d703ac8e385db238903ae2e985d52391033e07580ce8e171c2c7a0842b1e7d1c2e21c842d229111ae8e284391edd033e23580ce8897112c385455584a6442a225c725089503962aa80e48ab7335c15983bd02bd04ae095855a8cdb1ecc3d5866c8ab702a42ad89368dc31b846504713831228da2b0d36325320a0c3aa8560821f043c076817c8913176c244470b8e4a2d72370d0e504a6445a33dc1cd067a113a2ffc5ff0831172e5748ffa89073e342418f868b8f120c237906c8a833dbc7b284751dd9138e06a81bf12e111ae37085ca88cb354c55594091a91115e1e3930885bb0b744b342e98c4a1692040c3f307ea466a00bc017110e02020c9c1930eb50a5e271854083db0ba422b826108ca11aa097c2b3025e03c206cc3e501b105662e3867a828f07b40a341498a4a056208fc11f029108a614b822885eb0a3c17a43b387664d021b0c7d706c11b9e3e39504822f149c08b46c78406264a000c7cf00011b063d68a2084730bec11c44258406109235ad39b157103663e880d88cf71bfc5074345842e0d120a3c1e1028d16ee17d85ba8cf319e433d88188aeb0b54142425198462b6c60e8bfb0d6a15d412846b5931220ea358c52708a6096c813468b86f222ea340d4db1e2d0f364b98fda87670efc1d983cd199119fe0ae91e88b0316340e5426384c653fa263c715230902ce0598b50850b0a143df43ab8f760ef2185c7890f060eac31242df85c20b7c094929c860f1f4c2c0878e860b2bc45ea8c7d18d2317c63d87cd0ae50c0626e84c707b50bfe47e852685170a2c17e82ff060e406217fc30105fe4082145c28b061642ec186901685fb0c0c17e830520b114ce2998f7c8cbb318c1bb8a5e8c970f9419e84488c7312ac254868d082d03de3ca896f01ed186648785bf13551026910842b08110f8e1f189f7138103ce07984ac85bb0f8c16e4451805203cc22846098bf637d22fec7d32545178e48085508ba31744215842d1f15177e189844e8ac716642b144a78e261b3221bc1bd070103de25484a701ee17f21e7c437079d17467b88439238d03ce07988f2886f10dc21484351ed9172629d83868b8b01949a245a192aa0e122c7d1f5049a1a02235d1a908d63fe21a7c69d069d15e6288857c89a31d3426845518a76104a271d1db2362138c8e34549874620941d04541a3ca46fc27391d68a673ca47b384e31ee114b66c086c107460e8435e819089d30c4c6d344dd8c5e257223fd33f23ea0ef2068c6c101a2135a229d40f257641dc273906487373ddc8e991a3084e471a142c639073624e438b427f93aa13a4a7b8ffc84c711fca5d8b0e83e34cfc0f8415d80264dd201ec52d050a1e4401e87d9002a197c331897f04fe210c449403d8fb214b41b082850f221484762803d040a05742f385e927361cdc4c786ff059a114c731818d063105763ec852d06c2)) (q (ReplayFast.packedGroup 6 0x12343c982f1208240dc27c8c2285e30c7c246831d05e2139418f831d28361aa431e848d0f26118c018876d00060b9c21586990b5223349068849074e40bc31182ea874f18ec71082a118610bc631e831f091a1e4c18e941b00621db40018c22859f10ac81b41118bb60e9c36840b98c76184c71d4031863a00c402190530106017c20d905480630c74829831d1e0a10cc82b4003863a1654234831f063a506c18882e705320ebc00190251f2a40dc4df92550d520a7483285b50b6e38ec1c4844f009a3c1c6fc882d109a0b3c702811109ae417a001c31f063a506c18880030d5200c2001c31d0622000c018d043009a10cc7804003893e10cc18f831d28360b9c24f80310fc611a41d7876d0bb60c441a884a724aa40a484185b50b6e38ec1c4844f000617e483580b90da2238c4758849110238149f89077194641ba05cc4530b720bc2001ce3b0712027ca0d85db0006114c65180b90c4241ba253c31d05323e7224fc42b07ff0c740268f0c8007083c1f985db0da2238c4758819191e2204322800311ed02e61f980b907fd11a618e8469093e0a3c829804d08663c1224fc31d093e013477f449f863a40bc2198469a0ae0a3c81a44479eaa0a3c7994401a5162cb21f3d2472a410f8e02380d6873f004401093c3013e1f6a08fc11f0ef50e663cb8468869704543548dc0861b0c3408a86a90f4106fe0df851513150cf60c485a28677177432b407183fe01c2089c56f0225051e0f58146864f06243d4430b8f72111a040c3f70101028e00480a28537062419d421384260a6a16dc2130d8d0a9e109858e85031994451427b84062272132c2db063508562ea84a682c31f44200411d83d61d42056c265015902ce3eb8207294102c605880350166278208bc2bf0147028c08b930127a24d642b487af0752037208bc0a32a65004e00992a681470a04051811d022e0a9c15583e7070a0e7c19e85a0823b0a04153811d192e028c29e411d823a028c08b828105560f9c3e9893325460c2c163411da602045a051c117093e18c410a811d014619a435c40a3823a045c14082a701da0f9c24f8719275e028c0b08467075505861f287cf2a2a058408692a1260e260c8ae8399064e0f8a0b0c6b51cc5028e24f8117023a0f943e7951505020f9c6f882070145047608b828105560f9c4e087830bf9045e9e8867113320a0415580ed0c7e127c1038117075252bc0268587260e0cb4067834a822f19c427a899905020a9c07683e70c7e127c9518c910c8e1eb413d865929ae032408e8389042a14f4284816112d6150c1cc8191070a23f411781168cb33244103804d0a7a161c550828b065a0b343b380cf22ad191ea81945e8833144420c4281a62618c4a148281278643e231fd28b040618c433880cb0b1a4d2a31ac4610dbe283416c40178f9e005c35c462b9f6a429c14690fe82ff05fc85b41b383fe0f047e781b28baf304c3268d328b8f3c342158f068b2b414c21590568aab155486842e98fa60ba22c9c7d90d4626842d24565821202122adc5650cb1153e8a491c7029e41922a5d227068a325a031ccd7077a018c2ad450ba80a335c1a44403857e05f434382b2877706243bd43b3835213ec0a2c03b02824a142014005876600143ae814507760f1c62a44d9a36647242759066898f26444dd44c1898e455225bc5e10da112c61a08384895b1a6470144a989b2419a24fc5e7187a4c046ef44738c4648ec6cb446d901a21447164305a1ee0a2c2938304889b3edc13082f6873b1db41ee40a39386028a125c7b30f5a0e7412544478f5a0cf416e444180f207fc3e6861529f601c2218c78b10863b146e8862b26fe179c218872c8877002404283ce81bb037421044318c5a26a2217c021002209ec078422f85ce08bc19dc33b0cfd0f9637f876086a714441a940138022004c97843e187c23e2c7b8842f1f050f861f08431086647821f0d1c7087646f21eed22b071620e443483d685f3545c01e42bd80ea278a151c51706310a2623685c720c611cc82e427da07611bc81b42418db614f20f3c51503e90766141827d0b7a18d41f386d6830b328475f86e082ff0a2488f4113830649b206ed307079d036e0048084806b00d450a40978d5204544d9407186e60fc2037cdd1242900d601a8add02ae037456a817f13b20af403781e72592200c40388a910e2143c9bb8441080a2b6425d87c7095a2b5c57281e5265d01be15e8185159a00d456e817f13b2036c0ff83e102ae165449a89310f321e8c37986f7088221c443a886d100e077c42088ff0546025c0ec81ff02ae3954976811300de01cc03887dd04810af61b98aba85531f5ca8c83e524ee4a8c3d3855319ae1dcc1ee429f8e6e1a8c37c86fb08b506160c289d915aa07fc01a8add02ae2aec1b9852f2592200c40388a910e212d41f88ad90f3253f499f41e7806a2b740ecc52b15b5061656a817f83fe00d456e800915c22aec1b9882110e2201c0acc1570a5e538201ac15915c600d416489d8806b00d4570815915c614ec37e87d701ba03ec99b859f05f207940f38ad50ad613043df84b70e82153c56c8adf095610fc2a288b910ee20841a882a8806b056457180dd0a761bf43eb93370b3e0be40f3950f0f7e076494787350a960f3c18f803482b305fc572815915b505fe0bf8ae1097a12e44ec930115ad) (ReplayFast.packedGroup 6 0x1fbc3f987f71092232446a854f129e1b3493985a9071e1bc43e487230c3a230a05dc003005e176c011802b06220b9c8a480970eda4612011c02b08c60134001831101d648844418801116e02ec188800301d600ac23192211106200445b8013009a008c2198f4280470bec00180eb08c6488443e88cf10fe232427f8013063e1164173876d0da216bc34c802281d70c7c02685d08057013418f85d1074e0d44173831d063e0c440018013009a03ac1ac80af0e2a118c01580bb885a3d02015d22110fe2324441880110f6212427f81150d52253c0a7802b270a143425b91971eba1f0c0fb816f0ed64d740d080ba874f10ac0754359885610b4770402b89fe00aa179c115122903ae026831f0ba20134188870b00060bcc17d81a900260c7c188831d06b20e9c8e091c50952443424688d9234217cc1d780ea874f0bcc17d8359000606a4009831f0e2a118c3b683a7237e3fe4885848d235202f41d79134874f0bcc17d80030352083c354835908720206009831f0e2a118c0268f6b1ede3db47768f27091a1a643b688d91eca3d8c04086210be60e9a1acc6a9041e000c0d48013063e1c54231804d06b23dac7b78f6d1dda123434c876d0bea3d941fb8621074f2064466865286b3004c1ac839d887247121acc0030352004c18f871508c60c4418e876d087246fc7fc848d23520fdc31080bd226a027c92a817d0b6616d42db879505060e24227854f0b7629c442485f92372238c8cf8c39083246c217dc04d29990bce0268003034a5332167c4fd059e0b9c3b58097228a3f6479f8299091201dc56542f1841e11c404b86a9000e00bc3688f6f1eca3db446482f50c423ccc2d885f5075e3c9a175d1f502fa100c23f9484859f00cc017803b1dd90a360ab88bc84fb176c2f09186844b4684895839d1fdd087e0fd8b00842b0cc4257814909f64772069c2f5061a46aa015c5e1022a1aa4356401381a6000c188831f254e4b3c6d280130056024c10a94cd2966087c047828d006a1e6c2e8870b0716053c4f3884f0976215a10fceed08563be210ac31d0006034c9678da51dc253340d2842b1dd907c620a8e6283ab079498640d381a60024967801300da52cca66823b051a10e40c3c42d1ff1034e15f92cf00da024a055c09d12d6138a049d4d702f9000e18e8003006343bc21c85c680070c740018043254e42242159066804f271c92a4003863e0c74a0d80ab01a6121c018876d0006009c2d488d3110210246f0827c804f0c7c18e941b015600c43b680d3006e121c2ed8699085a12f498f8f0d0d320b9c18f831d283600c43b680930156034c08d81d5004e18f46f08453059e07c42ad411b8bb61b44815890481a702ac013831d08563e72055c31d0156009c7ca40ab830e149404981d5004e0c7c18e941b00621db4001863d06220b9c81b90650902034c05582150ad6046c82d8de108723c1a08dc5db0d3216a446888c90d9a1c3c38886d1119a083c6ee8dd907ea17cc91c861d0c3e231445385030236323a10ac49903961e4c1128b26830f0c74832831d063e18f4018941b0eda009c10f9061062240dc04981d500060b9c10a88e311ce483444c88cf245640bc31d80ab0d3216a42318eb701fe417c26d8186859f1a6481a421f83961e4c1988225166d048e07f844f2531024e013831f063a506c018876d0006176c18885af0d523e44240865b11a622040498905206d024e18f831d28360c4435490370b5e000c18f831d2836176c018876d0622009c3548f910902196c46988810d4e40f435281d5012613cc820903f247a048c288801b2072548420f8f0083ab0c740ea821f085641ba10fc1d5063a087c13ec42d0b8d087e18f831d283600c43b680030706234c440863d004e1de46f0840883ab0c7418f941b00621db401380030bb63e5482e821f0cea1274469905b0fea35a46f08f0681a740dc1ac902e804f034c023831f063a506c018876d0006176c18882e705d60754179827d041e1aa4013809f13e2495406b80090b6a067471d838925be0f5c5af89811862219c320860a804f1aa43b685db05ce11e482e902f11960e2c1448027119a238c17d8e0283ab0bac0ea80d3063e0c74a0d80310eda000c2ed831105ce0ffc17883a706b20b3a1d3d02d20620e9c81743ff808e0c4492a809d182216d49568e3a85d707542c582ea874f0fcc354820f0eda176c310838324722344464860d0d990b3e18e8311059e410a1acc76d0bb6188c1ac88cd05134834424828885e3410c8379035017b0e2c05e42eb88c6034c18f831d283600c43b6800306220bac1789065085a0ffa178c003063e0c74a0d80310eda0c4417382f10d520b3a178c5db0cb62344464898112fa48e4366860f16bd0bae31e861b0c42188c83790310d32027c7108e3b1862002496991eb2a790a2635482ea83ab0754069863d0925075618f80d3063a00c4001863d0f26506c3b682891821034e17881d50142011c18e925501a6035c2da91ef0d1d07560ea89bd19450e8e02392b483ab0c4417880b9014207cc1d181d5008e0c7c18e941b00621db400183a70716495406b8bf50b6a162492b43a7a83640bc819847909ce30220eac31d063e0c441788003206e0284a0d83a703aa13e42799041207e222c20d9038874f40dc23c8c0885e30c7c18e941b00621db4001863d0622)))) (q (q (q (ReplayFast.packedGroup 6 0x3adc8d0861b0be60fd42d84051800600ec017807f022a083c00991ab07ee1f940288053221a0d4c8d04033863a0c7c00984d901d6000c4e2807f05ce00ec17991bb000e02241f181b90066109c8d04033800e004c188802d0a2246ac18b8099074a00ca015c00301d601fc0118081029e2124009831f0e2a0bec01d800705ce00aa040c2fb00fe004c1c4838b0067009c89b402b808e1aa401781150ff6238c0a086d1033a06a41e88095238244dc95a80d28047004c01182e7000601fc01d82fb01d60c7c38a839d0056069408a84ff028a10cc17b402ba02a10cc7fd402380260c7c38a807f01d60bec003804d00060c74173802b0a3e1db40d2829900660f74011847109ee085426d91a5010244c2015c2fb01d61db4009831f0e2a00ec03f800700060c74173802b030e069414c803307ba008c23892bb09ca44d404091a880570bec0758013063e1c5403f803b000e000c173802b012210cc7e585cb0c460a2446684ac81231db40d28299017e00cc1ee847109fa44bc8998091225a008e23a8022812300b42138224805b1444016402b80260c7c38a809105ce000c07582fb05321db403f81a500560e2423886a9007600bc08a820f000e0c4409183af273a0a7405780510bea0974736894b105608d440d8089227d02be2e68023220d024617d80eb00260c7c38a807f0d52000c01d820f000e0c741738351012213f427f827f1fee02047f883f70c4202bc40685bb0fd60e2401d83af273a4c5c7e040af8be617d47f783531f8102463b686a9005e0454107809706961b44219881702ce238c4738daf1b562124467894f029e0e3c1dc80911fe602047f883f70c42380c40c86970cf217c42fa8afa81232264354820f07f2076c177853f01fe3fc43108e0310321a5c33c85f50361022e216803b800601fc08a8007009a004c188831f05ce0d4407e80911ec236246c2827d1eaa13fc057826b00763bac05c80951eb206742378144807713fc01d83f30d520454243811b120a14340a287650ebe21ec43f81f7033e2124464894f029e4e140aa930f0de22184432885f10aa077c46383370116187411c40af809a02447aa80fd063e3d84001803b05ce01fc35487e309fe0fcc009827d1b0a362408a820f06a23cc431180af244214340a2887b10fe21f40fb920d1092206446488cf129e053c368938502aa0e4c1c88765017606bc137922f04ee038433c82c481771bd4409880f10aa23042fb8336815f03f4048804d08b9024607e800300fe013418f809101763dc423c804d063e0c74001800700fe03f404880bb05ce3dc400981151e760c44057838b051e17740a28f090a5a2faa057c0bb05ce069477e819d1e760e2c08a80df1ee20a3c02380ae81770b9c354876d017613fc76d84b681771db435481151e66111c17a838b061a13f4628802b1eca3dac776819d0745024607e8007000601fc08a804d00260c4418f831d05ce02443c980df0bb61db4073847101763dac0e582ce81cf067404a81a681bf3dc47c384830bba0eca048c0fd000e000c03f8115009a0c7c18e82e701be3dc42ee80e71dfa069424381451e1202047bd84870532024422a87ef0fee222446a896909660cea073c04d063e366c003925513e202542d985b50572262c1f093cd0735037e07e800700fe01340098003063e0c7417386a90bb61db407388e30da213dc27f8f091ed20874040813d01be009c92a89f119be16d415c81be827b3d9477682110045039e07e800700fe0134009800305ce212444c814f0712009c09e8eed017e039c7b3413d8eda1aa427f84b7023611c447383b9119e0e0c77880ff010214fc0ee8ef281fb004c0268f6f08563e22073c0810422008c7b240df812a3ccc223830d07463d9205ec38b005502ee3b685db00fe001c026801300060c441738f6b09fa0bd479980b905e102be04e92b507423dec2378bea812b011c1aa40338066069404b40818a9a03fa03fc311009a1c2a027c04d079d00b62698021111500ae472814e80470a64310809124e64c7422a4007809a0c7c01180071ee210e40118007063e471a003c04f00fe00b42ea802300560134009800306220b9c7aa8f3f0eda1a640038095119a21240a78389071652cc97f804d004600b42ea807f1eaa1db434c82e70622000c009802b000e0254466856b1e7e1aa410780af091a02047b285f507ee385204ac4630b52194c14c86211dda12347b240079e7e1aa408a876d08c612642498f6b014213f4488809705ea238c47380072966233c2d68c8e80ff008c009804d1ede013e21c802d8046004c8e28023009a3db42ed807f004600ac231800306220c7c18e82e706a200bc05d84fd09ee46fc8c28e9722921db410781150d5200b47fc848d23520fdc31080bd226a05bc36688e311d6239c42488190ffe233c2a7894f0dea04f43298389071e0e340b3816b0d2a1a6c9579231053a03f406f804f012a039a0b7c0bb00460d44173831d063e0c440018463005601fc27b9185005a3fe42ed91490eda13f48df848d235202f489a862107ee1aa408a820f09d646c4009819102de1bc4376846c832312348d4862108c6194c46688490a9e0e2495782a10b1a162c5a1416f808e3a5c03f831106a21a5434d8a6d11e2230411587410b6a16dc71d8191074900b68a486a90eda3a5c2ed8299005a) (ReplayFast.packedGroup 6 0x24164873b0a86074e66a83ad1eb90466004869124ee4cfc2028119154e07fc03c81791a8a0b2439d8d4f28161f2c9fb83f1196221c438481631062099c11883bd0a864a620bcc1ff02ae05642978803100e22a443894ef0a1d046699f8405040e1a4493b843f0f9a05e403180a3073e4a6431d811903fe20844388807115a082c3eb81d3043250fc8be845e84330564598420b80121cec558853d189a477c326846483a707fc10387d7090a1694292856b03a601e40ac817b18f2054c1cb828c823310141038aa3041628741e292d910e221d445688f510d6046455487d7090a1694292856b25ea29ac37f9519039a1d044748aa4841718549458aab078e19348cb4179a67e1a4493b80ed00120b24206873b02f207fc0fd8a1d2516066455589ad07be01b44388831041505e600482c90e764cfc20687cd0d2249dc07683f110e220c40bc820b00da53640cc8a1d078a5332105caa904d2144c10c821b0462296c10583bc82f31f3400483f110e220c4164873b267e1014348927702f201e422082690462086410d83bd13de082e0519299153e0e147888109032d05e629c87cd07e221cc46e887111ea221440392d714da1e8c37586ed295a1924327864300f205e403c8441087a082c1f9924e8453002408b8bc7183e2d5452587cd00e20dcc0ff8871100e22144188229096601e430a8159182609a460d82c9267e50dc202843d02f212e49ee42298012307c3e68a4b00e221c440381ff06e6056460d82c9286e4b5c610411784ae33ec6238bfb001233e412d8cfd0c9a045c6778009096633e208bc00919f22a04164933f19ae018c0518b950c2a01e47c4811700be5484114425b801233e498084b919c5095e3868009188e33e4308831b022f2a045ca8079001233e425984b919de338c99f879526022fec67e864d04ae04240268de1032e3f8408b817e84af535c2478f8884a71414408423983020e5211ac5170a7908be39e9110845726ec2638554845308a41298261223108a6873825b2135089e2269010831306241f340238312008a112c18905d108760c4859284230624151420f8312178a0fac189086107be0c4822e83cf062420b41df83123c3a05ac189016907760c4871683b706242ba41cb83120c020e2c189050906fe0c48436837b06242b141b1831215e20d7c189037906a60c4857c82c306240b041a38312262a0d0c189143d067e0c487628333062413d4191831218da0c3c1890cd906160c4863282df06242ec416b831216720b3c1890e01053e0c484c881d30624074414583121fb20a0c189130504fe0c48318827b06244ba41398312286a099c18905b5048e0c48a02823f06244e0411b831225e2030c18900c104560c489a0822306244b540fd83122402075c1890665039e0c481c481c3062449240df83121cb206bc1890891034e0c481a2817f062431240bd8312521a05dc1892a1902e60c494aa815f062435d40ab831247fa04ec1890f7d026e0c481f48133062450040979ca20a9a04ac2970392476421c8532812306240f3408b831206d40a181bb120100ce27d8032811327b425a8c7281032a74040400d83fe0032040c03500ab01542a0407f83ee501a03ec2c10d8600da03bc1fb14f9014e0ce8053151a04e452c4053826604d4634405183121a4a01dc1890a2201f201bc32b00060ca2019c4f9283500be00192e6805b0e643ba402b8006089a013c4cb1ca9008e2f3896d0dd21cb2009c9bb085626ec08484ef08f6151c95093c3231e041408680fb0056028c0cb80270932125c0098041023d004e85b89bb0a8e004c9ee917b004604fc2b385aa805742dc4dd847b006e447c0bf8e2b0fee4574559888318ca179400984ff0ace45ec28893bc804f042407d8197216e26ec277847b22ba2acc6328013004616ac1148ebb0ace00b40c24023802642dc184825680271704811400b8faa4b4a003c07700f2273a001c07f01d61aa417d8003007600bc00382e70046004c2ed876d00a200ac219800b004e025c368819d11c6025442488992266053c1dc86990222186c465925701423adc29f81dd225d002e3b685db0d520a3c1c58623029e0a2442588cd11c620dc32a86cd04f2181c00585ba804f009c00180eb09d60b9c01d807f05f6004c0158433225e14b40178051226600cc09a819d043a008c0238007013a03542df925504ba16cc876806512d500ce013800301d613ac02782e7007601fc17d8013005610cc10e802f00a2008c0238007006644bc8998053013a035406b809b24aa16dc4b5810b0a29014e013800301d613ac01d802b086644bc10e8023008e001c02981ef0155014e011804f007600ac219821d008e06fc2db822a80671db414780bc804f000c07584eb009e00ec009802b08660874011800706220c7404a89f1004e49540048203031a4b7c66f889b0b6606647cd80ed04ba262c0df8065221100ae04582e7000601fc01d802f05f603ac00980510eda176c015803314e246e2028c76d0bb613f40d4809680670bec07580130046011c03f8007000608748df802b029e21244718c392362495405585b703c607bc28a402b80460bec03f83890716009c89a4013807610b4009831f0e2a008c03f80eb0d5200ec107800700060c7417391c505e646ec040814f109e213401589c509b200cc02880a1005a)) (q (ReplayFast.packedGroup 6 0x58c3868ac300f211041188c970a8601341318f5c80df286400086f10a720d940378b230c2229b447d887710422c3a037c00100de1f2c587406f800200244ed88530c2e2b0a027c0250f4d000659280710012276c00084b51639000600087d7127e4a440f28443242a18bc027896c800300244ed84b5163a1a1400087d7242a01bc39387e101ae19ca037c7d7143200244ed80750a7612d458e8685163e000449f806f01ba021448e40dd801e006c1c080f3034237d4784406f8012276c25a806f1639000600489db0fae24fc000853b163e12d458e8685242a197c331811b110e02fc070951309a21dfc20780948003286458f8535127e0004342868301b90006a65865f0cc60002038cb2516462b0c15f8b0f0f9a28640388871100e0dcc0ff815905922c82097c64d08ad00b63e2812f11ea00b438e89090f4652c2097c7c511b6241c0a5412d94320de4561405b94a608ac130841b045d016602c805b037d045600c830e81ef12843c740e9802a1142071c1a3256903462929358819b0c541c383150d6e1b6439487cf042e034419c817d019a03b4a8c82b30e9e522c0ec40d185c20b7c01081da819b0a7403d877c818b0dfc1228362815f07741c2403382920cc410a803320f502264c781668047005404480af018a1b4c32f877f004503160578009002a03144b6866107aa0352062c009010a02242f387d50e4e035c33980c5015e116c105803c818b022439386b301c102be04480af0faa1ca406b87310bce005436986e901d102be3ea80890e621ca406b85e70ce612442cf4089802a034424886610cca221c0708089015e27dca81800903aa100a057c0890012005406886610cca221c070869f0faa0a7c534848f015e18140be8795018a038c2a840c58c0a4b3c06680c5069e0dfc0458039025e18a403140898d3e1f54068829f091e02bc07b80090cc20054332888701c21244967812d08b61af499580e3022a0a6c0f781c9011104b60be8879002a1984332888701c249ec123837f022b005401b8357018a050a068c00901aa03449458dd081a30344004811502fa0ab406a806503462f6208ac0091c3602bc34f811502fa00dc022932701e1045609680d1127a0024057869f0faa05f408a892f06fe08dc48e41158f66002470d80d50b66374408a873f2a0603c41598045038d04b6068800901aa1a7c08f83d481a30024497869f0faa04b2057c69f0faa0024068892f015e04b64c78167127a00f2057c00901a2386c497869f0faa02bc49e812d0c320b74171830b0cf61cfc0be83ab1ba207c2096c69f0faa02bc004837d02fa0b94096873f0df6126a096c37d1ba204b437e891c825b07141758e6281a31a7c3ea80af259e18f400480150922123c3338661053e199422d888701c202143a0825706fa05f40e280f501a20334062802905ae04b40c940d186260df41a880af02ba247c06883fb04a1095e004869f0faa0a7c33080150cca29a444380e1015e116c333932b01c6057430c921f0c0a02d40be83bd0aa105a63c580df02d107b629d87d70e71074e00493c5091e3aa406a417b81de06644d640c7818e4f0c9508109002a080c1a881d302f6369412b81ed0c5e47bc1dd931884af002431a867082f7095c0e9817b018e0424101835104b254846f0818900b6254c38f909884b30d440bd8257192e074c06381090406089c11586df08c218d420d842908561c7c117909503d2016c9e681170bf60aa212bc1d302f6031c084835100ba50bca9082270dbe118431a8229096609641b9825719c10966545825785920aa2114c00907a5074e0bd835103a608a464b853d288d08a606381091bd2160210dc1c9001905ee47e817b03a71f5ca1f417b82f612e416c40c7818e080c08740c7802a00241a880cb018e03040e9821b0d3a0bb438f87b906c608cc36f83750146193c12c421b83a6032c10d92cf04b205ec024864f05b1086e0e98834843313345eb8c6d0ca232220e9c0c10206074c099820b8c06398a0e9c0691cc505ee0048a8500120dcc1ad8a6e82a71ed40f984aa8233045c20880b9031a49fa08bc0fd0825003608b800d146a07fc0048bb116ca08a40a9887510d605ec5da81d3158e12e45cf943f0fae1cec08c41d389662e9c3ca843f25c22ebc64584b9173d05ee0048bb10f9a4c049458b9f158e15cc2338bae82a71b9c9118bb525162b1a08cca3503fe00245d887cd17660c6c29c94b910e221cc25c88f511ba2e7c39193010f460c84a56400d8452045c03d817d040e0024006835106ce0ad485c837314b61bfc3eb8aa70232054c43a886b02f61a4493b82c92a3210fc99f85a50aa6335c031856b123638e405a834882a71b9c9118aab2516287208cc00906e62a9c85c87d703f62874a1f84b91519003608c800d02a607fc0bd415382f6054c25989af0c2a52e4259817b10e223d43e693010bae0b244708d310f4614e4391417b89662a620a9d4b910e2201c25981591a5900360048aa703fe095c4388807001a05646a2400d80122a9c08c820b04322a9c0ff825710e220c44038079001a05ec658815328a21c2439d82670462325c2a1804d03a5082e0048aa703fe095c43880790436082a12bc3e90dce0f146a8928b1669086e0048aa704331494242940a8417201ca8b8009154e07fc006817b1962054c05b804d0e12) (ReplayFast.packedGroup 6 0x1b14a20872106be1e7437586ed17c6041c0b185d30136027c6dc8bc901da01fe0ac89ea80fb00d403f8c31180201f45f1835d183e14d4a2e407d81a630bc03f8c31006a30048a9886f11ae21b442e8875102a157c60f807d0c4e06fa069c07f186200d46009471183d022e29d933680ff01fc16482be80ff307c6178035026a14dc0458be306ca01fc4038871043e3002045c7d3185e03740698bd7006a07dc0738c010296138407483ef0ade21c46158807011503a658483ec81cf1d3ca0a941329da02740ca82b0811730bc29b8035026a1f4c06e80d317ae1d3404e8025011627aa03fc36500fd037601a87090dfa2f8c617815506ca300410f8871100e0fac60f40d381a6036c60040d385ce06fa03ec035186215ec60087c70abe07ec5f88745100a0edc90b8777026201f45eb40c186ee0d74617839717c5022e3458b5a80d7044c3ce80d280c30f640e08bd901ba0afc00a81b50376030408483870286022c1c2806100d5037639981c103761692038c07105a5036e1e083bf0069034e29580dc81531a14074405595060152037c7b300dd00860c280a88023004401040d1801e045205dc045028d027e106847280cf019c1094091818204ca043c2d10a1501de1b481b280df1eb4108405d86d623f416883468093036c0be829d00de0afc084810d020a4f0c043805d1bd250bc02485fd0ce213d410d88a10f4e51fc09d809080930afc043805d285e37a4950817d053a01346d2806f0092166433893d10afe4acc00680d3065a266c03b4087857e041408680a302fa0a74026806f06c61ebc45785a50092016433884f50a7a15fc64b800d18fe0bfa03bc52708a623bc17e876680b30164952406f80de179c8c780850aca0024a27807709ea19c49e884f080ef1e2c27a818702d101be3c2878b25460212029c0bb1415001e0038bb91732256c25e84b9096627945d18bad040e4c0464580ef14762ef40298bb7059607fc065858d27864a840739421031a18f41fe8d7f0ada2eca003c00715924a2c5de932b17462e6400489e504022d7432883c70ae23aa45db4007833a001c5d1800909762792016c2ab05061d2c04e400797662b2451d81350fb2001c0c08183171e2edc2bf859f0a4a2e640378bbd024251744f7835111fa501426a400797662b2451d802d176e2e640038bbd00df199c15d402d805a094c5de402d959228ec0168b9880a72ef45cc8ac9177228ec2598bad09722e8c6458bb7005b060c5d98007a2a60f24992826c80032a340298a97000e2a4c5238a310c2a000454a86c5152a014c54b80071526193453e86df078e00b2000c007152628c430a8053152e291c3268a8d00de00041e8857b14fa01dca53879f025d01be53e820500a62a5c52383c7000e2a4c3268a8d0f8a1f5c2d285a722fa15ac29d8a91151e130c6bf81cf1215014e029856b0bfa021a029c0071526027c945800100a6060c2338a9080a7291c53e800715264a2c000922310ea20541e280770fa62a3438d81ad14b204c40688025148e29f40038a9325160004911886d10ba21c447a83c50fa6014c07882c9152a09545338709013a1d043a7803700de29da078c025151e291c53e800715264a2c000922310ea21ac43888ad0fa62a349ac84670a7a2a44079811314ce1d04a8c4087800e027c5494053a516000453e8007152601dc02986db152a1b0c07b8086813f12f44e74087a5ae28c2029ca59148e4a2c04380010796014a003c09f000e0a8204fc009010a398c4b7803d0012273c25a8a8b0d5e492c523802f07f5001e00480851cc60f3c4e78007146212d4545879514fa074c5238201013e2a5436f861716023be4438883104d20a4ca66409f8f2a1a1429d8cd700c600f41d592990eb2047a010c021013e03c2029c0530b2900660088019029a09c2052ce3f033e02944e1809a82971f2c3e48c00808743fc315828705263f4a00ec0431bc5006e007801d003651ec3ed411b8efe052a024c58b03b21e0c3c481d70f16046c0b780252516028c47e95150df601240be80ed00c60acc72e824f28f610720ecc1d9017e313400481c7097d076600481d725161e2c4579445004a17a40438371051627bc25c865c83af4a2c3c583070b161e243c1915d0a4207540758e131bea4c1c2cd8517044a035c34284a50cde50c42f4830483ab458c559843522c907260a9813e838f19c437f814f07c9071629d892a83870a4c01a4007800e0af451841bf95ea021c2ca41a383863f820d0c45f03e615642b089188237046c1b54193867225620b3c707070d036606c849b070905764c292d482b327a425a8c1482930524824414b8f0a02720a4c42b209d048617386e30242021ca0d412d808a02ac392411b87ca0b32079ca91003e2a3a06ec157282d01ce3c08787013901c6007801908460bb2037c2c104710006000807101ba00244ed8a1903fa01bc5908531158601cc976880710e22c0458740dd80de2c8400080dd164601c4000806f16421bbc3868ac309be29b447d8877161e01c44108a1881bb14a458f4071825a0002037c001161e1f2c0378aff0e12058c3868a190a7207fc1bb83f110e221b4403883110ba01c400487d913b601d496484b503ae2c74342809d0e822b0c30b8267046208dc2a182c1160a098c1ca407180022c8c3088b0f14320ddc0378aff0e12))) (q (q (ReplayFast.packedGroup 6 0x301c00f4039809a536201bc0cf031a0012005c2450d0e0adc13a800b0112179c1a2402f840a00bc07e80370f6205f4632811700de018c09c80f9064e16cca6c82bf2656087201bc02f02fa0a7403d820518ca14ec28c809b10c60e1c01c402f82fa0a7403d818b031a010c29d802f0b920e141898143048608da017c18b031a010c29d8037005d010e0be806325320b5414185bd179d00be1028c650a3200e4017809a807305f407680f905f20afa017c205036e02ec017403782fa0a7403d820518ca218c29e8519013606bc0da802f99664c3415f4025890e0c8a001c003070d008e25c867c8033006401282be803310ec00c80230fb21a7c0be8075055a18b40178205251645f46e88ec50b8a1d6a017c019087601241d7802f0046009406a80430046009406a843b0fb2006434f804900ea18b40be82ad075e00d411d8037034e13a42a494cd003a01543318096806f01242cd87831ba201944d185530395006621d8019006e008c9458ec50fb245f401c83850a7a16843848a9f0c961d6c0704039803200dc00a802325162f640fa87d922fa3744102872b06fa250406b80a50071006601b802325161f648be8dd1040a17241c380190073015c208801c806f012401c930d03ca008c01280d5005e00744c694cd0d3e05f4201804b02ba245c01b81c28097008c00a816101b20c1c49680ff02ea098a01cc7d9002a00e43c1801d01d61a7c06c817c8073008c01280d5005e01244c694cd0102033c0ae8917052600d40d280310bbe1642011c7d90cce19949958023091615fc01c804d00ae0f3c00e94cd019e02b4422815d0d3e01e402581b11e120e0418985510b4100e6011848b11b20072011d30d03ca078c33286610cce1f6401280150d3e008c201864700721c0c0e680768073008c34f817d261a079401284030c8e10bc3ec804d2a3e00bc99586650cc2199c1c2837f140e016c3988759035200e41c080950d8101de38180b514e9012e398814480470ebc026932b0cce008c274854901025332011d51f261a078402680231cc647d44508192804700bc0268023091e012c03b951700d202a203bc04d1cc5008ea8f87d90d3e01d40be804d2656236424a8023070a199c14087530102223203ac09d023e02bc1254037806e245c0d58f2480d7360426e83a0806f0ebc78d4025809a028c004817d053a03b4012836300d601d403b8065040e026ca578671126602fc3c1878b02ce1b94258811f006e00341c086fd0b9d01de03a8009014600941b1817d018a18040b793d080eb0024051802506c632441c2833f02fa03b4026802f00d6081c04d834100ea261c1ab8cb280eb002408d8c4080d705f4076804d0596080c0be80ed0012028c0128363275e019404d818b031e0f6c338819d24ee1002012c7af0f7205f4076804d014600240358671029e00941b685c900c6398a035c207295e4a8a019c033001900de0f581e1015604a401b405b8a763ac202bc79502f9010e1da84390085006699580570142006202bc45f03224a4200ec001010a398a000c0771cc601348ae8075021a0414084842125424f0c02b80c700d60d843eb85870002125c35f808d0eae39740a0801d00b5000602b806b0fae4a8c731804d22ba0d849e192a100ee01d40868105021201f4804800106e608a42598ce080d7398c026806a80af01d40048057173901f60b580e50dfe050200ec1e906c2007408484970d7e023409582651d06037c35840579cc601348ae8075021a002403e801d00ae06240f4871f0a0d01f6731810900ee01d42ab8009047e157203bce630092108203ad33f02f901ae73184210092398c084915d084214f403586df092e126411688fc80d7108429e8e630212457400482c305ee40240358611045a19f2035ce630212015c113800680af1084731801d15da0b1a027c0811582033a013c2bf003f01f46138a4d003e067460f8c01004e2f5c2958b5b06e605e4a2e8405080e30c40278c14804f036c02b401f9802111452681ff006a01ac606807d184e055c03a8c310f8e007c1f8887110ea21bc452886b11ae307c2c28577004e04c409b8c2b0e86130ca8385010a8901d69458034803f1b0c52681ff00ea30bc01a807d184e055c3e383f110e221d4456886b00ee307c2c2856b0b061b2c0138c2b17ae04c42758747003e2fc45f1837d101101de03a8c2f006a081445f407580fa309c03f8a4c80d701f46138a4d02ae14bc045803500d64c043e9858b13d6300425a8075182a01dc6458bd70b4a30ac60f81e3030604d42b78127004e07e406084e08117293403e8c27122630bc03fcd83180101ae6188a4d00fa309c01a8c010abe360c617806b1856322c35f807e80d71f1c52681f707de21d44358871115a01f4613806b183d01f65268c0103fe01f49458c31183e027c1e183b117ae2fc40458c2f06ee14dc3628c950de22f8c1688a9f0ee21e6a045c07d040a022a04fc07d251630c43e381ff07de21c4437880711ea235c04f80d301ba30bc3eb824918561f0436186cb03da2f5c1a8837d17c62d6c0aa807925fa13dc0b940dd86ee1b2429b875481a7027c03e928b18621f1c0ff83ef10de235c43888f50a4a14ec61783770edd027e03e928b18621f1c0ff83ef10da210443888f5040a25ec2b68577185630340c78c8b038a305461783770a6e) (ReplayFast.packedGroup 5 0x1e9410b883f001d004e64b871f069a14f42e14007802600a40038ef700161482009c2070016043c014802f040e22fc2469301090a0b243eb833d020600cc00080090172057c09e8413179e1ad43d984cf0b6603d400980508067081c01788bf091a015a017c207117e0b243eb8009173a03bc3558153005e160c0dc813f04e500be005801b0ed205940f3811d022100a60058f10804f145c2ff402592de03b4126810b008a04b403380bc802f002c049400f8002003c00b836119ad005e0078009001600040e386ff01a2512c38680b701de14841978c970e3e247431c8b4502b616cc2de85ef0d1a0284212802907c601144c68f11066a00c41118303103a208c414885b06f605b40be8363053a068494c823d002e1dcc10c8f2c804746fc21c8f6a804310b421584771f09003e00585210dbe002425c82328017013400e93c300160d8410388bf0fae4cdc262836f1bea182439b81bd00e6165c082800b040e4cdc45f80590092463c95093c302124c0435f83610fae008401180250dfe5464595808d001e0aa2012c0130281008e9e181091c4637842da87a7105d00861b088af0c121b5436e849709da3a0a009c3250816037c196400b8012002c00093070b7a004c98093d10212066a009c00b0002500c6cf805f040e008428c80230202066400940238042000405b80090086008c0254021800202dc00481d50cfa12e402a4013807e1c4a005c1090002017c077952100164f0c00980210a460dd2010c009009231349e88020802703bc10489452532017447e836b0a36021a005c00100be081c036800901f6075408495210016009c25c804918ca112c8bc8149034642dc8b293dd22f600ec2b38221004a004c0478209104d00860be933f00be020c0208795053a04948c78009009219c427a83a9141600ca005c00b0856128c051829080173f840bf80a3032d00163c8801d00320014a8b80630079001621d80490d0a016c21d80190d4200dc3018cd723ea236410485170a9619940108005005e013ca66400599ae180c00c86a123ea152c2f486650876002400a88d900a6016c034925d279a002c10481771e560a2c0028064806f006401e4005803218bc33985e904be033c002803700d608141a1406580b618bc33985e923ea10ec0048019000e0194795815116da130423d81d30799019600c802f014e02c40ae83cc80b7005400c86630fa2197c02d868500c600f40348e510131018e024843a80b710ec00c805b009200f202dc43b0cc6272c72880e080ab081c99b86df03a9012e00e80b7040e010c0e882c9041e367c6594043803a545c00485211bc2004c5ce401f8012)) (q (ReplayFast.packedGroup 4 0xa740069301189a00740158467001200441d58511239a2e72008c467260231343e9800902fa1ec41d5836300221e34013802c8043005c62685fd0fa6000406687310f0205f405785a0802f008c00b92a30f561eb410388bf0026008400a8001070e0e14014866b04c500a600083850016223c2a180808047081c0008017117e0e141d783390a9202040094021800200640058021004a11f401140178026005c0008019001600ac0568845131a009414a8035026a0cf4018401380165332007c58d0549001e000803904e61aac07782070fae0b2445f80b303720722000c2070016043c0058521002623f4003800b299a0f3c0008013008e003c98080cb018608d403880ce8027081c45f82c9090a001c02380010206004c2d985eb279a104445780e324ed0096005802508564fa2012c00b08d5004e92a8007840e002c087800700260094017802901860324980800b02e214f44ab803b049e1c24169402f805e040c103817d055e00cc4ab8037012200ee0348000806f002c00d8957001e093a019c00b02e2081c94587d3048217f4233878100e6006c28b851d024500be005802e804b004c0058025005f0dac2904025865a001c01280008053032c980801300160dac06789a68027001c1648cd70001001e005800700262d1464b81710a7a) (q (ReplayFast.packedGroup 2 0x400c800b004a000c4c68295003d0036004928b0406002c3eb82c922fa046473140078002002401c80612516005409b82730022001c00640118012002c206817a801b14f400583ce8013002c0498207002e040c0ef800100564c0400587d30032006c010817d0bda007400491f51ca20772004c00102fa) (ReplayFast.packedGroup 0 0x1415f80090016003c003800d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30198 : (runProg 6 (evenMask 217) (s30198,get4 s30198 0) p30198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h76 h84 h86 h88 h94 h96 h98 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30198 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R Z7006 u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R Z4883 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1723 36),(R (R Z5370 u86 86) u96 96),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2635 113),(R Z6195 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3639,Z7166,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1072 u86 86),(R (R (R Z5005 u76 76) u96 96) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1940 40),(R Z5571 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z2834 127),(R Z6526 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z380,Z3873,(R (R Z7350 u94 94) u116 116),Z380⟩,⟨Z1301,Z5125,Z1301,Z1301⟩,⟨Z2157,(R Z5744 u96 96),Z2157,Z2157⟩,⟨(R u127 Z3056 127),Z6735,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4311 u86 86),(R (R Z7689 u94 94) u98 98),(R u15 Z621 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5240 u84 84) u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u112 Z2377 112),Z5966,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3209,(R Z6875 u116 116),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z7052,(R u65 Z28 65)⟩,⟨Z887,(R Z4916 u76 76),Z887,Z887⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z5401 u86 86) u106 106),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u49 Z2706 49),Z6270,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,Z7193,(R u65 Z227 65)⟩,⟨Z1142,(R Z5035 u76 76),Z1142,Z1142⟩,⟨Z2016,(R Z5605 u96 96),Z2016,Z2016⟩,⟨(R u88 Z2900 88),(R Z6566 u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z440 65),Z3990,Z7432,(R u65 Z440 65)⟩,⟨Z1330,Z5159,Z1330,Z1330⟩,⟨(R Z2240 u111 111),Z5806,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3095,Z6764,Z3095,Z3095⟩⟩,⟨⟨Z683,(R Z4486 u106 106),(R Z7739 u98 98),Z683⟩,⟨(R Z1494 u94 94),(R Z5282 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6038,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u63 Z3239 63),Z6900,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,Z7103,(R u65 Z63 65)⟩,⟨Z941,(R (R Z4939 u76 76) u86 86),Z941,Z941⟩,⟨Z1873,Z5442,Z1873,Z1873⟩,⟨Z2756,(R Z6338 u116 116),Z2756,Z2756⟩⟩,⟨⟨Z275,Z3765,(R Z7243 u94 94),Z275⟩,⟨Z1235,(R (R Z5062 u84 84) u96 96),Z1235,Z1235⟩,⟨Z2083,(R (R Z5656 u96 96) u106 106),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6663 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z484,Z4158,(R Z7486 u116 116),Z484⟩,⟨Z1376,Z5185,Z1376,Z1376⟩,⟨Z2300,Z5837,Z2300,Z2300⟩,⟨Z3124,(R Z6815 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z715,Z4698,(R Z7764 u98 98),Z715⟩,⟨Z1512,(R Z5314 u86 86),Z1512,Z1512⟩,⟨(R u113 Z2532 113),(R Z6090 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R Z6922 u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R Z7132 u98 98),(R u65 Z126 65)⟩,⟨Z985,(R Z4977 u76 76),Z985,Z985⟩,⟨Z1923,(R Z5537 u96 96),Z1923,Z1923⟩,⟨Z2782,(R Z6454 u98 98),Z2782,Z2782⟩⟩,⟨⟨(R u15 Z317 15),Z3832,(R Z7284 u116 116),(R u15 Z317 15)⟩,⟨Z1285,(R Z5085 u86 86),Z1285,Z1285⟩,⟨Z2141,(R Z5717 u96 96),Z2141,Z2141⟩,⟨(R Z3012 u106 106),Z6713,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4258 u86 86),(R Z7646 u98 98),(R u79 Z556 79)⟩,⟨Z1402,(R Z5210 u84 84),Z1402,Z1402⟩,⟨(R Z2342 u111 111),Z5868,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3184,(R Z6838 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4768 u84 84) u86 86),(R Z7847 u116 116),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5345 u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6139,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R Z6979 u116 116),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3436,Z7014,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4889,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,(R (R Z5383 u86 86) u106 106),Z1783,Z1783⟩,⟨(R u36 Z2653 36),Z6214,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z194,Z3661,(R Z7170 u116 116),Z194⟩,⟨Z1082,(R (R Z5011 u76 76) u96 96),Z1082,Z1082⟩,⟨Z1944,Z5585,Z1944,Z1944⟩,⟨(R u127 Z2846 127),(R Z6538 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3877,(R Z7356 u98 98),(R u88 Z391 88)⟩,⟨Z1305,Z5135,Z1305,Z1305⟩,⟨Z2189,Z5790,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6742,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4338,(R (R Z7696 u94 94) u98 98),(R u79 Z645 79)⟩,⟨Z1447,(R Z5246 u84 84),Z1447,Z1447⟩,⟨Z2384,(R Z5987 u94 94),Z2384,Z2384⟩,⟨Z3217,(R Z6881 u116 116),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z7065 u116 116),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4923 u76 76) u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5407 u86 86),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u49 Z2719 49),Z6286,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3716,Z7201,(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),(R (R Z5040 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5623,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u49 Z2921 49),(R Z6590 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4018,(R Z7442 u94 94),(R u65 Z449 65)⟩,⟨(R Z1337 u94 94),(R Z5165 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2245,Z5815,Z2245,Z2245⟩,⟨Z3101,Z6775,Z3101,Z3101⟩⟩,⟨⟨Z690,(R Z4522 u96 96),(R (R Z7745 u98 98) u116 116),Z690⟩,⟨Z1499,(R Z5287 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2510 49),(R Z6058 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R Z6906 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3553,(R Z7108 u98 98),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R (R Z4944 u76 76) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1896,(R Z5463 u96 96),Z1896,Z1896⟩,⟨Z2766,Z6402,Z2766,Z2766⟩⟩,⟨⟨Z286,Z3774,(R Z7247 u94 94),Z286⟩,⟨Z1256,(R Z5071 u84 84),Z1256,Z1256⟩,⟨Z2107,(R Z5662 u96 96),Z2107,Z2107⟩,⟨Z2981,(R Z6678 u116 116),Z2981,Z2981⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4190 u84 84) u86 86),(R (R Z7594 u98 98) u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1389,(R (R Z5194 u84 84) u86 86),Z1389,Z1389⟩,⟨Z2319,(R Z5842 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6820,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4706,(R Z7768 u98 98),(R Z721 u94 94)⟩,⟨Z1516,(R Z5324 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2536 113),Z6098,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),(R Z6935 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R Z7136 u98 98),(R u65 Z130 65)⟩,⟨(R Z996 u24 24),(R Z4983 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u40 Z1927 40),(R Z5552 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2796,(R Z6482 u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z328 79),Z3847,(R Z7291 u116 116),(R u79 Z328 79)⟩,⟨Z1289,(R Z5091 u96 96),Z1289,Z1289⟩,⟨Z2145,(R Z5722 u96 96),Z2145,Z2145⟩,⟨(R Z3017 u106 106),Z6719,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z568,(R Z4267 u86 86),(R Z7651 u98 98),Z568⟩,⟨Z1406,(R Z5223 u84 84),Z1406,Z1406⟩,⟨(R Z2347 u111 111),Z5891,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3192,(R Z6843 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z747 79),(R Z4791 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1627 u24 24),(R (R Z5352 u86 86) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2574 113),Z6154,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3327,(R (R Z6989 u94 94) u116 116),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z7029,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4896,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1812 u100 100),(R Z5389 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2664 36),Z6230,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3689,(R Z7177 u94 94),(R u1 Z201 1)⟩,⟨Z1086,(R Z5024 u76 76),Z1086,Z1086⟩,⟨Z1970,(R Z5591 u106 106),Z1970,Z1970⟩,⟨(R u127 Z2852 127),(R Z6551 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3881,(R Z7367 u116 116),Z406⟩,⟨Z1316,(R Z5140 u96 96),Z1316,Z1316⟩,⟨Z2217,(R Z5796 u106 106),Z2217,Z2217⟩,⟨Z3082,Z6748,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z656 79),Z4366,(R Z7725 u94 94),(R u79 Z656 79)⟩,⟨Z1464,(R (R Z5259 u84 84) u96 96),Z1464,Z1464⟩,⟨(R Z2399 u106 106),Z5995,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R Z3227 u94 94),Z6888,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,Z7074,(R u1 Z39 1)⟩,⟨Z917,(R (R Z4928 u76 76) u84 84),Z917,Z917⟩,⟨(R u36 Z1833 36),(R Z5416 u86 86),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2733 113),(R Z6306 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z261,Z3733,(R Z7227 u94 94),Z261⟩,⟨Z1168,(R Z5045 u76 76),Z1168,Z1168⟩,⟨(R u40 Z2033 40),(R Z5635 u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2940 113),Z6615,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,(R Z4125 u86 86),(R Z7448 u98 98),Z459⟩,⟨Z1343,(R Z5172 u106 106),Z1343,Z1343⟩,⟨Z2252,(R Z5821 u106 106),Z2252,Z2252⟩,⟨Z3113,(R Z6782 u94 94),Z3113,Z3113⟩⟩,⟨⟨Z696,(R Z4534 u96 96),(R (R Z7756 u98 98) u116 116),Z696⟩,⟨Z1504,(R (R Z5295 u84 84) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2524 49),Z6066,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),Z6911,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,Z7117,(R u1 Z91 1)⟩,⟨Z969,(R (R Z4951 u76 76) u86 86),Z969,Z969⟩,⟨Z1901,(R Z5514 u106 106),Z1901,Z1901⟩,⟨Z2773,Z6426,Z2773,Z2773⟩⟩,⟨⟨Z295,Z3814,(R (R Z7254 u98 98) u116 116),Z295⟩,⟨Z1262,(R Z5075 u86 86),Z1262,Z1262⟩,⟨(R Z2130 u106 106),(R Z5680 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2990,(R Z6691 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4210 u84 84) u96 96),Z7625,(R (R Z511 u76 76) u106 106)⟩,⟨Z1394,(R (R Z5199 u84 84) u86 86),Z1394,Z1394⟩,⟨Z2328,(R Z5851 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3162 127),Z6827,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4744 u76 76) u106 106),(R Z7794 u116 116),(R u15 Z727 15)⟩,⟨Z1520,(R (R Z5329 u86 86) u96 96),Z1520,Z1520⟩,⟨Z2541,Z6118,Z2541,Z2541⟩,⟨(R u127 Z3292 127),Z6941,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z152,Z3616,Z7150,Z152⟩,⟨Z1038,(R Z4989 u76 76),Z1038,Z1038⟩,⟨Z1931,Z5558,Z1931,Z1931⟩,⟨(R Z2803 u86 86),(R (R Z6495 u94 94) u98 98),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R Z7321 u94 94),(R u79 Z340 79)⟩,⟨Z1293,(R Z5108 u106 106),Z1293,Z1293⟩,⟨Z2149,(R Z5726 u96 96),Z2149,Z2149⟩,⟨(R u63 Z3025 63),Z6723,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z585,(R Z4282 u86 86),(R Z7675 u116 116),Z585⟩,⟨Z1410,(R Z5229 u84 84),Z1410,Z1410⟩,⟨Z2356,(R Z5911 u94 94),Z2356,Z2356⟩,⟨Z3197,(R Z6847 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z752 79),Z4840,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),(R Z5360 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),Z6162,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,(R Z6993 u98 98),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R Z7042 u94 94),(R u65 Z24 65)⟩,⟨Z864,(R Z4912 u76 76),Z864,Z864⟩,⟨Z1817,(R Z5396 u86 86),Z1817,Z1817⟩,⟨Z2669,(R Z6250 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z213 1),Z3697,(R Z7185 u116 116),(R u1 Z213 1)⟩,⟨Z1096,(R (R Z5029 u76 76) u106 106),Z1096,Z1096⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5599 u96 96),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u40 Z2871 40),(R (R Z6558 u98 98) u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3886,(R Z7395 u116 116),(R u1 Z423 1)⟩,⟨Z1323,(R Z5146 u96 96),Z1323,Z1323⟩,⟨Z2224,(R Z5801 u106 106),Z2224,Z2224⟩,⟨Z3091,(R Z6754 u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z660 79),Z4466,(R (R Z7731 u94 94) u116 116),(R u79 Z660 79)⟩,⟨Z1490,(R (R Z5266 u84 84) u96 96),Z1490,Z1490⟩,⟨(R u112 Z2492 112),(R Z6019 u116 116),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u63 Z3233 63),Z6895,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,Z7098,(R u1 Z43 1)⟩,⟨Z936,(R (R Z4934 u76 76) u84 84),Z936,Z936⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5420 u96 96),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u113 Z2744 113),Z6318,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z268,Z3741,Z7236,Z268⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5054 u76 76),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z5645,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u113 Z2952 113),Z6654,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z475,Z4138,(R Z7458 u116 116),Z475⟩,⟨Z1369,Z5178,Z1369,Z1369⟩,⟨(R u36 Z2262 36),Z5826,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3120,Z6791,Z3120,Z3120⟩⟩,⟨⟨Z706,Z4610,(R (R Z7760 u98 98) u116 116),Z706⟩,⟨Z1508,(R Z5310 u84 84),Z1508,Z1508⟩,⟨(R u113 Z2528 113),Z6078,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6916,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R Z7127 u94 94),(R u65 Z115 65)⟩,⟨Z978,(R Z4970 u76 76),Z978,Z978⟩,⟨Z1918,Z5531,Z1918,Z1918⟩,⟨Z2777,(R Z6439 u116 116),Z2777,Z2777⟩⟩,⟨⟨(R Z299 u86 86),Z3827,(R Z7262 u116 116),(R Z299 u86 86)⟩,⟨Z1268,(R Z5080 u86 86),Z1268,Z1268⟩,⟨Z2135,Z5693,Z2135,Z2135⟩,⟨Z3002,(R Z6703 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z531 15),(R Z4242 u84 84),(R Z7641 u94 94),(R u15 Z531 15)⟩,⟨Z1398,(R (R Z5203 u84 84) u86 86),Z1398,Z1398⟩,⟨Z2338,Z5856,Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R Z6831 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4752 u86 86),Z7839,(R u15 Z732 15)⟩,⟨Z1553,(R Z5338 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2545 49),(R Z6129 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6961 u98 98),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3620,Z7162,(R u36 Z161 36)⟩,⟨Z1048,(R (R Z4995 u76 76) u106 106),Z1048,Z1048⟩,⟨(R u40 Z1936 40),(R Z5566 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z2808 63),(R Z6518 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3863,(R Z7340 u116 116),(R u79 Z346 79)⟩,⟨Z1297,Z5114,Z1297,Z1297⟩,⟨Z2153,(R (R Z5735 u96 96) u106 106),Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R Z6728 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z589,(R Z4302 u86 86),(R Z7685 u116 116),Z589⟩,⟨Z1414,(R Z5235 u84 84),Z1414,Z1414⟩,⟨Z2366,(R Z5943 u116 116),Z2366,Z2366⟩,⟨Z3201,Z6861,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z760 15),Z4871,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5365 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6182,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3385,(R (R Z6998 u98 98) u116 116),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,Z7007,(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R Z4886 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1737,(R (R Z5371 u86 86) u96 96),Z1737,Z1737⟩,⟨(R u113 Z2636 113),Z6198,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3641,(R Z7167 u116 116),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1074 u86 86),(R (R Z5007 u76 76) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1941,Z5579,Z1941,Z1941⟩,⟨(R u127 Z2837 127),(R Z6530 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3874,(R Z7351 u94 94),(R u88 Z382 88)⟩,⟨Z1302,(R Z5127 u96 96),Z1302,Z1302⟩,⟨Z2158,(R Z5745 u96 96),Z2158,Z2158⟩,⟨(R u127 Z3057 127),Z6736,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4322,(R (R Z7692 u94 94) u98 98),(R u15 Z622 15)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5242 u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u112 Z2378 112),Z5982,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3211,Z6877,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,Z7056,(R u65 Z29 65)⟩,⟨Z888,(R Z4918 u76 76),Z888,Z888⟩,⟨(R u40 (R u36 Z1824 36) 40),(R (R Z5402 u86 86) u106 106),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u49 Z2707 49),Z6274,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,Z7196,(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R (R Z5036 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2019,(R Z5606 u96 96),Z2019,Z2019⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6567 u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4002,(R (R Z7434 u94 94) u98 98),(R u65 Z441 65)⟩,⟨Z1334,Z5162,Z1334,Z1334⟩,⟨(R Z2241 u111 111),Z5808,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3096,Z6767,Z3096,Z3096⟩⟩,⟨⟨Z685,Z4494,(R Z7740 u98 98),Z685⟩,⟨(R Z1495 u94 94),(R Z5283 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6042,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 Z3241 63),Z6901,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,(R Z7104 u116 116),(R u65 Z64 65)⟩,⟨Z960,(R (R Z4940 u76 76) u86 86),Z960,Z960⟩,⟨Z1892,Z5452,Z1892,Z1892⟩,⟨Z2757,(R Z6339 u116 116),Z2757,Z2757⟩⟩,⟨⟨Z277,Z3767,(R Z7244 u94 94),Z277⟩,⟨Z1236,(R Z5064 u84 84),Z1236,Z1236⟩,⟨Z2084,(R Z5657 u96 96),Z2084,Z2084⟩,⟨Z2965,Z6666,Z2965,Z2965⟩⟩,⟨⟨Z491,Z4170,(R Z7568 u98 98),Z491⟩,⟨Z1381,Z5191,Z1381,Z1381⟩,⟨Z2312,(R Z5838 u106 106),Z2312,Z2312⟩,⟨(R u63 Z3127 63),Z6816,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4701,(R Z7765 u98 98),(R Z718 u94 94)⟩,⟨Z1513,(R Z5315 u86 86),Z1513,Z1513⟩,⟨(R u113 Z2533 113),(R Z6091 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),Z6924,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,(R Z7133 u98 98),(R u65 Z127 65)⟩,⟨Z986,(R Z4979 u76 76),Z986,Z986⟩,⟨Z1924,(R Z5539 u96 96),Z1924,Z1924⟩,⟨Z2790,Z6462,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z318 15),Z3842,Z7285,(R u15 Z318 15)⟩,⟨Z1286,(R Z5086 u86 86),Z1286,Z1286⟩,⟨Z2142,(R (R Z5718 u96 96) u106 106),Z2142,Z2142⟩,⟨(R Z3014 u106 106),Z6714,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4259 u86 86),(R Z7647 u98 98),(R u79 Z557 79)⟩,⟨Z1403,(R (R Z5211 u84 84) u96 96),Z1403,Z1403⟩,⟨(R Z2343 u111 111),Z5875,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3186,(R Z6839 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z743 79),(R Z4775 u84 84),Z7848,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5349 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6146,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z6980,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3437,Z7015,(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4892,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5384 u86 86),Z1808,Z1808⟩,⟨Z2654,Z6218,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z195 1),Z3663,(R Z7171 u116 116),(R u1 Z195 1)⟩,⟨Z1083,(R Z5021 u76 76),Z1083,Z1083⟩,⟨Z1958,Z5586,Z1958,Z1958⟩,⟨(R u127 Z2847 127),(R Z6539 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3878,(R (R Z7359 u98 98) u116 116),(R u88 Z393 88)⟩,⟨Z1306,Z5136,Z1306,Z1306⟩,⟨Z2211,Z5793,Z2211,Z2211⟩,⟨Z3068,Z6744,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),(R Z4342 u106 106),(R (R Z7702 u94 94) u116 116),(R u79 Z646 79)⟩,⟨Z1452,(R (R Z5247 u84 84) u96 96),Z1452,Z1452⟩,⟨(R u112 Z2388 112),(R Z5990 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3220,(R Z6882 u116 116),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7067,Z35⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4924 u76 76) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5409 u86 86),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u113 Z2727 113),Z6290,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3718,(R Z7216 u94 94),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),(R (R Z5041 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5624,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u49 Z2927 49),(R Z6591 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4046,(R Z7444 u98 98),(R u65 Z450 65)⟩,⟨(R Z1339 u94 94),Z5166,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2246,Z5816,Z2246,Z2246⟩,⟨Z3107,(R Z6776 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z691,(R (R Z4527 u96 96) u106 106),(R Z7746 u98 98),Z691⟩,⟨Z1501,(R Z5289 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2511 49),(R Z6061 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R Z6907 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3557,Z7112,(R Z87 u98 98)⟩,⟨(R Z965 u84 84),(R (R (R Z4945 u76 76) u86 86) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1897,Z5501,Z1897,Z1897⟩,⟨Z2767,(R Z6406 u94 94),Z2767,Z2767⟩⟩,⟨⟨Z288,Z3794,(R Z7248 u98 98),Z288⟩,⟨Z1257,(R Z5072 u84 84),Z1257,Z1257⟩,⟨Z2108,Z5674,Z2108,Z2108⟩,⟨Z2984,(R Z6679 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4191 u84 84) u86 86),(R Z7595 u98 98),(R (R Z508 u76 76) u106 106)⟩,⟨Z1390,(R (R Z5195 u84 84) u86 86),Z1390,Z1390⟩,⟨Z2321,(R Z5845 u106 106),Z2321,Z2321⟩,⟨(R u127 Z3152 127),Z6823,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4726,Z7770,(R Z722 u94 94)⟩,⟨Z1517,(R Z5325 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2537 113),Z6102,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z6936 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z139,Z3613,(R Z7142 u116 116),Z139⟩,⟨Z1023,(R (R Z4984 u76 76) u106 106),Z1023,Z1023⟩,⟨(R u40 Z1928 40),Z5553,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2800,Z6486,Z2800,Z2800⟩⟩,⟨⟨(R u79 Z331 79),Z3848,(R Z7296 u94 94),(R u79 Z331 79)⟩,⟨Z1290,Z5102,Z1290,Z1290⟩,⟨Z2146,(R Z5723 u96 96),Z2146,Z2146⟩,⟨(R u63 Z3019 63),(R Z6720 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z576,(R (R Z4270 u86 86) u96 96),(R Z7657 u116 116),Z576⟩,⟨Z1407,(R (R Z5224 u84 84) u96 96),Z1407,Z1407⟩,⟨Z2348,Z5895,Z2348,Z2348⟩,⟨Z3194,(R Z6844 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z748 79),(R Z4796 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1628 u24 24),(R Z5354 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2576 113),Z6155,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3328,(R Z6990 u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z7032,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4904 u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),(R (R Z5390 u86 86) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z6234,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z206 1),Z3690,(R Z7178 u98 98),(R u1 Z206 1)⟩,⟨Z1093,(R Z5026 u76 76),Z1093,Z1093⟩,⟨(R (R Z1971 u98 98) u104 104),Z5595,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2855,(R Z6554 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3882,Z7387,(R u1 Z411 1)⟩,⟨Z1317,(R (R Z5141 u96 96) u106 106),Z1317,Z1317⟩,⟨Z2218,(R Z5797 u106 106),Z2218,Z2218⟩,⟨Z3085,Z6749,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z657 79),Z4374,(R Z7728 u94 94),(R u79 Z657 79)⟩,⟨Z1465,(R (R Z5260 u84 84) u96 96),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u94 94),(R Z6890 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3515,Z7076,(R u1 Z40 1)⟩,⟨Z922,(R (R Z4929 u76 76) u84 84),Z922,Z922⟩,⟨(R u36 Z1834 36),(R Z5417 u86 86),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2738 113),(R Z6310 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z262,Z3735,(R Z7228 u98 98),Z262⟩,⟨Z1181,(R Z5048 u76 76),Z1181,Z1181⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5636 u106 106),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u113 Z2943 113),(R Z6619 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z471,(R Z4126 u86 86),(R Z7449 u98 98),Z471⟩,⟨Z1355,(R Z5173 u106 106),Z1355,Z1355⟩,⟨(R u36 Z2256 36),(R Z5822 u106 106),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3116,(R Z6783 u98 98),Z3116,Z3116⟩⟩,⟨⟨Z697,(R Z4542 u96 96),(R Z7757 u98 98),Z697⟩,⟨Z1505,(R (R Z5296 u84 84) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2525 113),Z6067,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),Z6912,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R (R Z7118 u94 94) u98 98),(R u1 Z92 1)⟩,⟨Z972,(R (R Z4955 u76 76) u96 96),Z972,Z972⟩,⟨Z1905,Z5520,Z1905,Z1905⟩,⟨Z2774,Z6430,Z2774,Z2774⟩⟩,⟨⟨(R Z296 u86 86),Z3816,(R Z7255 u98 98),(R Z296 u86 86)⟩,⟨Z1264,(R Z5076 u86 86),Z1264,Z1264⟩,⟨(R Z2131 u106 106),(R Z5688 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,Z6695,Z2992,Z2992⟩⟩,⟨⟨Z512,(R Z4218 u84 84),(R Z7631 u116 116),Z512⟩,⟨Z1395,(R (R Z5200 u84 84) u86 86),Z1395,Z1395⟩,⟨Z2329,(R Z5852 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z6828,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4745 u76 76),(R Z7795 u116 116),(R u15 Z728 15)⟩,⟨Z1521,(R Z5331 u86 86),Z1521,Z1521⟩,⟨(R u49 Z2542 49),Z6122,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6943 u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨Z158,Z3617,Z7158,Z158⟩,⟨Z1044,(R Z4990 u76 76),Z1044,Z1044⟩,⟨Z1932,(R Z5559 u106 106),Z1932,Z1932⟩,⟨(R Z2804 u86 86),(R Z6502 u94 94),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3859,(R Z7332 u94 94),(R u79 Z341 79)⟩,⟨Z1294,Z5110,Z1294,Z1294⟩,⟨Z2150,(R Z5730 u96 96),Z2150,Z2150⟩,⟨(R u63 Z3035 63),Z6725,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z586,(R (R Z4286 u86 86) u106 106),Z7677,Z586⟩,⟨Z1411,(R Z5232 u84 84),Z1411,Z1411⟩,⟨Z2357,(R Z5915 u98 98),Z2357,Z2357⟩,⟨Z3198,(R Z6853 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4852 u96 96) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5361 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6163,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,(R Z6995 u98 98),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R Z7043 u98 98),(R u65 Z25 65)⟩,⟨Z875,(R Z4913 u76 76),Z875,Z875⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z5397 u86 86) u106 106),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2700,(R Z6254 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3701,Z7186,(R u65 Z221 65)⟩,⟨(R Z1100 u24 24),(R Z5030 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1977,(R Z5600 u96 96),Z1977,Z1977⟩,⟨(R u40 Z2873 40),(R (R Z6559 u98 98) u116 116),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3978,(R Z7423 u94 94),(R u1 Z426 1)⟩,⟨Z1324,(R Z5147 u96 96),Z1324,Z1324⟩,⟨Z2235,Z5802,Z2235,Z2235⟩,⟨Z3092,Z6760,Z3092,Z3092⟩⟩,⟨⟨Z669,(R Z4470 u96 96),(R Z7733 u98 98),Z669⟩,⟨Z1491,(R (R Z5267 u84 84) u96 96),Z1491,Z1491⟩,⟨(R u112 Z2493 112),Z6026,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u63 Z3235 63),Z6897,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z7099,(R u1 Z44 1)⟩,⟨Z937,(R (R Z4935 u76 76) u84 84),Z937,Z937⟩,⟨(R u36 Z1838 36),(R Z5424 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2745 113),Z6326,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z270,Z3745,Z7237,Z270⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5057 u84 84) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 (R u36 Z2043 36) 40),Z5650,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u113 Z2953 113),Z6658,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z478,Z4142,Z7459,Z478⟩,⟨Z1370,Z5180,Z1370,Z1370⟩,⟨(R u112 Z2274 112),Z5827,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3121 u116 116),Z6792,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z708,Z4612,(R Z7761 u98 98),Z708⟩,⟨Z1509,(R Z5311 u84 84),Z1509,Z1509⟩,⟨(R u113 Z2529 113),Z6082,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),Z6917,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R Z7128 u98 98),(R u65 Z116 65)⟩,⟨Z979,(R (R Z4972 u76 76) u106 106),Z979,Z979⟩,⟨Z1919,(R Z5533 u96 96),Z1919,Z1919⟩,⟨Z2778,Z6442,Z2778,Z2778⟩⟩,⟨⟨(R u15 Z308 15),Z3828,Z7263,(R u15 Z308 15)⟩,⟨Z1274,(R (R Z5081 u86 86) u106 106),Z1274,Z1274⟩,⟨Z2138,Z5699,Z2138,Z2138⟩,⟨Z3004,(R Z6706 u116 116),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z550 79),(R Z4246 u84 84),(R Z7642 u94 94),(R u79 Z550 79)⟩,⟨Z1399,(R (R Z5205 u84 84) u86 86),Z1399,Z1399⟩,⟨Z2339,Z5861,Z2339,Z2339⟩,⟨Z3175,(R Z6835 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z734 15),Z4759,(R Z7841 u116 116),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5339 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6130 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R Z6971 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z162,Z3632,Z7163,Z162⟩,⟨Z1063,(R Z4997 u76 76),Z1063,Z1063⟩,⟨(R u40 Z1937 40),(R Z5567 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2811 63),(R Z6519 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z353,Z3864,(R (R Z7343 u94 94) u98 98),Z353⟩,⟨Z1298,Z5115,Z1298,Z1298⟩,⟨Z2154,(R (R Z5736 u96 96) u106 106),Z2154,Z2154⟩,⟨(R u127 Z3049 127),Z6729,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z590,(R Z4303 u86 86),(R Z7686 u116 116),Z590⟩,⟨Z1418,(R (R Z5236 u84 84) u96 96),Z1418,Z1418⟩,⟨Z2367,Z5947,Z2367,Z2367⟩,⟨Z3202,Z6862,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z761 15),Z4874,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5366 u86 86) u96 96) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6186,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R Z6999 u98 98),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,Z7012,(R u1 Z6 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4887 u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1765,(R (R Z5372 u86 86) u96 96),Z1765,Z1765⟩,⟨(R Z2645 u116 116),Z6202,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3654,Z7168,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1075,(R (R Z5009 u76 76) u96 96),Z1075,Z1075⟩,⟨Z1942,Z5580,Z1942,Z1942⟩,⟨(R u127 Z2840 127),(R Z6534 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3875,(R Z7352 u94 94),(R u88 Z385 88)⟩,⟨Z1303,Z5129,Z1303,Z1303⟩,⟨Z2159,(R Z5750 u96 96),Z2159,Z2159⟩,⟨(R u127 Z3061 127),(R Z6737 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4326 u96 96),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u15 Z634 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5244 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2382,(R Z5985 u94 94),Z2382,Z2382⟩,⟨Z3214,(R Z6878 u116 116),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7058 u98 98),(R u65 Z30 65)⟩,⟨Z889,(R Z4920 u76 76),Z889,Z889⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5403 u86 86),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u49 Z2713 49),Z6278,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,Z7197,(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R (R Z5037 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2022,(R Z5607 u96 96),Z2022,Z2022⟩,⟨Z2912,Z6579,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),(R Z4006 u96 96),(R Z7440 u94 94),(R u65 Z446 65)⟩,⟨(R Z1335 u94 94),Z5163,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2242,Z5809,Z2242,Z2242⟩,⟨Z3097,(R Z6768 u94 94),Z3097,Z3097⟩⟩,⟨⟨Z688,Z4502,(R Z7743 u98 98),Z688⟩,⟨(R Z1496 u94 94),(R Z5284 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6050,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3242 63),Z6902,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,Z7106,(R u65 Z66 65)⟩,⟨Z961,(R (R (R Z4941 u76 76) u86 86) u96 96),Z961,Z961⟩,⟨Z1893,Z5453,Z1893,Z1893⟩,⟨Z2763,Z6342,Z2763,Z2763⟩⟩,⟨⟨Z282,Z3771,(R (R Z7245 u94 94) u116 116),Z282⟩,⟨Z1247,(R Z5065 u84 84),Z1247,Z1247⟩,⟨Z2096,(R Z5660 u96 96),Z2096,Z2096⟩,⟨Z2977,Z6670,Z2977,Z2977⟩⟩,⟨⟨Z502,Z4178,(R (R Z7578 u94 94) u98 98),Z502⟩,⟨Z1382,Z5192,Z1382,Z1382⟩,⟨Z2316,(R Z5840 u106 106),Z2316,Z2316⟩,⟨(R u63 Z3128 63),(R Z6818 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z719,Z4702,(R (R Z7766 u98 98) u116 116),Z719⟩,⟨Z1514,(R (R Z5316 u86 86) u96 96),Z1514,Z1514⟩,⟨(R u113 Z2534 113),Z6094,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z6929 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R (R Z7134 u98 98) u116 116),(R u65 Z128 65)⟩,⟨Z990,(R (R Z4980 u76 76) u96 96),Z990,Z990⟩,⟨(R u40 Z1925 40),(R Z5540 u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2791,Z6470,Z2791,Z2791⟩⟩,⟨⟨(R u15 Z320 15),Z3843,(R Z7287 u116 116),(R u15 Z320 15)⟩,⟨Z1287,(R Z5087 u86 86),Z1287,Z1287⟩,⟨Z2143,(R Z5719 u96 96),Z2143,Z2143⟩,⟨(R Z3015 u106 106),Z6715,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4262 u86 86),(R (R Z7649 u98 98) u116 116),(R Z562 u76 76)⟩,⟨Z1404,(R (R Z5215 u84 84) u106 106),Z1404,Z1404⟩,⟨(R Z2344 u111 111),Z5879,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3188,(R Z6840 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z744 79),(R Z4782 u84 84),(R Z7850 u116 116),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5350 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),Z6147,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R (R Z6982 u94 94) u98 98),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3446,Z7026,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4893,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5387 u86 86),Z1809,Z1809⟩,⟨(R u36 Z2655 36),(R Z6222 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3665,Z7173,(R u1 Z199 1)⟩,⟨Z1084,(R (R Z5022 u76 76) u106 106),Z1084,Z1084⟩,⟨Z1959,(R Z5587 u96 96),Z1959,Z1959⟩,⟨(R u127 Z2849 127),(R Z6546 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3879,(R Z7360 u98 98),(R u88 Z396 88)⟩,⟨Z1307,Z5137,Z1307,Z1307⟩,⟨Z2212,Z5794,Z2212,Z2212⟩,⟨Z3071,(R Z6745 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),Z4350,(R Z7706 u94 94),(R u79 Z647 79)⟩,⟨Z1453,(R Z5249 u84 84),Z1453,Z1453⟩,⟨(R u112 Z2389 112),(R Z5991 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R Z3225 u94 94),Z6883,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z7069,(R u1 Z36 1)⟩,⟨(R Z914 u84 84),(R (R Z4925 u76 76) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5410 u86 86),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2731 113),Z6298,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3719,(R Z7217 u98 98),Z244⟩,⟨(R u88 Z1161 88),(R Z5042 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5632 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u49 Z2930 49),Z6607,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4050 u76 76),(R Z7445 u98 98),(R u65 Z452 65)⟩,⟨(R Z1340 u94 94),Z5169,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u36 Z2250 36),(R Z5817 u106 106),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3109,Z6777,Z3109,Z3109⟩⟩,⟨⟨Z694,(R Z4530 u96 96),(R Z7754 u98 98),Z694⟩,⟨Z1502,(R Z5290 u84 84),Z1502,Z1502⟩,⟨(R u49 Z2514 49),(R Z6062 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),Z6908,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z88,Z3559,Z7114,Z88⟩,⟨(R Z966 u84 84),(R (R Z4949 u76 76) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,Z5509,Z1899,Z1899⟩,⟨Z2768,(R Z6410 u98 98),Z2768,Z2768⟩⟩,⟨⟨Z291,Z3810,(R Z7249 u98 98),Z291⟩,⟨Z1259,(R Z5073 u86 86),Z1259,Z1259⟩,⟨Z2109,Z5678,Z2109,Z2109⟩,⟨Z2987,Z6682,Z2987,Z2987⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4194 u84 84),(R Z7596 u98 98),(R (R Z509 u76 76) u106 106)⟩,⟨Z1392,(R (R Z5196 u84 84) u86 86),Z1392,Z1392⟩,⟨Z2326,(R Z5846 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6824,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4735 u76 76) u86 86),(R Z7773 u116 116),(R Z723 u94 94)⟩,⟨Z1518,(R Z5327 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2538 113),Z6106,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z6937,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z7148,Z141⟩,⟨Z1025,(R Z4986 u76 76),Z1025,Z1025⟩,⟨Z1929,Z5556,Z1929,Z1929⟩,⟨(R Z2801 u86 86),Z6490,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3849,(R Z7297 u98 98),(R u79 Z334 79)⟩,⟨Z1291,Z5103,Z1291,Z1291⟩,⟨Z2147,(R Z5724 u96 96),Z2147,Z2147⟩,⟨(R u63 Z3023 63),(R Z6721 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z579,(R Z4278 u86 86),(R Z7664 u116 116),Z579⟩,⟨Z1408,(R Z5226 u84 84),Z1408,Z1408⟩,⟨Z2354,Z5903,Z2354,Z2354⟩,⟨Z3195,(R (R Z6845 u98 98) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z749 79),(R Z4819 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1629,(R (R Z5356 u86 86) u106 106),Z1629,Z1629⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6158 u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3357,(R Z6991 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R Z7034 u116 116),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4905 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5394 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2666 36),Z6242,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u1 Z207 1),Z3692,Z7183,(R u1 Z207 1)⟩,⟨Z1094,(R Z5027 u76 76),Z1094,Z1094⟩,⟨(R (R Z1972 u98 98) u104 104),Z5596,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u40 Z2862 40),(R Z6555 u98 98),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R Z7389 u116 116),(R u1 Z414 1)⟩,⟨Z1318,(R Z5143 u96 96),Z1318,Z1318⟩,⟨Z2219,(R Z5799 u106 106),Z2219,Z2219⟩,⟨Z3086,Z6752,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),(R Z4426 u96 96),(R Z7729 u94 94),(R u79 Z658 79)⟩,⟨Z1470,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6010,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u94 94),(R Z6891 u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R Z7079 u116 116),(R u1 Z41 1)⟩,⟨Z934,(R (R (R Z4930 u76 76) u84 84) u106 106),Z934,Z934⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5418,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u113 Z2739 113),(R Z6311 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z263,Z3737,Z7234,Z263⟩,⟨(R u88 Z1218 88),(R Z5049 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z5637 u106 106),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u113 Z2946 113),Z6623,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z472,(R Z4127 u86 86),(R (R Z7450 u98 98) u116 116),Z472⟩,⟨Z1356,(R Z5175 u106 106),Z1356,Z1356⟩,⟨(R u36 Z2257 36),Z5823,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R Z3118 u116 116),Z6784,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z702,(R Z4550 u96 96),(R Z7758 u98 98),Z702⟩,⟨Z1506,(R (R Z5297 u84 84) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2526 113),Z6070,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R Z6914 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R Z7119 u94 94),(R u1 Z100 1)⟩,⟨Z973,(R Z4966 u76 76),Z973,Z973⟩,⟨Z1911,(R Z5521 u96 96),Z1911,Z1911⟩,⟨Z2775,Z6434,Z2775,Z2775⟩⟩,⟨⟨(R Z297 u86 86),Z3817,(R Z7256 u98 98),(R Z297 u86 86)⟩,⟨Z1265,(R (R Z5077 u86 86) u96 96),Z1265,Z1265⟩,⟨(R Z2133 u106 106),(R Z5690 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2995,Z6698,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z518 15),(R Z4222 u84 84),(R (R Z7633 u94 94) u98 98),(R u15 Z518 15)⟩,⟨Z1396,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1396,Z1396⟩,⟨Z2330,Z5854,Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R (R Z6829 u94 94) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4746 u76 76),Z7836,(R u15 Z730 15)⟩,⟨Z1522,(R (R Z5333 u86 86) u106 106),Z1522,Z1522⟩,⟨(R u49 Z2543 49),(R Z6126 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),Z6945,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3618,Z7159,(R u36 Z159 36)⟩,⟨Z1045,(R (R Z4991 u76 76) u96 96),Z1045,Z1045⟩,⟨Z1934,Z5560,Z1934,Z1934⟩,⟨(R Z2805 u86 86),(R Z6510 u94 94),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,(R Z7333 u98 98),(R u79 Z343 79)⟩,⟨Z1295,Z5112,Z1295,Z1295⟩,⟨Z2151,(R Z5731 u96 96),Z2151,Z2151⟩,⟨(R u63 Z3036 63),Z6726,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z587,(R Z4290 u86 86),(R Z7679 u116 116),Z587⟩,⟨Z1412,(R Z5233 u84 84),Z1412,Z1412⟩,⟨Z2358,Z5931,Z2358,Z2358⟩,⟨Z3199,Z6854,Z3199,Z3199⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4853 u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5362 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6170,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R Z6996 u98 98),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7047,(R u65 Z26 65)⟩,⟨Z885,(R (R Z4914 u76 76) u106 106),Z885,Z885⟩,⟨(R u36 Z1821 36),(R (R Z5398 u86 86) u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2701 49),Z6258,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,(R Z7191 u94 94),(R u65 Z225 65)⟩,⟨Z1129,(R Z5031 u76 76),Z1129,Z1129⟩,⟨(R u40 Z1978 40),(R (R Z5601 u96 96) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2881 u24 24),(R Z6562 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3982 u84 84),(R Z7424 u98 98),(R u65 Z434 65)⟩,⟨Z1328,Z5157,Z1328,Z1328⟩,⟨(R Z2236 u111 111),Z5804,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3093,(R Z6761 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z671,Z4478,(R Z7736 u98 98),Z671⟩,⟨Z1492,(R Z5277 u84 84),Z1492,Z1492⟩,⟨(R u112 Z2499 112),Z6030,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u63 Z3237 63),(R Z6898 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,Z7101,(R u1 Z45 1)⟩,⟨Z939,(R (R Z4936 u76 76) u84 84),Z939,Z939⟩,⟨(R u36 Z1842 36),Z5430,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2753,Z6330,Z2753,Z2753⟩⟩,⟨⟨Z272,Z3756,(R (R Z7238 u94 94) u98 98),Z272⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5059 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z5654 u96 96),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u113 Z2955 113),Z6659,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z480,(R Z4146 u96 96),(R Z7480 u116 116),Z480⟩,⟨Z1371,Z5182,Z1371,Z1371⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5830,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R Z3122 u116 116),Z6806,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z710,Z4626,(R Z7762 u98 98),Z710⟩,⟨Z1510,(R Z5312 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2530 113),Z6086,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),Z6920,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R Z7129 u98 98),(R u65 Z117 65)⟩,⟨Z980,(R Z4974 u76 76),Z980,Z980⟩,⟨Z1920,(R Z5534 u96 96),Z1920,Z1920⟩,⟨Z2779,Z6446,Z2779,Z2779⟩⟩,⟨⟨(R u15 Z314 15),Z3829,Z7267,(R u15 Z314 15)⟩,⟨Z1282,(R Z5082 u86 86),Z1282,Z1282⟩,⟨Z2139,Z5700,Z2139,Z2139⟩,⟨Z3006,(R Z6707 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z551 79),(R Z4250 u84 84),(R Z7643 u98 98),(R u79 Z551 79)⟩,⟨Z1400,(R (R Z5206 u84 84) u86 86),Z1400,Z1400⟩,⟨Z2340,Z5866,Z2340,Z2340⟩,⟨Z3177,(R (R Z6836 u94 94) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z737 15),(R Z4761 u106 106),Z7845,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5340 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6131 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,(R Z6972 u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3635,(R Z7164 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1070 u86 86),(R (R Z5003 u76 76) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1938 40),(R Z5569 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2815 63),(R (R Z6522 u94 94) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u40 Z360 40),Z3866,(R Z7345 u94 94),(R u40 Z360 40)⟩,⟨Z1299,(R Z5116 u96 96),Z1299,Z1299⟩,⟨Z2155,(R (R Z5737 u96 96) u106 106),Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z6730,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z591,(R Z4309 u86 86),Z7687,Z591⟩,⟨Z1424,(R Z5238 u84 84),Z1424,Z1424⟩,⟨(R Z2369 u48 48),Z5958,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3203,Z6870,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z763 15),(R Z4876 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5367 u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6190 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,(R Z7000 u98 98),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3434,(R Z7013 u116 116),(R u1 Z7 1)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4888 u106 106),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u36 Z1770 36),(R Z5382 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2652,Z6210,Z2652,Z2652⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3656,Z7169,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1081,(R (R Z5010 u76 76) u96 96),Z1081,Z1081⟩,⟨Z1943,Z5584,Z1943,Z1943⟩,⟨(R u127 Z2841 127),(R Z6535 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z390,Z3876,(R Z7354 u98 98),Z390⟩,⟨Z1304,(R Z5131 u106 106),Z1304,Z1304⟩,⟨Z2162,(R Z5789 u106 106),Z2162,Z2162⟩,⟨(R u127 Z3062 127),(R Z6738 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z643,Z4334,(R (R Z7695 u94 94) u98 98),Z643⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5245 u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2383,(R Z5986 u94 94),Z2383,Z2383⟩,⟨Z3215,Z6880,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,Z7062,(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z4921 u76 76) u84 84) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u36 Z1828 36),(R Z5405 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2718 49),(R Z6282 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3713,(R Z7199 u116 116),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),(R (R Z5039 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5618 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u49 Z2920 49),Z6582,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4014,(R (R Z7441 u94 94) u116 116),(R u65 Z447 65)⟩,⟨(R Z1336 u94 94),Z5164,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u36 Z2244 36),Z5814,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3100,(R Z6769 u98 98),Z3100,Z3100⟩⟩,⟨⟨Z689,Z4510,(R Z7744 u98 98),Z689⟩,⟨(R Z1497 u94 94),(R (R Z5285 u84 84) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6054,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3244 63),Z6905,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R Z7107 u94 94),(R u65 Z67 65)⟩,⟨Z962,(R (R Z4943 u76 76) u86 86),Z962,Z962⟩,⟨Z1894,(R (R Z5457 u96 96) u106 106),Z1894,Z1894⟩,⟨Z2764,Z6346,Z2764,Z2764⟩⟩,⟨⟨Z284,Z3773,(R Z7246 u94 94),Z284⟩,⟨Z1248,(R (R Z5066 u84 84) u106 106),Z1248,Z1248⟩,⟨Z2104,(R Z5661 u96 96),Z2104,Z2104⟩,⟨Z2978,Z6674,Z2978,Z2978⟩⟩,⟨⟨(R Z506 u76 76),Z4186,(R Z7584 u94 94),(R Z506 u76 76)⟩,⟨Z1388,(R (R Z5193 u84 84) u86 86),Z1388,Z1388⟩,⟨Z2318,(R Z5841 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z6819 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4703,(R (R Z7767 u98 98) u116 116),(R Z720 u94 94)⟩,⟨Z1515,(R (R Z5320 u86 86) u106 106),Z1515,Z1515⟩,⟨(R u113 Z2535 113),Z6095,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3268 63),Z6934,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3598,(R Z7135 u98 98),(R u65 Z129 65)⟩,⟨(R Z995 u24 24),(R Z4982 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z1926 40),(R Z5541 u96 96),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2793,Z6474,Z2793,Z2793⟩⟩,⟨⟨Z323,Z3845,(R Z7290 u116 116),Z323⟩,⟨Z1288,Z5090,Z1288,Z1288⟩,⟨Z2144,(R Z5720 u96 96),Z2144,Z2144⟩,⟨(R Z3016 u106 106),Z6716,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z567,(R Z4266 u86 86),(R Z7650 u98 98),Z567⟩,⟨Z1405,(R Z5222 u84 84),Z1405,Z1405⟩,⟨(R Z2345 u111 111),Z5883,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3190,(R Z6842 u98 98),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z745 79),(R Z4787 u86 86),(R Z7852 u116 116),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5351 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z6150,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R Z6988 u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R Z7028 u116 116),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4895,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1810,(R Z5388 u86 86),Z1810,Z1810⟩,⟨Z2656,Z6226,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z200 1),Z3668,Z7176,(R u1 Z200 1)⟩,⟨Z1085,(R Z5023 u76 76),Z1085,Z1085⟩,⟨Z1960,Z5589,Z1960,Z1960⟩,⟨(R u127 Z2850 127),(R Z6547 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3880,(R Z7361 u98 98),(R Z401 u104 104)⟩,⟨Z1308,(R Z5139 u96 96),Z1308,Z1308⟩,⟨Z2214,Z5795,Z2214,Z2214⟩,⟨Z3073,Z6747,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z648 79),Z4358,(R (R Z7724 u94 94) u116 116),(R u79 Z648 79)⟩,⟨Z1454,(R Z5256 u84 84),Z1454,Z1454⟩,⟨(R u112 Z2390 112),Z5994,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3226 u94 94),Z6886,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R Z7072 u98 98),(R u1 Z37 1)⟩,⟨(R Z915 u86 86),(R (R (R Z4926 u76 76) u84 84) u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u36 Z1832 36),(R Z5415 u86 86),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2732 113),Z6302,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3722,(R Z7224 u116 116),Z247⟩,⟨(R u88 Z1162 88),(R Z5044 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z5633 u106 106),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u49 Z2932 49),Z6610,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,(R Z4122 u84 84),(R Z7447 u98 98),Z455⟩,⟨Z1341,Z5170,Z1341,Z1341⟩,⟨(R u36 Z2251 36),(R Z5818 u106 106),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3110,Z6781,Z3110,Z3110⟩⟩,⟨⟨Z695,(R Z4532 u96 96),(R Z7755 u98 98),Z695⟩,⟨Z1503,(R (R Z5293 u84 84) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2518 49),(R Z6063 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z6909,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,(R Z7115 u116 116),(R u1 Z89 1)⟩,⟨(R Z967 u84 84),(R (R Z4950 u76 76) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1900,(R Z5510 u96 96),Z1900,Z1900⟩,⟨Z2769,(R Z6411 u98 98),Z2769,Z2769⟩⟩,⟨⟨(R Z294 u86 86),Z3813,(R Z7251 u98 98),(R Z294 u86 86)⟩,⟨Z1260,(R Z5074 u86 86),Z1260,Z1260⟩,⟨Z2122,Z5679,Z2122,Z2122⟩,⟨Z2989,Z6686,Z2989,Z2989⟩⟩,⟨⟨(R Z510 u106 106),(R Z4206 u84 84),Z7622,(R Z510 u106 106)⟩,⟨Z1393,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1393,Z1393⟩,⟨Z2327,(R Z5850 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R Z6826 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4742 u76 76),(R Z7788 u116 116),(R u15 Z726 15)⟩,⟨Z1519,(R Z5328 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2540 113),Z6110,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),Z6940,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z146,Z3615,(R Z7149 u116 116),Z146⟩,⟨Z1037,(R Z4988 u76 76),Z1037,Z1037⟩,⟨Z1930,Z5557,Z1930,Z1930⟩,⟨(R Z2802 u86 86),(R (R Z6494 u94 94) u98 98),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,(R Z7304 u116 116),(R u79 Z335 79)⟩,⟨Z1292,(R Z5104 u96 96),Z1292,Z1292⟩,⟨Z2148,(R (R Z5725 u96 96) u106 106),Z2148,Z2148⟩,⟨(R u63 Z3024 63),Z6722,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z580,(R Z4280 u86 86),Z7665,Z580⟩,⟨Z1409,(R (R Z5228 u84 84) u106 106),Z1409,Z1409⟩,⟨Z2355,Z5907,Z2355,Z2355⟩,⟨Z3196,(R Z6846 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z751 79),Z4824,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),(R Z5358 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,(R Z6159 u116 116),Z2594,Z2594⟩,⟨Z3372,(R Z6992 u98 98),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,Z7041,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4910 u76 76) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5395 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2667 36),Z6246,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3694,Z7184,(R u1 Z211 1)⟩,⟨Z1095,(R Z5028 u76 76),Z1095,Z1095⟩,⟨(R (R Z1973 u98 98) u104 104),Z5597,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2870,(R (R Z6557 u98 98) u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R Z7392 u116 116),(R u1 Z415 1)⟩,⟨Z1322,(R Z5145 u96 96),Z1322,Z1322⟩,⟨Z2223,(R Z5800 u106 106),Z2223,Z2223⟩,⟨Z3087,(R Z6753 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z659 79),Z4450,(R (R Z7730 u94 94) u116 116),(R u79 Z659 79)⟩,⟨Z1471,(R (R Z5265 u84 84) u96 96),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6018 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z6893,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R Z7097 u98 98),(R u1 Z42 1)⟩,⟨Z935,(R (R Z4932 u76 76) u84 84),Z935,Z935⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5419,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u113 Z2743 113),Z6314,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z267,Z3739,(R Z7235 u116 116),Z267⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5050 u76 76),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 Z2040 40),Z5644,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2947 113),Z6626,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z474,Z4130,(R Z7451 u98 98),Z474⟩,⟨Z1366,(R Z5177 u106 106),Z1366,Z1366⟩,⟨Z2258,Z5825,Z2258,Z2258⟩,⟨(R Z3119 u116 116),(R Z6790 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z704,Z4590,(R Z7759 u98 98),Z704⟩,⟨Z1507,(R Z5305 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2527 113),Z6071,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z6915,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R (R Z7125 u94 94) u116 116),(R u1 Z104 1)⟩,⟨Z974,(R (R Z4968 u76 76) u96 96),Z974,Z974⟩,⟨Z1912,(R Z5525 u106 106),Z1912,Z1912⟩,⟨Z2776,(R Z6438 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R Z298 u86 86),Z3823,Z7260,(R Z298 u86 86)⟩,⟨Z1267,(R Z5079 u86 86),Z1267,Z1267⟩,⟨(R Z2134 u106 106),(R Z5692 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2998,(R Z6702 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z519 15),(R Z4234 u84 84),(R (R Z7640 u94 94) u116 116),(R u15 Z519 15)⟩,⟨Z1397,(R (R Z5202 u84 84) u86 86),Z1397,Z1397⟩,⟨Z2331,Z5855,Z2331,Z2331⟩,⟨(R u127 Z3165 127),(R Z6830 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4751 u84 84),(R Z7837 u116 116),(R u15 Z731 15)⟩,⟨Z1525,(R Z5337 u86 86),Z1525,Z1525⟩,⟨(R u49 Z2544 49),(R Z6127 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6960 u94 94),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3619,(R Z7160 u116 116),(R u36 Z160 36)⟩,⟨Z1046,(R Z4993 u76 76),Z1046,Z1046⟩,⟨(R u40 Z1935 40),Z5564,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2806,(R Z6514 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3861,Z7339,(R u79 Z344 79)⟩,⟨Z1296,Z5113,Z1296,Z1296⟩,⟨Z2152,(R (R Z5733 u96 96) u106 106),Z2152,Z2152⟩,⟨(R u63 Z3037 63),Z6727,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z588,(R Z4294 u86 86),(R Z7682 u116 116),Z588⟩,⟨Z1413,(R Z5234 u84 84),Z1413,Z1413⟩,⟨Z2365,Z5935,Z2365,Z2365⟩,⟨Z3200,Z6855,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z759 15),(R Z4854 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5364 u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2607 49),Z6174,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3380,(R Z6997 u98 98),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R Z7050 u116 116),(R u65 Z27 65)⟩,⟨Z886,(R Z4915 u76 76),Z886,Z886⟩,⟨(R u36 Z1822 36),(R (R Z5400 u86 86) u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2705 49),Z6262,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3704,(R Z7192 u98 98),(R u65 Z226 65)⟩,⟨Z1141,(R Z5034 u76 76),Z1141,Z1141⟩,⟨Z2015,(R Z5603 u96 96),Z2015,Z2015⟩,⟨(R u88 Z2889 88),(R Z6563 u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3986 u86 86),(R Z7431 u116 116),(R u65 Z437 65)⟩,⟨Z1329,(R Z5158 u106 106),Z1329,Z1329⟩,⟨(R Z2238 u111 111),Z5805,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3094,Z6762,Z3094,Z3094⟩⟩,⟨⟨Z676,Z4482,(R (R Z7738 u98 98) u116 116),Z676⟩,⟨Z1493,(R (R Z5278 u84 84) u106 106),Z1493,Z1493⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6034,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u63 Z3238 63),Z6899,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z7102,(R u65 Z62 65)⟩,⟨Z940,(R (R Z4938 u76 76) u86 86),Z940,Z940⟩,⟨Z1871,(R Z5432 u96 96),Z1871,Z1871⟩,⟨Z2755,Z6334,Z2755,Z2755⟩⟩,⟨⟨Z273,Z3763,(R Z7242 u94 94),Z273⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5061 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z5655 u96 96),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u113 Z2956 113),(R Z6662 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z483,Z4154,Z7481,Z483⟩,⟨Z1375,Z5184,Z1375,Z1375⟩,⟨Z2295,Z5831,Z2295,Z2295⟩,⟨(R Z3123 u116 116),(R Z6808 u98 98),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z712,Z4628,(R (R Z7763 u98 98) u116 116),Z712⟩,⟨Z1511,(R Z5313 u86 86),Z1511,Z1511⟩,⟨(R u113 Z2531 113),Z6087,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6921 u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R Z7131 u98 98),(R u65 Z118 65)⟩,⟨Z984,(R Z4976 u76 76),Z984,Z984⟩,⟨Z1922,(R (R Z5535 u96 96) u106 106),Z1922,Z1922⟩,⟨Z2781,(R Z6450 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z315 15),Z3830,Z7282,(R u15 Z315 15)⟩,⟨Z1283,(R Z5083 u86 86),Z1283,Z1283⟩,⟨Z2140,Z5707,Z2140,Z2140⟩,⟨Z3009,Z6710,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z555 79),(R Z4254 u86 86),(R Z7644 u98 98),(R u79 Z555 79)⟩,⟨Z1401,(R (R Z5207 u84 84) u86 86),Z1401,Z1401⟩,⟨Z2341,Z5867,Z2341,Z2341⟩,⟨Z3182,(R Z6837 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z741 15),Z4762,(R Z7846 u116 116),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5341 u86 86) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6138,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z6974,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3637,Z7165,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1071 u86 86),(R (R Z5004 u76 76) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1939 40),(R Z5570 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u63 Z2826 63),(R (R Z6523 u94 94) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u40 Z366 40),Z3868,(R Z7348 u94 94),(R u40 Z366 40)⟩,⟨Z1300,Z5118,Z1300,Z1300⟩,⟨Z2156,(R Z5738 u96 96),Z2156,Z2156⟩,⟨(R u127 Z3051 127),Z6733,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,(R Z4310 u86 86),(R (R Z7688 u94 94) u98 98),Z618⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5239 u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u112 Z2376 112),Z5962,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3208,Z6873,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z764 15),Z4877,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5368 u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6194 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,Z7004,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30198 ok30198)
