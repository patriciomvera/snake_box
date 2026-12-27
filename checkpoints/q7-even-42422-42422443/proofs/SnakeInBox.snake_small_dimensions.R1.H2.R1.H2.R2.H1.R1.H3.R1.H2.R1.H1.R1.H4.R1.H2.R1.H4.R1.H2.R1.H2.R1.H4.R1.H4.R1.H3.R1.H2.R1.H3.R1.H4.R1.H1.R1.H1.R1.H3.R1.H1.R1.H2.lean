import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8657969217) (lf 8707709970787567370278) (lf 57349)) (node (lf 85837127663781805736280076) (lf 131951059927056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125357748953282) (lf 136347495596096) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577781959) (lf 1098989372571549770) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760533807327459983364) (lf 3506487) (lf 8707854095871248138296) (lf 79791760533807327459983364)) (node (lf 1335331) (lf 900803493995544600) (lf 1335331) (lf 1335331)) (node (lf 59929625468941) (lf 13154902111) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211051) (lf 8560235080896750436360) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3178861) (lf 13892722831) (lf 13892722831)) (node (lf 16040452239) (lf 102266795671606) (lf 16040452239) (lf 16040452239)) (node (lf 135804116164759) (lf 1004413777510744084) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863588) (lf 882795696850501652) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237015) (lf 14631067738) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 16643981408) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 1004403883919212594) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 7305658340891777351716) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1204363) (lf 3350935) (lf 9003056036550084984874) (lf 1204363)) (node (lf 121506572181645) (lf 900799096754339856) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 981894675970031688) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 6051162634893771505672) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490135177) (lf 3342663) (lf 8560280145480326545468) (lf 13490135177)) (node (lf 10847144912192639614982) (lf 102265050841116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16174932113) (lf 945860934235734024) (lf 16174932113) (lf 16174932113)) (node (lf 62129856946281) (lf 8117234002149041668108) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956877) (lf 3424633) (lf 9731956877) (lf 9731956877)) (node (lf 1089973376620322978) (lf 12483035194) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 50033349713947) (lf 860285396368900132) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577781975) (lf 882803393432010772) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 7896134300734210031662) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 107764958822456) (lf 942183) (lf 942183)) (node (lf 141304224719069) (lf 8560090981101837107236) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 1098986073164251186) (lf 10000375941)) (node (lf 778263) (lf 8855139800492854706200) (lf 778263) (lf 778263)) (node (lf 13490512009) (lf 117654187327564) (lf 13490512009) (lf 13490512009)) (node (lf 8255266891) (lf 6272631650169745866760) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476885643) (lf 3227987) (lf 1044956072983199836) (lf 11476885643)) (node (lf 15637880999) (lf 1116978477548437532) (lf 15637880999) (lf 15637880999)) (node (lf 63228026183699) (lf 1004403881369075724) (lf 63228026183699) (lf 63228026183699)) (node (lf 17248952557) (lf 9002758782482003574796) (lf 17248952557) (lf 17248952557))) (node (node (lf 3422724115) (lf 13087408144) (lf 3422724115) (lf 3422724115)) (node (lf 7852236857) (lf 13422559304) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029609626) (lf 1004418176631062564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130793) (lf 7305757411287486660628) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805780629) (lf 136352529055828) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860061) (lf 1116992771199598646) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1062972120223285308) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 9002857874867945439268) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 8117414170323392626744) (lf 11208302727)) (node (lf 8191210140627507527822) (lf 819738700702728216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829174300683) (lf 1135026961187029076) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727060930637) (lf 7748434226463977652232) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720901) (lf 3318163) (lf 9003074068540780544074) (lf 86321394720901)) (node (lf 129204361715851) (lf 963856088607408156) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045589) (lf 860278798225293332) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 1044942875085570060) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944596496403) (lf 12214362166) (lf 15944596496403) (lf 15944596496403)) (node (lf 100617327796375) (lf 136353267253326) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555702301) (lf 107763280371750) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615707) (lf 8707754996888236507156) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 684626313834856464) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 109956800512064) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 127558315704424) (lf 16443547845) (lf 16443547845)) (node (lf 2056383) (lf 9002920925262728740900) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 155659) (lf 17249018097) (lf 9002902911963730853926) (lf 155659)) (node (lf 103914386186389) (lf 819734301314039824) (lf 103914386186389) (lf 103914386186389)) (node (lf 125357547602052) (lf 119853210615872) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 1062972121699680338) (lf 1908841) (lf 1908841))) (node (node (lf 9740205143287027277828) (lf 3375425) (lf 9003074058645175894072) (lf 9740205143287027277828)) (node (lf 417827) (lf 927825091759816728) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 860277697908342792) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 8707908112678497615880) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 3342701) (lf 13892706439) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 113261912113206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430052505) (lf 990873288258060308) (lf 14430052505) (lf 14430052505)) (node (lf 138554908754148) (lf 8117306064141126238228) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5838675991) (lf 786499) (lf 5838675991) (lf 5838675991)) (node (lf 12416639129) (lf 138555109113976) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 107764958773298) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 6789167521225479897124) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597587) (lf 3293449) (lf 7305739413381651562546) (lf 1597587)) (node (lf 8117288054694580748428) (lf 981863890047156240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486430125394151096454) (lf 981894676372734024) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016101) (lf 8559919828922833928200) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812045835) (lf 3244363) (lf 9003074060844199149628) (lf 1812045835)) (node (lf 12282290311) (lf 113260167282716) (lf 12282290311) (lf 12282290311)) (node (lf 131955221397648) (lf 1062972116733624328) (lf 131955221397648) (lf 131955221397648)) (node (lf 1657395039200723052) (lf 6125057699778824273932) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 88520417976457) (lf 3187075) (lf 88520417976457) (lf 88520417976457)) (node (lf 4094107699) (lf 13422362688) (lf 4094107699) (lf 4094107699)) (node (lf 138003542139091) (lf 1004406082002976804) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 8707664924895688933396) (lf 2039929) (lf 2039929))) (node (node (lf 10330320810210796666888) (lf 10939531328) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260044443) (lf 9298086850338686091310) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 1004413779926663224) (lf 1925349) (lf 1925349)) (node (lf 141304224522429) (lf 882806693040685092) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 8707755013380910923826) (lf 13221666949)) (node (lf 1319063) (lf 10201071640) (lf 1319063) (lf 1319063)) (node (lf 15638012101) (lf 136347495694412) (lf 15638012101) (lf 15638012101)) (node (lf 16846266603) (lf 882795696045195272) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3424597) (lf 1099005865581510760) (lf 1155085)) (node (lf 1908901) (lf 8043681221830785957916) (lf 1908901) (lf 1908901)) (node (lf 102158438020455122562727954) (lf 122608700981260) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952553) (lf 9002812825677532119052) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570453523) (lf 89620398735384) (lf 5570453523) (lf 5570453523)) (node (lf 4093943829) (lf 13825065036) (lf 4093943829) (lf 4093943829)) (node (lf 53332555817037) (lf 1044925280483532836) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249018101) (lf 8560136008302017871892) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416458905) (lf 119859854442586) (lf 12416458905) (lf 12416458905)) (node (lf 8389107741) (lf 927841585239539766) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 108864805265478) (lf 7852597349) (lf 7852597349)) (node (lf 974959) (lf 990899681167638564) (lf 974959) (lf 974959)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 891820490707484728) (lf 11208417415)) (node (lf 4362346525) (lf 837753097870065688) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233316286277107722) (lf 1135043453861691476) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408012) (lf 9002839845076273135624) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 85771571798154) (lf 3473761) (lf 9003056058540317540434) (lf 85771571798154)) (node (lf 1053944578863022218) (lf 9298275991627431346204) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1531287651155091476) (lf 1004403881905946644) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16577880243) (lf 9002902897670079692812) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 13087752250) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 786516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 1004418176765280294) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 8560199058696801173524) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 702640711002193936) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601592) (lf 5637767232) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 134153573490804) (lf 1892455) (lf 1892455)) (node (lf 1958111) (lf 8560280132286187012132) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 6936777505910978658346) (lf 1138821)) (node (lf 121508719730843) (lf 927820693310537744) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821735768226848834) (lf 138546787385408) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642341) (lf 1099000919389798492) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13490004103) (lf 3506497) (lf 990899682778251324) (lf 13490004103)) (node (lf 1466531) (lf 963853889584152600) (lf 1466531) (lf 1466531)) (node (lf 16040714443) (lf 860280996443275272) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 6124985642184786214924) (lf 16175194287) (lf 16175194287))) (node (node (lf 9346855575561) (lf 3457393) (lf 9346855575561) (lf 9346855575561)) (node (lf 16107552912) (lf 131953610063926) (lf 16107552912) (lf 16107552912)) (node (lf 14362935448) (lf 1062954525352886292) (lf 14362935448) (lf 14362935448)) (node (lf 8121147447) (lf 882796796362145812) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 16644333688) (lf 10268893331) (lf 10268893331)) (node (lf 136351858475160) (lf 900815587818078254) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585337444088922204) (lf 945860937054306354) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 114852675792886373586534460) (lf 9002776810074652622884) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 8117414167024857743410) (lf 1409359877)) (node (lf 8117414157133615890572) (lf 85772107743256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259986953) (lf 9298276015816687157320) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 6124985639985762959368) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5033385995) (lf 3391821) (lf 1098987173883838534) (lf 5033385995)) (node (lf 1368229) (lf 10469769244) (lf 1368229) (lf 1368229)) (node (lf 1728595) (lf 666609717040283660) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 6936714439023520940044) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (node (lf 4094058533) (lf 14362001472) (lf 4094058533) (lf 4094058533)) (node (lf 138003542139035) (lf 891817740586237988) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528306077753) (lf 7305739396888977145876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428900450345582600) (lf 13086916684) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227824150619963546) (lf 837769592691966006) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 1099000916973879352) (lf 1925351) (lf 1925351)) (node (lf 139104127525053) (lf 8707691955289546227748) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 9002920932959310135346) (lf 1006706695)) (node (lf 1269911) (lf 10201235480) (lf 1269911) (lf 1269911)) (node (lf 1646729) (lf 1117005965339295822) (lf 1646729) (lf 1646729)) (node (lf 16040943787) (lf 8560027915313891016712) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 3424599) (lf 8560280150977884684358) (lf 42333143965709)) (node (lf 1908921) (lf 981870486714155036) (lf 1908921) (lf 1908921)) (node (lf 1089990970954113218) (lf 1004423672578670604) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679251) (lf 882808890453360652) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 10940022812) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 786508) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 1098968476817285156) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114361) (lf 909834886801080340) (lf 16712114361) (lf 16712114361))) (node (node (lf 1946378259) (lf 136352529055840) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198940) (lf 9298276005921082507318) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564517) (lf 122609104093258) (lf 7852564517) (lf 7852564517)) (node (lf 2105595) (lf 7453376408669798318116) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1122313) (lf 3162411) (lf 1044942878038360120) (lf 1122313)) (node (lf 6509830169) (lf 927825091357048856) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173398212802) (lf 1080983764853325914) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091621) (lf 9002857859474782650376) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154255887) (lf 3162467) (lf 9003074078436385194076) (lf 3154255887)) (node (lf 61026049810471) (lf 109962840309806) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 122608701046804) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 8560280119092047478796) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 1597504) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 14362083414) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105181121531399715726983196) (lf 1099000915765919782) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846315707) (lf 8707809040083765051412) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237069845) (lf 100065222246416) (lf 51129237069845) (lf 51129237069845)) (node (lf 581699) (lf 138546787221568) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1004423676470984774) (lf 7047274535) (lf 7047274535)) (node (lf 8658067577) (lf 9003056033251550101540) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 882806693443338282) (lf 1138823)) (node (lf 103914654638221) (lf 79171280175120) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768159698950) (lf 981894675969966152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004680) (lf 1099008064269221996) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13490004101) (lf 3211591) (lf 8117459208518689669180) (lf 13490004101)) (node (lf 125355399856260) (lf 1116976278525444120) (lf 125355399856260) (lf 125355399856260)) (node (lf 131405532717199) (lf 122608700948488) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 882786900220477452) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784716) (lf 3195253) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3959840787) (lf 109963645616186) (lf 3959840787) (lf 3959840787)) (node (lf 16644636824) (lf 1099000914557960212) (lf 16644636824) (lf 16644636824)) (node (lf 16712130775) (lf 8707628896098669903892) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 927848737299611694) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 1116988373153087534) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337444088922144) (lf 1098983324385181746) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139105067180253) (lf 7305712384087305895972) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483200005) (lf 3440913) (lf 909834888814346290) (lf 2483200005)) (node (lf 778273) (lf 702645109854011416) (lf 778273) (lf 778273)) (node (lf 110514274869385) (lf 6443139148) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742795) (lf 6936642379230459625480) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3490127) (lf 1098989372907094090) (lf 11476770955)) (node (lf 1515687) (lf 85767007764508) (lf 1515687) (lf 1515687)) (node (lf 50033483997203) (lf 1004392886252634124) (lf 50033483997203) (lf 50033483997203)) (node (lf 1974511) (lf 8560027917512914272268) (lf 1974511) (lf 1974511))) (node (node (lf 1319057) (lf 3441023) (lf 1319057) (lf 1319057)) (node (lf 7852154917) (lf 16643981376) (lf 7852154917) (lf 7852154917)) (node (lf 138003407790235) (lf 909817291058266148) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528070710125199416) (lf 8560117993903508357140) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10268893321) (lf 138551552344140) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026781) (lf 963870381587300406) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 1004411581171810364) (lf 1990891) (lf 1990891)) (node (lf 9445872513899808129212) (lf 7748479277853414228004) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3522847) (lf 9003056040948131495986) (lf 4764852231)) (node (lf 1237135) (lf 138548666662936) (lf 1237135) (lf 1237135)) (node (lf 58829174317131) (lf 9298276019115222040654) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224444023324234301610) (lf 9002776794681489833992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797112474236461066) (lf 3490139) (lf 8560235117180634153034) (lf 9887797112474236461066)) (node (lf 58827831894059) (lf 981870486714220572) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 1099000914021089292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332435) (lf 891820487754694668) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 13825114190) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767885) (lf 860288695038050342) (lf 53332555767885) (lf 53332555767885)) (node (lf 16712016057) (lf 1062957274131955732) (lf 16712016057) (lf 16712016057))) (node (node (lf 6107389979) (lf 1135043458626453624) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 102260219150394) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 122610312052828) (lf 15638241445) (lf 15638241445)) (node (lf 2105535) (lf 7748542328248197529636) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13745036271621) (lf 3457327) (lf 8560199078488010473528) (lf 13745036271621)) (node (lf 10805813401) (lf 83569326686232) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 1135043453861691488) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554573168874) (lf 1044942874817134600) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301985295) (lf 3178857) (lf 5301985295) (lf 5301985295)) (node (lf 11745452175) (lf 117659421818926) (lf 11745452175) (lf 11745452175)) (node (lf 14430134423) (lf 1004411578487455764) (lf 14430134423) (lf 14430134423)) (node (lf 8389566549) (lf 6125057704176870785044) (lf 8389566549) (lf 8389566549))) (node (node (lf 85772108734610) (lf 1335380) (lf 85772108734610) (lf 85772108734610)) (node (lf 8120639543) (lf 131956025983066) (lf 8120639543) (lf 8120639543)) (node (lf 14832844956) (lf 122608701227050) (lf 14832844956) (lf 14832844956)) (node (lf 2072701) (lf 9003056024455457079316) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 113259361976336) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 117653516222528) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1099000917913403462) (lf 15638257863) (lf 15638257863)) (node (lf 8658034801) (lf 9002812839971183280166) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 90117) (lf 8657838145) (lf 9002857875967457067046) (lf 90117)) (node (lf 85837127663780156267462668) (lf 136349106503696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 109964384813188) (lf 138546787287104) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577781927) (lf 1098989367538212938) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205138888510980100) (lf 3359035) (lf 9003002001051137835064) (lf 9740205138888510980100)) (node (lf 303139) (lf 83568521478168) (lf 303139) (lf 303139)) (node (lf 12249124504285601153036) (lf 122608834625599) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211047) (lf 9002956938666584981512) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3195245) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 12214337590) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116066455) (lf 945860935041040404) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863588) (lf 7305649324896429572116) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910035) (lf 14631329882) (lf 1677910035) (lf 1677910035)) (node (lf 8120705081) (lf 16912449632) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 860290894866645042) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 8560036937906308562980) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335435) (lf 3178761) (lf 9003074050948594499626) (lf 1335435)) (node (lf 121508719730837) (lf 79170474967056) (lf 121508719730837) (lf 121508719730837)) (node (lf 118211393151111) (lf 109957605916744) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016103) (lf 6936606350433440595976) (lf 16712016103) (lf 16712016103))) (node (node (lf 7379382255801213173892) (lf 3490121) (lf 9003002003250161090620) (lf 7379382255801213173892)) (node (lf 12282355879) (lf 10469507100) (lf 12282355879) (lf 12282355879)) (node (lf 16174882961) (lf 1004418174752014344) (lf 16174882961) (lf 16174882961)) (node (lf 70926084186217) (lf 8559955859918876213260) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956877) (lf 3449251) (lf 9731956877) (lf 9731956877)) (node (lf 1089971177395601554) (lf 131953878499386) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961242) (lf 1004400584444756004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 7305712375291212873748) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026202252887867526) (lf 927848738104918074) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 8043708253324154880046) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 107764488331320) (lf 942187) (lf 942187)) (node (lf 141304224719037) (lf 8707664933691781955620) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074117765) (lf 3326229) (lf 7453376416366379712562) (lf 11074117765)) (node (lf 778255) (lf 9150287705672744402968) (lf 778255) (lf 778255)) (node (lf 1646789) (lf 119853210615884) (lf 1646789) (lf 1646789)) (node (lf 8255266859) (lf 6567779555349635563528) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624369291) (lf 3277139) (lf 1062970471492714588) (lf 13624369291)) (node (lf 15637733513) (lf 1134992876326354972) (lf 15637733513) (lf 15637733513)) (node (lf 102158438020456222141603906) (lf 1004406080392364044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952557) (lf 8560054939110678544396) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570207763) (lf 1080971122617221136) (lf 5570207763) (lf 5570207763)) (node (lf 3825508373) (lf 131954818023496) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956382669815962) (lf 990882084351082532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456441) (lf 7453331363877431509012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876937) (lf 138551552344148) (lf 10268876937) (lf 10268876937)) (node (lf 4362575901) (lf 1135007169977516086) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 1098983325056270396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056863) (lf 891820489365307428) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 8560136028093227171896) (lf 13355786375)) (node (lf 1318945) (lf 819738701508034584) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385855918146) (lf 131948912312404) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630630988) (lf 8117369107938839773192) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 702640716170477700) (lf 3375457) (lf 8560280157574954451026) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 981870487116922908) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1531287651155091538) (lf 1004393986301149204) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16443662547) (lf 1062957273595084812) (lf 16443662547) (lf 16443662547))) (node (node (lf 46730922074131) (lf 13087719478) (lf 46730922074131) (lf 46730922074131)) (node (lf 135801968418983) (lf 138552290541646) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 122608701194278) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 9002902902068126203924) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 684626314640162832) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 109957605818432) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 129755526979692) (lf 16443547813) (lf 16443547813)) (node (lf 2023663) (lf 8117513238520078680100) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 286739) (lf 141304157634800) (lf 9002920926362240368678) (lf 286739)) (node (lf 121506572230805) (lf 9150404794865009737744) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 1135026961187029056) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1098993770618060882) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84122371432583) (lf 3408193) (lf 891820490975920188) (lf 84122371432583)) (node (lf 1351843) (lf 927825092565123096) (lf 1351843) (lf 1351843)) (node (lf 12322920488879339945998) (lf 738665112055087112) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 9003056017858387312648) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 3285391) (lf 13892968591) (lf 13892968591)) (node (lf 1433745) (lf 12214501430) (lf 1433745) (lf 1433745)) (node (lf 16711868569) (lf 1004423673115541524) (lf 16711868569) (lf 16711868569)) (node (lf 138555110105316) (lf 8560027921910960783380) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3691175955) (lf 1597536) (lf 3691175955) (lf 3691175955)) (node (lf 16711622839) (lf 7600878309163263246382) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 107764085678130) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 7305676355290286866468) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 8560118010396182773810) (lf 7158066364012550996100)) (node (lf 8117414157133615939732) (lf 1116971880478933008) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466154191170060422) (lf 1080973869248675912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081641) (lf 8707493781512778776584) (lf 16712081641) (lf 16712081641))) (node (node (lf 2885787659) (lf 3260747) (lf 990900782826750022) (lf 2885787659)) (node (lf 15503646887) (lf 10469670940) (lf 15503646887) (lf 15503646887)) (node (lf 16107815056) (lf 1098953083654496264) (lf 16107815056) (lf 16107815056)) (node (lf 1657395039200723048) (lf 6272631652368769122316) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940489) (lf 3219847) (lf 9731940489) (lf 9731940489)) (node (lf 3825623077) (lf 622656) (lf 3825623077) (lf 3825623077)) (node (lf 121510733439131) (lf 107764958658596) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440393833) (lf 9002812830075578630164) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450345598996) (lf 109956263641123) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7010609527555859234970) (lf 1116988373153349678) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 1004418177973239864) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 7305739405685070168100) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 9002902918560800620594) (lf 13221798021)) (node (lf 1319055) (lf 109961363914776) (lf 1319055) (lf 1319055)) (node (lf 13490495625) (lf 138546787385420) (lf 13490495625) (lf 13490495625)) (node (lf 15906726091) (lf 7305649318299359805448) (lf 15906726091) (lf 15906726091))) (node (node (lf 42332338626571) (lf 3490133) (lf 1099008064604766316) (lf 42332338626571)) (node (lf 12416491657) (lf 900805693824106524) (lf 12416491657) (lf 12416491657)) (node (lf 102158438020456222074355730) (lf 1004411577950584844) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974505) (lf 6936804511016068513804) (lf 1974505) (lf 1974505))) (node (node (lf 10134659219) (lf 89620398997528) (lf 10134659219) (lf 10134659219)) (node (lf 7852236837) (lf 688204) (lf 7852236837) (lf 7852236837)) (node (lf 68725987057755) (lf 1062954526426628132) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283577) (lf 8707709960891962720276) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12416393353) (lf 1080983770423492698) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021021) (lf 100062001266742) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 122608835657798) (lf 7047258149) (lf 7047258149)) (node (lf 974943) (lf 1044942876696182820) (lf 974943) (lf 974943)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 909834889216999480) (lf 13355901063)) (node (lf 6509830173) (lf 837753100017549336) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 981902372954128470) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845590604) (lf 882808890184925192) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 85771370446980) (lf 3490145) (lf 9003074072938827055186) (lf 85771370446980)) (node (lf 8633913991695749628042) (lf 100067235512366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 1004406080929234964) (lf 1761367) (lf 1761367)) (node (lf 16846315731) (lf 8560199054298754662412) (lf 16846315731) (lf 16846315731))) (node (node (lf 5704458261) (lf 524323) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925158) (lf 16107044948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718491165) (lf 1004423674323501094) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599003) (lf 8707773011286746021908) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 702640712344371216) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 6443073600) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 134153572876383) (lf 7449944167) (lf 7449944167)) (node (lf 1958079) (lf 8707854084876131860516) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 882803394908405802) (lf 1204357)) (node (lf 88521223348365) (lf 79170474868752) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 1117024657037197376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 1062977068226936936) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 84122371432581) (lf 3522881) (lf 1044942878306795580) (lf 84122371432581)) (node (lf 1351717) (lf 981868288093667352) (lf 1351717) (lf 1351717)) (node (lf 13893197967) (lf 1004406080123928584) (lf 13893197967) (lf 13893197967)) (node (lf 16040943823) (lf 6567707499954620760076) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143082815497) (lf 3482023) (lf 18143082815497) (lf 18143082815497)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 16644751512) (lf 1062930883168428052) (lf 16644751512) (lf 16644751512)) (node (lf 7986667575) (lf 8707610881700160389140) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893319) (lf 16644595832) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 927837185984954414) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348640) (lf 1004423675128807474) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067245805) (lf 6789203550022498926628) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 8560136024794692288562) (lf 2483101701)) (node (lf 270363) (lf 6715317487938654404632) (lf 270363) (lf 270363)) (node (lf 180326886875206) (lf 981897974504865868) (lf 180326886875206) (lf 180326886875206)) (node (lf 1925227) (lf 6272559592575707807752) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3359055) (lf 990902981850005578) (lf 5033517067)) (node (lf 12416508069) (lf 131951865233436) (lf 12416508069) (lf 12416508069)) (node (lf 50033618231379) (lf 1004384090159480844) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194349) (lf 882795696313630732) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187981) (lf 3359103) (lf 1187981) (lf 1187981)) (node (lf 4094058517) (lf 14630469696) (lf 4094058517) (lf 4094058517)) (node (lf 138003407855819) (lf 891802892548751396) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515448) (lf 7453313349478921994260) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84122774184073) (lf 119859854393420) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 100060658925622) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 107764958855228) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 9002839860469435924516) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1543577607) (lf 3440927) (lf 8560235103986494619698) (lf 1543577607)) (node (lf 1269903) (lf 10201333784) (lf 1269903) (lf 1269903)) (node (lf 15638012041) (lf 963883576398102606) (lf 15638012041) (lf 15638012041)) (node (lf 16846250187) (lf 8707601867903835865096) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887580933094851559428) (lf 3490135) (lf 9003002008747719229510) (lf 9887580933094851559428)) (node (lf 1908873) (lf 85768350040092) (lf 1908873) (lf 1908873)) (node (lf 981902380672499858) (lf 1062972117002059788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679219) (lf 8117414146134136815628) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 10469531676) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 16107044940) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 1099000915631702052) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018089) (lf 945863683820109844) (lf 17249018089) (lf 17249018089))) (node (node (lf 3959660571) (lf 138551552344160) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198940) (lf 102260219052090) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906709733) (lf 115461875032146) (lf 15906709733) (lf 15906709733)) (node (lf 2105591) (lf 8117459195324550135844) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13745036271623) (lf 3309867) (lf 1062957276547874872) (lf 13745036271623)) (node (lf 4362346513) (lf 83568521379864) (lf 4362346513) (lf 4362346513)) (node (lf 981897982089117834) (lf 1135026961187078234) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399416036) (lf 909834885995773960) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301739535) (lf 3195235) (lf 9003074085033454960744) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 11677564974) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248573974) (lf 891794094777950228) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727597867093) (lf 9003001976861882023948) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321931657349) (lf 13423370312) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726917660) (lf 1004406082405629994) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16846250203) (lf 8707854076080038838292) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025421) (lf 9664200720) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 113255335444544) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1062972120894373958) (lf 6912794663) (lf 6912794663)) (node (lf 8658067569) (lf 9003074047650059616292) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 891820489767960618) (lf 1204359)) (node (lf 121506840682637) (lf 1116971880478670864) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393167559) (lf 109957605851208) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044872) (lf 1099008059235991647) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10268844169) (lf 3227975) (lf 9002902924058358759484) (lf 10268844169)) (node (lf 1368103) (lf 9298239960631389061144) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 891787499385962504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 7305577262904345001996) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971784712) (lf 3277173) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 102816619585683) (lf 12482871354) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 860278799299035172) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 9002776801278559600660) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 1080971124630487086) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 1135002771931004974) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 1098976173398679602) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 7453286336677250744356) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 945863685833375794) (lf 9463472261)) (node (lf 221207) (lf 7600761203478323494936) (lf 221207) (lf 221207)) (node (lf 1646791) (lf 136347495596108) (lf 1646791) (lf 1646791)) (node (lf 7315742763) (lf 882786899952041992) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3539279) (lf 990907379896516690) (lf 13624254603)) (node (lf 1368201) (lf 85767544635420) (lf 1368201) (lf 1368201)) (node (lf 63228026216531) (lf 1004393985764278284) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303419347177) (lf 8707601870102859120652) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 7852154901) (lf 16912449600) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956933029675210) (lf 1004413778584485924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 8707691946493453205524) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416393367) (lf 1080977173353726030) (lf 12416393367) (lf 12416393367)) (node (lf 68723839311931) (lf 981884780365217846) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 1004413780195098684) (lf 1925315) (lf 1925315)) (node (lf 9335178535360133824700) (lf 8117414159328276348964) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 9003074055346641010738) (lf 4765048839)) (node (lf 1564823) (lf 783709902341521432) (lf 1564823) (lf 1564823)) (node (lf 43435877294091) (lf 117654187327572) (lf 43435877294091) (lf 43435877294091)) (node (lf 1941613) (lf 6936777487219280986120) (lf 1941613) (lf 1941613))) (node (node (lf 9887797112474035109892) (lf 3178845) (lf 9002956974950468698186) (lf 9887797112474035109892)) (node (lf 10994736874783047434250) (lf 85768350105628) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045651) (lf 860277698713649172) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332403) (lf 909834886264209420) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161436819) (lf 11678277678) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 117661569302606) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057749) (lf 1004403883113906214) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 1098986071150985236) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361555) (lf 5756068777307456864272) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 1135009369000935482) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 127556503011391) (lf 16443613413) (lf 16443613413)) (node (lf 2056439) (lf 8117477209723059650596) (lf 2056439) (lf 2056439)))) (node (node (node (lf 40133315338245) (lf 3506479) (lf 9002920936257845018680) (lf 40133315338245)) (node (lf 10805813393) (lf 1080947480969347096) (lf 10805813393) (lf 10805813393)) (node (lf 59929625469003) (lf 122605479125012) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371817700) (lf 1062957273326649352) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731956875) (lf 3211625) (lf 9731956875) (lf 9731956875)) (node (lf 16040452267) (lf 11677728814) (lf 16040452267) (lf 16040452267)) (node (lf 16577650887) (lf 909808493555867668) (lf 16577650887) (lf 16577650887)) (node (lf 112434676557187077582389332) (lf 6567779561946705330196) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83572884127876) (lf 1597524) (lf 83572884127876) (lf 83572884127876)) (node (lf 35737953558553) (lf 136354072559706) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 891817740988891178) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727732084829) (lf 9003074038853966594068) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51131384569877) (lf 9664364560) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 119852807913536) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1004423676739420234) (lf 15638257831) (lf 15638257831)) (node (lf 8658034785) (lf 882806693174902822) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 90119) (lf 17249050873) (lf 945863685028069414) (lf 90119)) (node (lf 85837127663781805736230924) (lf 138548129792016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026930679425286276) (lf 117654187327552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 1099000918181838922) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143286557491204) (lf 3391803) (lf 8707908139066776682552) (lf 9740205143286557491204)) (node (lf 319523) (lf 83569326784536) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 666607518017028104) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 8560280116893024223240) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3244397) (lf 13892706443) (lf 13892706443)) (node (lf 131403384971431) (lf 109963377180726) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 945837291984273428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138555110105330) (lf 7453223277486374420500) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1677910023) (lf 786467) (lf 1677910023) (lf 1677910023)) (node (lf 8120639513) (lf 136355548954736) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 1004406082942500914) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 8707610890496253411364) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597579) (lf 3211529) (lf 6936804531906789441586) (lf 1597579)) (node (lf 121508719730829) (lf 79171280338960) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489772093634) (lf 1117002666804412488) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803301) (lf 882782501905465352) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3162443) (lf 8707908141265799938108) (lf 1138699)) (node (lf 11745419399) (lf 109961632350236) (lf 11745419399) (lf 11745419399)) (node (lf 16107815112) (lf 1004423672310235144) (lf 16107815112) (lf 16107815112)) (node (lf 13577380161132323242088) (lf 8707529812508821061644) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956873) (lf 3506553) (lf 9731956873) (lf 9731956873)) (node (lf 1089973376418857106) (lf 136351925076026) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357895706) (lf 1004403882979688484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 7453286327881157722132) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 1080971125435793466) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 927837187193028654) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 122608701341752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653533) (lf 9002812838871671652388) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 7748524321546269409330) (lf 13221601413)) (node (lf 86441664369572614215221262) (lf 95667712540696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638012101) (lf 1135026961187029068) (lf 15638012101) (lf 15638012101)) (node (lf 7181262891) (lf 6789140484234552836104) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3342675) (lf 1098999268511744092) (lf 13624500363)) (node (lf 1515685) (lf 900805692481929244) (lf 1515685) (lf 1515685)) (node (lf 102157552558725185994768402) (lf 107764958461964) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974509) (lf 7305712370893166362636) (lf 1974509) (lf 1974509))) (node (node (lf 5570224147) (lf 10939990040) (lf 5570224147) (lf 5570224147)) (node (lf 7852204069) (lf 136352864600136) (lf 7852204069) (lf 7852204069)) (node (lf 1810525) (lf 1004423674189283364) (lf 1810525) (lf 1810525)) (node (lf 16712130745) (lf 7748479269057321205780) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393365) (lf 1080981571400237142) (lf 12416393365) (lf 12416393365)) (node (lf 8389140541) (lf 100061195894838) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 1099000917242314812) (lf 1876069) (lf 1876069)) (node (lf 1007735) (lf 909834887874822180) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 8707709980683172020280) (lf 11208351879)) (node (lf 2214830105) (lf 8855256894083166552088) (lf 2214830105) (lf 2214830105)) (node (lf 99739700883462732043010058) (lf 136347495694420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314408036) (lf 9002812823478508863496) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 702640716170477700) (lf 3408225) (lf 8707854110164899299410) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 9298140883638609985564) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12544308438262509879316) (lf 1004396185324437524) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662515) (lf 1098986070614114316) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704425491) (lf 12483584058) (lf 5704425491) (lf 5704425491)) (node (lf 135801968418967) (lf 14362001492) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718556749) (lf 1004411579695415334) (lf 68725718556749) (lf 68725718556749)) (node (lf 8255135803) (lf 7748542319452104507412) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 9297843639466133225488) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1117002666804314176) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 129755526299743) (lf 15369543845) (lf 15369543845)) (node (lf 2023647) (lf 8707809048879858073636) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 9003056034351061729318) (lf 77978150488493595035746308)) (node (lf 103914386186381) (lf 837748699823554576) (lf 103914386186381) (lf 103914386186381)) (node (lf 47834058006599) (lf 131948912312384) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243913) (lf 1099000918718709842) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731907719) (lf 3440961) (lf 909834889485434940) (lf 9731907719)) (node (lf 1368227) (lf 83569326850072) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339913230) (lf 1004392885984198664) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 9003074032256896827400) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1974447) (lf 117659958689846) (lf 1974447) (lf 1974447)) (node (lf 16711753881) (lf 1044940126843371540) (lf 16711753881) (lf 16711753881)) (node (lf 2023543) (lf 8707601874500905631764) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 16107724912) (lf 5838659603) (lf 5838659603)) (node (lf 136901614297241) (lf 819750796135940142) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 122608701292594) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658288700) (lf 8117333094534983532580) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1089541) (lf 3178765) (lf 9002839868166017318962) (lf 1089541)) (node (lf 8117414157133615939724) (lf 1134986279256850448) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 1117002666804510792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145161) (lf 9002641686692668473352) (lf 16175145161) (lf 16175145161))) (node (node (lf 5033271307) (lf 3293515) (lf 1044943978355294278) (lf 5033271307)) (node (lf 15503515783) (lf 117658213859356) (lf 15503515783) (lf 15503515783)) (node (lf 131955221397648) (lf 1099000913752653832) (lf 131955221397648) (lf 131955221397648)) (node (lf 1657395039200706664) (lf 6567779557548658819084) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731940489) (lf 3375485) (lf 9731940489) (lf 9731940489)) (node (lf 3825623061) (lf 13825065024) (lf 3825623061) (lf 3825623061)) (node (lf 138003542139083) (lf 107763146154020) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440295481) (lf 6936804515414115024916) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330428896601853558792) (lf 109956800512035) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029098) (lf 9298276001523035996206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 1004423675531460664) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 8117396144929766834212) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7231862348606289805445) (lf 3490077) (lf 7748542335944778924082) (lf 7231862348606289805445)) (node (lf 1564833) (lf 10201169944) (lf 1564833) (lf 1564833)) (node (lf 128106595131529) (lf 1135043453861691468) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 7453223270889304653832) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143932939) (lf 3359063) (lf 9002920943954426413126) (lf 42333143932939)) (node (lf 15637880997) (lf 9298059818845317169180) (lf 15637880997) (lf 15637880997)) (node (lf 133605361377491) (lf 1004413776973873164) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105585) (lf 882806691430072332) (lf 2105585) (lf 2105585))) (node (node (lf 10403094675) (lf 1080971123154092056) (lf 10403094675) (lf 10403094675)) (node (lf 7852236821) (lf 14362001484) (lf 7852236821) (lf 7852236821)) (node (lf 53332555816989) (lf 1062939679261450276) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114409) (lf 9002857866071852417044) (lf 16712114409) (lf 16712114409))) (node (node (lf 6789122479188201341064) (lf 1135026965952036954) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685099164) (lf 981884780768084022) (lf 12685099164) (lf 12685099164)) (node (lf 7852630117) (lf 111063829307466) (lf 7852630117) (lf 7852630117)) (node (lf 909407) (lf 1062957275205697572) (lf 909407) (lf 909407)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 945863686236028984) (lf 13356032135)) (node (lf 2214797329) (lf 9297996766251510611992) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 1080981565830070358) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358860) (lf 8117414143935113560072) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 85771571798148) (lf 3514795) (lf 8707908158857985982556) (lf 85771571798148)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 107764958527508) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315699) (lf 8117513225325939146764) (lf 16846315699) (lf 16846315699))) (node (node (lf 5704491029) (lf 1335360) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 16643981396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105181121531399715726983244) (lf 1062972118746890278) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980598971) (lf 9002920916466635718676) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 9297861653864642740240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 131948912148544) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7986815079) (lf 134155385471092) (lf 7986815079) (lf 7986815079)) (node (lf 9445859000902036996286) (lf 9003001990056021557284) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 9002812842170206535722) (lf 1335429)) (node (lf 103914654638229) (lf 963849490866372624) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217785703672605851654) (lf 1135043453861691456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044900) (lf 1099005865245966440) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731907717) (lf 3547567) (lf 1062957276816310332) (lf 9731907717)) (node (lf 1315106069256880132) (lf 9298140881439586730008) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040714439) (lf 107764958429192) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 6789068428839538032652) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035172900632860393480) (lf 3506545) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3959873587) (lf 138550679928886) (lf 3959873587) (lf 3959873587)) (node (lf 136353804779672) (lf 1062972117538930708) (lf 136353804779672) (lf 136353804779672)) (node (lf 16712130803) (lf 9002758786880050085908) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282175639) (lf 16912769148) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 95663149285422) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 1062972119552196658) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245789) (lf 6936777502612443775012) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 9002857882564526833714) (lf 1409392645)) (node (lf 270359) (lf 702645109048705048) (lf 270359) (lf 270359)) (node (lf 13490512069) (lf 117653516222540) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 6567707497755597504520) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3408207) (lf 1044946177378549834) (lf 9597722763)) (node (lf 11208532105) (lf 136349911810076) (lf 11208532105) (lf 11208532105)) (node (lf 63227757764691) (lf 860277698176778252) (lf 63227757764691) (lf 63227757764691)) (node (lf 16175194345) (lf 7748371178268217606156) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715081) (lf 3383707) (lf 10805715081) (lf 10805715081)) (node (lf 7852236851) (lf 786496) (lf 7852236851) (lf 7852236851)) (node (lf 120410684874907) (lf 1004411579561197604) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872496543863466164280) (lf 7748461254658811691028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101715094462613) (lf 6443073571) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 927841584031465526) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 107764756766780) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131196) (lf 882808892063973412) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3473695) (lf 8560280139982768406578) (lf 2617319431)) (node (lf 1564827) (lf 131951596797976) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 981897974907617358) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 9002749773083725561864) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000833945388945089052676) (lf 3359067) (lf 9003074066341757288518) (lf 81000833945388945089052676)) (node (lf 1044936279761125512) (lf 1134992876326453276) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1089988771729391762) (lf 1098983321835044876) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896979) (lf 8560136003903971360780) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 16643981388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398229021) (lf 860285396503117862) (lf 51133398229021) (lf 51133398229021)) (node (lf 141303956185273) (lf 990899680093896724) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 1117024662070427760) (lf 6107144219) (lf 6107144219)) (node (lf 16912982172) (lf 981886979388473402) (lf 16912982172) (lf 16912982172)) (node (lf 16443580645) (lf 122609640964178) (lf 16443580645) (lf 16443580645)) (node (lf 2105583) (lf 8707755005684329529380) (lf 2105583) (lf 2105583)))) (node (node (node (lf 40133315338247) (lf 3326251) (lf 1098986073566904376) (lf 40133315338247)) (node (lf 6509830161) (lf 963853888912883736) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 9298276025712291807322) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 945863683014803464) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723147) (lf 3309923) (lf 5301723147) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 113261375242286) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134471) (lf 891817739512496148) (lf 14430134471) (lf 14430134471)) (node (lf 8389599349) (lf 8707908114877520871436) (lf 8389599349) (lf 8389599349))) (node (node (lf 702645114753925252) (lf 1335372) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362543159) (lf 136353804124246) (lf 4362543159) (lf 4362543159)) (node (lf 139103053766813) (lf 107764958707754) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 9003001981259928535060) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129505521677) (lf 109960827043856) (lf 51129505521677) (lf 51129505521677)) (node (lf 680003) (lf 113256140750912) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1098987173548294214) (lf 16040927463) (lf 16040927463)) (node (lf 8658067553) (lf 6936777503711955402790) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1044942877098836010) (lf 1335431)) (node (lf 121508719763613) (lf 1134986279256588304) (lf 121508719763613) (lf 121508719763613)) (node (lf 127007486189767) (lf 1117002666804346952) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860028488) (lf 1099008066416705644) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 110511187435657) (lf 3260743) (lf 9002920938456868274236) (lf 110511187435657)) (node (lf 30239724199943) (lf 95667980976156) (lf 30239724199943) (lf 30239724199943)) (node (lf 16174932169) (lf 1004411577682149384) (lf 16174932169) (lf 16174932169)) (node (lf 8855513644349823500462) (lf 7453151215494289850380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1224996691971768328) (lf 3252619) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 133603213631667) (lf 12482936890) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 1004393987374891044) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880279) (lf 6789203541226405904404) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 1135014320159031342) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 900815588086579246) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645)) (node (lf 139105067049149) (lf 7748434241857140441124) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 990899682107162674) (lf 10000343173)) (node (lf 221199) (lf 702645110390882328) (lf 221199) (lf 221199)) (node (lf 13490512009) (lf 138546787287116) (lf 13490512009) (lf 13490512009)) (node (lf 7449960523) (lf 8707529810309797806088) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3162451) (lf 1044950575425060946) (lf 11476787339)) (node (lf 1908903) (lf 981870486714056732) (lf 1908903) (lf 1908903)) (node (lf 50033618214931) (lf 860280996711710732) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175177961) (lf 9002749775282748817420) (lf 16175177961) (lf 16175177961))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 4094107685) (lf 13422395464) (lf 4094107685) (lf 4094107685)) (node (lf 8191345281055680184474) (lf 945860936114782244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130805) (lf 9002839851673342902292) (lf 16712130805) (lf 16712130805))) (node (node (lf 88520954912905) (lf 1135020368882270286) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094124061) (lf 100062001102902) (lf 4094124061) (lf 4094124061)) (node (lf 1925283) (lf 1004418178241675324) (lf 1925283) (lf 1925283)) (node (lf 9445872510601273245884) (lf 8560136017098110894116) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 882808893406150712) (lf 9597689991)) (node (lf 1826967) (lf 9150368770466037219352) (lf 1826967) (lf 1826967)) (node (lf 58829979623499) (lf 119853210615892) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129722712141) (lf 882803392626704392) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9887797112474236461060) (lf 3277149) (lf 8560280153176907939914) (lf 9887797112474236461060)) (node (lf 10994736881380117200906) (lf 1080949679992766492) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995624981) (lf 738671709124853780) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 945863683283238924) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 119860592590926) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767837) (lf 860290894061338662) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 7453376399873705295892) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 83572547584016) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 981886979791339578) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 127556503724136) (lf 15906676933) (lf 15906676933)) (node (lf 2056431) (lf 8560199067492894195748) (lf 2056431) (lf 2056431)))) (node (node (node (lf 40133852274697) (lf 3359031) (lf 8560235107285029503032) (lf 40133852274697)) (node (lf 10805780625) (lf 1116976278525181976) (lf 10805780625) (lf 10805780625)) (node (lf 51132458688525) (lf 122606687084582) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554573168868) (lf 1098986070345678856) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9731956871) (lf 3309929) (lf 9731956871) (lf 9731956871)) (node (lf 11745419407) (lf 136351119769646) (lf 11745419407) (lf 11745419407)) (node (lf 14430036119) (lf 909832138022010900) (lf 14430036119) (lf 14430036119)) (node (lf 139104933028083) (lf 6789140490831622602772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771907383428) (lf 14362632278) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023607) (lf 138553095848026) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 909832139498405930) (lf 138553297944732) (lf 138553297944732)) (node (lf 70926889558109) (lf 6272640672762163413028) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51131384569869) (lf 119856431841296) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 6443139136) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1044946177043005514) (lf 16040911047) (lf 16040911047)) (node (lf 8658034753) (lf 9002839861568947552294) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 155655) (lf 17249050865) (lf 1098986072358944806) (lf 155655)) (node (lf 86322065875085) (lf 783705504295010320) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 1135024762163740736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 1004423677276291154) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205143287027277830) (lf 3350935) (lf 9003056044246666379320) (lf 9740205143287027277830)) (node (lf 352291) (lf 1116976278525280280) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 1004384089891045384) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 9003001974662858768392) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3309933) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 12214435894) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711868617) (lf 1004418175557320724) (lf 16711868617) (lf 16711868617)) (node (lf 136355885498596) (lf 7748371182666264117268) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3691192343) (lf 1335392) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 138554572243056) (lf 66524816023577) (lf 66524816023577)) (node (lf 778327) (lf 107764085415986) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 9002758795676143108132) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335443) (lf 3227913) (lf 882806693980209202) (lf 1335443)) (node (lf 6936696433977169445004) (lf 963849491537641488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7896134315035445444742) (lf 1135017065582329928) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 8117197971152999383048) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1006739467) (lf 3195211) (lf 9003056046445689634876) (lf 1006739467)) (node (lf 15503581351) (lf 10469605404) (lf 15503581351) (lf 15503581351)) (node (lf 13826064528) (lf 1044909887320743944) (lf 13826064528) (lf 13826064528)) (node (lf 1657386792662171752) (lf 9002677717688710758412) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187983) (lf 3539321) (lf 1187983) (lf 1187983)) (node (lf 8929061901273685835922) (lf 138550948364346) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 860290893927120932) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 8560090972305744085012) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759285257) (lf 1135014320964337722) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109979) (lf 9150512897748741242926) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 1004411580903374904) (lf 1892581) (lf 1892581)) (node (lf 141304224653501) (lf 6936804524210208047140) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 8117459203021131530290) (lf 11074183301)) (node (lf 1319067) (lf 100065759117336) (lf 1319067) (lf 1319067)) (node (lf 13490495625) (lf 131948912312396) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 6936714436824497684488) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 1062977068562481256) (lf 7453250302387237781643)) (node (lf 1351817) (lf 900805693018800156) (lf 1351817) (lf 1351817)) (node (lf 102158438002440724053245970) (lf 107761535541260) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952553) (lf 8117369110137863028748) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570256915) (lf 13087473688) (lf 5570256915) (lf 5570256915)) (node (lf 7852204053) (lf 138551887888456) (lf 7852204053) (lf 7852204053)) (node (lf 53332555817045) (lf 1044940127917113380) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956283625) (lf 8117414150532183326740) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805780617) (lf 1135024766928781398) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311901) (lf 100062001201206) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 108864806051910) (lf 7315726437) (lf 7315726437)) (node (lf 1007727) (lf 945863684893851684) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 9002857885863061717048) (lf 13355835527)) (node (lf 2214830097) (lf 9150404799263056248856) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 138546787385428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429734148749317144652) (lf 882806691161636872) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 79174300680324) (lf 3440993) (lf 8707908153360427843666) (lf 79174300680324)) (node (lf 1053937981793255562) (lf 1134992876326617116) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1531287650685304852) (lf 1004400583371014164) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577880275) (lf 8117459182130410602508) (lf 16577880275) (lf 16577880275))) (node (node (lf 1946361877) (lf 12482797626) (lf 1946361877) (lf 1946361877)) (node (lf 135801968320663) (lf 14630469716) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995575837) (lf 1004413778718703654) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980599027) (lf 8117477200926966628372) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 85771570872336) (lf 12550627467) (lf 12550627467)) (node (lf 11806208975238779568160) (lf 1135017065582231616) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9003074085041038983332) (lf 129757338959980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2023615) (lf 9002956954059747770404) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 9003074048749571244070) (lf 1106053)) (node (lf 121506572230797) (lf 900799095143661584) (lf 121506572230797) (lf 121506572230797)) (node (lf 47833655336967) (lf 136347495694400) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500755017) (lf 1062972122370768988) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10268778631) (lf 3473729) (lf 945863686504464444) (lf 10268778631)) (node (lf 1400995) (lf 1080947480969510936) (lf 1400995) (lf 1400995)) (node (lf 13893198023) (lf 1004393985495842824) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 6051198665889813790732) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 1974417) (lf 12214599734) (lf 1974417) (lf 1974417)) (node (lf 16644751560) (lf 1044916484390510612) (lf 16644751560) (lf 16644751560)) (node (lf 8121147479) (lf 9002749779680795328532) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 16643981347) (lf 5838921751) (lf 5838921751)) (node (lf 16711622809) (lf 7600896323561772761134) (lf 16711622809) (lf 16711622809)) (node (lf 1827023) (lf 1004411580500721714) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672121417788) (lf 8560054952304818077732) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 872488965) (lf 3195149) (lf 882808893003497522) (lf 872488965)) (node (lf 8117414155484147122316) (lf 9298275985030361579536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646665) (lf 1135017065582428232) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 6051198663690790535176) (lf 16712016073) (lf 16712016073))) (node (node (lf 2885902347) (lf 3342667) (lf 1062958376864809030) (lf 2885902347)) (node (lf 8486322024707295297670) (lf 119857237147676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16107765904) (lf 860268902083624972) (lf 16107765904) (lf 16107765904)) (node (lf 132507192107241) (lf 6789140486433576091660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 7852204083) (lf 688192) (lf 7852204083) (lf 7852204083)) (node (lf 121510733373595) (lf 122608701177892) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926621122665) (lf 882806691966943252) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345598984) (lf 5637767203) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 837769590544482358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 1062972119954849848) (lf 1876131) (lf 1876131)) (node (lf 139104664395965) (lf 8560118002699601379364) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1105927) (lf 3522845) (lf 8560199075189475590194) (lf 1105927)) (node (lf 1826977) (lf 113259898847256) (lf 1826977) (lf 1826977)) (node (lf 1908937) (lf 113256140800078) (lf 1908937) (lf 1908937)) (node (lf 16040943819) (lf 8117306057544056471560) (lf 16040943819) (lf 16040943819))) (node (node (lf 42332338626565) (lf 3408215) (lf 8560235114981610897478) (lf 42332338626565)) (node (lf 1515657) (lf 85767544733724) (lf 1515657) (lf 1515657)) (node (lf 133605361344659) (lf 1004418175020449804) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 9002839847275296391180) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 10469269532) (lf 12013707411) (lf 12013707411)) (node (lf 7852040213) (lf 14630469708) (lf 7852040213) (lf 7852040213)) (node (lf 51133398294605) (lf 1062972118612672548) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905641238713) (lf 891820488291565588) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 131954482479200) (lf 1269787) (lf 1269787)) (node (lf 16912982202) (lf 9298140897932261146678) (lf 16912982202) (lf 16912982202)) (node (lf 7315693605) (lf 111063828521034) (lf 7315693605) (lf 7315693605)) (node (lf 115457138689183988937637950) (lf 1098986072224727076) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 990899682509815864) (lf 7305658333200028598407)) (node (lf 4362346521) (lf 83567984508952) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 1135024762163822678) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091627) (lf 8707709954294892953608) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3539297) (lf 9003056064037875679324) (lf 1171471)) (node (lf 25841409253391) (lf 11677466670) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 107762072412180) (lf 47834326425623) (lf 47834326425623)) (node (lf 16309182643) (lf 9002956940865608237068) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980732527781374738436) (lf 548928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 16912449620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105180088500219139439820828) (lf 1098983323579875366) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16846315739) (lf 8560235087493820203028) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 95667175669776) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705568800) (lf 136347495530560) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 1004418178912763974) (lf 7047274567) (lf 7047274567)) (node (lf 2105473) (lf 8707908128071660404772) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 6936804527508742930474) (lf 1597573)) (node (lf 121506840682645) (lf 981863889644290064) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 109956800544840) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 1099005860212703327) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10268778629) (lf 3162439) (lf 1098986073835339836) (lf 10268778629)) (node (lf 15369281669) (lf 1080947480969609240) (lf 15369281669) (lf 15369281669)) (node (lf 13893165199) (lf 107761267105800) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 6936642381429482881036) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224988445433233416) (lf 3539313) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3691405331) (lf 12482773050) (lf 3691405331) (lf 3691405331)) (node (lf 136353804779672) (lf 1098983322371915796) (lf 136353804779672) (lf 136353804779672)) (node (lf 16712130791) (lf 8560054943508725055508) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429659287) (lf 16913031292) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 95663954591790) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 1098976173398417458) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245757) (lf 882803394505752612) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 891820490304831538) (lf 2483134469)) (node (lf 270351) (lf 7379400274593406222360) (lf 270351) (lf 270351)) (node (lf 13490512069) (lf 119852807913548) (lf 13490512069) (lf 13490512069)) (node (lf 8255283307) (lf 6789068426640514777096) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403029131) (lf 3457359) (lf 1062960575888064586) (lf 10403029131)) (node (lf 15637733541) (lf 138548935098396) (lf 15637733541) (lf 15637733541)) (node (lf 47834460741651) (lf 738667311078342668) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194345) (lf 8117306059743079727116) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187977) (lf 3408255) (lf 1187977) (lf 1187977)) (node (lf 3422855189) (lf 16107044928) (lf 3422855189) (lf 3422855189)) (node (lf 138003407855771) (lf 909832139095752740) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259417144) (lf 8117396136133673811988) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268893333) (lf 13087014988) (lf 10268893333) (lf 10268893333)) (node (lf 4362575931) (lf 100061195796534) (lf 4362575931) (lf 4362575931)) (node (lf 1892515) (lf 122608701374524) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345000124) (lf 7305757420083579682852) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3490079) (lf 9003001997752602951730) (lf 4764803079)) (node (lf 1826971) (lf 136349643374616) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 1117005965339394126) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 882798994580127752) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797105876965343236) (lf 3391835) (lf 8117513259410799607882) (lf 9887797105876965343236)) (node (lf 1400875) (lf 927827291588378652) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 1098955282677751820) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896947) (lf 9002857861673805905932) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013756563) (lf 1080971123422527516) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 16912449612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 1004400584578973734) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018041) (lf 1044942875622440980) (lf 17249018041) (lf 17249018041))) (node (node (lf 3959644179) (lf 1135039060579942512) (lf 3959644179) (lf 3959644179)) (node (lf 1564735) (lf 102261024358458) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 120959433171036) (lf 15638241477) (lf 15638241477)) (node (lf 2105567) (lf 9002902910864219226148) (lf 2105567) (lf 2105567)))) (node (node (node (lf 40133852209159) (lf 3359023) (lf 9002902921859335503928) (lf 40133852209159)) (node (lf 6510092321) (lf 981868287690801176) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173196812426) (lf 1117024657037197408) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957302051044) (lf 990899679288590344) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301723143) (lf 3342691) (lf 5301723143) (lf 5301723143)) (node (lf 11745452199) (lf 11677630510) (lf 11745452199) (lf 11745452199)) (node (lf 16577650899) (lf 891794096455729172) (lf 16577650899) (lf 16577650899)) (node (lf 8121131093) (lf 9003056020057410568204) (lf 8121131093) (lf 8121131093))) (node (node (lf 702645114753925252) (lf 1597516) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825655833) (lf 14630518874) (lf 3825655833) (lf 3825655833)) (node (lf 16913244378) (lf 107763548807210) (lf 16913244378) (lf 16913244378)) (node (lf 16846119099) (lf 8707908119275567382548) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 9664299024) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 1135020364117164096) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1098987168514957382) (lf 16577798375) (lf 16577798375)) (node (lf 8658067521) (lf 882803394639970342) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 9002902914162754109482) (lf 1597575)) (node (lf 103914386137229) (lf 900799095412162576) (lf 103914386137229) (lf 103914386137229)) (node (lf 113812943986823) (lf 1135017065582264392) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803303) (lf 5460866824533992112136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13490069641) (lf 3293511) (lf 8560235109484052758588) (lf 13490069641)) (node (lf 10847144907794593103878) (lf 100066027552796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893181585) (lf 909832137216704520) (lf 13893181585) (lf 13893181585)) (node (lf 1974385) (lf 7748299120674179547148) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 3375481) (lf 79724190736521) (lf 79724190736521)) (node (lf 837769598262853778) (lf 119859250413626) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626072694859) (lf 860280998322323492) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880247) (lf 6936777493816350752788) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 1080971125167358006) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 95663954690094) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 1004406083345154104) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 8117369123332002562084) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 1044942877635706930) (lf 13221568645)) (node (lf 188431) (lf 702645111196188696) (lf 188431) (lf 188431)) (node (lf 15638012103) (lf 981902372551442508) (lf 15638012103) (lf 15638012103)) (node (lf 7449960491) (lf 9002677715489687502856) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 3195219) (lf 1098993770953605202) (lf 13624270987)) (node (lf 12416508041) (lf 85768349941788) (lf 12416508041) (lf 12416508041)) (node (lf 63227757748243) (lf 1004400582834143244) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175177961) (lf 6936723446222775697420) (lf 16175177961) (lf 16175177961))) (node (node (lf 1812111379) (lf 1335363) (lf 1812111379) (lf 1812111379)) (node (lf 4094107669) (lf 119860189937736) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956933029675162) (lf 945846088077295652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554745) (lf 882808890990231572) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101715631349909) (lf 131954482479188) (lf 101715631349909) (lf 101715631349909)) (node (lf 8389107771) (lf 1080963973643763766) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 1004423675799896124) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 8707709969688055742500) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 7453331383668640809016) (lf 10134560903)) (node (lf 1564815) (lf 819738699360550936) (lf 1564815) (lf 1564815)) (node (lf 58829979639883) (lf 1117012562409111636) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792478797) (lf 7453286321284087955464) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86321394720907) (lf 3342685) (lf 9003002010946742485066) (lf 86321394720907)) (node (lf 102816082649227) (lf 1134992876326518812) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 1004392886789505044) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 990899679557025804) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 13825212494) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057741) (lf 1004406082137194534) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615731) (lf 8117459186528457113620) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 684626312492679184) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 109956263641152) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 127556503011423) (lf 15906676901) (lf 15906676901)) (node (lf 2056415) (lf 8707773020082839044132) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9739988966106397196292) (lf 3424567) (lf 8560280143281303289912) (lf 9739988966106397196292)) (node (lf 88521156264080) (lf 1134990677303099416) (lf 88521156264080) (lf 88521156264080)) (node (lf 59928551710733) (lf 14966882367) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 8560199052099731406856) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3342697) (lf 11745239183) (lf 11745239183)) (node (lf 16040452263) (lf 138550143057966) (lf 16040452263) (lf 16040452263)) (node (lf 16577650839) (lf 909808494965243924) (lf 16577650839) (lf 16577650839)) (node (lf 139104933028069) (lf 6936714443421567451156) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85772108734596) (lf 14362894422) (lf 85772108734596) (lf 85772108734596)) (node (lf 66524279136281) (lf 16107044960) (lf 66524279136281) (lf 66524279136281)) (node (lf 16913244316) (lf 1044940128319766570) (lf 16913244316) (lf 16913244316)) (node (lf 70926889492541) (lf 6936723459416915230756) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85837127663781805736280084) (lf 9664462864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907571875973) (lf 131948912214080) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 1062972121162809418) (lf 16040911015) (lf 16040911015)) (node (lf 8657969249) (lf 882808892198191142) (lf 8657969249) (lf 8657969249)))))))
set_option maxRecDepth 524288 in
private def p35334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff426b45438b16150a29fc58b0a7d14f62c5853c8a83162c2a0510d87f64432911c3f92445487e1c6921ea3d70ff48f551cf851e473a8c4c291231145861f19160a47701148965239809244aa91bc22302f148d6473884592462112919c55b241948c61048260a45f16cc38148d391da234a43fc92310fd48b60328260a457077c1135005a00a401a914c2f9017a0b9a2fdc6030bf61d6a913c66f0ce2170a912c1e902fd488e03686050859488608381030055487e1f1871b032a0db290ec5831006165290dc3b9242d48663b585750f6d13561fe84d4a00b401426f8f10a42f1574906521589be42ea909c4df217948460f480fb04c1483e3fd85870a4612cc46a88d7126a24c447188cf0b2a08d4278484f84d623bc0ff8895109d483613b91fa8a4707643b284b30a45027604e920b84fa0732904c76d075916662c18598880f00fc20352078b1a143a902c68d0d16170a901c3e3032a0da2900c8e71243248c49051ff8b0609ac2ae8594a3fb1f4c3ed87b289ab1bbc26a4b25964a2ad226ac15b09a947ee2c188030b2a46541f64b2596720ee459243af87c20eba8fcc24704a207328fbc50909a147d631d80ab0b4a0b6c47b8875910e21d28f9c24f04ba07328f8d1e704f2094411551ef82a2135a8f6c58d0a2547ae2c5858d09a147a630185ff0fd9479e13c81cca3cb0ff40a884d4a3c71db41d7518d900e46328f0c3fd09a9477e2f7805723bb18648edc08523b323f4414c8e11051441e3f387e5220d475e07882f4a3ab1694150882111ed0ec61f083b0a3a70f843b683b0a3a3077c11651cf8cae031417442998516178c14c51c9815618ec06991c91dc5473634c86950b853b8e14380ab05b93b6e76f8edb1dc544c6055847f22613b6e23d8edaa397124423c51c990e220b28e3c3e10dc21b941d9513187e6191489891c2a18711f486151c587c21b8437283aca3870a1c05982dc90830a2c8e146c991c2210235bc6c90d6e1fb28e1c043053147063d787049087221c42151bf82da07fa8dec68707be03c417951bb8fee0faa8dcc5830ffe165a8dbc5cd0f0619aa8dac87110b546ce8cf88050fd946c61fc858f0b1a10b28d7c0b305b546b65a88661170546ae2e186fd0ce546a60ad84d886ab0f741aa519387b2464a8d3c0bb08e546960f081dd08e5468e4448877926a21da8d0c931109545268a488b2a33f1da43b385c281db193c34e40e981d20044076519d817611d211ec23d0231466e3b585750f71466605d8476a32f174c3258676a32b2244475c8ed11d5464e13b83eea3231d940ec8396a31f0f843ba918d8d161fb28c5c58b07c21ddc3f64405809210128c4c6ef02b60c8a118c6df0b861c5c383422f845e091c11851718b4a45c433551878be6016c20b5185852a460e041892b90ba20964958824a303010410f817ca2ff0694042517d8266039a8bdc76d0fd945e640387b2a2ef241442f51758d8a45ce3d88678a2e3240449488f0a2df18e43335169807645a28b6c63b0ccd45ae071820704260982482c91d120945a609580e6a2cf16bc2d482e6a2cb197430b516390c60a528b0c72503420db28adc0b722b5457e42d8294914b2294494885aa2bb00940088406a2b7006400880b5025a028c0de81b304c110262df85ab08111aee35d86af0fd9456637687770649455e13582450b2a214449a88e2a2ab1cec3a387eca2a701142025151908e23b4492417f8ed614fa0bcc17f002605e28a7c0b901c5453622786310cdb1d043a987ec8cd30fec8a6459d8cda1674334514d8cae031423a514581720bdc1735113829a052c1304867a28a219a3dec58f0d36126a3ddc7bb0fa21ef2437c29122252086410886ea29721b444fc8e1113d100e1fb8402a29324d4486489792522292407c80f112d451e44b9145925223e2438c92910e1450e010817ca283177420444038886100a461c19704c1206640c88c2a27f17bc20a513d805a44e247dc6191027204c47d48999026226289dc3f7080544e62f29124a26f22a448e88c0a26b0fdc203513387ee1022898c467103a21ca897c66b114a24a44804869925621a2896c5d707ee1114202512b87ee178420448ad829e05f240ec81d115944a61fb843b080d447e88f8eb30bae3ae2893c92910cd44961458298a24717c430c512182a205f288fc5d90bca3b8288ec8e91077244c41d511b84f60384114467d8336067c01546798cfa16a433c5119833a06640155117832606440154bc18ed6078429f4a7d81e2046a1f6c3d907d91c2e05e82f905d502560a78322811b023404a802a8e0b1c2c2d5870494cf299c53e838506f2297a53eca6717820ddc53e4a6787060dd41c08a66963f44541db8b1f1642151c58e5115965e2ccc2a38b34a227053c3728322a2230924128822ca21f41bc23e906aa21b07740f08476a21741ac23f9072a2131f643eb91078416085c130401f851a007c2da82aea20b092c129822c9f5b420c1a58faca2070d641c8429585060a52880c28d0b660c7415750ffa20243fc8818fc1065640d2880d10106820ca419e8fa4a2070cbc1a28f94a1ff43fc880d101066a0d2c7c951019f660cc481650ff9f4e409419c9066a1fb01940348260a1f7011420450f9808205f287bd0f721f200bc0198e8ea1f343dc71780371c3d43de01880350072388287ac27707d5) (ReplayFast.packedGroup 6 0x28a1b4c19906d14c46245930f916e23a2986c00501b5464618a9190a617053c18f51f5a3ea1e325d3c0f301e22e9a3c7c7f50f1d4c261fe83fb0a794c1e00d81749177214445d53058536248a981c84510954c060e281788b2f158c2cb52b5a56a11a297fc2dd00aa4bf640d8872a5f70ddc94c52f98fc21ee297bc04522814b061f092c0a5eb00f48dd802aa5e747d492152f1807e44ea977c845111a0fba976c60108554bae18582e6a5d3070c0bc52e78b5216e438352e5861e19e2971c5df22494b8646888e6a55f4abc24552df8baa1c1a96ec8d711c94b6e9309192a5b303cc08c48cd919a4b5e4718598811b076c0ee808ca5ab076c0ee802aa5a7061c0d752d186c20c8a429c83b10a522d646b88b4921b243435452cf83be474a966c2750b314b2e3e987db0f714b2641a8908a58f1c743f652c588ae4b0e344848aa5831dc41d792bf8dd21fb295ec68905e54aee0239124a573204c42e52b7a21a126a95ac81d10a94ace32a82eaa56303c4343883ea4df0f1c93752afa41e0462956c0f102314aae3f18308a5531fd49215287878e4a1a953c64d05c9230e2c688c2a54b246c44552a382e605c401548f391e6234427952a1808e0b5294fc07d02354a76409882ea53709dc1da91faa497492c354529984ea01f494bc599246a06ba481c81312054a56022913aa52701f408e9291a23a1662947c877106d4a3612c81cca5171d9422b8524a51303e4246528784d2158c8fd52858eee150a941c16903554a06389818f09e549fe0ca836ca4fb16ac191527b81e249da93cc04101c949de1f69261023149d692686a890932354424527386360da211ec19506dd080611e8200a4e31774200526f8fee0fb2936c1e10a8149ae302842aa4d345dc335526790ee0bca356c1eb0eee1502353c6ad0f821a9a932c26924c720041f65261907a224292fc27724bb200c1f6925b912223ac2cc525990060fb292bc8eb10f5495641d811aa4a7244435552518ed61502927c685081a1232926c893122d492e9088598a493211c4485247a48648464758914a41f22cc41b51f78d120bd23c7d2430f1e47d648d88e4a3bf49048ebd11d0235472e43a8856a377017402f8260a35f206c42a51ab848a23d241fc1190d5220fc48b518d81e6046a8c2c7f50ac6490a8b5ce2f09be39528abc15b0dde0c928a2c00f003605f289fc04122d543d614391f4a1870fec8e5493d87fa47da49dc5db235524e62c19156926f1c3c90749358862477a499c033230916563fd85949263162c90845238b0a148a497c47f218524a63b4918c92470f7c8eb491d87b246ea489c645235d23b61f8913e91c30a3c8a243ef87b20fba179c3df05e50b7614382dc85b70a1c16d446b87e611aa46cc27314f910461f88410882f0fc420b435787ba0d5a150c28505410a7e142829e85eb0f7c17a446787e6119a44ac3d921e90fae1ec83ea87d30f641f443e787b20f9a263c3f5098d104e1f88412882b0fc420a441987e21062261c3f50985132e1fa84ca898b0fd426245258b0a1492245c5890915214644a885091272254449483f912a20fa122c8ed0489232e47688ca909b23b442648b991da22e2451c8ed11b120f6476883c910f23b4451484791da211a006c887001921964438864906b221c41a482b910e20aa40dc8e1103520ce47088329223244c48848b7922622da43cc91310f1232649188c891a3248c468491b926224ba46bc93111ad231e49888c6916324c4458488592622212478c93511e1207e49a881e91ab24d446a48cd926a2332459c9351165220e49a888290fb24d443e490b9216246a46ec90b11b922a648e88a890632474418485992522162406c929101922f649488bc8f9f24ec3e748f7926e1f3a47ac93d0f9d23ce49c87ce91e324cc3e745a591e6169242cc8f10b49215e47b85a490ab23d42d2424590ae0912429c8550489214642c82449097214c122481f90a20912006c81f0019206e40d800c902f205c0064815902a0032408c81100192036406800c8b2f09ac2c1859711ca24c442581d303fe24bc3b1878d11c624d4441833b072d49160249132872f0f6c1cb44f18b0e13c2279c58709e512362c4848c88cb0fcc232446987e611a2231c3f308c513261fa84c8a487160c2ca45918b0616422c9c5830b2548a61479228a2830fdc8a052258b16489290ec277243948261f09208880f0fdc203417f8b1605fa8f1c3e123c547be1fe91eea48309d48dc51939006464a8e1c645238546961fd91a4a34f0fec8d351a98dde46a28ccc3fb233145661489158a3230f6c8c8519d87f646728c3c3f1230d10161fb8404a2a70fdc8a9523f808a44ca5e0c575178148f6024840286130f94184449b8b1e126a171c28f05c50b9e14782e685cb0a3c17250fb87f643ea29dc58b0a7510061fb840088f30fec23c447387f611ca238c3fb08e10256148809486d70f8c1b5436f87c60dba1b8c3e306e113461fe84d087670f841d943ad87c20eb21d5c3e107550abe14682ae85d30a3c174470b851e1c2a18fc291063d0c8e148832289b30ff426c44d387fa134a215c3f9085514162c6850486d30f8c1b4436d87c60db2193c291064d0c861488320864b0a4419242eb851e0baa216c3f9085910a61fc8428884b0fe4212442787f2109a23ac3fb08e911de1fd847689af)) (q (ReplayFast.packedGroup 6 0x41629a8c72526a151362d485a7091e10a4a25c01908e944be056863908fe44bc2335449806e00cc712544790d22172a22c52723dd510e3fe83eb288350ac399543f9a5650f69eb8d89066e33b2a1dc751238150e62ea86e30e9a1c1aa1bc13301d150d60a486dd099150ce3d594318bb61c22052c0a505d550be3a88706a85b1d44382542b9126249aa14c7fd284f1ccca12c92711260fbaa11c7fd07dd4f7e2d493dea7af4f5c69583e107c60c7c1908013284316ac8924b1586fa2c52a0fc01901cd50760f780e8a77700ec9dd541b8026008407254198042004c073541780aa069c03f53e78b564f9aa0ac6cb0c61504e14d807105a9504622884aea81f004c010813301c94f5e18983e107c64c2c9eb834f19d9503628e8468a2ef45dc333540b88624f6aa04c66719022422a03c08323b2185aa02c5cf00660a529e9c63b0c7235fc9e98dfca80732540178cc4a80317bc30b406180c24fba439c87310664e729ffc6e323c133861bd89f087af338415e83d6a7fb16e417553a18e9a18c2690c141028634849d08d3c9b9b02ac0568d7527a637321ebcce105620f5a8e1c6452396470a9e8c3e107c60f949dec2e5277a0b8a1ebd3d107ae4fee6ee85cb1a550f5e9e883d719c14fe643f884aa7ef16c433953f5829220329f1c5db27c54fce2d385b10ced4fc609693ef807a070c22880a2a7db06249a79151a2a206aa9f5c69f0c2d4fa6325919ca7cf16e433d53e58d8a12aa9edc05701090f5e9ed83d6a7c719cc9efc5b90e054f6e9ed8d2b1b124f7c1988337065637a46d98ced1b42176c3d693e2a78702ac9e1538f834a4e3a9f1c3e307ca1c2438285b3055e0e3c9f0c00f003605ea1ebc3d727b64f7e69583391b110f5e1eb93d6a7bb015c0d38084a7b70f841f183e506420c7c2d993d980360aba9ebc3e107c637a49d48d8887af0f5c6ee4de38156035a1ebc3d7057632526e3c8130c2d0f5e9e083d71b8d3206432829487af0f5c69546d78b620aba1ebc5ef0862015c1f893c10fd6097c1eb80331902378c14a86d710c621746ba882910264f4c041861709364f56087869f09554abe2f7843100ae216c431885d101e20a440988ed010a020c30b826d01e61a8495753d387c20f9436dc657018a0baa36bc5ef00ae0a2431d829510b6218c42e880f10b220a440988ed082e1b7436d86d7010a185c30c868526ae1fe446988f4a7a3110c67093b307ca0f8c2d382af001e44ea9e7c63b10b14f360079134a797004c89953c98b6211d2495c92b05294f1e44c8810a78b1214087869f09514f0e40d8862a7830f8c1f293bf8c0a01b415753bd8b62006415753bb8146006407253b98d9612929dbc0ad10c620cc06d53b5891e19a2208c5ef08214ece2218400a76302b406d53af8bc248fa9d6c881108f211c0d553ab88924e962eb8400a7430f841f1939382b61bbc19353758c9619ca896c049225935be48286649abb1b2c1884d5987c20f949c84d5587c20f949534d1b843e0f32670d3a119c235549d08d5d26ea346c12d83e10fb2093412a83e30fce4e4c6b782c9058e0b140e68d59079a299c11487af0eb535be3f083e10fb221041e685e3044a1eca6aec3e11ade0f3c6708d559aba0f841f18d549adf33849ba8d1b07c20f8c9d28d5d1aab0d341998d6f1aaa4ea63728320a74b4e8c1f0824d04aa1ec49ca53a38bbe21029d0d3a11ade0f8c1f0930b1aaa4e8c9d283e107994e969d083e307c24c2c6aa93751a36011c3f087d9224a177c9d282230f660f3a9d3d2c901b54e966b793a3866a35729d0d3751a364e7e0238298a73b02ac06d5375a6ea355419b8ce10656356419c8d6f07c607149cdc75107214e6611090f8a72f1eac382539584520f329c9c3e1079d4e4605c82e2a71f1ca41c8538d8cce167c30a538b886217bc02b8416a7134df416a53878d3e12ba9c2c3e506214e0e08784aea70313d48f2537f8bf210aa9bec5e126f7112c2035379826e028a9bbc44b22694dd61f083e306424c2c3728ce1069e35ba226c44d0bae101a9b9c6e323dd4dc688e92cca6df1a1c354536d878a24729b5c3db0ec623c293bc27324ed4da613b827514214afe37692bea6cf03e4961531184ea03cc9888598a6cb09c40d5884511ce16629b1c1eb0eee14fa049c0fb01fa00aa045c1dd03b6024c045802aa6c349841f7535f83a61d8c1cb52d7900622cc96b535d90064b329adc27525b14d66389818f06ad4d5e0c4870f09e1221644288f6a6ab1a1435451ada35a2dfa9a9c37f030e1c441ab5351834214129a7c70f0e652c360c3818916194d360ed8226a6973b6c49790b282ab05640aa8260a69329643308a54a68f126c2525345888e4bc29a1c7fb252f09c494b534184de0f143fb838107d54cfe1f081df04c14cf60ef83b0a5a701f496952d1a2024b4299dc2a306114ce631882d4a66f08548895335a61643fa999c04902f54cc6442888aa65f02e4996c64d05cd4b3e1e592cea4b309dc92c532b83be478a505c37514154ca63728706a37f07542a991bea64f094c91483b0921b23c4486420184ce20f44268200a64b447408c53238856126a429c85302314c8613a929102354c7e01d80e2a62f4c5c0f2831ea63b0154150531b80fa06ba98bd189262e0c8298cc65505d146161359184a62f1bb429f53158fb645641b65313807a) (q (ReplayFast.packedGroup 6 0x3a84482845d1d3617bc42c8639255d1176214842b09d613f422e848f1d39117624288bd112e1b4431c845d0a3611ac00484ca88bb32cc24b85770af21de4332869f095e09ec19c933f064a3a4a066c5ab0b5217142d3802d0026004400783f51ca2033443a845d1d4a3a3c75382830da2119c42d880f117a0d2c74b85a51d3a18e442c85ef1d3610ac275833909863a4c28d851d1c663a822d2c47708ea146c24284c31f1213ac2158e9a8b4317c402a829e88cf171414a445d8b5616a42e285a707ea119c7bd8f0d0da20a0c22e8f610862305c8af85ef101e21647c48459090a11d47b5445d8da210a4215848509d60ce4794829508ba216c7b588bd1c4211da22ec0ad05061b441fa829510b6225c45e85a10986117442c85f11e260d1419183591e751686232851b0a3a3dcc263ce3306963d2a233c5ab0b5217142d383f508ce131c78786d10b423c0c214842b289a12142758f050c7211fc7188c17135e22ac40e890b10322154261860f0a36147437d8f090ef215da2d0c6d107ea17bc21889ad182e11fc782847708ea146c2428f89113a226448588190b4a130c32f84eb0df61ca428744c7852a216c40784c70b423db423a848f090a3e247b145a1852a217c48288631066216c44b828307ea02b431c847f0b42392c2608468898f0a5442e881310be241442d828307ea1b442638e4b1c7a3902725c63908fe2164333860d182d390636882950696216c45e8f431eba10ac27584c30a362d2c2408f671c6715dc2bc83cb0649131e368829510b622f4407847708ea146c24284c90986001c275842b11da143c288834506460e3479844678b5217142d38e3310b60a547878efb0da205242338f0508ee11d4247851b090a3c0ca1a85ef0862015c45f88990829119e056863908fe305c2188f03085210ac24284eb08ce44dc2634e338b52169c1fa88bd1c663c3c77d86d105120524a1a84c70a3613ac23b842b1e0a3c0c0568057101938ce45e85a90b8a0fd4141829510c620cc7198f2b029250d42d0851b08ee3db2719c5c5052a21744098283112e0fd436883391c663c8c71ec5ef086221648b28c169c67169c214944d090a3c94718c0ad0c724022710c51b098521d61fa840f9c7a38bc71f8e1f0da20a0c2d585c506720d2c1a28e351c7238dc191832506b20e4c1cc8e311c6617c431d91cb1f1d03362d585a90b8a169c01680130022003c0a180cd0da23aac1a78e531c420d34723840f118a21d419d8e43064a0e4c1cc8f8f1c81103e1fa84c7099213ac28d842b08ee392c72685ef015a18e423f8c17135e103c8d74eab8b5617147558f7d069e1b440a18f81067616a42d38ec1117e230444c88a91f0a11fc7cd8475091e12147cc8f898bde10c402b84149f0b169c60b84311f3210a4a2684851f3602b431c84669d83131c26484eb0a3610ac23b8f991d823e6a7c0c33b1f453df62d385c5069e1b440a185ab0b520fd41a6834706460c947be88a1118a23fc26384c909d6146c21584771f0217bc2188057082a185c4d68c1708ae215c32e8fde9f030e4c7d58fb71faa3f441ac839908fe3e047c589af0be2470a7bec39306a221d44108eaf1efa0d647d88fa71f1e0e647c44f7d87263e147c78f7f07323df27c7c63b1dc53b0623f8431182d3aae36883f51d563b02757c5f126393aae1a7834d068e0c8c1928ebb1d623abc1a8835907323aa475582850be2015431d91d49d830cec1a78eac819b16ac2e2802d0026033475e8e2d1d820cdc7644f878bde10c430c4ec19d7a39661a18e591d9d39c609c82609cb30c8c1a883591d8217c402a82a1288e0a52066c1430b5600b400983f5019a3fcc74682830686422419b905b06920c8c19290a906a20d641cc900f204617c402a80ab054221a64348810819b16ac2e2802d0026033472a8843866e0d247328e71064a0e4c1cc91b51cb11686056847f101a035c03a8c16819b050c2d585a90b8a169c01680130022003c1fa85a11f0e11fc7f0847708ea513428d84851fae17bc2188057082a26b4450889d1086003440c80cd098a05bc27581a50a213e1e0a183f5182e26bc2188fd7085210ac247848509d63f84056863908ce22bc455800d103201542638f870dba3e942428323064a0d641c98fb3067e3f041cc8f912262123c7f045a1828600b40098011001e0a0c14a834310b6218c44b88bd10520cdc1a485a1000a015402b8f8f085210ac24284eb098e13142d1851b08ee402c804c47f08cd3e3e83b904b1f1e4022805d07b20a2402c7c7c3590645168645e9127101e00b40098011001e0fd440680ab015a3e3c191832506a24034218901f085613ac26384c50b42146c150847720160d6483d501fa03e0e6484d500d982e032c0414f8f8022003c828847708ea146c24284c509d610ac82588ed886223b2728c5ab0b8a00b400983f51e2e050c7288e8b9fe23bdc7458283005a004c19b83490686513c82c90a7210e0d64192900d0732015481093c30529394601680131ca20d3c7f74e518b5639441a7911e9f070694a294e5182860fd41a78e5106760d341a38fa11f7a3ebc191832506b20e4c1cc8f831f1e0a1402a863b01564bf4771545389d61ca428a4f179eee3de47858f171d455146275850e9e2f0ce41a58f271e920c941c983991e2e46d631d8295236a3b8aa27c3370646) (ReplayFast.packedGroup 6 0x209a760c58f094a37862218de09d573a741f74ea58ffe4904750d2110d5522163b2888523213a76929888e9d374a943c64e93884e1094746c00f0b4e44d2745c58d0b161b3c3688ccf02a2136272cc7ab0aed394e2c6858b1c95394637191ea9c9b089c2bc4e4b82a2134a721c7510a2539061fe91a89c7b088c2bd4ccb9996488c65d4e338bbe4aea716c58b0b1e388632584709beb162c3d8857699f7018c21347918fea1e4256fcadf0a962b62679c77703d60ec24d7c06d24d516562c1855b0de616544d6d2010e6526ae403917a92130e241b748a382aa478244ec05b053d207e056847d2819199e3338339067638ba333ce35069e390a2d1c5a30991183e2dc82e88c1b20cc8b145a58ed614ea28dc64d0ced131e17b932c8973172c14a43ff8d8a19da0a2c64b08e901d632b847680e74ecc004c045007e012c024802d0026004400785c50b5617842ee83ff0bae03340a284df000a3a348b588431c5900160078011002600b40a284df0972001426f85c509ba3af42d385ab00121b7472c8ec880133bcc14a885b101e218c414889d1dd210ac27588bd0286132c28d83371d9238cc1a48ed6800b003c0088013005a051426e84df097200147f98fed0b5217140048fe108ea12142e2944d1fae17bc21880571f122284407882b11f2020c30b810f270d002631c847f001220b441a8897121238c433384850d3e1292004c47f015a117406d810f03de129c2bf84850ef244ba002c00f0022004c016814509be12e42d485c50b4e001400490e108ea121414a885b101e3e2424790d4801302b426f84dd21e20a0c0a1802d001e0fd414a885b10c6217444b88bd101a20a4419881300ae4354214842b09d613ec03984c7090a015c86a80ad1c32387403a80d3092a07bc2bc857f0a3600242d1846a898f12140568e191c3a02240878495095e1a7c36686170fda167c235851b0aee1e741a490a880e705a403980d2800b003c0088013005a051426e84df097217142d3829510b6218c42e880f1052204c00284c70bde10c402b8f8727b63e0c20b44c7805a0a5442f890510c620cc42d8897001e119c7028e0121be4334214842b092e13f42638349213a084430744c7801e0d2426344678c7211fc718846708b9131e7028e0121be433484e8429085612542bc857f09f61ea43b587ec800b00b42e2829510c620cc414885b101e137c26e85ab0b52004c008847708ea162c2428f89000a043ca2684911bea434c29684af0d9a1fb419b8343209641dc1ae8322800b00b40b5816d00fe001406944b9828616ac2e283f51d151176056847f01ad05162d585c5028a3c5a054c3f5028e02a4406440f8a3221d440487ec828b0fd40a2840e839f07240dd8260828b16ac2d485c50b4e117425c84c7028a3c3c7b68475052a121442d880f1f12123c7b141458b5217142d381451e0a11d424281cf090a23e44078f89091e3c0a0e7c5c5289a3c0c21880571f123e1c4508729105645fc28c414585060a5442d886310be21744148833120a204c40f84db1ece33f468088bd101e1b441fa889d1eba10a42158495092e13ac27e84fb028a073c34f84af0272098429280090af207bc06e80d30cba001442c860d0105002628d876b09961fb400480070b4914962bb81e10afd073e7b38cfd1a0212c429287ed0fde073c33287790c6b15dc2bf853183c2150a0e7ccfd1a0233fc67d86d10b3e18d431b86150e521cc40e745259ece33f46808cff19f61b443ae85310cca167c31a86150e521cc439781cf8e56146479988f5034a0724451807f04c2001c0e785250995051626d8f6719fa34040878111022612bc34f86cd0fda1d7429886650b3e185430b8075028914c667e8d010ef21e0c2bb857f1e8614c4307c21d04c1051667e8d0119fe33ec36883f50e521cc4397872b0c1e1bcc28c8f3310b216740e486350196098447a880d039e0514122489d8862015c7c48083090a043c253481f852a217440988631066216c45e880f09b61b4423b84750a36162c2428f89103e0014003805509960f5c275842b1ebe14b4248850f0e5222742bf81ef01a6043c03a84af0d3e187244ec8050fda0d143a28f30903f0a5442d851b117a0a0c36883f5103e203426584eb052a2174409885f120a218c414850f0a221ca40d2807f021e032c257869f2719207e14a885b101e12147c4858b10ba204c42f890510c620cc41484db001205140a384b7091e3d7c67a852f0a5a124c248881f00fe16940d288750fd9207e7af8cf319ea33dc0878111022612bc40f82450d3e1b3447187ed0b261c3443a889d0afe1de4332859f0c6a18dc30a872f11e9227613c826109fe2dc243ac5190e3214422d2c0d300fe07bc0d2857f100a1462263cf0d1ed60a5423a885b090a203c7c4848f1ec112e625c8f7b1e1a131c3228f190b4a197e19c8f288b4b3c347bd834b064a0e647a544c7852a216c44b84db1ee60a0c36880ad07ea21642f78f6108521214235851b0672131c79444b98b4a3c3c26d8f09097222bc44b8835120211fc31c80ad0cd6036c3bc81ef0afd12e623f8639015a0fd47188469090a12cc25c84291e0617bc2188057082e26ac9e345a588fe18e4056829510b6218c42f88971066241471880d708cf4f14333445d8b5617142d383f51d4a3a3c75382830da2119c26d885b10be)))) (q (q (ReplayFast.packedGroup 6 0x12f44c7847f191a02b431c8de10b8e2dd43bc866b120e20cc06d8c3f83de15e25bacf67000d263e69d898f09da39346e8498f8b1638141a58f7d1b7512f62048ca9187e10244608ca9008e32346408e531ba20fcc05686391baa0a646f081f50b8e1f5c2c687e50b1637b436882c51b4a1d6c3988b7516f6263c25e82b110ae003402a8d629953011c89c4c8d806e00bc6548d2f268a3232654d13d187d3206640802f006e32a41638d4e990337d46548dff1bc2396405683f304ba1f9464091271d1a353c02382c5056236bc1b78d6d050a3abc406835302763654a1083229d1b396405683f30506172c40682950276218c41488331d2601246f34c8190b63a3472c8047058a0ac46d78d6d050a3b5c09d814f103636544368c809daf20b44118e939cb2163c0be817b03de06940698085021e10bc2534e8d8972353a6fac25d0fca0b3c6d782c70576353c1b78df510de0cac6ca4e598b1a163c02b80551be737cc9118d6c89db088c2c584ec9beb36bc1a28e1c9a3b162c7be4cfb9efa34a2640c3531d5d317e2f88616987f0b1c64c48c1800e10244608e331f2234ba619ce0d0e6236aa48cc64d05d123062c58e591181242e2e58c8091833e446f688c11f220ce46c648f39a3a488c69a48c19f22317c4798f91118123ce37294329183378446088f291f710bc90348f39bda0d146d248c1859e0ae46e885cb006e0a5442d912705063d741f98ded1baa07d464c8d630da22164757864506a235e49858399069636da42ac27710060fbc8ca921c8813001c680840910aa33c245dc4510396145a42ac0c91bc2130442a847f1f16345242ac443167920762c58e4d102f1ebc2bb44c188624d1464344099a02001c6f08cf9081233c42608d150bba10d42c6858f10234f3421344c18b1e16349118ce30872321c02a802f2016341c14280ad07e61dec2e386390982216c14a8cdf0efb17940259128898320342608858881333e4127825701921224113858f0b1a488c6718285015a0fcc6f0877b0b16402c68385771bea1ebc68a8d190b8e18e423f86d12569001e0038d0b1a021024678477b8b1a163c2f885ef19c6488c67c440988fa16342c5858f0812341c28e84430ef633e461f8c33081a30623bdc58d0b1e3a4a395ce8d084d1bee40888991f1119063eb858d0fca481c89b8510800f43348a080068c7b07148f64007a2c6433400345ed9176122a243c58d0b1e33ea005c0f32641001e7298de10b1a37446f68dd50b921b4426d85ed0e521cc46d281c50a2e11440fa800b0c72001c8bd400b8a3a0fcc40f88ab103a206442a800b099107d62c6858f0be217bc0a3cd632446372a003c58118fe18f46f0872b0e5e19043e789110c72167c01b842f09b61b442e48c99000e22fc40986a90c2d001e31e85810c8223d446988eb085e147423e80ad0b16163c26184c9000e06340a384f303ea16642438c5483eb07d40898ed701a917b66f68e531baa136c3688de10b9211f40568c7f0b02205c83d8d8d118234bc14185ed0b3e19146bc86fb11f6246237dc6fb0ef21e147af8db68bdb136c28e86d10b920fcc40f88ab103a242c40c88550df6130c26485eb0bda17bc3bd877d031a23ca460c0ad08fa172426d851d0da20fcc63f85811182130c264800b031a45fc40f88ab103a242c42a86fb0bd617b42f7877b0efa23ca460c8c1115211a48bfc6391c66379a83dc4db0a3a41ec46088a908d218e419c917b9bce317e7198d2e902f37b47298dd509b614743688de10b9202b43eb87e5085e317c3ad917b1b9610c42f78c99057e358c142805b22fe363440b8037059634ba8bfc2bf1ac60a1401e81c50192093c12b814f02ea08b48bf838b063d45fe1f983930732470c6bc517b9ca63754056858d0b1e488c21284271ac616cc0278063050a326401788171b1a0e2c04a481787e641ec0a4881698bf162c62f516b8b1a163c6b892231bf145962f29376a2c748f46ec51418fae1f942218fd5240e44de0e2875aa26335ac9118df0a19b433491c8dd91ba211f4728858b1baa14745a7511f8b1a070c2288510a1e3193433a50e18ffe492a86fd2110d51435617b82aea19b33c47d5d37d1f563f5284dc037052941ee28e9434a047053c19250218b16163c8d3466384e2198c2434ed79dae020a726d3af049e095c2c592391c99198e3ff87f50cc5407e02d85f30829403e02291411f6d40362c784430266129a40bc819102d3f562c68fd4a01716342c584d323d6006c2d991b0a013129c7efc30f0949205640a88a91c613f5622185109fa3480439b4fb78fbe1f5c2c585770af208943da4fb18a3a1e0463044098b1a162c26991eb002610227d5d1f30ea2110c90344398b1a163c0318439084d3e8e3d58f669f2317749224f8b849e095c2c585791bea089a7c2c5b306453e0e2c6858b0b1e11cc23880210b7213627bec2230af13dce2c5858f018a195c23c4f6b829e13be372832489db1ebc2bd44898b1615e2243c4ef09da122424391aa9ecf162c2bb40f78b16163c2398471002216a489940f581ea03dc4064f618bc621027afc399079d3d762c6858b1c813ca62c6858b0b1e109421385b1003211e278cc39907993c5e9cf87b29e27053c0bd4f098dca1c22760c0f9257933ee2208cfa9bc33b041878de09dd308840744de18b1e37842534ed79062) (ReplayFast.packedGroup 6 0x137449a8dd90e524702230c5130142143a15ac58d0ea222ea159c14702ca0d3c6f6414782ca18242308d2f028e0acc6b1414782be358c15a814688c311840b28e511ba911860b2805109ba137c6978d631bda376415a82b308c2171c7d18de68efb178ca174461993200c40af91f31b4a47b40d387291269059602884610bca16ac8f585e1103a17747db934502c911869bd80510b1a162c0b78811247e1df40b2c15f02ca328c26f8fab195905960af90f701ee05946a084df1f56354a0b2c057086215141f881f50506172c0b593db126a208c4158729101e23fc7c484170c2e1c3c3fc834f06920d0c0b28733101a249446584e3096a21642308e05238236ea408c15f10223eac40ec81d1c22137c703481d89c2137470648118b1a162c3bed3cb09a51b2644f8862890f00c49ee416f809644e20a3c7d70b1a1f948f98c8080a3051c6b28051056205ba0a3c05102de1df40a3416f8b1a163c47940518c1201440b7916b06720d2c63d8cbe83e30f2c3db416f80a2182436a9239028f16342c7814680a316342c7805102de32a426f84dd22d607c49118d63086e178440841f19b9620746f8416f8b1a162c1fe91a91ca232fc19c916a80a3121c6478c7d069e0d241a1833722d631d465f86e50ea2340465991c1057235ac0b788fb00a20694630416f890e323c029c03309710146019858110c61b24414816f0112021413381f903e2014c0288852996716342c78cc0890f121c6594d018b1a162c09d814309b232a2672c7ad0ce9338e10f8178999f006c1914cbf8b1a163c65f4ccb82be3eaa630c58d1c8507d62f785f10bd207d46418d6505723182641c58d0b1e10dc2124c7d8b1a163c641922318f933066dc92231abd32fe6c792231aad32a62c6858f1ad2488c6f74c6198c232a42c68511088607d2659c2bb1ac932a63f287d70c1247cc05092070eb64df40fa4c9d843e03a2647c58d0b1e32749118c8e98c317c42f7860902be001c630900d03e932063ad851298f71b540a7800718c20d1463a8c7b0572359263dc58d0b1e488c8c08d5e98eb16342c78da72446356a630c58d0b1e332a619d12710452f46020817a979f02e417348e18c9a23824c7c98f199118f63a8863c96eb2dd4195833d1b092dd66cf83311b012d7641588a089831b54003898f09812d6e21d850e952b176c383498f8b1e1b1448046d599e2001c8068cb28c8319047b082c50da9240609984aa8dab378424486410daa1f5c3f2875b1a3233a4398858b0b1e469c68093a3120208942bc49019a2a34643ef87d70b16163c67587b50f06316463a84571899122636a864104421222320c6d5000e32cc162825d0fca3304158836f0c8213b44378cc3065232fa320ccc11bc20ac465d85f1050a240466985c71ca6333c1fa8cd90e623a2c320842f1992186407b88f9199a18e442c49019f2233223bdc2870b8e4f3a36ac7df0fae1b543bd8f170ef61b540038901131e33446698781273e33624c7c0470532263c54a8e1d1c221e1c6e24a95952a1e043c28cd3131e370254accd11c1e1e0c4c78dbe92031dec02380071bc21f5c3f28299058a1d6c4808e111b5a1cc41588dad04ba1f941b78d6b17a20d4c6c9814f24fa4aea480c90125761794664898f843e0f52483c323076524063eb87e5008e0a64162875b1bc224044838e53131e2a546198c790a8e31a254ac51d1bc22a548108e04952b1cc426d8c68931f36ac810851d1b51241e16280470532162c63a8c0b1ca630cc4838db109b63182483c25d0fca162c1c3837d152a2f3c15889089203093c12b858b19b23304116873118f231d42a68ae88f9f0e040d5924907d51dee68586d51a2a1dec68c87810fbe1f5c3d98de10fca1f3c4808547058a33a43ad873118d124061628d191bc21f5c3f2858b19d21d6c3988c748f9f0b1468c8de10fae1f94674875b0e6231e23bdc0071ec232ca36ac0071c664e8c65944c1a472332202cc6c50cf1001e0038e2d00b2001c07b8cf080b3016400384c101ee34ba260cde10982001c07b86d51ca6171c7b9858b0b1e35e40fa8dd5050e02ac31d83f5131e20b4480911f0aee15e464c877903de00bc33293d501a51b5607b8de10b8e3dcc729939f1af237540fa8dd91bda0a1c31d83f509021e0436891708983001c68a80591a9e162c2c78471097b16a495d4059800e378425e890700b2345436a84c11ca6382236ac58d0b1e17c42f78df28983162c2c782830b961b54260863308e11b5601b85cb22bd1a86010817489830fd443888591dc61b7436883931b2a3dac70e4059920e001c6f08b75190201642178f2919e2130467c40598b1e163422a8c7b0ef6341c5ad8ce3244633e405580370b020fd431d85cb05060a5442d885d10e2203c42c881305b61b6436a86170d421a8c3e78879116e0bd49b3805908292d6e1fa863b015600dc2e582830b1a16042c5858f052a216c42e887110b2204c16d86d90daa185c17782f10d461f3c45b92c316ba12ec5ad4c8d80aa24ca640cf83000d2dd648380071bc2162c2c78f8308e611c400c85b10b5246c492280370b960a0c6e581f51baa0fc48af898f8c7621c442c8f8f0dba1b441c98d8d1ed637b2483c0071ee633947b9858b0b1e11c42d492451af1230618882b9061112f671680068813225c7184007800e162c20488c11902)) (q (ReplayFast.packedGroup 6 0x150c12885048f17248448d878a9c9b0e1c726478b8dea1e2a93dc3c5112924c60d08930a4df0e0c1c28a48a4d70f1c55849ad935a1642929c57524d945468a88732a4970e6417248858b0a2212920c7fb0b31488e0688aa4a43b008400d810c9f4306841b842b582ce0f248c2856311ce239442291a1035208ec15a4791a5e61e42781c8fb14e610c41194e55831e13c256ec16702d62b72702c1671c0922161ee8884909f213c92148fb91f63c0c7d08ff096bb015c9c58b5d010508ce1198e548f171e2c3e287329f430cec1a78fa08ccf3c5c33352118fea156c921520184f623328fdc37d170947ae2b183c711292a6601081dd1531470e0c491c2a3ab061c64751cb8a8214ec0f291e0a387103438784f2a36b1ffc2cc51b18ffe1642781c8fb1e1529ce5398f029f8710c47e151afa226068a8d5c7eb0fd21f8c1b891a9874609828c8cb6f0abe2d2a8bfd303035545ee0ab8260a2e3442c76650838f0e1e0c8414e7f9d1239fc23f8e28a2d717cc20c516383d6078c26b51418066014c2188057230544f60d0836ea26f006c0514887910e24526b7c7dd0faa22961e587b8913b35bc42f4115a23a0452333c5f3113918360ab900a88d3055426b4003806e183400142338526199c71f83371cc9081645284688407080c1198204836300e414a41ad836208d40d641ff847607fa894c87f191d165e3fa8596a23f1d6c28b4fd786f228227ccc87d26b13c0e7eb8f0306763e62866c7fb1c39430e0f583b281b303647e6507b8be21684433c8670c2d39563338e54a0431bd44d685988b2b1c442ca500f80d613f4215500b87360c927e8c2711fa13f560c392fa9fa31c440c387fb0b32239c7dbc84510fe248464781ab06761cca7d8c82301053e8e0b58a129f171fc437a87329ee71fec794c2710b313b5e76b8b1306ea2ce278bc86d113e461a771c49500da10a26ddc0111b75249e5a2838716510d5e48f892710fa224c1ab823507d539361378e4c9daf0de41c18b029d2705ac0d54e8d84ee3932745c22501d105d688981749cb310c48574895a43a465444a4e4d9006496c44a4e4396de1bd45b64e1d9fa21662707c2a306dd382615189089c0b05ac5554df58ea2146206ec7110e6d03667e4847b1f89000e06e800301b137ce9008598921f24844874def8dea0e0c8334305860a1a72593cdef078a0edc5934def962e0efc59d4dd59f8a11fc7594dcb8172039a6dfc3bb1655363e43e8d8e9b7700640514db98df21bdc5c44daf82a60c8a6d6c3b1267a079c0754da984f6089a6d3c4912339365603184289b1f247c3994d7981820b9a0aec1db02b9228e72888a29ae30fcc8e14d6d84da4a4a6b4c64f2185116e2a3845a8b2b1fc42ca4d6784de4b5a6b2c06925a1358e13692d29abf09cc93d4597877e165a63dc5f518f5198e13a866299cb176c67249ab87c226aa6adc0f9258907660ec928a9aaf09cc9564d4f84ea47ea56fc19d15bd24260ca89089a770f049af4d1584d249ba489c2871225225640188948913057c2444bc18b162f02680c3cf19970f540ef83b2998302ac31d82da997f149c23b4cbb808e32ce111817c9953444c0be4ca3807a070c0bd4c998bea17dc3f64c8f8e220d52640c343068e395263fc06b084d31f61288249045131ee32385d30b8531d62fe842898c3019c1304adf85520dba54cc17b04510a7e2f8829e94e729cc19c83371ec529ce791834f209523ee47d9059069e3c9a47dc339066e3de2479d2bf064923362c7810104c1232e13781aa91770a341fc8605233d2076848847b21191b6636c816d02ce29ca36cca3502d62aea367c657018a15d423b466b8d26170a331c0f1264a49022c0c0f30d0a1232260c0c30a5e11da25dc0b905d112d63ea87dd0f65116e29192dd0b250ad613581fe85670df41bd8a9882cb1fec9a741478ff609c4466935681630d3c19d8d2280a3182445d80511bce130445d80511bce176c40e8d2f069236dc3d68343066e36946c687510dca1c0a028c81d117634bc2e582831ca23754159805107e207d40588147028600e414a885b056a35e422d8cc920423744059816488b722ec0fa805107e20acc40e8d2f0b9602c40a382b51af200e47288dd5052a216c0a1828301560596406805702ca326215ac0391ca2375414a885f120a216c45e889702860a0c7b98dd10c72216436786dd1b1a116c664847f056a19ac6ec87791ecd116e22d83491b6d116e05c839906420a8c17140b18b960a0c7288dd518fe182400386d51992408488f8dd1193200cc25c8057086218e41f881f50b02162c42d886310be203c42c8829120a3e2420b84b50db212fc25d93db10363174058845b0cc522ee66585e10c12491436a481f8a1a1c1a40ec2b10565204656f8ada8b47176c3268ce4857f0afc69183491b090afe19b83331a510ace6b186090566190436a80071976394c6b485a3057e35c426d8d63201e35aa2d1c60905661b540038cbb0b46358c6b88e531ad21f7c3eb858b2042403c97b8d671ad635b43d98fb08b47358c30482b30c821b5415fc63d27110ace1598d62856b14742d1881e8567057c7d587d70b1a1f943048fd50886143c1c7875a82cb0d3c1a181651ae20afc6d8416586864df46b182bf1b49051e0288165028e0acc1a4834302d6369415a8e510072172c6ea8c991b6e) (q (ReplayFast.packedGroup 6 0x189c8cf54f5900a1ecaa79c7c90d5553c61c391929d5b3a3c19d8eaca9df09ec6d484cf8f6208a2044c02308ed021e2678542800302240008086a9db1094a3194eb8c021fb2a74cc990c6151c62d485b928e1539e2ee9134a9cb179489a54e382e605c41f2922104c2077495154718ed251c2a70c28d0611537e8e78308a99f0ae4a6754b384e652ca39ac6130e6a52524bfc08f12fd019e0338426a9bb0efc1e28bd2a9b709cc1f654958ff25252a61c68926ce530c17a54d9832a073299cc2d305a207322dbc28d0b6e16bc1459338a9af175431885b325bd2c7659783b7163953561848310a9a72ca41e28b46a7ef169c9fb534b852206440ca934aa9a3012489d487f8ca611c21aac6490ce908ee446888910fe220c11d8354a92f1fe4a4b54cf85760732a66c2b906e1532e3148623233d53263fe925b84ee496aa63c6250c3e467aa62cec126ce530e45c887a80a301446f05275900249d41f454c18286050481d54bf8bea4e82a5ec4910cd12af62ae85471579505e01894169acb054c6b249378a8e24da182c651060952ae35894aaa2f71fec8bd49e984da27a2606c7f9181947561bf91d4a5fb1c9497e52898d124a22995c5cf2135494e3b59252a27b1c9489e4da78c9e369a932c3cb2655210e01b88428bdb16242f64c75a4ca46d24e2c49518e906a613881a8937f27144e584b3137d52ee3278470a9332caca4c8aa695772ff455d854d17f5101e2ee8406a97349241f352478aaa158462e4edd89be3b728d8c7f927d9437e3ff90df23611aa63ff92470d5149369269492860b17fc18254b7965221545a054b58bfa125434e4b2196422cd2a59d24d24c5516ea2d935ea9632cbc42a8b68a49b4934a4754af965e2aac1dc8b1ca44b48940a254ad8342144aa55c5dd26bd52a688b920aa94f172c2e790c6a94b41d426f906c9ceb38ec73e84df1ce9528e7e38f0109be3f3a646c5cb1919526e28c850f032e14127ebc6ef1fad5176a4d8b28947f28fca2e52658ffe3a8274ec8011d3a4992a50c44f05a9527e9879366a93b153461b549b954a0ee458c546b839a065c287545da8d65172a4cc3b91635134e0aa84d2a92f46d43098ea0a92b184c355494b84ee09bc4a544698fd61fa42344927924e292aa49c80107dd5246146828b05a9496e92d919296432c8455846a590021a94a13d24d24c52c861dc8b2085671ff439487110566509a894d2092252478aa47c8010d5128fea35826f04d228faa46c8b326cd40863fd9020a91714c42bb4df38ff637cc0b2534b864616fc88b50b784a2096406391169db7193c2488470991f323c11dc23b072d24be76d934b125e120485b5489a2ae4d42a43c05b0541521603e81aca907106c282517b8ffa45ea5d2c0f301e22e92a40c23311f629cc7818b5ca6db1bd43f8827307064db4a15d42b269d27a6137826513d12f0e1bc8bc297ab1d845ea547f9e5a409419b8fa6a8fb09dc2cc543392361e22916c7eb0fd250cc91682ae9207240c3324115822a490a70ec7fb0e1e3872a3dc21904fd3f5e0ad84d69417282c7eb8a1a94170e0c5055447a88e1412a3cc195286545ae02d916aa8ef00ec05149ed878a0f0c4f65475884601ba495c92b0109107e20f806ea4fb1f743f1927ca2f71fc4608500b8fd61fa43f1837104c2402c3f587e902a645eaa39c15102ed51c638387b2a8df17f4216478f8cc21e3a7c0cf811e1951b63728322981b1fec3fe8c0c81fb03f403753418e1e4d02a19c069286551ae13b826b04e228d2a34c3c91829519e2a6855d184151962a98c08a8c717f4212419d81fa0674037545b8b4e516a00ec01d0032003c154911900dd5186199902ca8bf419c796833b2049517653c8265157d516e2d4869ca8b315ac2ab8c429bdf0f146f74ae987860f1457454338fd61f743f487d52865515e3278474a8ab02dc05a8260a8a7003c008810ca89f055c1cd831ea88f019c21454418ca20b9aa1ac0c104c150ce8f482aea85f170426b542182da28fa487d30f248503ae02086a101d51cd64878734a81b19441725151870a4542941c2652505453e021914ea7bb0f541d74fb7830e1c447db41ff8aba07fa9eac29106e14f3e1e191be9dc717f4771440d881a16649879288a79b33cc2bc527b8ab649ea9e5c0f115e94f1e2d985b90d394f16994836ca7870f0c1db8aa08e071c0c87f4d79875a35e41d7512983ce0b9a425d12910954d061c393410dea51029c6c43b0a094e263238674a70f0a34148836aa6ef19445e741ff84ca490c47388e5108a46840ff81aaa6bf191c33b51838066460c029466b8d2e19aa91ac7f10de61cca0d4d23503514bf60d092fd26a14d6600b802501d54d5e1e48aa2a6071bdc0b680d11d4d45460b586f722a14bf6377837092ff0a94037496387fa0fe44bf935112c53e667cc891ea5f701040bb52f396520dec58252dd928a251c2e149939322264c2e1498b930e262c2e152d7841e03aa06ec37d01b91efe7028a5102da28c239cc6e30e0d1cd639c87bf0e694b4e00782aea5a3078426b52b58fea4ad2962c1e104514b0e379878ca57b043413049ad8ff61bdc2ac89ac846b1c4406e83151c3a247c11a887d191d4ad62af8590a55f15642ad8b56a54b0f2c3da5293817a0b9a945d1e10a85313661886f7184d22d637b8c4c83b3076445a8d5aa4fb) (ReplayFast.packedGroup 6 0x57c23f865b01924eac00293b31f3b16a40b784432a3644ec008800908ea414c2428f9c800b01c40b7904d08861004aa880052275413e0b791e109ea45248b28e612756413a8b2d3ab20a945268f084eb229239848b28f9ea2933e6c8a49042a2cb411c8a4d517271541162d593b29f3b3e748229131aa2e3e2288fc47f0902110c72f4e618a4e135a72fc40125e244ec2d48e631cbe00440048cbf1cc1409619c834b069e3c7a7d5cfab066e0d2481a4fab9e9a0cc47954f8b8e364d827c1c55d10a93d760c393f923a93a861bd924c9c2352248b04e078b5216e43844dfb817645f26f8c64b2a4a19da6f4c3e1049a09541e684cf079d377609d84d69bb30c548124dcd8b1a4b1a6d9d2bf064d08de889817b02fa06dc918411d87360c9a08bc117046e047239bc7f9111a223c490891129e61cda11ac7ff046936861ee818710a1231e92184e9118e23926c4c43b093535d62d385b30e1121f61df887c9ad745246ad4d4585c602f4a1a4d1b8d0e1ffc7509424987b529479748b5987a1be445a4d0b9fae4d42676c2bb22792a1e1c18381150d331613792ee992b192c23b4b1394de0ddc5d94b018c4618a42e14aeda35e09824b3c159285e4b524b0c2932036410419b8f5a8ce716ec2d6867290db16c42d4863090d30a3ca704319a5aa089a18bc86d1a5650f44368d2b12ce00dc6e6831707ae0a141f083e32616362418a896106320cac6d082d1059e377464a805510d23aba4b3c31710da0f8466293d7287e35646c48d75072a346c6d9431790da50fc580886d1a560f5c14283e107c60f945768967053a2c4c6e680372616362418b832b101a368442d82d127f60a52589c86d1a5633149eb8d8916260cc46d94b1387c2346a580c3e107c62c02436c86d27ae36241628da11ec20cbc6f4486d87ae0b246ee85f127ae36241628da106a60b1c64a8055054221b414283e3198a500c6e68b1312c2206a589c3d7059237749eb8d89058a36841a987d907c61f9c0a08ced273e37a43ad87311625334601a81f701b532962e791772655323e1bd8a5493c72c1c595837d16a92476137827313c5175e964939c880b10146ec4439850e02ac4064405880a351402584391bc21114a72444d8096539221cc4051a8a012c21c9165194910e603884051a8a182424487d70b1a1f942218fab058a47cc88f4405880a40346ec4405880a32942c5858f1bb210e46fd84710b524dea21cc405194a376421c85cb089910e666880ad080a32946ec803705060a542eb8439069e3842226c44d1bc110e643184391be20fc42eb891d1036016c6b580508baf1134003440599a23e2c70885d1191e10146fd8dd9006e0a5442d82830b16163c2388f8308e618cc2d48e0700220fd489a8859088a07d46f044059f1638442e88cd1015a0fcc89880370506163c14a885b10c637644068829123a342c00385d7080a043c7ae4405810610bc20251318b1a163c02a805722613e2e6ec92391f553d763658445095935ae1618d6a9b27174c35f8674923b050c0a0891c991f1b4c368891d9b263d74703478b8fee0e0c48e888d0f16222a3c8c7f50f21247e2e5805325723e1a43ec379062a1c443b1887d123e3e2a43ec87d1106323a46bd425232a524a424c553237e2124291485381e2214a467c8d7119d557e1f286990fd9553e0f4954eaabb02fc23a555b8bc21c02aacc4372aa1555e2ed8672aaab07ac94284d50eee0ebaaa9c5e1226a00542e155518bc21002a9fc3fb0bb654faaa7c1e50055022604485c2aa9b0964282554b84a6150aaa4c76b0a854a160f59284aa8f1dbc3b985c28d43004435055458cc23792aa1c30f01d1550602180e2aa7f192c2e1553d8b0630e2a9dc6b30fd9549605d9524aa7316242c280b30c8a11aaa9bc2bb1ac1548e1638d2c8adb118ca91856caa6b21949955533869636d2051c03d0386028aa98c2c7192d54be05d952d8082039aa95c0bb01cd54a665f85270042135a232c5890b0a11922b6c5850b0615b2261c5850b0e1b442615527883217cc15e8d608adb1e042b65525861e039a231c5890b0a18e423144118b12161c2084465815a11922b7c1f90add13162c2858702861312a91c89711b55486407938a83af015c20940af90e202bc16e81d71019547e00d82a9063d54760178082aa3710d4a26551990b6014aa8bc8a12987219402952e1a36a4b84279484b81f2530a09ec13f027a050442555158dfa1bfc335551387c61c6c3f64075818a01d2a88c06d2a211896312861f0b85543e38c875aa1fb43f4157501baa1e0d3c19c8f209caf406c80e84311cad3b1e75b83391d8d3f0e7248fc31f9554463028428a6330e8498c550f9e020cec7cb4c4da57e0c824eccc4d0df21bd461249c19382270c37b89d893831be437a89c0aa1b1bac37387ec9f8f136c7e34c3d987a1bd461d550b8dc21b7c3f6474f8e9e4702a15c2730ffa50ac1f755098bc61c22a83c76d076554163b085510f1147d63fa855b0df21d8c8fa8590a3ef03e48fb525b9006496aa81c5d30c6154068d0888b07cd53fe400925aa9fb1c5c38a85c2a9f70fbc11f888d108a4922913c809244e1c5437e875aa63709cc98d5361871a08f298dd36102354926136931a8c4f4924a4946218c42189aa12c7ff259905963fd8383284a0592a7cc30d095d53de237849a8c4f))))) (q (q (q (ReplayFast.packedGroup 6 0xfec347849a936726cc2df85ad0e020fdc4e090c4936745244d989c90a9e26da4d9d1490ab2151c4d951658e9a4b7a8a4c1e12611447e2b2854f139942ae8608e77086242aa87ac3f707f624bc4d847bd82161ef2872c4ef22ae055c0bf50bba17649c487250a98cc21aa281dc279267d40e66ea8fcca02709e49624fa18bb619da7cecf4b1f7e0d3c8544f5d9eba0d2c7d54f5d9eba3c3c19a8efa9ebb0ccc1a68fa48a671fb429986c69ce31e943cc87ec8afb15f4497484f84d615344274ad98a9215842ac8ad885df406c1774dc78c8e19243f64d8da8aa4af26c3c3612351258656e816d14812206440837712c130fea538fcd0b8e3f2a5dfc6fd0dfe170a53fc85d0b3e371a532ca7f077e29a24b0c37514f522065328381177d21ce17382e30caa0eba07dc10101f611d242bc6e32a7d211e3d59556905f44ec0048400904303cc927930f2849197632684ba8bdb09d492044878e4a3e82177c9611f9d08d62938fd6827f21cc7c740cb8c2608d2011c77507650016002813f019621949958f97008e3c8441588211cba008c217843b206e121c7ce413f800a208472e802f027e008c21783171b1a120481e847f2072228447f844f087640fc81b85c707e217bc02b8f892802121434f865d105e19a425582852026043c09388570156020c25f882305de40ea065c005004617b4002886526563e5c41588211cba00bc011842f07e2015c9ed8083034a20bc16280cb050a409c0068487027605ec790482188a2008a25fc1550a4e134c73084f90b7230fa177c05707ea203c40684bf271503b624880ec83db14bc0f6413f8046001409f84511cb904fe002847f207204e417784ab091e40dc02b83f1090a00bc1318023085e361c6c58e71050a17cc80f88a1101e208441588f9089e40fc2e38eaf010a547430c8187019604441bf91d51eba0034440813f108d39c6002847f207204e417784ab091e40dc417c0051fee0af4158903f105e3e5a177c023000a0bbc2f6c43b206d0bc630282b922c20aba177c00508fe40e4011849d0cd2404c31d80ab050e1b2c81f85c70d3e00bc131842f1b0e0fc42f780571ce241ec30b82ef05e223e4407880d015e4e2c7c4818d0bd939c600286cb207e3fdc41782b11f2d377691189f4905f545ca8c8f8910e220ba44fc48f18fd008e002847f2072008c738889f017e030c00c8011062e36346ee8e5d21ea09840dc9378a1eb04d40e38dba9ce317c42f78ff70cae40da6eec02f000a11fc81c889f0032008c2e38ddd0a22143c0d28729126a40dc24784269bbb001401185c7005e13ac8a4800508fe40e444f80bf01860c5c6c6848f09fa39c4253489f8046171c00283171b1a120481e847f20721ad444f8ff70be2377472e802f00aa43d4275911f229340dc218938b16ba203c08788f927d612ba88fc6b5091e13eca2b84a50d9a1fb287ac3171b1a43d42189037091e53b436684a4a1eb144428781a50e524772822d1d90c313e7616290269bbb04dc253800508fe40e4240903d0046227c7fb8f9d202602ac2f88285090a123c81b805b1bba4112826c73d0a1d37761f88527197e16e48f78f21006a41344508ddd0019413620c84eb09a14116002889f1fee11fc81c848f206e016c1f8848500463e7480980ab0be20a1481d82c71f2e00dc995885b101e20343bd84bf08313e7633493b5090a40dc06982ed1f3a397409b94f89f3b3e248a585a0913f001423f90390cae40dc14d802305620aec7cb8e5d2656227c4314c3f8982098244fc89f0bde0fc42e38481000a40f423f9039005e015c7c4938b090a212c33484732026149c14380ab21ea40ec25f881a905f11fc0029039090a212c3348cc12025008e002903f00460af47fb46b58ca614b423b4657891e5442011c005207e11fc81c802320261b2c069830b095d034e062865705cd008e002903f0d960014240903d207e008c79080350d6a40dc055847f2072034c02d83f1050a203441182d31cba0b442579027021e505a069d4c10a4e0b4c06984ae8d8f543426b40d39cba00d40878c3f01a620bc412941705a2409a35ac005207e11fc81c848f2771008e002903f1f3a008a2fbc0bf092611ca011c005062e3634240903d08fe40e4011852d0d6a19b40028481207a11fc81c8ff70046149c29683171b1a17dc9dc8485091e40dc2f9805b28a2106445088650d9653a42ec932b1f2d1ad635a8491094917de3e986c7209a1292011c005090240f423f9039004617dc3e986c7094a123c822903b288a413e2d985ab0c614116258949a8bef008c002847f2072120481e8579044615dc76d83171b1a41142fb87ed10fe4136247949a8bef196c3ed85f70f6a1754a0a40238902001481e8579044615dc32d880500461f6c39d87b48047001423f9039090240f46c683171db615dc40283fb0fda194c23b802329954116a8694449f3b001415e903e9e4b14b443f4e5f8a5e082c2bc40058886534400284431cbe4e947934e5f888611fc2408e5f000a110c2268f2529a23bec8a09517021e3e2424284a69e4b001423f84431e4a0334a688f229e4b534479240cda89a123c89a800f00224f242144005800a004c2014005a08a447c038816f02be11fc240865b019200149d5904f08861004aa8913b019a3e7482650538bc21c22002d045223e11fc240904f223e) (ReplayFast.packedGroup 6 0x21a24d8c4870a2521a64ad8869061a12aa4d3d507079926961dd89649347121c28a499f888624ba434c10b0d3621a2467c8cf0a45266e187867693331b141884997a1463eec19c90308f1b155c3c6481f8b8216bc40f49938ac24832339c1eb0ce5263634a830893171ff498d46b7802e531c35b44b7896e4d724c1c4f5135d25ee1d783ab12ef19545e749738e7a1d243f64971817649e24b4d3f1025a456c02f805d227d25766178acb0aae30a24acc7170c0d255e3fb8e9b07d1255685d8eed08fe435a4a3c3c515a9250e2a985690aba31ca4a0c26b04d2099c50c467385220a3c3bb83b2822b09ac2b080d1022914f62a1853d0ed615fa2dfc8011d5516ee7358431212516d61378627119516b613a92b089671ffc9b240178b7e16b42dd85b5002e262a1fdc43120d1005e00b897087f3070c9bc4017802e496a1fbc55910a90ee698a853a80531c4c2594017802e25c42df85ad0b7616d44bd898b132e00962ad801f878a483200bc3f9131a005c1878940802f043c4a1842f002e12bc03889710b7e16b42dd85b5061a266441d88e926ba262a00bc017021e250c217867306e60ee4257862b061a129c4e08253049609649118947004a16ec17383b90b7e00a42d681cd0af24aec967832505aa487c00f4017802e043c01280e7128610bc1fb83fb095e1b14497897687f32554087869f128610bc1fc831092ab25c42df85ad0b760fdc2da801707f625044c5830b04ee49744ae8687026643844bb9125067a37524a6c6871ad6523a4a1c9730772143433985bf0b5a16ec2da92dc926f1eac33d48d9901247723b2d50f0a2119ce1c089708a43236494789228a3f1f743db44b7a23a2362250c71b06dd115e37b838328550ff637b942a87730ee44bb43f9a32a12b21edc71106f248d21dcc3b912f6264c2df85ad07ee0fec38386f721710ee64bd83b90a8a24dc8d7876487730f6c1dc83fd07f625521edc4b707b612841fc85770b5a00942dd83f7002e0fec33d80e7125d0fe625b89c104a612741fc91950b7e00a401285bb07fa147c3b682e70766115c191451f877225a222bd3510a1d0f6e25b83b90b7e16b422b89a30a3e15e42bb8707100e1db41e583da8a3f25ec4c985bf0b5a0fdc38386f72189115e22b8982896f25ec1dc899307f20fec1fe8673134a4a144e585850a9e27444e78957137e4d444cf83dd0e22164447188ef096e147c290845711e226ec33f932526f6126c284894301de253413a8da0896f25ec33983fd07f60ee44d2928512ae26fc4e5854f07f24d4425b85bf00520fdc8598577064649924abc673139e27444bd83fd07f60ee44d292851396153c4c986f70b22239c46484e2896f19cc4e7867307fa0fec1dc89a5250a272c4ab897b0a9e264c01283f7002e1fec8ff857911c622cc25b899b1ab626ec9da80e51286034476f467387720fec1fe93610ce615e44aad28512d119ce33983b912aa465401285bb248225a24aac673077200942dd84ab12d24bac967467392f6264c2df85ad07ee1c0433989550de619848654955a6c20ee41fd83fd134e4a142bb476592aa15943b2895893431f6c3db49378ab2153c4e443db8d8a1ed21dcc97b12ee0f6c2df85ad07721c044c983f70de615948628977077215fc1ed89930de616fc2d6870107ee0fec49b9025133b432c85c847f1dc924de1fb8225077e425a3b2c5452292447a1edc3b913a60ee449b895913860f6c2bb89b287b7264c3fd8583077224dc4ac876513420f6c8a489b10a8a26f42c888e311e21a2425b899c93630ee449b89592292264c4e987fb0b0615141fd83fd0a621d944d083db232a48c44ce859111c6143c478849d0d0e275a3b2c3fb07fa1d743b28531139925564aa856b0ace270a4aac9b90ad226c240ec81d212924de1dc81ef0afe16b42dd867b26b225c44db921b21e90ee64aa8937235e15142df85ad0b7616d44b883b9241a262a4aac93707fa2f044aa53c9885e12ba9b0c5ad004a16ec1fb801707f619dc9b0528384de524a49bc9371305258e3f18504926f4a0c4b893c912f6264c49b885506fa258a9e4c5470a9226c2941c5bb0b7e16b42da898a9cab061c94144b3896639529dcc48509554ed61fc83fd093e4dec3f1949a932716fc2d685bb0b6a264a8a3d1471f0d48c61fc83fb07fa1f6c3ee9230a73b449416a49b787ee0fec49789b689e710c4279416584ee05929bdc3f907f64c3a9b0d17d125d26861fc83fd0e1e2682905c09b24151036344840c93431c444d05331a8662392992c3f907f61294257930f8202126a984c7f72635213e40086aa83ab0754427478d8ec21fdc3c64d3ba66234ea977c2570fd90dae38d836aa5bf077c1d544cb8b0e1614265400d801a22bc23552c7890a12b2962c0330b9e502295ec57f125d17ce2f99486a5731d6c4e3c7db0f6926661398999023603bc4e0499991b226624d0c9a126a2271a4ccd18d1331493e2a481d8a4830b9c9675231aa9a126a911c3fb07fa55228f9c27502314776315875aa3b309d49929242a04b1b143394fab8a2221d428244b7861612da779d0251f5527567f6833720ad274677989d10ffe2752779c7f90ff6273a763cec71de546be1fd83fd0b4946a634290e0896f0c348ca84aa831b20340c684b709e1465634d83f907f6042c24d517784a2092411549c187f2)) (q (ReplayFast.packedGroup 6 0x3d9a058c48902be0c4c07b8405058a50ec05844898626093c07b8405102e122467486d5058a1d3c0584489849e13b468384891a49341e07b840509da088c1628b7499f7003c9834b7d9b620b146a944ed867203dc20284ed0446093c9808db096eb093c56a8178902f093c6cf881716fa0b146944817849e367c31e8cea849f093c164824f0c820d1c40b805116e9205e1278641068e205c5bac16f1bd9205e1278641065a0cfc14d837301ee10142c58b75102e36125bac5e30fca09741b786e50646004c89247d781ee10148e087070dca3612127c0f7080a162c1278d070fae354c1a08cfa8faf093c6838345067a371407b8d1d0809093e3eb837304ba1f9402885d50e9a093c9e28b748faf1f5c1b98cc901ee101468387af23821d3436a8343065a348c37287091a8317846974d079a0e354c1a38cde9a0f0d0c1a28d188faf0dcc3f2825d05360dbc07b84050fae162c5ba8d070eb644b46978345067a3df46e24d0786e61f9412e829b06de3b5a5bac37301ee101443784ed16ea348c1948d2899cf0dfc9ed4cc99992339c674833d19d5339e1a183491b3d33266928cdf067e34a2622c37717792df65be8dc50662367261bd53511412df619c834b1b09263e2c5858d016239044c78d0688a710ec303424f84ba093c3a691ed240e114c0e64b678eb2144a1f5cb6f0a962d9a18ac55b0a8e2df211dc71306ea0c5411d83ea978f0dec5e34489a57617642444ad599be071469240f781ee2d4456a854716952b5607b858b169d2b460c49364959f2b3c6258c430aae2b4a567c54d15aa152c568454d8a9a158c622416582ca2caa4c7ce0d069e350228ec51d09ba30da058c0b11a32337c19c8ce6816302c46ce83371aa52406480855d293924065688547159d128e2dc85ab0ced03de07b8cc908fa2404251898e999b17749d94901920203de71680f699933744251c4a30b1e110c25249018946163c4808cc88947162c2c784a308e2379c3628cc91bfe40346664de78d8a11ec2c7858b094611c46f3900d1991128e36284a299a7003ca0f47e98b92172c6a944a38fd21f7c07b86591992128c6f38ccd88f63742251c0450b52454c2518dca99933324669847d1bfd3326240847b199903de2c5858f234e03dc6f384811991452689d8401001e169c21451478abe215289fc7f525313e06361953a8cbf3e041a7865ea23f451c9c5511983d61ddc67983af01a6445e8c49284a1eb1fdc6af50d78d0e186a85dc34f1e391fce3f9866126dd42ce029803310b6218c42e91271052204c7578351216542e613a8df2a16f121c1c840cb86f2032a859c619271e0212854c187031217f24c3c3b524bd220e4c38281076a220a819c6f502c940962ea870898c301ac630501181a208027facd7104513f4613c91f9044d3ede7e0833b1f293d76084802a9e2f03846d44ebd81be03844de4ead84ea477a4cdc0bb008a039c2ee864b133513260a184c89d5703f40154e9b8ed61ed21abc7fd01ba0df438883569cb73844a88913c9bd31d842a588f111c64aa230ec7e30faa1d6a30dc55f215117f678b85f28b3718742cd861a853f17f4a7540a5a24e0a7c40682ed01492efe15e8308919f233c0144017802e2efa4b3c01712cd2c0600b8b009bb3005caa94089802e02226eac0172a8d368600b954e8633005c18c4d71802e4b52310c0170c4135ae00b94c69ac7005c9134c7b802e53f2614c01729c52d7600b95148c4b005c31249d7802e52a24e9c017216d023600b808c803b005c00e466b802e19aa4e8c01718f5022e00b808a8127005c04949cf802e4a8a4e6c0172399272e00b92f49393005c90249c3802e46ca49dc017127508c600b82309383005c8cf49bf802e44624dec017222d19f600b867c8057005c01545c3802e170a4ddcead1d79009e013801502f526e612a92ee936f09cc1f7484f8d0e213a4d4c3b51eb926969d18de885e301b417848d784ee235a4bfc10712fd26562ea94be92fb09c44be491d900651f208ec1570239079613b891c810f079404340cd886a03324c8c01705da21a491048438b96210a4c0c3791f6d0ad613582b492fb15642c9497588622d72451c6e3114525b61438d7092cb159c92345ff8bfe48b24afc37f1ac5107e084841e928b09a49e740dd8ffa037249fc3851fa10a06140888b930e220e4ba896d241a15644bc484d845e08b4886892f24721eea3c6c5af0b7a0ffa140c281076e25b2381c273106e20ec43b888f12461f041f7428185220a3c140920912c916b63ff85ac87d30e1c92d439784d646e216cc2ed06210a064b68995134a0b644a882811a2a222c48d829105160a3487f87030de20dac3c6895f130226dc33989648503345444488831122213413482cf05a20a044b28673130246fc4bc42d9932a26944b687f7135225944dc8373059e0b441f4888911060a063b187f7127e0a44146828112be121c4a5838912fa26449a08944850321a4148828b05020a34147831520223e547fa9033072e396c16c829d00a600cc057885a937326a44b28995134a25b4148828d0e0626dc1b5895e936f0dd46ec49a985220a3c96f49a592da0a4414789a5078e0eac0ef89508e071704148828b0b5e1c0a4a5c291051a0e2c1b54949929626a41388948934b26944b649b388f639da4adc89111724d9a434c95b0616) (q (ReplayFast.packedGroup 6 0x47360218dca9817151c2ad8c0aa37f09c44ef51bb802e187288fc731223d1dd63ba85c2a3671444402950ea35f1fb48d3c15523c1467e3d48256a32b087413f518fa0de138483a5185853e10a27a7cf571c7610c47a7515b8e461c7c2e15159937a093a8aac5b9064d45363298256835306a479451398eda40ea615c7f90ff630aa3a5c73f0e96095a891c021123137e601081a28c83190410a82091bf1444e1cf80c1123143f61cf824ea11f13fc0d1508b8f361e9c12b503b8e8a1d5c12b500daa060afc3248f649b0f361c12741bd80d606f27e0c0bd02193efe13c82269cb3431c72c8e7a9f6f19ec3b385c299b333648324f8198f61d6a7bec1b70382093a2ddc5bb21153d9e30389c09ecb378433a4f53816e4b5a796c4f51de714f42bc451da11a424479f851d211d3aee40287b49ce3094c125822a9ca71f6c3e8875a9ca3086c107824e9c831c945b34e3d89fe180c1b381a31c5b14343934e0d8daa462c2bb4dff808a372a6fcc1a3049d24de2ed89369bdb09e44614de7a0ce0d3c7964de198f612226e8c79f0fd1371e2ee86769b8b1fa42e14dc389fa109a6e0c0550be2501a6dec1b9038e093a6dbc3471f8136ce3f880e69b6313b4157440590121db43388c7b04ae10143468d629b5735c412749eb829e00aa097c12f0242093a4f0c9e102d605b44ed49e193c2059c4f54da59b4a3aec2e38eb89b4b172c2e78ef49b3f27043d94d9d8d124c426c6c67d0a09361e0a981a29b0b18e465242058c7208126c1cf65069e3f626c0c6bb064514de29b89b89ae737542a04d5383ce00aa6a2c2570f660f841e8454b8ac6152c5644d1983ce140e0f1802a837b140c97640e5808206cc0de87f11a320394103858c9a83030c23b496783c2259a69ad49f230934be125928c9a530f8c0ca824e83d300840f491590a85332e66583ac9a4b09ec31e4d239de63edc77f4d1d88da1dccaa5849a83ff05ac1c08803078607fa68cc8830fe201044e780e49a0f095c00389c483eb15a40fa4cf993220c22678c2f701a533ae21d898299d301a4032824e99b33d2c1a18cd91f7d337e021913899b305bc84a4cc380ae10c46614cc98b92448a661c1a70062021265cc3a3049d32ce901913d09a932b6010817a99531d3c64cc207049d324e6e183391b05321e7aa8f5309b63d6a641c0c1049d31865a18b3d0cc22d1a29fc47508e6194c29f4c4d8bb650c470386df0dc230a433a4007800e318214fc007053d30a60038f8092d3001c4b446b7800e1ada4b9c00712e52df60038c4c96eb001c6c64b67800e371a299c0070a651b1e00386c695db001c81d4ad5800e39c24e5c0071b0d270e0038aec846f001c11b466d800e19b20e7c007039d26ae0038d44931f001c6d944bf800e12fa4a2c0072abd134e00384d291e7001c4794929800e53a240bc00718511fc600394548fdb001ca8647e9800e542a3f2c00729d91f7e00390fc8faf001ca89474f800e32a2395c00719311b5600389aa881f001c20746bb800e4afa320c007266d18f6003933e82ab001c0aa45e5800e272a2c7c0072581163600391ba8b17001c49444ed800e47a2244c007138511260039154880b001c35d42cb800e463a15fc00722990986003911284af001c3f6424f800e09820fac7f1258505d613483c32a0225120a0c007040e05d207bc00718c210a2058c0d30d59029642e8813280101462d98706800f0144162800700a203dc20280a504464c02052c0a5131e02c40a0882f1a5d05062218d2e816302c4028834f05a21b52058c24f081607d405280510b1a1f9468c80390162095c6f087e9057e526c2888729034a072c49a8140857f110c05842578b1a1d64224850e849f0afc12780b10b1a163c12b42bf8b1a163c69a8d2f04af320c21b872a849f029467c834f1bf105060528cad069e321a058c0a51bda0d3c67840a589da001e15f800700a20504058800700a202941a487510fae17846db4141800e050402880a51a461d446a09328800f05041278d531b8a0d240528d9d1a32053c02880f7080a07149cc91ed19b21d64003424f849e095c15fc2d100a1095e0528d85028234a41a78ceb029e03dc20280072732330a127c14101ee10141a5834d19be093c0038cb904422dd2127c14106960d34028824f0b1a2b545b341f589623944729898e82830b14028c24f00a236c40a08d9f06960d340fa4141849e01446d882571a4a0d3c6748141225a369212bc2c90283093c6d2824f028201446d88257069e05bc6924257a48a33a20a0c051049e36c42c5858d014a36047208dab01ee10140a087b104ae34942f3834f001233a40a78cb284bb00841744141849e050412bc5e51b49050612780511b6203dc202858b1a4a0d3c71e8ce880a3093c0528d8101ee101412e87e50282014414d836f10de095c66487af1e1217846d24257849e02946c086e50fca09740a0805105360dbc1918013053105062ea824f014a36043a69328814b093c052833506660cc45be814103eb3494164864082830b44058c63d0da902961898289049e1f7c12b848902820cec0588d9f057e0ebc6e28e51059636f464986dd00620b346f080510596324c02a81f501ee10147288dbd07ea1d448f692070efa4e5c0d2842f0b72370404288230ef602946b940b1891202c4127833b1b6213b607b84050f5e) (ReplayFast.packedGroup 6 0x3b7c0fd8e98ab1b07f40fb8f54a8df1a6ca37558b92320c22ab0c2512ac1562610e8211049d435e13890d6ab0f0864106824e86d30f8ca8e836882531f8c09455859a16144aac1c325278e23ca220c67d08821412a8ec1532a395606ab28678a42b11049a850bf84c205ea643d215190e138485f502b8fce1f643ad4fe1a0720d0c7824faf8cd6126a0a2c145221d3e6e79c8faf066e40aa782ce991eb211fc7a846758bb62d9c3c986748ef73c147f0833b1f351b4e369877a88e3193c23854f3a2c64d42730ccbf0b72398229bc53729e555fea3686e5276b055c0a993b5064155f63278476aaf720143ad4a819502059c5635579802e15ea8a6d3c70fd1193e327914ca61b07e498641ad82ce06b2abbce072aad55d637f8488aae70f8c38d8b66a21f443c7665571900a3e02a3ed47d165155be40287b6a40f0f8c903556d8aea08ba9fec3a327fa0c9a566c55d0ab62b32ab5c03700723a62ab4c607091153e60ef94f8a91f523c524556796aa293459583e916a1000e2e58002aacb176c3cf956396ce19da4b6c6d312d93f167e28fc908fa3aca2cbcb5716a22a9c2cb8b1aaac309241134e3d80d238f24b4c45112d13a4e1388e928f9f09bc3e7431985020c6240bc279102d544e2b09512a587096c961454d8ac215325dfc69b177d532e37694ca9a3b1a4c68e5273833249ca4d2ce33134925fe0c9897e880f111c20340878ede021aaafc5270b5211dc01085ab09ad024604c8091110600aa8fac6710cde3a8644185c289db0a6c2764843869e210a006c3f300191f3e3438ea0815f0a1c05743dd84de1f3a09ec3dd0279272e1f189ca90930ef442443bf877e47d2aa9cb5124b62caaaa7c34906963cf27fbcf11066e3fdaa80c8832a01552e1a583351f3d55266088beb0aca2ff2aa3cbf10ac62ae2a9dd17b0fea30524dfc36d270e26faa34d469158142fe26e90bea2c71bbc8b1915697670e0c1bc8bb2988b3114a92c38106ea298a5e3cbc715092f2e1bd8bcaaa3b055c127551b903a0cf406c55198502024a483c02103ce241aa8ac8090eb5544e2b3856b18cd54364dd848108fe3f6aa85c7bb21333a6c2bc4e6da13239b2a80c9c9260d29be1388a6ea9fb35ac9a954f981820baa90ad0c5242a321a84cd0a11f76247c84c54f382aa1b1aa76d25b1587157c2b08ac2a6631fd49989242a9d72ca41c18b44960b2d14594837d1609529e37b9074a4df49bc52b8381167104d65298b81070e2cd2092c135024a093aa33cb29294e50ca6e6cdcd04ad493e9278b16a6af519c9ab8b3a8f170f143c554e9900e1ee2935d26b166953967e18f4f29c70d242dd54e19682496c59454cb873a0c82a63c0c308e553068c88b68a97f2cec2af8b2aa3d72d445958b5723d62a9a692c3d51a4a0f3aa54c5290aed529e1e18aa4a93f1db49a9549da4b62e02a47d25b14a552263ee87b8a90f29642af8a4ca49f493c599526ba4d62e0a5c4c7fd0fee2e22a3ecb47078e2a92a33c3c507862adaa2acb5124be2caa4d3c9a707a951460b58b2ea88b2ce49068b80a87b2ca4a1ad25f168113b61eb84ec96f72ce455a8b6d02ea2deaa19cb29285f3a345a0542b8b6216e439382caa83f0a7c92351eda34a47b2a0bcb5716562d449198b4aa393472472b52af8a5a15da8c8d2af232150262a88b76a80f2d449068b2aa807094406389be8d8719c433786c30d7e31ec7c0879318510eb61d881e31b020eb29fdc77725154fe61f189bf0056093c0ab8370a7d700840a253d98ac62b1a9ebcc4d1f01361e1918d00823b04746c353cf97d2497c61c53c5a5ee50fa56cc901188630e42a98ad292032b6448047218e42181a9dac3e1049d257614080170f69152e4ae854b28ce2b32572c54715c9219e2f888671d5d4eb62e58dc08a0726ac0608502a45f169c917539983d615e29cbc65505c94e3e3928512a6f7195412b457d90fe15f29b0d3611da1370e0038dc3049d4dbe729950f0fc94d8623f908ca5472f8492f8c22a53315e474d857e873f4a641f183a1073e4a8a94cc3e305ca26ac32a929899730f8c0d08cb922c1457617282e30b5245729aecc1b241a2f7a9acc06f1ae14d4e40387b4a68319bc33889c1240d4cfe8ad927ea66f061c9d69352a64b0124a7353078cb2170a980c24d04b6073297ac0c105d14bbe2e98676a5db183412752eb8baa1e5c494477587661dc43ba52d58176126a2ecc5d92575456625a848882531f6c96a408b823e04a401d808b01be456287ed0fd13554b766de8dbaa5af17ec3ad871b055d0e8632a83a0a5ab19648ad52c382a63602861c77721854b062bb892ea57f078c1278153076537e600c8df8a56313ec28b52a3849e4a661af8256a51f08343f88b75251b003c07343a187420b9256ec7ed23c12a3e17182e5002216a4892496195ba2584547525d935e4d1a923c00708553e16010810c999f1fa438385a70e4d10a66679125001e004c7c28428999f169c2d58ccf0851459e007801922ce4492920c27b045148c63ce876b10fe24ba916c4ed0fbd489e29f892ea4474f641915221808e4484779519f8f3a467a90dd1cb09a1481e8ad8256a40b3ecc7c9833b1df947b6108892ea3d320143eb4ed99db23b842188e248a932fec5f4854917f931166228a789b9b373439085c2a3bf1d9428c51dd8aa23022619cc330109)))) (q (q (ReplayFast.packedGroup 6 0x1ebcaf786d504aa09349ca44d9827a136438d880906d650045f844d98d8a500409e86b909b2575c18b813d0dfe50041878883179e129c39e8489083a25625e7c6ff110610ec39e956889b304f4a0080232bd60c3426c8809179e543c3ad902b1ca61c348ef86b910121274ae59081075a3114593925f249e2cea840ca8f01a644649604bcfabd60c5c09e86b9179d367638b95a6979f2024af644d990120c3c42080431ec216a42d5950f2056394c5e79081267a506407380b7017637e494587f109b2084c10d8c87163a2074ae54023a80204f46ce8022a0230e7435c87d69b3b1c6c1b5880917e31d6c250819909de1b0c4d2c6e52a120b52361d5e90da9008ea00813d1012220c5f895eb1b3a1acc4d285df0d86449418683d5079e004400981df265a360401193d69b3b2fc4af583b5280204f4404830f2be636748b895c70d72465418695f72a1e1d6c8158e530e2a56fc8088575042217dc8ef824f093a37e42395011ab8e15141878a3f202156fe06983cf1a02361c483801b2b7e5472afbc8090f5e1cf470683ceabeb124c12755f3abce2fc2165c3d5079e077c40485e30e7a0a64165801105ce471c38455f1a3c230f2af7c79712e52fc6a00813d17e257acaf786c52bd22024aeb86ff1082571c39e8795062e095aaf7c6c52bd62fc4a00813d10120c3c82e830d1b3a571c59391190aed3676074941900863d84073950f2056006405d81a31b3a41aa5f8d401027a220caf5831720ba2fc4af486c32bae3d8439e89730daa1e5469a949897e341745f883c5165557b63f49508abd7500416a55e991061a2c34691baabaf394c9a952b5ab1215fa20ec41d08421442808cecd202221fa8ebc26d00fa03c48eb92b4a49f0c3ca3a9403161a338495a925f11ce238c4748b2d15de2cc446888b3107603cc2789367249e47cc25884550a6221faae5ca4d16560dec5834bc7978e2faaaa0cb3b24b62e0a5f8cbf124b6312a840d5cb1bf255023c2d08321121e1484053cba31a4f2c08d547594a6497c524540387022cd2670cce113e54bce9798a4aa31f193c8cc419f833e463aa00c62b02794dee13a92a8a5ab44f42885261816a4b528c7c10928e940668c78f2e9ff735649bd84ba827b04f428c4dc193e6496c4ff43fba0e20fec7334d9d84361fc24dbc6cb05a925ee4db92611aad04f6362813c8e5f0964a01462d9ba21e4c14f91f48567497c43f413da4de575caf482b312f618b418695c70d3e10ec83883b5085e151439782231cce41cc7fd8da320d240647668f2f0062171c14280551b820fc4a0080ab288a044408988f9101a449c09e85f28e5f0c3c2a2917108aa127483883b5147e0f543d79075288a1cbc8088aef13e62cb46ce8b34a0230f9c92f889113fe404455855e98566579e1da9454abcb45e4af1c76d0799578611184b4856749bc159524f965a2bbc6ad8b329a6b08bc9cf87ba90ff2a8c06889f28567559caeb86cd093a25ec3169171061a0b5469a95db2bc2466c43f847326a6004400c86f1273e144c18c913d04c60acc92d8b2d249e2bbaaf0d1711a6a576caefcb2720b9577661e94b0abb74cf4679887e9a6b45c422a905d061e34d4a768b21164a496c3fd8b2d13e6367457754eda3a633cca634d35a2e2115482e926b29da34d22beccf30afa0ec284cd39f21321eeaaecced1212a12048485099a73e4262aebc49d12f619a4ae8d56724de45c2159cb0f166a0acc5c0547ba27a144a69ad05d24d621545518b2d167634d45774f1d866a0d3478e497b8c5a25ecae882d500860c3c07380bb01d2087c7458f6128f60ed483583170fe2144c27c8c87279d25ee4bd95d1aba2144aaeac8e91239574e8f9935b2795574689e8a6692f725ec289506ba0d641caae7c7db0c0d25ee31682d500860c34187913d0d9a1ae4074941901ce02dc4bd905d062e573c8cd86c71ec205ec61e8b1cab9f02dc593897b87c236044bd55cb84fe572aae6c0d31b0d572e3f89540ab93094c03751dba3b6185a835d06f08f641aaae3d07320de120476655c59cd20d3c71b55c38fda13427cbcf97065e3f3aae0d0271f520ce483a55bf89260432adec00f085556ee03e84b6ab73006c2bc8add0a79227644e8294ab6f1eac33c484993ee2d345538b4f16962c6c13388488a0314048d355b582663a2a300d5110c0156cea8e8322ab631e5cad7cccf04ad56b60de849aab571ebc2bf4ebd843e0a0475e53f7900a4fda923c5f9248d0b861708308a9bf1a6c3de810b29bd14de29b824e98ff1cac2e14601a27a109463f860106dd56a628d935f0611569634d95a4a51b10ac00c928cab4f1c6421555a582160c22946c30f251a10aaad1c257053e1c9aad0c133095d1946328865508911a8697d86a1029a052c0979278ab3f176c2518706ab3b0beca204a7d907629f2acdc68721c156660ab83b09bcf379c7d34ef9aa3a0c92754cea903ee3be2572d49307de303463b49439286156c5725591ab22308aacbcdf31661565619b902eab27496c59b559190aa2f82380d14d0e01505e4e683089ecf12d47b34ab995723f224b2c96515b540f66d094c69b7f2ef46048c05119e2f5a691cb1b16ae36fca0b4ab9a18a0ce481e4a3982da05ac51c49a986b60e6c12749479352348a1e4c94717e20f2455c49478786251aac7cb6f165e0f1c555558dab1a) (q (ReplayFast.packedGroup 6 0x8c037880716360b549cf87b50fb608f476b4b1b8d96114c037823b143e3b74365845300de08ec50f8b1b1a6a0b5258dc45300de201c8cd80230d9608ec50f820b05aa4e7c3da87e11efa17dc511d1712aa5287e110821f143e1eea11dc06f08a6008c13c91f91a5e4c04a6c88c304763f4411491c10a8a15d426989b79dae577211dcb93061e220c011845323ce0644980827923f234bc46194d900de26dc02188411ec247344de85ab259e02ecaf88b1b076a08948bc906b0eba2fa45ec8bc5186a30ec51182730ffa08ea58dcb1d20b925ee5838b4d1636233c5a7406f8d9625ec74c806f085e143c5ce913d1dad2e76229897b173a30e476ec2232b8e554a61cc6cb00de008c4bd81b707f6114c0b98171085e09e444182d520ba4aec2d38b2707c2077caf54b9da0e6114c011897b0e0a05c4110918120ba420caa04b938046114c13c94d91dad25ee011845300de10bc2a4c27928d501be362897b29d625ec22980230a9205cc0b88b9304f2220c284849d187201bc1da8209079e0f845ce823d032a1f4c3f195fd1bdf24bca2a4b9d87c21b2cafc82d5224a1b3435c85a70b562b743938b9d125e512a037c279222208b48828d71087601ba61cc54912f6114c011827902e60c3c10380e7016a34a476b497b88a6008c2a4817317260c3c4bd95c72a5641aa4bdc705116a41d22a4cb930a92008c22991e704f247e48f883b503224c0469788c329b21c14afc925f0d9a1ae46f78add190d1526441802308a6479c13c8b9323f208a406486cb0a920b5402189bd061a02ec835897a8a93008c22991e704f22e4c8fc822903224c0469788c329b247c424e8705079e1b3435c8add2856321c9b1906f233a1524835925b18713a6671982d498b74db462d4ba78d964e8c16a4b938d96008c16a8ba717264aec2d485ab036e114c1058223004605c413c85771dae480c6949315264e0c925c9c6b90d9a2e4c186802308a609e48fc8d2f2602479c7e894d9118606441e792c315ba493c2bb4ba997523a626f7cbb706f230025d4cedd1dc92e9e2a2802308a609e436686b9174e088c1088d2f2602479c461819115ba52c43828c3c974f008c3658b93061a0b5422982791fa2082c95d905d0b5215dcb0082e5252634a488c4b938046114c13c822129b24264a35822501920c342a2830f093a1c14afc8a0b04ea164c474883b26b647cc9568ba9174e37bc5c9510b8b664a2a84cc8830046114c11091e70d960b5402189bd017606449808279041e34bc461822520ba1b3435c857715ba4a14298876f0e0a57c458e4ccf82e205cc1058cb393223df2229c6c508a515f6129825f283d114e229842f26b215f25d2ced9056651522beced70af92a9e5779289165915f6365830f08a610bcaa18ecd07f615f438f95c72bcd15f63658453061e15f435c83fb2a863b34217871f2b8e4b2c82e86d529311c7e2a284a7091e442c8c24453a13244f428786c5004615f440386cb05aa114c38f8aa723f24c041e6876d22f20a642f1870700221fa4515d59d238d1c7e22983b50d960c3416a857d093a008c6679543061e15143ce87af0af24264901823d0e3e32cc3068543079a11549398cbb29b2098c9eb82b3145648344f98aa3165e4c0ca224a2b876a476c5158ba5023249dc41b87c10ffa22cc2458c56a3b72afc5fe816d1d31426676b8cce88a71b2c16a857d100e220c84c92cb0f761ee42f187dd08a6270284cc6cb05aa15f424e8023100e42642bc91f926023a6c2f191250e0e004400987e928ae57fa159c2b32c05333eaa1830f1d9a1b1466795c70a8a21fcb0183f72961333e365830f2a8615f416a80231d9a2cf435c86c5100e0c5c8c28545154e47e42848ad90ed605fc12b91791966333a8c2cb2b10aa2d425c4c0550be2476a553d39f2bc915f6362857c8cf7461433d457d8afa550c365830f154e2e24b01887f2c0b4d5c92f560393fe03445584b89885e3b642538b25891e4af24f6c0d3257915f6187830d0afa2cf4a3e8af113ea2ca45c48d5e8afb0f5455386cb05aa550c011830f110615fc497849d0876115406996030afa576493589ed164a17b447188e9116620ecae980d115524d9c54e4aa796ae2a9c5a892871655580e128825323f20534061806f008e00aa4f6c9ed13e547aeaa1857f2b8e47aab00ccf3164d5796af287baa95f44742f64b21964252bc92d8abd20dd57fe284857f0af2201c74d876b27fe150aafec24f15ba02fc29f4199833208b281aca1914570e0c5154f1fa06a0d1c1978f1ea06b3d341969034abf702f47be40f7892e03daafccb3517020df458755f788da15e2af9c9c10f6957ae003824f01ee041401540dd81ba2a7a8add15b0479572e139878aab4f2d544fb8b4d1656115c5a5556996162db41be8b2eaa4b26f48f3544ba4be2ece5d98beea80302f464153d796aa0e0c59550f9a83643e29cad29321f94d6689e850ea58306dc93cc7f124f1493e86180d3250946162ef82d4967b377459e4c1d9cb23b6424090aa973b0f849b18470884f109421385b12895287e7b082d492f70c3c5ef8b9d143e30743fe897aa023135461e44d989ee14ca0ccd10526b104f628891850a09008e26c8023280204f4404836b09421c6c0cc875b202213ba011c02309b20ed48cacbf121032c0c1bb8a4897e3497ca924bcf8e7a) (ReplayFast.packedGroup 6 0x2ff24eac9d51ee93d7630682289c97350424d4d739c9607846b94f0b8ab6231a772c013226d2a4e5498fcf0b923f2a29bc4f909ee14da639c35d073a095a610cf3f069e425a60cc3e1063d2e8e031843d13892e861a5833120812e3e7ab8337207d2e2e0bf8900931703c44c54ac9869e3d3a563cb8b171e2e8c4678ba08aab312c2aa8c72958b445c19049298f261e7c49445538ff61cca2a7c54f158a305c2a98c188a9f153c6108555158d153e2a7856715913b768a2874f1f0a05f274cc351072136b65ec8cfa95c7453438349658e0e321a480c90115c62592561cac32a8d35ce8f28e4b0b6635ca6c4d0b70a25361e6c484aa9a83094c125822695d309441cd837094db2ba4a344a6594ca0edc1e28a6c8d3b1a7412b4d35820a3d72693cb67296a095a28fc7d50a3d3406a8e898e93431f4c4d04cbb83ee3c2a656c711285132369128e208e4310843904c3b89a247849f591ca9873114c1a58fc2986b1304afa4087810e0c7a5edcc931a4d2f6610b820b049d2f3e73a854b1d5e40125e2c34906963d6a5d9c01119592e9e802854b1cea3234a514ba584da46c234ec4ed0d39255e5fd8b9517a607645f943bb8776255a5cecfb5205e0ce484b4b998dda4cf25c9c24f074e3be245ac8b5212d2b660fb8ef0952717442e590c895232a447e447ed8fda4792548cfc71f9d29d6a6e8c03076e2f6a4b2c90112ca2b62535ca5f14d229dc4678a7494c7298c5498a6b119e2a42571cad90a9e159c5714ae7a3ba30422a8cae70aa22b8a5a7d5a509552c863b68b7c963744445158370932f265c7eb4a2b845e4744811499799e6455a3bfc77f132d214e1ef8852943f034408b49ed86424f1c5be4939a29617ca424d189128d1dfeaa58fed0662415a38fc7db0fc61f9c6e6467b8c963502316d3b5064518ae7dd8eff03f23ac22bed25723ed133e98a8530880b194c8ce43d3939e479a11dcb99070a296a0dec2131b65042610d820f16e901be73d84811c49008e441802300de202411d81bd2bd204246b186710cde25647c0862d2602063e9cf82d4821308ec03781bd101204240c780230a1614341e9902b0eb6394caeb91fd076a0f34108822304f2507c32a943c87a7042411d806f101206f4af482d50046142c187873d0dfe4e7c7b0912526022f3c7e8801112e61dac3ca957d125e21220dec6c5004601bc11d810907a606f430e83cf05aa4e7c7b08fd0837b04241e781bc875b08248fc41bd80de08ec40483ad0eb61c5c08480231ca60f4c13c850d0a16133c202862b037a4a342be91e7220e165e4978d22899f01bc011850d29a650f21e9c23b00de2024011850d0a1604241e984cf0fba1fac34787e5080a150a267c06f004604241e9823b101214341d695430a86101431592bd0b2d101659385ba875b01bc011823b10120b54af6939f260104261f0823b00de20240118f8b11060eb4084840507aa0b5471985df189a479c7c08e53032216e43268d8682130eb41da802300de08ec286850b07c23e2c18781092bd257bc1e586d50eda47f438a8e8b05aa0c3433d91f9099e2e94a1e467b87c2070495d8047197602542d48237029a4a4c1d94109875a008c037823b0a1a142c1f088091f160c3c44182d5061a0f5413c81df0cf61d6c30e8e530e2a507cadf84a7093634bc0828109139d19ee1f095ed053254240088a2a8cab3d3c1a384528a9743249098f56875b0f8403788830a960eb4202c66f08090eb62a5806f004608ec1f088091f164f9ca18861d1ca60eb4326867a8a9701bc11d854b2bd2575c39e86d48a97008c037823b1f160c3c16a830d223215dc2a5827923a23d8402191cd1ca636b22a5c02300de08ec7c5830d223215dc16a850d0a160f84404830f01d21ae4af6875b1ca61c5c1d689ed22ce0f242a5842b0b75152ea69854b212118ae815848f26dd150ea3e943c899f20243ad871720564dbc215848f2b71114e73e90b10862432212ec655074a09744c7418f8d8a063a0f9cdd50a85063e037880900463e2c11d8453061a063c0f9939f008e4aec0e081b720561d6c72985a90b5608dc04a939504a60ecc68083cd0597088c8fe41f3804601bc11d8453031e142c286830d099e20248fc930103e609e48f382290322151435c8add05961d6c61e81bd07f65642165d5ef059507ce011930100de08ec0c7850d099e202418786b903e60fec76691eb2bde1d6c38f91fc83e7008c037850d099e0c3c59e8ecc831f133c11d905d004601bc229850d061a20247c5830f03e64e7c2858e532bae07040db818f29a60fec2be863d164d07ce11d84cf20ba1ae4011806f061a3e2c18793011fa2142c0c795d70e7a25cc36a876b0f2a2c820c7d26b20e63b3492d8b3115de2a8c58189f316760f7c078856303e6063c3bf8938899f133c11d8453008601bc011830f273e40ac0e081b71b65133e11d8453008601bc40480231f160c3caa191e71b96133c14c82250eb6187472991fd25863402267c88308a6010c011954323ce26f405d8191047601bc28591f1224a3d842d58e532bae4784a45445385aa08ee315806f847601bc3658e9880df08ec037802308a609e48fc8a1f099e3f4250fcba70477114c03780230d9608ec0b88a1f16360b549cf8b4f197647f48bc83b5041208f43f0876b1efa17dc4978bb324be57e25a7c23b0d96))) (q (ReplayFast.packedGroup 6 0xfec7e1834508a507560ea8ed707f514be29794c6967f11fc85a43bd962e0ef455141d5954a2d145a08b3f185607527e9c3cd07c243f27cfcf8d133a0d2c81c4f9d935e0c24ad294629f1b4d8484a4f479dc2431c24090c09d8f1e0c72c4727a7c6128c3934e4f84aa094c72746758fb61f4433a4e4faa3a51b2418c5b30b5618c484c4827a48e26bc16a465f87324554925445da1ee23ec119807f104e2094418885d28aa1174029950d0cbd25b62e585c90b8e3fca369c96d1f3902067278ec71e8e3e7401783f10bde015c8a080811f3e3e347f58fed0da6208a29dd363239e0ba43b9853a92db393c7a385ef22823e7c7c68fed12da3f6a7cecfe921de0ce482a4f47a08e3f4c19c90d28e6f184c39b49bb8bba19dc9af93f329ce192c00793228aa31eec3bd85511e8d1dee8d68f9c88bb12e44dd877b08ba3fca6c0c7e10f691c86127951d0e4107960f28d8094330794946826d14314ab684b902f06763cfa946c1e51b0229e2939cb0310aa2c3a429c26d10a539ee74694be9ce71ed4ae795f2936739ec4d98e729c4b39ec739847f1c492c1e5aa8b51149a24fc583513981d2086c6d95113987632325c5cb8b0ea22e2c362959e97171b14889805906224e1421d84ab0d3644e45c551138d8a02649f2843b06224e1415c8b8b2b4a042c1cc9113039e362292bcb1d2b1e44145764727a7e61c9cab248499092321a467cb3116062ccc4678b1688af115c63751bfa97e55228c8d48714a5360613a91be983330646c05033a32215945c14b6596da2d945978b6f20662da20dec0e9008206f2918c69b095503e607880f913f1489605a810c928b1ec404c47238e462512909cb2f1d1a2da28f6d49928a947ae0268c7d045257247fa51dd89ba41b2731d0750672409a727ce4f1d0e0ce47314c538b06161c2c48c52a3b7005c63d8944a06313b41574ac38a1a1c122a8ce8d158515362a685508e071c0c6ab4fc184ae181c6ea4acf8efe2e84567430386063f027ddcc7b2a293eb67dd9031065641826f3cfad1bce0d0419e8feca38f155485190ff07c21aea859c5cb216546c69f195570e921cf45b3516787c6459a0a0c2550281155699a8db68a9b15342aa51ab8cd2576a8c2c66929d91c8606093fc85c31a5c390410382060b825dfc10b177d27ae14889ea9bd316146f45167900e4d02654c20d23d931463d192ea92bb1e6c9184943808232a20a0c24702812046402895c8d0707ac9fd45519022250c2a846818d021a0c42c425dab3a0972544ca89189e0fa46284d739ae616ac8f250a3a14636da2b1c56316d14536acd91a915e9452eac98b7ea26f2bbc92d8afaa25335c41165123854e0c2288bce0f04b24cea888c4512941440e15c95a506213f16ace82569b970c8cacc83209a572ac41e18b34999f053c04a8b99063d1cbe397836c9993193489492a6992b324c99b948e99272c0c92d8b0e97170c4415c94de8603506407492cf064d097612e825681330c0471984a3013202840e290ff012a113c5c54099860202640bc4301860202842518c930712072418882c507ca251c255810b2b65324e6db8d2f0bbe19dc9af864b1b0d31de32692a7252656cc8944b4f86460c840ab91d286030c042ef851b06220ac45a7430188860c025c5c2d512330a8c18843078572121a180c099128e36dc88183911b6e251c1ad84a30cf209fc18089190c9a0c1c8918324860f0f8c1834919928e128c33c8997190e24641928b1d02ae2e2c7a349198cf2147c8e9825329a90c061ae835b07c615e43d28ad51f8e0c044cb8cf3064a3be401081570a7a126423a43078eda0e8c993824e86030f8c18091ab1df10c06183929281cf0c041884099894619e448c93a301320104a958dcb24a64b3c64a92f72046010407380b50426088463b877f036a2c7c6548c931a55325648c809914570104a0c817a81332464a0c93a30946098c04c48e187125362131c9471b6e0e24191409992324e8c4a3891928324e8c25186790cb60c8c19292cf265e146c6e588e105f2174c04c82d506e60d6c131863c923328ac48c817102e609e4251867911060c444c88c1324ca3254888851f045a205c0ee82a52b153256515891907ca333a609d023012a065457649199a8228acab08aed1f7e077448c8279299e2d3c1884ba1973a2e847e24a2b8622332433c84a30cb632541b983910572445c88889a106e228ac131c2631b82559c6099137166a2cdc59789ad0f92438289bd25b16d22dfc37b924d0f9250a2609cc131672235c5c0511787ca445c5ec810b0955445e1c8910786b6362264ac311199238cc2518679192a44444d08e0f2147025487f4c95999219e42ba8bb3192a144c255841b0f793d36151913c9993350466485df056256a41884cc999920e446db4cc999920f8c33c822f06220ae45a782fb15aa0d746c44cc986220a8ca3d47318e62332263bc279110643fc6db9023029e02540b981df1a5234d42554c1398ee496c6094de79f760d148514db79bce3d348838db71dfd441e1a0833f1e1d379e6f390b7aa9e3ecc1a68efc8e3f1f4c38f50b188863b327d6cfad20c13d361a1833d068a3d3284cc2af05a9420e96982d4916b0f2445a4f1f9e3e517a82bc0470e9d3f3ea8e831e8aab51642aa4f479e8e3eec1a790a29f8f0f8c1ae8b669f0b4cf49e64dbf9b7e) (q (ReplayFast.packedGroup 6 0x143c994870722c220c21d3c30f0bb609f4980946b0e921cf4ab141d58f5a55da00ac081024e0c2c04e801503aa4d5c6ba87050a161d341d39145247210ac2dd8542874f1c143a68d7504fa0c3ca6c81cd23f24c0480787df19b20b540b785bb18c1075604081270616027400a8281061e07549cf84a5074e142c3a4873d0e9a2d7416a829b135e0f5c24d8f7d04ae193c061876b08ed0e9e252939f2472451428783a71ed62b8c8b0848f10623b5c4ea916507f50e9e67991d32412079c2bc93290b5211dc49793d71445075604081270616027400a828104fa0c3ca6c81cd23f24c04a35957f032e0eac394873d0e9a1bfc252955116ba25cc24487950ed624040ea82b112b2227c4979499212107564138e6d29ca4b4a00ac27d061e12941ea83cd07c20db40db874f002a0e9c62881d4874f2d74af7436da9b247e4abf89a6813b0c2c0938081074e0274369836c8e631dac8e5436d861e19e49f984a30a12113c221842f04fa043c39881b71c664514888829b055e0f5c130836d0f323e1419290fe86db26841b68d2b1df11cc60d294d923f24c045a783ab0fbe469c0008b1d1e3d1b4e18786790946142421d844f093e110c8b9879b2226472c3988e3322220a6c1eb8f7d15262404087860d079a0e4c369473184fa53648fc8848813b0e9c1858127010202721d8c37d165900068028c3d1cea152c00088231056449c47f8bcf0e620d4c820409d8a1a127c221827d061e02741d889b7008e4aec3a7817d0b520f8c1f0802108ea3faa4dbd4d923f24c044db93571016415478f49b78f76474c2a285791fd6149c4db43b18a121434221911105360f5c6db8f7d07361eec45a8b652066379a1cdce5f0af22b8c2959284813b142424f844304fa0c3c1e683e1013a415c1e683e107aa0ed4a6c91f9134e135431690550b561ea48928c870022489c9e7409d879a0f842219111013a3df41cd81eb0af2240455c409d879a02748fc8d65134d0e9e09383b1074e2a545bd850b061e45149bf85d3094a465c9af849a96f70e9c1d88e3316f536865b4925f165d2dee54a808105aa0e9c1d8830b228a4b5c40292e4952b0e9c1878a9527e6540a54ac3a7076238cc13e83a70a1e02041d881b70616049c16a829b07ae093c14d83d7061e451454a90ff22aa1c945bd8ee3094619e48118ad51a5733cc4808de696f753cc8b04a9585360f5c1ea83cd07361e9c3cd91611b610e9e1d881b7024e02041d38a95225a0b2431486230ea62dec14095f326ae417484b83451f692dee13e83d5079a1db43d983e12732093a54ac3a70a160ec41858127010209f481591450e9e011c02482d525ae26bc40283d526ae16eca1e43a787620c2c040850f074e0b2415e913d061e413c8968a95012a0ed41e690c31dae484ca538b7a874f02041d8830b024e0e9a4eacb0529c10d5e5878b3517020d5c5a08b7f0c262e021d3c50f061e16dc0db827d03aa275416a829b07ae093c3a780490bce2a548b087250556458ca4d86571dc62b8c18e83a7260d2b8e8f68abfa2e23e3419e9038952b45148aa90fe93ab09f40b780470e9e1f643f087b526ae15fc84a41d58a1e057c1da83cd07c208dc1278047009207ac1cd82d522c24efc0ea49d38afe4d8a1d8c08104fa07340c9946b260247e4a6c830b024e0c3c1d890991092274c2e987410ea6558a4e9c2810c3a274c16a89590bbe3d94325934693a74b5c9fb87de909309f4187881f134d0ec6040827d28d60c2c093830f10920ec41648db6876309f4a35930123f253647298ebb07624d5c7e78f1e90934c048fc81cd29b2269c1ea82910c5a20142dc85ab0d7641547c093b309220b2402689d28e3f0c3cacf460f81820e8c3078ef88aa324bc9e74503a8ca2afa131c71f0a09032e3d18ae281030ae40e281bb04fa4ce4162838f024e098c04080cb0af20a040e2804d037609f41878551087603f428145518502143c252819f0a07368418b824e8197020416281c5037609f499c830b024e098c02682b9071e0e2418780cb093e10ec28480fd0a06128c3168a95128d140e0e2850309aa55fc64387bb16c9140e14081c5128e1c1497b81cf0a0640f4904892f23d9140e0dd8503039d032e2a887052afe567c1b988491a56496c59b80cb01a624bc59540cba4b64824a3380cb1925212625281c506e6519ca2a94e5091e3e322a8c1bb038a0dcc4a388490aa2207e251862c8aa315443dd925683c71b945a74081824e0f341f081cf03d615e41e6812707c2073c0f581e30712513c0f3827d03760c2c7e983b5058a071499c8263009a0ae41c78373034a043c48089d5085e10ec07e802b0f1a207c04049d5861e143c252819f005616bc2e0870713a9098e1c78389038a110c99b8401227655442d5801304c54156a8e9054a66f0f341f081cf289e07ac2bc83b5088607141b9955113ab0c3c90989d5266e23eca338b7b0c262dfa4eacb7b0dee275299bd25b15794cd611295871a4a1f643f087b2a6474f549fc5303a60643242e690c6a607171c2e490caa5f30e8c7e752f78fb24be2975caa507862ca2969d45d23c651f25a6d5951f6905965a68b5102ca2d52065cb3901962c5a946ccc921e1455604a85ab257620c284cc30f27e6403a84ad5d928a94156ad993c718313fae76b917123d93f6e06982e72b3a16c4807849a9857) (ReplayFast.packedGroup 6 0x35c400a8aed04fa0c3c28784a51ca655bc9728199091e165a0ccd4910332007403fc2b10aa9000e001801506ae0a7413e830b00fe05bc9d982d50b4e150a03fc29d04fa0c2c00a91f92482536469780030a1601fc45187af0aee55fc92783ce80ff0a740018e5304fa0c2c0e6819303225364697830f00fe0b542a192d7074216cc40295cc80ff0c3c0008003076a0a7400a8d2f23f249048b9827d0a160734252861d08ba17fc729830b090a53640d2810f0562180c2bb83cf0c6a0e4c927889f01a611bc9a5802d1b4200540f781a5061e043c2a58e75200a2ea402a807f1046203c7c486552392396232acc61215d180e729861d076a2014961941f0caa1a722ffcc3d2425117625f91a7093616cc8074357871e3f4214ec38f0007000413e800328d505963ea87dd0f69000e000801504fa0c3c47080031f7e4d3415c82c503be0c7c28784a5033e0c640269551128d000e13e88e1061606ec1b98001002a0ed409382c515da093cac48fcf02ca00540f081db080249c441795510b5216ac88684d7034a0c3c0878003222a117492d8c93226e0a741ab4003802a07bc08790e31dda3f8c4aa800282cb09f409380150376562412782c50572013400a8001061e1294287819f1ae2259c2d785c112ca25e2000c50d000103f675e89432302546204ec99d1f1a0d34782400184fa03f42848015061e127c09981270002027416a828d02e6110c11b81b71efa2bb45ec8d71234a0aa4a8f816521fd027600a8173024e04cc13e828b056210ec11b81b717b20662000c0fd061604cc24f827d0a1210bc00a830f23f223847e892410886000488885430bfe180c8cf880b0aee462c1e74001802a04cc7e891f9248209f4470830b024e0ac400a827d061e00047e790550796202a000d1c10a8a09f40e68191002a0694187810f013a134c0009569296102762ba880b079e027492741658de21c9c497816481fb005413e843b088607140dd8133024e0ae416281cf01fa013418c8d71076a222a418c5cf24d24caa413d03329811fb614f842a8e9f0a042f395f28e031ea440546978e921cf45b3893b23621a5c3c9897287371244061839b1371005604d80148daf342c8b0465f88864a522fad5692425032e065855d0ab62ada00ac13300290ea63d08795137105560aa809c860b0a34036802a81972e0c2b48ab0810303f4991401581960054187808105c719349774081824e0054065844f01020c1413e830b07520f8417185518022450a1d4c1b71efa26ac06083a92b3a19b2182c30f10da0c2c17282e707c203047be40818196113c00a828f024e020413e830f29b207348fc930128d606440cb92470e9a1d4c16493a5094a01344eb80c50f7a126ca0685f5274a0a3c18286290afe57cc32f82ee8a8340e48b8834513390c16356892f09a6131a065c015024e020413e830f06160c141d780cb0a1a12942a0939f0bc6073436b8fda8a8305bc069902b0c3a394c24d90570a16034c0e691f9201e507c2d98805234e15fc49784c7990e2d2a1d7c5df0a35032e18282b1002a0c2c093808104fa0c3c263849f0a824e7c2f193010196202c38040cba73e4c048fc827d29b20c3c06585e3051e0144abf8a8f13820eba065c5e301951506187827d0102049c00a830b060a0ac426385090876127c217816f01a615042bf880b125e2d2c2a881b7008e03f418b83a28aa307349808c87032202722a0c30505620c2c00a812704fa15440db80470a81154618282b1002a0c2c093808104fa53640b780d3151e154478c91190af21eea2a8c76d04fa07340c8930123f20694187810f075e0ed42a884d3013a1ea435645518a7a00042bc8550898f1294a35850f008e067c26346d780224492369cc2f24be2f9a34ec0012545150607e84c787460f8454743a3836e0a3c1308f7d1aa626aa182c0150616034c093808104fa0c3c16a93d1060a142c28689af094a126ca3c8c832b390c160408127002a0c2c16a830f04fa0e8c18282d527a209f43a782d504fa01442a1430581a60c3c1d083048747131c9f98019018234a415743a18a16143430e925c860b4f44069827d061e1b4c221849f0a120c142a0857f10160e840db8f7d0fda26ac87e83a326c62b3a1d0c0d3125e1a741d088b48a8314249e880d30a8215e43b586d7039a47e42a18191221515069e880d3125e1eec1da90fd07424f3c1288195036e1f7c2a08c870b6624f23a7c1b71efa26ac87e83a307524b9c6bc46d7836e3df40f589aa8da74f44a35850f036e3df44d590fd074632e41d48d79228a1b5a34ed4d9039a47e49de8d6527b9150e14d83d729b247e43ef436d85360f5c5b3836c8a73177c33b43a78f66578c3dd439b8a7211da1b6c7a70f36422c17f869c83ab44f47c5850e813b469c9e38adc802b049c040830b013a005422181d5273e444414d83d71efa4e7c286849f1586451438f8051055e0db41cd92cb24fe3dac6799185120224bc9eb906e86db0ed48e083cd03d6531c6f741d5802a1424286809d010209f418794d926021c9c00a809d024e09f4040844f093e110c185930123f253642868ac306da55fc9048feb00a21f7c16a85e3224a1c1c00885b908e901462d38050802b02741858081061e00540ea8281074e4e7c2ed9577228a1e7c3c985430e9a0b54276873d0536005c1eb8b668a87)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b61878679100a486413d822d0cf62e845a8914b29fe2caa14ec01502be0dcc1da839f04f60824093824f03020004187948f0676452a13ec6290e861d54ab1408985a2079c1c5801500020e7c13d808905020d6413e81650f76201410593e105720b1409385e717b2270c27e8e7284fb079c1c5830b01120a74187857722320dcc13e429d873e04cc13d830b01120dcc187829c81130e7c09981e707160054000830f04460d6422e94f5096a1da43b3876b05720b1409385e708661294af3892f0112123c4ac445d86e60ed41abc30b061e0d5a219c50727c219021acd23d0029079e00a8359061e128c33c813300020e440f3839f04f60ae40938433220e2f62219c9a116350f7624f8516873f00541b8c00102f10d6609980150616079c0938001072205e413d8373061e0d64a568bd886b31eec14ed1d104fb2c9c1ab41e7802a00040bc827b0412049c1c894ad049d00561688014833b1f248664199900a05945908eba813b30847da40838b4e16ac9114081957a140a035c06b034500561628015010602740cc819d07160d641ad835d024e04cc09c824f009a0a0418784a31df2079c9fc829d010106760cc8015061e049c09c881e813b020c00a8373061e17746e394ab0cf2128c28d86490c9606646e5838b1f8e0c2c3d28133045e110c18784a5261e102c1879467226e452c1c986870139066604182c5128d020e09c8127057204cc1858015061e45cc16286790f1a1e9c3cd80830716066424f945b21160e7c1af824f088606741e6843b23d5067602692bf03ce00ac14e819c83330c3c33c879b0f4e128c8b98001094a06641ee94ef18fa47ac306900b04fa0dc21eec001079a26a44d141999b8e39044dd4083802a0c3c33c879b0f1a04e409382b902660c2c16280010722066424f808283330c3c00086790f361e9c87b917324e201340cc83dd23d5066618786790f4e0004251879b03320f7643a8d2683330004316810f03324cb487e8df909d652020ccc3cd0c5a269c95f890704a23aaa041d45b2075005600a808302720c2c09382c507ba0e2c140830f128e3f3c31685b30b7216ac3b894b5102206621eec43b0a950056041843b00290f4e558925f15450d5e89b945522961a1caa0866107a6117200ac3b506160dcc000830f002a0e2c649948f030e452c19d816b24250cee19d84b316690cee40083dc802b0ed41b98357002902763099495110e10ca041c1390266049c1628083013a0e2c19d4597aac2165c4d5433b928e3f3c2cb872906e60c3c3ab833a8b2f558431e409d810604e40998127058a00041c8801d013905561ad860f049d02760008391128e0d6c127854b093e559c2218281009a40f404e4083858a04cc09c830b024e0ae4000830f01060e2c0aa89a306b6093c30692fd0a2d055624f859705220d6c1ae8155049e1c0457483cd088647aa2cbc0011b110d5e89b8687072650cc6d086f70e6905561ad951d2b060c749764083858a04cc09c830b024e0ae40008391076a0c3c0878083085e127c1ab85070eae36840aa8ba686af110c041c00107221ca487b8373021e020c148944f0c5a16cc2d586e906ae1514a5b93b31f862b242294357a2b20d5a041ca73046623ec78185ef00ae020c4b690448a97000428c445da1be49d459a43d3a4ea39ec59a43bd88aa256a058c0b121850e8622185188727527459c4357a4820f5219dd2990f764d5c3dd8e6d1cf61dea182d3c307790a76000830f087612940cf851684fb40ec958419980020c3c81d83911016481a08fcb2b112a2d42063c7b323fa3d9a04dcad50af213dc29e401580020c3c52a8b7f170a393459b4001802a0004049d3ab062d005604d801500020f5c14d8093038a0b52049c001011705bc18b4015802a000412a808b1f7e096c90582c50cbe50fa045c09b00020054049800104b600548f38255248250ec045825f07c609f46928575018e4ecc89d882f0b56004c31684d71b22340c19d8e0a818f0c5c000409381c2031c000825b04be00540499334818f0a64895943e81274e8c9e2408b8002000e22183168003005413e809301c2000c0cc80150126037c07080010502022c4eb4001812600541068001023e36f2000c0150126066400080c7274a037c070830f13ae0a2c14885b70e9a0bba0ccc2d10001024e000830f018e024c07ec74d29ad024e0498001053a0af47c580fd002a0b44164827d23a21552049c093024e066400a429d81fa031c0498001024e0b441648015061e413c60990fe833306dc5ec40fd84fa0054093809302e608da063c44f0001024e000809b04fa4ce400a82d123f249049d582c91fa2113c0cb850f0e9a1d4c3a0804d03222384697830b012603f41e785770ce6462c4eb86930922031c92582ee81fb0f2c18f82ee812700042278fde8003026c000400382e203f2000c1330002000ca688015000605cc0b88199024e024c0e28f7d03ba0c140c74199802a000c0b98171036e06640e28093000209f4a4881271efa08dc57681e126e60a74382871f0a1e4b2c282429d802a07840ee8127061e1d2439e957d094a126c34b8b5d0b2d0666111951917b1024e00181b7038a00540b9800104fa0c3c04984a502022334576823703ba0a041e98423033e384403f4093800606dc0e2801502e205cc000827d2922024c7be8bd9046e) (ReplayFast.packedGroup 6 0x426c42d885d10e2204c45a891305b641442cf86430c7e091430b86190ff21cb448644f1838224aa122c4312082033482540a980a6216c40780330b960a0c1f885ef00ae450448f893d1f124e2c08981110ff21a1438781890152245447a93550c6e001442c875f106102a64698245015213c2052c5cb00a610c4052493d8b9610c402b843285e324f44a18ec90576399415e9059120e0bc445e8fa500a6218c414885b006e0a0c1f8843100ae4f6c40681a502764ccc8204943917a250c15c90fe92a71c6cabd4951800203a24a7c00102e2506a4a1c93d043e50da49ec2b9205a22f47d283431e550bc6178904a9257000496042f18c0a01b4178843b085522d617682f71169241e05680ab20a233c480a48d599c2277245ec16f208122d6660901486770b1c162833a8b1b0b1416382b102de008a0a0ccfb00ba003c0a082130b19030e06192dc81ef086407b9586914b55f401086c68463095c4b992e70461228e8388e6720d244c47d4489f9e3e227678e94611e79225621d85189117361c257423b84760e0c1c08a5c910f04dc257486d8dca304c78948518f762f648848d8089a7134c13c8512909f0a0440286230c5257ca08cc11923e628620aec17102b9212637e8b0090731f4c4e3482d8072208a04ecbc50139208e2e7889c9043220c009801b28323fd240fc79b0fe7506419247c98eda22923cdcf5d045d1e36200913b0b4e56f23bfc0510bc637123bdc4fb283d1dc622195508eab3e8c4ef47538b6216a49738d9e8e870a9c30347359eb23d5423d8f508e4f0c4417e82d48e3f1ecc28f86808e030a2c18882b1282d1aa64e683108d3b0ae44ac468ba99a0e420a5c14b025d1a0672987b28a3f1da43b38b008993444428a448b8fc61fac28f95650949117e01b93b7213503d60a180310bde203c45e868110b23e24264845f01ea122a331c2592b59182e2b3856116d116fe0f590c31aca093a2a3c099095d148e40385d50f2619bc3578dd118fd12368c49363262d103600084ae851b0a6c1eb828d2ae90f4e35e92ee831b1c4437b942880f72ac41e98aa3123a238c46a925b031a2ad403d8375153d063655180f38706496a03dc18d146201ec8f4876d0ed62aac5508aaf0a8e148c07943d3a6ae0f4a0c5c7f5031644fa1dfc8e9047e49520c5c23f264104fe137870f070e50a206ed5b10e09036e136807d0ffa0e1ca7d931a80f719fc06d8aa500f62ad409f8ab3061e1a3c34889e715522a7406e8a3100fa09b48c68839106e2114468887712be470c4918a9f155a0a6c89e83731c0a521206ecab1027e2acc3488a9d0d1e2aa418789e700f62ad406d8aa50cfe1f8c3fd92cd0016239c471892110ee22cc4919289053610c4551890901b904fe03d8ab501b62a9433f9495122a23ac09f89e7284a2ac209fc07b156a036c55286130cfe00045188aa304de0e1c2df407b9562254403d854503162acc09f868d0d161fac3ee87e3002e30a4a7a418b831a28c400089e704ea036c55287d50cfe1f8c4a883bf031631d4304875b0a162d74556882115510efe0c6838f1461062e03d813f81962aaa03dc18d146200044f3827501b62a943ea867f0fc625440c58ab31d4a46e4354860911c623a443b8911071e1d6c2858aab155a2084554869b16ba2a7455b80f10cc60bcc3f98ead077e01ec09f418b8316200c551418b831a28c400089e70d1e2aa43488a9d04ea036c552840d01e7142c55640db9562182c246818b155200044f380f304ea52bc06d81188c172ad4286848d946206363808ab0831712143478ab103160634246418b831612364f380010e0228c20c5cab51566062c2868a30831b1a74554869b153a03c4558818d082b52bc8f9418d94622aa434d8a9d01e21a3c559867f0fc609d4a4b8aa50a122ab42f68d1b11ce238c474860b11a221dc41d892302360a6c02a802f010a24244118a9f101e105494040db84ea52bc8c680f30ff619fc2f6931111c622cc246805701b61a7451840db8bda239c46880ad005e254c4a78509155a2aac387871f01b60634416471f8bda238c43b82750cfe1f8c2ac847f0d522a8c559925b06fa1a4454f8a9d260a2422380caa30d570e0492d418b84e21ffc33f8953129e509487088e311d223bc43b88b31076244435585c703162a7434d8aa900164c442c0935b00f211fc0568f87253a036a0c5c5c704e2160c1ef80f1124646f48f9811b00aa17c431d802f015601f430c88f9224e2034057931d0316214234ec3e9154519ee3258fa08ce74c647e242dd8c760b7232ac64b19c9183e69d8d148c07509c42745ff8bfe2fac1378a848bff09dc53745b7966e00041878c8f1621145e38c8d8c8a072c249b38aea894b1f54a44445d84ae0d745be4433806624aa1acc28f137a0d621d1c17302e20a3c0158d712bf50e7e0db817302e209e41478359003202f440b83a286b30ba4173899115d90cee158802280d713f4035429d95d62c0c25b89f084fb01f4a47422d8a324e34289409589fa145a044ce271de210c47734015858a00540f38089061e09f414e8133073e09ec185838b06e6000433c84a3100a486404a9265024e3e44116849f28b6388419d820b15aa4f8438c89c286771dfc5d08b1f28a908b61878679100a128c04a827b1f220004116854504161e649f089c30e32341c5ce8c39296d)) (q (ReplayFast.packedGroup 6 0x136456e45a38fea37a228acc0b15cd14063768b9287bb234c93c43bf84b214021b6c939203d0a3ea0082e683cf0efc9a14125850209e4894401986160062060cc4521c2220200cc679026e193409280c103ce145497792a7051e1db4ab7864d05ce00646aa801106d9079e060828f0c9a0b9c00c8d550a96113c28d93f30bbe0abc0f382d486db1db43d38db105c74b8c16a40c1851e0b8c000851512a64e3c14792a70c9a0b9c060851505c6254c00892e305aa4a4c1b6813913950db600091e322c21e9c1ee836c8a2b0a3c6aa8014824b0a3c32687b1128a0f8c1738cc90182049400a864d128a0b9c3d88cc901824a9c18e802101a60f8c2d18515027218dc34185788a2b1e642bc8f2d251504961f1800105a6027c09282cf03420d94abd8514928b193417380210f62332425183228b470004326867906164cbca7c82e7176653ba147c5a30bb6193414789451b2635543c9879f0e56170c372830b1991251618585a30bb643c44a293292519251614785db100a19343c991db002e13b409b928d05ce0044010912528da0e2c16a4563ab6e2512065c07b0196158c5b749a384f23fd24bcc3b5045e563a4b3c27d1b81257e13a92910231256e9b891f2929f2cac57984b716a1244e1a790c8921700ec095952a85430a847ad4831887620a624790088c87010c6fd455793820afa225c48f1b290a861508445274a0a8615093451c7d081623f80ad2656081431c847f08be155c4184417921622ba150c2a1199a3dea16cc43112b50a867bc82d905423cf216ccf7905b23a9c41485c7005e01c4029885b10c6217c44b8833120a105c7b186430862247c0d287290886249a16ccf7919be3c3c022844b026654ac6ff8f6d1e36014c42d887105b2244a150c2c505720a84787444b9eb6112c71f89671d4e257c78d86c51ef61a7c18680d31eda11fc31c8ca51e1e0b244a7496792be3c6c1878dfe92bf1b2c7bc86c51ef618ec2258e3f0d3e259c75389791e1e4b14052847f12be3d8a4bcc44b1c7e1b2c4a7cf790562253a4b3c30d0d963de4414830f008a54ac7b68cd30d8a3dec31d844b1c7e1a7c68b82a1258a029423d8f631eea18149df84350856068489c4965861e334a225c44b25e23d6a4afc0cd1ed9256e02b803308660a54499891f014a09b442d87f927da5482225c44b1eb5255601d952a929f0a84414c16f1e1d0a8678a82a110523a9c1228f5a90533c5415080330972217c48288631066216c44b85cb129e3dec7ad8417886a03342338f6c854317c402a80330972216c89382a110c620a440780711ec6190c218891f014a105c8a08ce71749253e6668f5a92871b1409984af17160b52043d189158a4a14043493185c24022363c64b0a4e32fc76d802109ae1b1c2d587a50d824dd2483c68f081d14c693e853109361f6caa645d984a6092c11443ab845e01ea1cfc1c51be9019e4d795a500ce3e72144c67d04c5098614493f4820f202496b401da0ea41bc26d906c800f4aec2d48007229e084c469801d2452098200ec007229e4aec2d48bd111a60e7a003c2c5058e43e4103816f11a6010415880230622001c4a78cb2800f4e7c0b793a30bb243e416382b100460c44110821f0f76084c10388d30082241c00d8007020e33e400e861d0756299caef490780824e7c0b793a321f224c4110821f0f7627ac96f8b27120d24c6109820711a6010405a8f7d217d24ae11087ba92534b2c2528488921b124c29f4907a0ba40bc197909691eb0884a1b48d3a47a0c5a45ec3e1164e2f6a45ad3d31c2521663a685188f0b1e1483390610f02419218ac31528122e0a2dbc30f0b6d1dd62e186a18556456a291c5db0a4624a2321ce3f127a3d8a30fc47f22de02b49d345fb80020c421d5c1df199e0eaa253c0010a1a220c2fd817103be0f847be81731a6a129a2fdc38f04f20f840ef850d0a160004257900910121a3c2fd8dbd0216041424991691f7e08a470687170e2a1c6c1e58e0d0fb618d426a904d03be220c30f86430ee9187e2d485ab05ce4b3c2bb8ac5218517ee2868001095e17ec011816f274a0b522fdc50d000212bc13c86a11012187c38b85fb0d8635d23afc2f705a91cb6011816f05a91a8618685428c870e64111827907c215dc186924f15ba469c0098d2f22760b1c177463f9d523dfa134c64b1b8d09961328269149118de49886d68a3f147c8f445f38442167e27886a0888f176c1aa89728213334c08480e886ab19247db41418bb60d549c4874b27c502a682080a91d9205048258245886a4a520a0c141247a3caa0a0c2451ff2050442d91270be602a4764923b20b2218c41488bd1f4a4d14732891f127a029466187f90e22363c8ea40a981524d1473240a9917a3e940a0885b112e111c01b88631066217c482859f20b6173c2339051019a02a4825459f999a4102054c8bd1f4a366c6cb80a927564162223c8bd1f4a366c6cb8435088a412c82c80a9815202920d8c6c5095d05060a09059117a3e942238ec92656416c8208445264a3cac1a181b0888f050482c923b208106c6168902c828322f47d285cb1b32014c25c909b03624104732802d1d923cac096844701ca05049bc42f1807a070ca3942db8cba03a49328678848b091415e9058848b0bc417b901505da22f47d28d9b1b2e172c15d8e65057240b44a18ec9120e) (q (ReplayFast.packedGroup 6 0x425383d50d8624623f3c3cf079a0c9481187af0fcd21f63f5838d12a620861ea8815894e0f3a3f5c2bd1f151f9e13c88208fc3032c73647d984f2533a37dc24b299d1b6e7c5800112311a4638d8f8b071a000446c89188c27114c76385ba866b0cd4054834d1e410cd6199833505410676a4b861303390056001809f0029199600182791b55189e0f7816714722a0a213c48f084d0f8e3d3849a87c309e418c40a79e7e029c9d58f48814f0f8434f8627014d0f861f18eff07c23d2c3328f430c721a4474b847f19491a4632f8f3e8ccb199471c83e31dfe3cfc06680a51e8119969a28f3e87c70f8c313c4431e7d0f8e2268f3e814f12bc053810f07c23d2c09b81331c723a5c23f8f3f1e8603347a086271e9210c402b918307c5189e9d58f3e814f3cfc22181331d2e04dc71c802f0002043c1f08f4b0c4e29342268b2b1dfe09bc931932b11120c2c431887715e620cc34380a68c4f0c3c5a94615892240221f9c0030d7a40321f2d3a31b6d0f8e0b78efe87c3333479f43d9800600521ebc38116510ea659e800114950a3e001828e862f0cf4194833f1df50bae04781cc850b0f641ef8b9484b709b4313924884ab274430e424d97d2300c3308bfe8127023c04b8d1881171a4491840738b3623fc4328053136500b60a590c680070f5c14d8093005a022c16a831700064bc2016c2c5102a00b201fccc5119500b6016800322760c5a016c25b005a0ea4016825b062e01243628d11069e3862016c093062e012401f8045005a000c1eb828507c20f94804848500e632d46448cdb1a8e348402a83f31a6e1b6c0668d1f1a6202ac1f886fa80e7000c12d90090d3e0c5c024803f008a00b41f083e5049a0954039915d07c5095666a834f195d01ce18b803f005a173c14a885f120a218c419885b112e21c400882eb0092000c2338f8f04aa01cc2f98c9e84ab173c14a885d1026216c893880f090a024c33282550c2a0d3c70a461587ae17c430a887d1d5d199618b80cd19fa0d3c70043e38b9e0a5442f890510c620cc42d88970126000c18b8cbd1afe324423383e285d7173c32d8093062e0f841f2829510be24143328633116a18e431d82eb19220f8e6be80a5019a35ea126c65b0499097e4b394e084ab0f5c02a80931a1a23b467a424d87c61fac3ec801318320c5c02480450fc2093412a87e7045235144a3425b87c61fac3ec80131832096c0f78317000649c43f083e10fb20f343da88bc84b74e1418b8003080220bc2d5807b07c61fac3ec801318320c5c024825b04be095488d8f171a4a15d426b8e0b1a7a0ce46c848158006554418b4073862e01cc65043f387e602b440a49df8b96426a4ebc7110aa510860e1842090e7023c04b802a88434f849f743a98d8a352a113ca670002282a0f9d5590876402424a849703e641342878511135e0ea43a8850100460c5c6de41f38876402424b84951062556427a84fd09f610841d48ef313ae14643a482272b1239449008973050212bc3ca8e0d0aee07cc2ed8b271f1a5152113c5191de60f941f1824d07c21f8431a87ab0f5e20449d486591ab221cc5d9822693af20c427a843b2012125427d83a91de6108c24b9559000212bc6f693c113ae008c1cf82c5287d275e00080a3058e50fa1d4c3a90a4927563ca87a109d9272e2ed89c912e5035e27a93fe814f378c06b80a705e526ee23f89ba938f123c8ce49c38a4e01d24ddc639015a46dc9648cd083f726ec0fd81f91da926ee56c90a087ff192c1ff412f9ea604bc89c45979a82165a4dccb6310962bfa4dbd1711c4a069c78249a98b76114c1a68f4e934f0c3c18f944f13da054c46649698716532c81d4945844a56aa49cc5c313822d9c3dc48d3826212040a58939019a43442f990ce826304c446945f3aabe44cc00880131cc105de05f8d3508e9052e0bb847f02463b844a28131826248f47514131888655441a78ef68247048c4a289690cbe004c0208f57062e0d3c1a4833706864324849903f20e21b94a36860d06b604bc74541238cbe0c5c4b48945029643242f98f5706920cdc1a19093207e41c43728e8b0262048c77c89a90c59052e32f894502960d3c7ab414b8cbe0c5c0a5896982ee11fc23d90c10cbe3bc24a2c17708f62514860816f1fd125160bb847f128a3f2c77089691eae04cc003496982ee11fc77095b521260b1419f907092a315d47eb494582ee11fc32f88d382de3ae20bbc1771dd62cfc469816f1fb9234e469907902ee3bac59f923d06863da2469c8d302ee3bac24090dd167e37f449c90d9268a110c9d99551201244ec2d5801309ae14a44838015095d24e6221882e91a700040bb8eeb0902437459f8dfd08864ecc89d882f201212bc2d5801321b21a3c8f084d709ee14a436682568f4f1ae425741778cbe42d20a6c14d0afe15e428c8875100a467c74d414d8afe1e843ca887504ad052e11087a702ee05340a5941a8f4f08844a843f580020c3c9a4426187ea0982102c5cf040913c646984f08a03143420642db80320b6a0dec8d303790efe3f08500849309241df40e591a60392397c8d312d1112e21e844a82bb06440ae46638fc6198a082c10529ed1a561238e4e83cb079450c430380ca0c0a081c69502050066187801881c7010407186ed8426234c64c413d90ea04f2326d19315c918de9c3872e89b3) (ReplayFast.packedGroup 6 0x37242e18dd50c8e49b41f982f1009f377c2188c96807b16242c385e90832013c02b803d192d17062c285830b82325c17881ef0ae61de49f345c18b12161c2188057099b549c6ef4425a70213d426685b30b7216ac2e08425092a2744287456f8ade45cc33c84af24320dc22b7c6c10f4a19e228dc6b126bd0fe693883011b9d00f601e83f8899b4f9c9c043a5a4e20c041d28dce888b160c5b443a5852a0b6c93883a509c2375c8ba829505b60c049388cc7074a402426f8dd302be16142c38583050236d40fb834b1a5a177c03d8b7716e2350427a84cd1f5d0e9666383a511561194a9c847d1aee11146eb43a5874a331a222d1751b6a0d2c69685df0d8a146a1d2c8dd074a375c8ba834d1b690e962c2858308fa15ba15fc6bd0ba60f4c9f9935f0c920afa180c64b07a60ffc2ee8ddf05b60ffc2ef85dd289a1b142c38cc71a5a37241808887192d0c0601b938312e90a26237828885b704cc36282db0487032432d94370cf21f342c2823904861f0c2c1925318e220fc51442db8d8a0b6c14a899b27d254bca9580430cf2128c18895a505460c0480d42dba65e0c3432e801901d2111416d86790d920e641d28774888b006425744078d8a56821b3c5df07fd0a566f58367052a49c470d436786ce354421782951c3637ac2038435088a32ac6fb8e172a2e10425cec5890b0612745af46c98b0a160c5bb4295852a35441b3c16f1bd50a566f582950066173c1b38cd722be48ec70b8589101e3e241228df686cf0d9c9d58e1686cf0a542c4805310b6203c44b8f891c6237dc0668e02852b0d9c65540c3817e030a02dc5ef0b12161c02d82950d9210625cac5891c6254d44574367a68a37aa1afc36706be008a5c9c76317a92df633c8a952af51c861ca800480d301a4154872096f70004187888118ea31123f3c1e104f2065c3f38ab7092e14c25bace7115b52dbe7438fed127a434a56dc883012e023c3324a8d9106125c031866494c30c34157426d80fa09b447388e9108a20ec0d7823f0c1d24e6546816715b51fe61858af68da30e041ba8a608c2346ec4e8447197962a320a3c2570ed611c207ac27103121c3c3fc91b525c24a5c47388e300ae248445981890e1e09c497081470ff24d3c70e8ad1252e1b44308803101ea3ec2291c7ad0502148a303d2cb0c0e24e217fc2ff06212d9e195834501511a6634c83108673481419c82a1066e02a219cc33921752d962e78b648d331a648914b658b9a3eca5b1c94100f50f8e80484c107c525a675c8cbb1f79000e0018968829b000c0a6412f800604ba49cc0031271272e00189ca934f000c4d346c780061b1a59fc0032401241e00189069643000c85f4b1d80064b72494c0031251155e00185568a47000c291459f8006167a07bc00301ed030e00180c28213000c0844b1b80065002576c003251d1dfe001877e81bb000c06e4231800608c2269c00309a51dee001877a8283000c0a044478006111a452c003114916fe00185be8ce7000c33945978006165a0ccc00303311176001845c8fdb000c3f64155800605521d1c0030745026e001809a8d2f000c34b4ae9800656ba573c00325f12b96001905695c7000c7e74add800631ca390c0030e412b660018fc084bb000c12e4ad5800631da29bc0030a6d2b3e0018dac9593000c95a4ac580062f6255ec0031db92ae60018d0089b3000c26c4ab7800630d255ac0032bdd2ace00195c29563000c8c74aaf8006394209ec00302792ab60018db28493000c1244aab8006568a554c00315b92a960018ef88ca3000c3284aa3800655f2550c0032a392a7e00195888ceb000c33a4a9d8006561a327c0030c9d11c60018470952b000cac04a938006422a547c0031b990476001811c9507000c6e14a6f8006467a320c0030c8129760018f7c9463000c6de4a23800648b23a5c0030e952866001903a93db000c6e849e7800637b24e8c0031bc126ce0018ce89357000c683498f8006313214fc003053d25ce0018c288d6f000c35b48f3800625ca476c00316f923360018b749197000c5b34533800614ca461c00315a908de00182368cdb000c33641cf8006073a45ec003135522d6001898e897f000c25f487d800623ca3f8c0030fe11fa600187e88fcb000c3f247df80061f7a3f5c00311991f9e00188c28e57000c395440f8006103a35dc0030d75179600185e48b17000c2c5448980061222224c00308910afe00182be84af000c12b424f8006093a3f0c003235d1dd62ba956f01311c2e19583431e411bee19583431e4d1b6e1a282a08d230964a23460f84da4a7a174c2e9071e55ea174c38f05d10e365a7920885d3000c37f88050002220c286850b071a183c12b84890eda1da44ac831100ce0ba497a870b00224b749ce438d8a1a0004441838d051a0a9c2fd460f8a1a0004441838d96ba12b2189c6db00060c4c1c6871b0fd655ec37f921f0dca220c2c587748627487c34886e5204a000c348921f0fc213bc009815700363dac37287e7164e142c18981951f16220c28689af1aea381c6ec86fb1b7a19942dd8b1900f62ca43078b468fc31a4490f831d0e121f8415d8f8a8fc321f42ea85e30b52169c3f384a726ae3e2c38d800111061ca448c88090a1a462c2859579135e1f8243ecf8b00021ae448c47e790fa487c37280010fce1d347c5838d0e36)))) (q (q (ReplayFast.packedGroup 6 0x75c1788d2d03ee00340b0932b10b6203c1b68c9705861b2c6ef436d885e20a46e484cd2a6d0bc619d800c858710c44188dc882c302b419d8d2c801b07dc006807681ab548c056cb951b9d01de2179008801b07dc0eb803d0b1216142c182c3021e00041788dcf098602b47188639136a2a145ca88af1a5a20d409b8c97005e01dc06a800d02c24e7c67742f1800210bc01e84910a3223cc3ca92ae85874f240fbc2c3029a33bc1b6839503ee106c6e48451089e325c1788ddf114220ac4328cc300a60fcc6d141f786da07dc5ce84aa83ef075c161814d06da07dc2c285830b1231540f08cef007a000404f92411b522a2c64b81a72876368a0fbccef007a16242c183a503ee2b5a1d2c03d0b060e9456981f783f207dc6eb95ab1b690e9624f85832c050e561b681d70b0e160c1ca8ae118a6127c62080d1144d0e561b6814d072a16142c3858318d6314c2ba849d188231bc33c954518d90e561b6814d0586375c2a2822f076a075c3e685870b0631046298481093a127c6368a27296630121bfc47d08c90b0e161836d8b062d02161c1d7087600f416192391b910c062c2858303fa1e1c2b942c3807a0c041b685d505862284432837f1bca0e9435e8dcf0c964dd442387930f5a1e7c140872b10ae54fc646849113d90b0e266817d05850dfe1808151859205421b6c3010b12377c2f784111142203c415886511f20fe46f285c7072a325c01780531a5a0ac416293db0c3235846d1837f06d90fe61808ddf082200f42ed83a507fe373a1d2c03d113622a42c48585015a1194235847d0c6624dc6eb43959bbe104445088650b8e0b1c1d24301a47200f2178c41102fa329a0a4c6dd0292132a166c13708410a5628d8256846b192c2918d9283af00f43b88cc6833707cc01e414d8ee200f614a814d007a066c0eb8cb102de0d3c65b41d7a47a00f20cdc65f007905f62c4858703ad00f60a6829502fa066c01e8cc71bae138467780071a5a0d141a58da31b6a0714671403d833605f40a6803d052a16142c18cc71bca375c3c0823511b650742b84235852a00f46f2817d1bae0c046e7814d198e066c166800712e2087c11a42cd852a203c01e8de502fa375c1808dcf05e216242c18cef059a37242478c4e859b16247c48ddf069e0d1c69682cd1b450bc60cd817d029a00f414a8cc71bca375c64b82f1060225546e7430188f615b2178cc9702fa375c0a68cc703360a5427084db19de374c9f782f105b7017c02e86ec833705340cd4235aa6634b20cdc133198d05f601e8de502fa0a540cd82251b6a1e0c2c2858316ee15d45c1419ba86e05f6663814d829a11120a8d32b1a59053614a84250b9a0fe401e858902fa0c040a89009046a374c26f8cef033615bc80485850b06124c2488e5f1896310c52e8bc10299066e21282950b9a0fe48048235007a160c26188310926124472f8a5d0a22146443a814d0a0a088c10b819b05020b6c06286cf0a2e179435a8c2f008e28643368c2a85b7088c6da93510b0635dc5c185850b0620142ba92cf116a1c845ee42358b0a160c16d84c30a4e08d44e184930aee15e400292651aee12fc5ee821d072a36d216dc58905b615be8978dce899b16242c3916a82a305f40a88dd6860305f40a88dd7084a1de41fc85870b0640242bb83010a4e1244296846d16e21de42bf85772012160c3f3840f23590c063bc857f0a4a15dc1fc9009052a1bcc0be84250b0e160c18084c318823124298850b295213e44838b3f095d130e23f8dce86031de42bf852507f2402424b83011462144428c887509fa2cfc25782cf11b10c061fc9009092e1de42bf85250aee05f4261863506021dcc3b785f9201e2cfc1278883095e09e431285188987402424b8ceb09ea144428781cf00461402180c3f92012125c3bc857f0a4a0a54212878302fa18d418084fd153e36d2180c5110a1e073c729417d852a1be41fc844d02a20a54212923d02fa0c046a1834f1a110c0625885cd089a48f42c493b3275617cc89d93450b56004c8f084f506020d3c2b743018b060c046a48d33191611fc2188c1a82fb0fe414a844d247a05f426f834f1a7d05f64178d0482a30a5426d84e102a2374c91e8d0482a3109424082950f0217341fc858902a205f491e8cf7019a15ba0bec5870b06372427a8c4082a312043c085850b0617046778151098634b40be857311b6203c266953082fb011c0f7817c899b015c2c485871f121332261c4c31bbe0b441a28da2898700dc2e6858700b6358461b938b0986325a2e0c589089a48f49d5934519ba343c8988c848adf44bc67f44c3826e0182212c3f9007a379401e844d1a9a0a54a68834f1a25104e27a848f18a50fe6217803d052a161c221844f087611446e493031bbe325c208911f1142368c432805307e70b1469643a5a13634b2180cd391a8617cc69f42db8b0a160c2938c42807b0b6c221803c85b700f414a8587089e10ec2288ddf1b92325c2e4911f1b460f645c5403d8d8a49c414a830107f20b6c66383a519de00f42c285830ade2dda01ecdd708fa119445588a71032237444c8883007a374c26d84c2807b05442128dc9007a174c2e184111bbd00f62128dc90b12161c01e84110826461c6ef8057058735841618c96807b10946e48dd70b8200f41f945c38ba6377c2188ca3192d0fce0a884d7084a) (ReplayFast.packedGroup 6 0x2d40008173024a1e5412b89cd13920c42092c281125204940478623055a0b52081c92f047102d600b86ff0e7a2ecc3a88805233649145518abf0471005e7b0801702660a0437f8805057a018418882ff054e2704118401787fe1d44140801702661bf437f880505aa1cec35b8311109227343b4864f0cb1005e1ff86fd0dfe040c1408017025645a405a884900c21a62081c12b0b621da48b489550206540418843ff8ea23d849c884bb05ee02e4328916905a90fe61298d410f5e08a21f9d1f122ee2dd2003c00710a50e96003917e873f001c9b54395800e23da1bfc00711e10db63d1879704ad036e06d8b3486b325446b7915686a755843d78c7c860309e458d835885e3036439a834910390b6e4f589be83e31db40f842cb900a1c7a161c76d25490b061658838856f017c98942ab82e61992121c6f7072509060ca8664847329345a886ab165508d610f892a83fb125c1274107861a041a0ebc9dd0ff609c44c089f3111a53c20a4c149185e2b2c2b48c2282932b349ec8c2680c31d440eb87950f2e0c3c44186ff13821bf44e481fd0e5e1144030931f22ee39c456d82bb029225620fec6ff1106075c91f89c100460aac18788830dfe075c4e086c510121bf44e4923f004618143b687db1ff621043b58ab10f2a1e5c3bc8b4f2a8607f4283850d145608d4835905d16962c7c4bd4235aa360c5ca2a41fd861e1a7c80481fd24c254b48f892f31cae3f0c7a78e590c7620b20fec3fb29c1075e37f86fd1012220c4e482570e2e1f5c36281d72a0243ec187895519a6298401141d78e2e0c3c6ff80b919a645a486a802283371e4c4e5417d8d76506406b80f78716306206bc75b0e360c8a01ec20d01ed00365a38a0500fa2962003c03d01ae175400385f90e9a10fca0a4007800e003406b923b1b91035e003800d007a035c9d78dc8825b195c16a40d782fa075c69680d71b460d0c677812d029e0cac6c5412d82fa33bc06b8da303ae34b4006833d230236d206bc12d03ae00f43a8817d1bbe34b421d819b073e375c67780d71ba60d4ca6188c481af066c21d803d0dc613d406b841309a2006c0ac9251245e10aa0bec00d02fa00f2096c1d7000e003401e81fd26fa3724696812d00c605249f881cb19de0d0c6d141fd800e003401e8c9b02fa325a0ebc03d1ec2003201dc061025a220c0a4843d007626f498f8a8d201105f62f0814d886a454a0a4c43d00c651da027c2db2625001e01e80070dc645940be842f001a013c203814d1bc9013e006817d009e04b40eb814d1b9e052444d88a90482118a0ebc00702fa07f40eb804f829a013a0fec90b0019001e0a680071ba505f60a6800d03fa325c0be88a11136219445482350472379409982411b9e190ca028d2c8483003401e847b2a72375c6bb894511ea47346da8cef069234b211cc00d007a04cc11c4235801a00f409982350473176c36283ff048508d60a681fd192e05f444d88a92a7a203c47c88a1105600343e5823904821f0c6f284631b9e190c69680330b9e08d46ef940b22a23e1a11ac583089e306a0fec00d025a07de22880b7a2d2018605a80b71639001e006803d275e01840038cee80c3018426288bf113213346b081490582368c15b83431a5905262668d610b12377c7c482bb192d0186006803d000e07dc26e8dd7128a36d40308d8b0dca00f41a4833f1a5a1df46d14061807a003400381f709ba375c4a283331b69001e258840b001a23d40fe8149117e22642668d61000e08d40308c96846b00f42c3817d271610bc42c8dde800f003400081c5000e368c1958d2c83fb00f42c285870b06362c4378f6b26a24d8c63541f7801a00f49d78cee80c304b403041d7a87200f20c7d60316a1058638c87490a6614120a8c6cd04ad03564f381731a6902b6479870480b721b4456400d801a00f40fb842f2aa100360fb842f03ae00f40068dd700b6377c2ea86cb057a358406a8dcf08fa0dfc45588a711ba22642668dc90bf20b243188d2d0e8e1cec0568de503fa232c6c940d58d96375c01e80d502a219546f2415182c20af46b085f91b9213340a888a082c31b2c01e85d5085e4e8206ac6cb007a10bc1408db501aa3794240830111be0546432815081ab1754325823526ea1d1c49d87930e55016e06a8dcf06da37940fb81d700b621840b082f1192d05864358861085e10c40298dc91a5a123c32b8d611d5e0d44162842902c2368a02dc8dd103203546e7836d1bca00346eb81f703ae063c64b8137058637241638d2d0bde171c24085890b0e00dc25c805b10b6218c6b0880f1066018420c930d19dd0b0e1b682c2831f1824217803d00e210c46e486570826374c1a98cef073e063a06ac1d7001a375c1b68de503ee00f42c484551c622e544558d2d1032035414c939f192e004c677843106a6372406b8dd286db00346eb81f7085e075c01e85db06da325c2188dc91052373c23e846511561b1446e81fd0cea4e2447993e283fb00f42c285830ef21eb42b981fd1b690db60eb81f706da37241638d2d006e172c02d953686db10bc01e80631746263c3cf87930fda13ec12b435389ba1312178d32b2a450b0e0068dd703ae00f46f28481060236d406a844b05861e5c3d1829e81ab075c06a8de4858700f46ba844a82c30d4c6c5400d807a00346f287ab0cf200343628de4801b)) (q (ReplayFast.packedGroup 6 0x357c4ff406b861e00ec32f81f710121b14365941901d2259418680c9093a141c91286b906760914202897700d6087c1128a9d03460e2c06c807280d70c3c07488090d961b14186833b048a1f6c00b8405283201ac70692df01ee28ac11c80d98e6a03641a1906a80e72cac4fb8b5115e6200c156401786761b2c3628809002e236434e874e80d7202436586c5061a0cec12284050fb6141c1879419085e1ca434f807311ea0424035838b034501ae362830d061e1a7c39486cb085e01cc08488d905aa01ac1b08b27040e5152039cd2301b2209c03942458fae286481882d4840f029c18794190d8a0c3440e810903460e2c82e812386860cb47ca407380e6048c87641fd861e334c08381f7004505f63fa82ac80d735d4157404f87ae292a01dc43b061e00ec91e804f00d6084c103817d004626bca8884fd03f905f618781c5145501ae2cf803b80760c3ca0c403b92ca202421d83650d9600ec0be830f01d20c341c5838f0432083403581fd119905f6122833b12ca10ec4e2880906ca0c3c365803b0ea205f44a3403b8d8a20241cc830f087600ec12280230eb626bc30282b1130607cc28584fd06a603a454e823901b241ac19e881c80c301846ba43998c9e271a1b2c7db0e321fb21aed1f50f65075e02e849a81cb280c4f881d713fd013e072804f27750d6e9ab933d164d0d66249863486a7141424b8690864b0d0c36d431b854a205a071c1b703821fc444184f101c601944e7406980ca01a2173cddd19490a568048d1d0af105560aa957e85230f0c597425d80020974185829107220d6c9738139051d0a46000825d07220d6c1ae80e7132e0004116425d81ce1b9439f880507160c8c5a7802104b908c609c87ea81cf039c00082310dca18343d787ad076a0b9c0998139024e13bc12783cb03420d940bc93ff06da05fc14884431db624bc9e7890114723d52148c1a1000214420d5ca5d14620132073c1ab04621eb404183cd06363c6414a86e50c1a1ebc3d187970522039c2f1912505620cec008913d06224ffc391808d2b4a0c92073c1ab01ce08c43d1879706a61f5c1b6872506c613221a9c6b90622246434d9111095106ae3d68083079a3c6411887a303562b72073c23106261eb414a80830dca18343d18f19079a0c6c99485d50bc6039c1a9836d0e4a0d8c1ac846100450d661888cf9012e0b521a9c7e30d720bfc11e40e795ba073c35c80e6864b14fc98342318dca0c8c11882e78272049c55042318f5a1b9419180210f5e123414a810305221ebc3d18797076a37bc23b8edb0b5208c214cca43070628d214ac6e5052a0a641924295852a0a66009912a852b17843728291052a1aa414a86e506460e642f0860d0f5e1e8c3cb82910fae0db4903873906c604a40bf85f7131a0c4214ac6e5064617843d787a30f2e0a444e487d70ea6481a081c0e901071b9404183cb064a506404183cb02061b9419280210f5e43943d1812505220a543a98478852b020c1e58f6b0dca1ebc3cd824b21ca0c9401081031ad2473c190836d06c60c2418887a30f2e1174009801b0522268c14c8125093a3b9499485d505a906ae35c91030955040e372808307960c94a0c808307963dac37287af064a004c00d829113461b9419280132256040a041c1250dca0a542d485e10106455c1928bc1004206ac173847728325742173c08305ce1e543e883530dca1fca173c29501063dac2d482e7094a53a41178e7109762302173c0830dca0c841ae87a104ae1ae4045831083571b94041832503b63daca0c8fbe81070a542d492cf03be0fe4041812507220d7418d83730dca1bc417384d706b2462c0d5925b0fde12c40f28b2f149216640b588e71192139a0d5c12501060e4418d86e509ae25443b694e906e61bc459a84b103ca1934448883d111a232442281ab019255b40af84e716d106ae0f28413291e37040d5823f0231104ea47816b16d10b9e041812507220d741ad822c8107077c3b692cf052a178c2f085d50b520494372829107f24c9c04182bb05ce0b7ca3d8daf0646462453380131dca144c22092cb0d9e2abc208d17104710b9e3b692cf06220b9ca7480211b76254419192150a25020e3af82d50622020c403836307ff1ae412b43f984f248a4694957e86a71f247b5822e855b03c44af4295824a4ca209ec79f0f26176c14a812b8dbe176c38381258dfe005c3c987ad050204943378c7b12e5049640280170f2604943d682810dfe08c2092c0170dfe4d7a013c8831391005e00b879707961bf437f88050ea21cf43a688f32bd20234188802704f6038406f812102563d841068aa505aa26fc511408d85da21a44e64027802e1e5c479873d0e9a1d44af482e90f5e0c4413d80b5011a009c5ae923928ae040a046c74d0ea2005c3cb88f32bd20c440468137292102363a68751002e1e5c47995e9062209ec1fc86fd0f5e49040f0846906a61cf417480b5100a2d74046800f024a04f2046c7af248202340ed8353053200ac16a806d0a0a1444092c443195208e205ac0111531005e37e86ff100a0a0400b876d259e129c3a8873d0e9a08c436189cd2b3a4ddc1888bb304f6165a00bc751100a1bfc00b80b506a608bc3ca812523360a041188b5d2976402422182391f1a45c419f8f04824b350456d8fd0816b4e7c00b875105021bf437f88050e7a) (q (ReplayFast.packedGroup 6 0x21f219fc341067e0a82210c0431be11066242912e882f47748374413886617445b29088881300745b38a9087f331f48f343eb8eae202a0acc15925a10f5e18f8b9906450d3612b839d10f90d2e1a68f0c819b10dca68834b019a1134aac882f24e243ac7f2834f1ee10d2e21b84f50f19033621b92f10696556421b844d252a20bc9d59149090a10042d3913b001e10ac27a83eb09f6403c2e283d71d6a033424b84951fb210247f18781225d0f5eaac8437089a4a5441793ab2292121420085a72276003c21584f507d6534487b80cd07ae0fe46c1440994de2b221fcce31082e0d3c7b743eb87f23f9a1a5c4370802169c89d800f085613d48a48485275653444179295089a55641f5834b07f343a47778e8300a6033442d840921b50d2eaac8437089a4a5441794d10802169c89d800f085613d41a583eb9d6a3f9c7838fb9019a26ec7ec434b869e0d2c7a24075818a14ec03a43d7889a3ad4777834f1d3d0f261ec82d4873319dc255864b0f790e1e2b38af686cb0d8c31643618002559c3fc895710aa2a24631894d18b90d4e2b18678862b0c541f58b68867703c408d920f26cd0ab62eb916c840b173c22f40fd9e5e03f46668f3a81fb3cbc07e816f1df903f61028f2f055a3ce42e380fd1e5e4d1401b8e3700a6110c42d886310be225c419890508ce3ccc2f9882f1e6908169d58f2e81fb3cbc221844d1e5e03f474a8efd1e6e0d4c79d82051e660334798833b0d3e1b2c79c9345014a38da19dc3531e763bf407e8e951e6e0cec1028f33019a3cc4995885b101e4eac79c93451c6e45047c4810f258d0d4e938833b88863cba07ec65f1e5d02ee36580fc808b02ec022917c825f19f4097431d8f3e095a169c5091c590b2e44185a70b621a82156c65f1d2909be13783252b8909be7228c811c5d09a60b5816d146d07c65b08a4f070e2cb2076c0ed0d960dcc937812501da0764441880512a655ec0cd871704720c34108821d23be1f7c22881f683b3220c0ec957b033620e20ecc8830d7e53f2076d26f01b20c441b981e5024a03b4abd87151ca6254c622888103b23aec32d91a903e209261c08375148d07c61b982ad0216428c2ef83af0e0107661b9926f024a03b44a98c4503b203640f288052a1e0ed41e5925f222a07c41bb8baf17722edc22d8bba83e329ac52841d986e649bc09280ed2af61c5430e88052a1e254c2ba8bc124a607c411c939323ca2aa4134801325c60bba06cd26f06e60494076957b0e2a036472988052a1e027ca4881d90aea2f0492981e10596092459f911283b349bc402812506e603b44a9957b0e2a09ec185826f01b2543c24f81d884df0f2c9678ad50585076662281d9222a2c7c92f41d9910231140ec865b10720ed49068b13119e255a0ecc26f21be2f1c6df847114c60dec5e48b8d179a07645d8426f8d0e1a145638af681db0364317926e81b312bc18e926f0c4618a406c871b1296018424440d9895e0c2c19d82d3063a0b2493786230c120494440826f0f3a0364076866c84df0dcc1658869129209ba06cc373188a0ed493781250a8a0894111920d274a0364589433b85a60c7430483cb076a49bc402865b232e4bbc929957311963114440870d0ffe1a9c48a891711d6224c794925914b629dc52f8a690d0e221218ed26f024a20141b9876485a749bc1b98125100a0b4c3148741109e232c33b42d3824a46ca156ca7106ee2ed2137c68716f508e644182ca82574b2c09589a0843f0ac4a3d42078f2a1e8412b41fd859e0f620fbc6cb0e5906be1b9925a8337358c33786710b66066cab841a3831209bc1bd87132506223442288d109e606ba0bed49924bd017e26a913d231101760e1805d00be2b3a039c7d50fc6232c977406180c24022035cb7f24be2cda030c2d1061e2654164867f0c12000434d807302fa17fc6db83b500d6311c0308b9e82fb01cc187869325de04cc24882d1132a0b249d280d9a0720c948b840738d3604cc2488693225a0c3c4ca87dd0cfe182400092ef03460a040be816501b201cc6918d792ace2c0418e83c9199e2ecca2041a380020ed491b867f096a24bc039417d80020b44187899505920af451f8db721fe2eccace92d5199d036606c900909221a4c187899502660b241e993ab1f3d03de27c851081b3402434d84910d260b44099867f0c1200041da80f718ea05f406c8a7882fb18243018afa81ef0ed480484910d260b441878133000203dc92f80d9152d03de187800114f64024248869305a204cc06cc3d301b20b4c00093ab246e26da06cd3a5125d01ce000830f0bfe01ac5f591ad0d4a311a035cc7524be2fb2030cc750c062faa01dca6f059500e61399442802f0c3c365830d12ca07dc32f801706260e3c01181fd00c20aba00bc06b061e00ec32f81f701d2259418686cb10121ae419d82450fb600e400b80d929a60c3c18680c900e5036601d830f0cbe1b2c0fb80d914563d3a06cc30f0076197c0fb86cb06763f0ca718039861e00ec32f81f701d21b2c10f80d900723d3a06cc30f11062024362803b0d96197c35c833b01d2089406c80c9061a01ac1da80738da601cc59440d9956a1a042f382b9018d00e61da86c5061a20243658965061e07dc35c803b0cbe0cec12289770d3e03247e18e591cae00e431d882300e62bbc59a817d13e501ce92f87f715f6) (ReplayFast.packedGroup 6 0x70c26480d500a21c1461540d5885e05c40b980011106163415884ad036e143c69a819f0cc9020e0b88173110601b4a888d35055501460e1888300a2065406a82a901060aaa06ac4c902e600041719203047a11e416040838002220c0b881731a6a264402880d50a120b2c07182b105520c0c18889cf259e201c07d80bf02b2020c09485e102ca24bcad3416584462afcad3415982e20b0493f887d2bc2059206ac17102e6220c0ea850f055235c41d180d5259e396a028c4c902e205cc000888300a2143c0ac82d50b1a098c06a84ac84c7143c4418d71033e12b20acc50f036e0c6c9df8263041608240f0812b29364dcc0ac87ba84c74efc0db8279110629744d987df139e169c2d885b3017e098c92991ee80a309e428484c902e200040db84cb05aa038c18d83110d8a0c44403843f093a0c7c02890ff076a088c3d9844312ba5152028c0510fbe0824266431b91060c6a266c05125ce1f7c105884d2b4d132e0db8279099205c40b980010b1a0ac41718311273e264411b88508993113c26144c5910625fc40b44c380021b2c25741598002056437586e712e612ba25dc0d31dd51256401953a891b0f0c03d436186c24b9a102c47f04090d96374836481c30e2c07040e38002038a175c19305d511963ed8464890b0cfc44e447b867e42da05cc011017110fe1e5843e88f304f404140d9861e0362039c6af00e5091e129824685970e24165447180aa42ca235c21915d911a612c8fda85170a2c3bf446796ce398a232c7d30ef5118e40286808737193c1cd44618a6e1f82123c24715cd10961eb842515bd117e60c836306990cbe19783471df50cb615080a9065a0ce2225c88311e63eea222c9af004511060988f4684b7157c3c7423f80fa4c2411f825a856b0ad403d426f80f605e413742b582f20ad221fd265061e020ca4f43a1a046207a01ac43f006a0e8218ec94f063910fe22194d1006a033418693452276100428781f71a5e003c00985a7055e4d4435c86cd2012136424d4323a346536a01ac443006909be31380fc806b4e949a295510cbe1134a688035019a100489d85c50b56003c009826f087e202428085111b6e3c0c191860d201212bc0d08230887f477c280810703ed09be729861d0e52306c60b8db704de0ed421f87d723be30640d288fb126a29ca21fc805183e48cc5ef40b9804202e467c443d81e2355c93b88370f82499a146c28d2af5108e5218381158110861c08b3a880f514c55e42b7856e0b3422182b7006a5344166d4491c9200bc75942b7859a00d20d9c1b3056d0f962da8b348337220c0cd831086c305e40928e06806b43dc9a2956b1d6600d478042b58c4e029a136c6c504da4fa448591970cf2128c2038133286e250c6d3849328322a7471e8a9284db177c2104189831216d20d4c7f50ef206941b0807d1faa4b346b6826d00160ad447480c906e649bc1c08b2d00f620ec581860f0e3608fc07881a915de057c34d8e0f0546445cab08f5f06d50d861388361070227cc1f2837086c309c41b094ff1b820f9659586612b360c2c577436186c20dc659b830f13e50d8693d836084db09b4966436193f60c3c5b5431d96a60c3c4fb426996da2da4585893f14a100ae33e802b1a6a108c4b1849a81ff269c07f8ae284cb36e47214129825218da091c0a7024651fa0ebc06303ad09562de85af0ced068e3c9831c825f034403d40fb8d66459a070c62f12a50306000830f013603643d880190f321eac32d8a3f0876113c24f8f8501c2254c440830b01821a143438af481c3000404d85131c22299a06fc2691501026e36282650f4a1eac07d82550d8a1ec4140809b034610f41b080e101be04ba1b0c7b10d8a128c04d8255034610f400c92cf0aea1eac2a2865b06c1068e0d1809b81361ec43d590b11dd20f9212ac7b10f5609547c8816f1b6d095604d8ecd0f621eac0748001281e4bec1f240fb81f612ba04dc09b0f621eac12a86c50f4a0994220950f088a10fc07dc00123bd026e3d887ab04aa1b143d282650882543c222843f0002196c2bc8a3f06e203f424f80fb05da1fe42218c3d0d8e14ac04d867f086a49344b040fb888a1eac3d882550d8a1e9413284412a1e10fc1b880190f323e14a2d88c309ee1c9427f844b1de6192c07d8139049d112e12382531572227a222c7ab0f4a0994220950f01921b1425187b10a8a196c2ba8445000200648ef92cf06c30c2c1b08127093e2b14a2d84ff11850d866d48443093e056461e8360888b1b143d887ab0a8d110613287ab0882254c30e86c50f621e943cc87ab0946471c71983af1b96227a220c6c5087910fe04c8b3c887b1ec43d5850f0a26000404c443582f21b6407e4265889e1e943cc872b0ba60994a0a42558d8a10bc25780010a3210bc12a842f0f32099633680610f4d09563d882810f5655ec0cd850110e9068e0d187ab0f620a0418784a304aa230c38c88050f321f5c18585450f6249cc3cc80191f0a0c3c32d82650aea10d489b94b1119e496c3e78b7e84cb000421b41a38f561ec4140830f094609544618719100a1e643eb80010a8a196c06c807b061609942db8001188a1ffc92188e91222068c24f914c8347311497986a72b362bbc5758a4503462be221bc7bf02f203f2214c179085110d6000948e88531efc93780fc884b1f4c3ed87e3267a))))) (q (q (q (ReplayFast.packedGroup 6 0x127c61d93f30c2217743ad89a1076a00040bc8145990e368205ac30f0cf2056406080010a26127c221843b08520c3c33c80190002036413d92cf0266384405a8145160d0596221801c82b3027c1ec830f028305043c987ad0f56122c3a5959e82830c3c0a0411b8a121352035cb3700d6067c1c08a5481df1d8c1dd406b96d6000450080ef16e6220c08d807b004a09e45bf8275166e01ac48e925b076a239c474837311a220ec0cd8b8707e615d45bc845b00522c8c588819502b1046e0f7816500d503be5bf8b6b01de01ec2ae8b3710aa046c1c18b84823705cc52a831306ea2c42077c11b0a8a2cdc07788550e4a1c648fd8b108237046c077c17314aa03bc2fd8279004a065c59b93391c120ba45888b8506fa496a08dc0ef02560ed403540ef970e03bc2ad8b6a81df2dac5c380ef00f605cc52a800114021fd413a816d0df2231a077c0ef06e6215459b40ef82e629540128001140209d40cb91e716d601c490888e91076046c0778ada82e72dfc0b98b8507d22cda0cfd25b16fd05ce5bf95930a0e2dfc5a18173034a03b40d48b8683372cdc1e2806a82e701ec5bf8b6b03fe2cda0b8c7b501361eda0b2c48d166d05660e680710126046c077824e82530ce41968345065d04862428f1e81f7009413c822a81e7248c97f82f281c7162c3b686d50d1a204206ac99d1e0a0d1c8b840bf800206fc0da83dc80df01bc73b40a983ca37041c9913701e2046441d88e9111e17b4a118b34810b005c2894083842600940208b2104b204840de4069a1263ffc73580678be211c2032c63d15c5014e23c8704804b0714012405196de43ba012c02500a2070c00084c9004a014c2538279164e0c4c1e7930b00ca35d49cf82d50fbe082c0f083151f5901962aa858d0621014e092957b03360b02028c4c902e205cc0e181b70a1a142c18d84c500ce0b5425e8300804b0144012917b010606dc26280fb00a60a6c06a817102e6000444180650a1201a404280a9180628745cd8c070dee42e45e182a9048234d40cf8bf68153000402880fb004a035414d8053010606dc26280650a1201a407980859822319c516816507fa31ba034c00100a2035407d829b00a6020c0db84c5004a019428486f500d202143c5827313fd021606a82e300a200948bd8083036e131402980fb053605c40b98883172e30143878085055209046b889cf074634d405f8bf50d1202a449695051812133c98a928b09aa16e42d5933e81532e5c1ef837f073e1d845eb8c092186440434140858e1e57e45de8f99246901a601286f50002014406a80fb0536014c04181b7098a0194284917b010a04a42ad8069142a1c3c0548a0914163e641ed40a98002281c1ef817102e6220c15482411ae2273c1d18d35017e284434480a90f12246c1ca40a98eba1d843b18a1701c62832034c00100a2035407d829b00a6020c0db84c5004a019428480850252156c37a917b0e0a05c40b9815f110609d49bd87912662239c1da87c50eba2324490873309ca0ca425880a900d20f5c212933d0482273c5c980bf03d104a6028802522f6020c0db84c501f603540b881730002220c165828515ee2fe450995690e1e09d415482411ae2273c1d18d35017e2fcc2f6868911c60dfc2d1839f0eba2fec5e980e3a5164404861406593b204a403280e3010a2f82094cbe701e630ba071c0650ab602145078b9126f609d4471933110ee1f1c491408584ee1e2a032cbe32b962882012c0d500a201946128be5185a00946184065810606dc26280011332142407d8085088603ec0db80510e0a09e4071806503a9038e0db80fb01c6014438280011106273c15580bf05623e7cad3408581c605cc13c8883076a088c10482371366273c05f8443125e312492f8bee80d309e403483a280a7056409480fb010603540e180510e0a13240d280e304c60b8c37c90771cd2421c7678057005e021441282b110ba014c7d942e38002308c6328bfd144a142462d426381f60564094808301aa070c028870504c6496c165c001142630045f082750dea14246f98bf884c7196c0d286f920ee39a402b82b108263eca0acc12901aa0144000815904c62f9c6018a1d1822142437b82751be6301a131c15901aa01440008263185e319c516850908ad098e094925a83ab18f4154807e82b304a40288c1524b631e2094c051025205640b2cc11070631e20acc1290002220c0b881731dae03ec15482411a6a0a8c14d8051092a056462c8a2f033e2eb20acc00100a203ec76b888302e205cc1548241025212540ac89cf017e065406a815f07061bdc5f38a1d0a1209d446385450a2a35cc1dc415998d20e0c6014129800203ec76b805102be04a424a815902ca07547858c0104a30f1492f41d584ee09d450d41658df21e0c3c0920d18010566000888302e205cc15482411a6a057c1c181590dea0004151829b02be059457b8a13033f15f496641658ab613a446488e70b2105669b48bf30dea3c2a094c001206a03ec14d8ed705460aa4441817102e6090469a812918ae303c5d591f7078a1fdc191412987062cd207dc0830386132416a858d02e205cc0008311132213141288a5c810703540e180510e0a13245ad81970a1213ec4ec808306de0b54582844d20e903560e184c9085e035404182d50b1a1032041c9af032e020a06ac42f29a2) (ReplayFast.packedGroup 6 0xdcc076820b100a0e9c2a28101241a3114070894b12a6018428f4101876a057475d40f78002005412c80f7020204dc1ec8a5302d603f2080c25916d103de07b8255002a007c0008179046a040409b83d92b8d03de00f800102f2049c12a80151766040409b857501ee11cc1ec81e881ef127c07b401581ea007c00a8125027a04fc09988550ac201ea099c13f027a000400f8015024a05e407a82550202067424681a9014e097439f87af079a0db439a81331db504fe00080f502c204f400f8015024a03d4000848d070248344c98559147904f607a8001149a0e0400f8015024a01ec5a580f5000209bc7c1825d0e7e12340ba82b518861e5c3d783cd06da04f4099d4bd2185005600a830f00d500562a586f104be03d40008a53170204fc5b8800114a6127c105801f04aa0404099830b002a08c212fc20b04b3496c07a420b81ea007c00080ed026a2a1c10581fd891a264a0d4c17901fa06760fe893881eb03d459a4167a95a0e4207ac0f50002292209cc55d1695043e3dc815d014d03d6187806b0ffe03d45818377030e51449b240f5861e01ac138801f000203d438d91b511ce23241858aef0d0e31d4304810f071655ec0928434821f18241b980ed2af601ec3788167165e157427440f586a20c3c03582710002043c9378b39033a2ca424f830b04e22cb47b988e3116621dc4738845033a25ac4b78aef154e47dc85485fd1d2603d200fc001003e04e452c83c504bd04e609c8381003f007c59541618702294a09cc13926ae0f54000801f056904e61ab8139024e04cc1da8b27245618f40af818100020962027d35703be2c9a00fc001061e01ac0b081a9009e1bc413d82811492294c8c8801e85030e0459a94bf04e24cc43e3861a84f72cec1c08a5883530c3c03583f50cc21082027c161000209ec02782810682097c1c08b3503522cea140c2550202432a13dc16104aa040424f882702660c2c13d83b526ae2c9c1a091ab133909ee0b0830f00d6000413d940304bd0586187806b0502058412a810120e5058609b800102c24e6c1ec416187160582142c2df0ce50a06330954084ab4b9415f828100320c3c402900904aa006404f8001061e1a5c8ef42818032152a13dd20d14922bbc86b8b3a84bf0004a3a4231966a2bec5af8b5125060ef48b8415b884e24ba00ac001002a0e4412e830680c3018430e41018886040409b955107b1040600085110616040422681372756097a080d551019a402408093ab000245840d0935102b61bbc28c84d70c3a126c29a823084ef08ec42581f084c720046068b3884bf100489d85a7210503de012815f158a060407b857701da0966187806b291e088e25983e481ef2b14012851109fa1464111828101ee14c42378517008e1244296866d143223cc0d0827b026e0c2c1e484690b7e1552120c02501d908de1c994e1033a2cd4a498737072508ce68e8288825b571c3628237277204b4ae3910f08760d9c32583d30466228a096d10f2b8e1b140964237ab8e443c00c830f025b08cc8cb812c846704dca0886c52b8d04b6ae381b11cce571c8879071021e0d9c7d49141025a41a2115c65f1cfe3a242408e850be6110c4178e80842b1b344054213866a4ab2105c299070a108a0ffcb5d091107f60b5942083d304cc8b841d9804a13c20eac6fd011a12220e6c27304ee27fa0dfd597167106f63d08704836b105c07e419f9c760cdc72e419ba596162a05dc44f0175065e00d91452be105ce4418d6b089105965ae836c82c31c140fe4141804a479a04fc6c5013d04f6356926d0799027e04f814081d719e409e80e8817f020c05f80ea828312bc0a081fc82bb0c143b6935682b3009413c82eb1fa2025c18c410d800612ba063c805109e4ae2001c1250d961ae436281590f76118c1b982cf0b1a000c1c7815d0d960494362815908c60e3c15c87bb0b1a0c340b0880504122ecc9f080c729a2179a063c8831b3e031c20e810d15050586362812502b21eec10a82790d96118c16783730d721634001815d84be08ca0acc125100a1b1416186b9110616340ac8217043a07641c588ed128d0566402830d20121ae409286c5058616342ba86cb02b2241c28891df0f3a0e2c15c88ed1262251ca68874e82b31b2c0928805071e142c012831305d6394c559824511da025c0dc8adb02ba34d2062c6cb07161c6c36140bd817a031424d415184a64ada0a2c8bd28560a3a07fc4af0f4e054206cc5e31e11017602e80a28183103c288851902c2394a05acb0907622d8204fcb8b00330564000830f0032110cadb8679152a19ec09e873d0a261c9427b8a670b4a24048374019861e19e40ac80c10946113c05a88050eb61874a878e5313420ed40b9864b2436051400c809f01b2368204fc30f0cf22014227809f000233ec0cb40d982b203042218c86803305141878679094605cc2278159016a394c06088052a1e192c90d875b1342254c04f80190002036413d92cf01fe0594729861d00021fe4176812927c209120a2c30f0cf2128c0b9844f02b202d472980c1100a543c325921b0eb626841da8e3302de05120cbc30b048905ce18793f3089e19e40ac8255016a18442ee80c1100a1d6c4d083b51ca6543c251849f222630ec0b9800101b204cc887801d279d05ce227830f0cf2095405a880502b2543c0608e530946)) (q (ReplayFast.packedGroup 6 0x1b1401e94e90ed6066c8cc87bb100e12943f488830d96163404282b9017e037c2f0814d0c0d037e1b986c505e2554a042c30f0d8a00f436580e90b1a066ca74830d0ed64664064806305aa095414d865f20d627dc5798703165500f62c6803d061e1b14a0c8c9d100e02148fe84b5069a04a2042c58d007a1b2c18780e900c60b5466986c5100e0c340818797206200dc8b08084807b038c3cb8807061e03a407780df061e334c186829f007a127423584fd085900f614f820d043240244d5803d091e198a06fc6c5061e0b3c64e8f6102061b2c08c80331f863d3c19b80de82330c3c074820d19a60c34167849d08d648940e786b927360d7c1b640efa75e038e32f830f0d8a45e407482190ece1db41d08c9d0b1a0bba06fd03f206e10c472e40db83ca0e4c6e0948f12ce036c0f38f7281a71b141da80e328b900de0ca8063028100ce2c68003861a000c594813f00660ed4a1740339652046401980c900062ca418789f5168a037c578403380062ca409f86cb0d8a1a7c0698b450066046405b8ecb1f4e419480b803713be02ac31d885b194a208c43884810dea03bc16e41198d8a534c0a492ea80671b1459481190066534c0a4c3b7087e2c62019cb29061e27d41398003027e2d14a11888910ee2bc407886cb0d3e02dc08f85cb0066426c42e88130c2e317c2f582f482334bac08f86cb25d602dc34f825c81a71b2c34f80d302324bac05b8149023e09762e58033006e097c9958a7f04dd00ce36580b70b96000c34f82cf0572388c75f803304b909be187869f05cd05269758003027e1b14187869f1d963e9c832905f1bba361208cc0d3000604fc36281ef04de0b949cb820529a6052408c42058d8a4b9c9a9414984de0b9436581ef01a60b5c00186c529a64f7c05b896d023e052401b825f040a276484e426f83de034c001813f0d8a10fc0ef94d3023209bc08fc11f1f6909be36594d3016e034c16b80030b96052401b825f040a42344ec86b90d9a42742c7955a84bf1b2c36280b700061a7c16782b91cde400412ecb8910ce069474c41498d9602dc2e58b290d3e0b3c15c8e231d7e00cc9d6843d20f504667658fa720ca081482f40df8ffa357a001cb290006534c001811924be308c60d8565185d000e187800301be097c0a48119a41a2d0206fc30f0d962cf42c68017056e097434f8373071e0b3c15c92eb02f2037c0f283e71c3e3a447478ea311224eb441e80f1023105262a785450d961b140a495e908c61dac479425f861e000c975425d861a2bc212cc10d0a3109561b980ed048247c2118d265079611e43dd41fb81760b520f4d1b30a31075e3688a5106ee2eda040c081157506c695788f2823f047c32f8eb0823f03240668015088648f4aa88ccd023e402425787a7105e1b347dc92990be6392a08fc0c9045e18ac03d40b7a12602dc08f9063014e0b147de8771069e429a08fc11f212504ae00a84ae823f047c66690a4823f197c2218373002a045489d93b3095e002401a909f0be6052a08ac0b7014e07ec1d540eb859e018a00cc6c5013e006407480eb025655ec04c4101802a06c205bd23d2125025e187830d16c601ec04b80b713c62caca648b54816f0c3c05b8a0316722bf440180f1022902de2b0830f0d3e1fec92188e91076287c1b88a0b2991025e4ff95f9166a2bec4c58b8080c7075c05080632011023e187810080c702dc0eb808f061e220c04b8d71014209e401286c501463b5c9eb81951a522ab42ec8d4123824bc42498062816f075c0129345011e220c04b8d710d8a07a405b83e113460ed42a283cf023e15d48b885f7146107a60f480b783ae028418780b683d31b140eb80a1201200949a2808f1106025c6b882792456268c1da8545023e45c42498a3083af114406041b9966a2ce42ca8b2e836709d40f4829d0bda0df44748a7d15dd05fe13a92db23190406086881481831464051c6cb00b9018e7828347133901769a2820b00ba202400b830f0f4e40240e181b9038e018c2498a31014611841cd87db0e7a1c5c38a8c8706ba25e46d040a3a012124c24784bf156e0a54086852480c7005c3629171058e3f8202ec30d0d3e01c418e805d20120c3c16382bb1dca36ec3d38101014606cc03180c103ad040696a830f10121e9c362823111e61cf400b900918323f8408086b509b20e6c5518bf10e163f240bf91be84631d6c38d823080bb202400b830f0d8a0b1c7728dbb0f4e082c096917100ba1ad447987d704633064094420b861a1a7c038831c83eb0ceca09884a822f0dc459d811704ea447495441e99672280c5c084b715f906a60de8185a5ce0a2a0c1c0d125b105d63b181f4827f143c4938b29027e0dcc5828175027a1c9436686b904ae060c300818483071ae439286cd04ae04f40c181858dae1daca3e9434830706941d481a10e4a458424780cd09ea125c0c191f90a7a3bcc2a78ede8307095c0e083be82eb0dcc582830f027a03a209fc37319da2c1209ed13d034200943ec4137804a0fe2099c0252025049e012854882470c349df41078246040618b80fd06920ccc7c94001871e14349d5844d00024d142019551001e12bc08382d481ef060c0c2881a81eb480c1b589b081c31f4c27b8aa880c30f4459380a6803f067442a86d8802b005407a925b002a03dc5a84015802a03d400f82550002) (q (ReplayFast.packedGroup 6 0x8660128fd0842700948f840e18fc60382108c0190469081e3629178840b00947df41df8032466a0eac0190461062e336824482e32864225403b952600ea0b4c2530639057600c950a82a3127448340ff861650da04ac07d0315013e012831480570e3c0158095009e15d410881cf0a1e0f3c3bb900901fe13dc1ac4095a0121a3c075838f0056013c1088025003209e40198577238210fc4038a6f0f3a1b2c22e858d08ca3c0a027c38f0376013c04a90090056125c55740958056013c06681f3004a09e4915934d07120c7c109404fa0121a3c012804f012a3efc0a885a92765025694a804fa0121a3c34f86cb01de013c01e926122d20094a1689a8809f1b2c347802504f23efc9a68d4103ba054419c849b0ca616ec102804e805700ac012822f007a0252047c6cd07fd00ae04a808f007a201c804868f004a09e411481dd03b631f409985d900320b1456d850f28e2118423b8151005603340264095812a0ed402780fa812b05740128279079e077c04a822882bb0094117858d22ee39c401280a704f20e24032865f169904768e2838c821f0b3c060410194ba144a04dc4d5294502661b18a2280e749bc4708ed680b309fc127401d977e0cb200cc6c50256114402c86c527e601cc00c85d3061d00660808059003201cc36293f305e6057404f801d021e0c1a00ec0190d8a01cc33d82f480331b1414486c5094600642ef83af05d2042c0d9401980b2027c04c89530d8a128c18382d5054a428c0398059020205743e980990a1a00646668507013e254c04d827f08c21b1425187b1023a00740eb8ccd013e102200ec12d003a2d2a04dc7db0fa6027c076809b025a05c45a5864120310266080805900e6057404c810f8d8a0ebc2ef87d3021d026608086c501320ed41948ccd00b201cc0ae801927e6128c04f82d5044a0a8c169945514ce04b20aec6c5013e2df454a8a93013101ce03986c50c8e14e404f815c80331b1404f93a3003201cc0aec2ff05a900660808059286e057415e81690c9609b48cc8575003105a6362828902ba0bf417a415d8202027c9d19110828f3f44076410f8d8a04ac9f983010a36128c0d98289065e042c99d841b1555023624382b922c102063708e5280c301842bf873d0ea2113c103829f2bd206ca030c73d0e9210ec227816900c20204384808b0fd1020637e81d5011a1d0a030c1690a1a05e439e87490886141c03086fd04320894087808111e60a7c0d9410f893a009c0a38731120102063cb876b02ba043c040925f03390896362828884331efc7aa406182f21c243df86e300c2274c2a68f5482d314340bc87490bb61bfc2868169033a581436c416987aa05a4053420d8932515a0ded43b0ea207140de870502f20d845d9919b08ed03962bb919901ca15e203ac4a50631000ea1b8075013e0894118809500060a2415c81b30876537a072c12525cd01d600183eb012a000c1449437044a086421d81b301160b94085849b08c201d204ac12b0007197c00b803d05a20b3c1629437044a03941a88003201202541a990aa812b083424b8a9d039e02521a9c09f06e6396422987812a810d4600b830d286e03241b9849d061606ec05440e5802e00f43824015802a039206dc01501b5096600a8258846300541184165910605921a6c0150d31073600a81cc83ab220c0ea4053802a014a119c883046507fe44181fe8673220c43940ff802a03fa086c015021902a600a80a8866b0054203402b910600aa199c01524390cbe00a8398865b00546ae4329802a0d4a01dc88300750c8e00a8478801b0054006431d802a0f8a18dc01516c50bfe00a82fe8633220c303418f802a063a18bc8830cc90c5644195248117005404540939106024a0bbc88302ed0c4e00a8918862300544b3430f9106155a061c01501850c2e00a846a860f00543934303802a1d52180c88306a90bd600a888a85e7220c22342f1802a2352174c0150e010b9e00a88c085cb005488141e5802a079207cc01501f10b8e4418ad88133005404c42df802a580a16ec01510fd0ace00a82b285af005466942cb802a569a161c0151b810b064418a8e857f00544f042b7802a250215ac01528310aae44186208553220c63d429f91062d7214ec01513d10a6600a9452852b220c335428f91061222145c88313790a2600a831084ff005413f4281802a27ea139c015140909c600a89fe84df00544ee425f802a27ca12ec0151405095600a89ee844300544fc421b802a2792107c01513f9079e00a89da83670054255419b802a27da0b4d35702ba1ee20b3c169007d05367d4834f20e9052600a8071141606ccafc40e99cd603a46668e6e8233005422184ae81d339ac0748e23020602dc08c8e47247a100c9d980a7002616ac2f08842827f0054254411982de39aa084c42f0255040e22786cb025503be019806a81d3197c73540e38146111206fc49d01450216a5d85270459007e1b9801e807b550c01e830f061a005c04280df093a04240b3803d061e0c3406f849d021206ec04240df810a03ac01e82250d961634107822100664a5480480df039e125ca7240df861e0962042c0eb007a005c110821b061e0214a358258810b03ac01e81f7061e5064362843f100e0c3411280170442086c064849d0212021401b854328f222d44ea8120810b0c3c07680a8807b) (ReplayFast.packedGroup 6 0xf0c5958e8d16a1003e18680050d3e03bc0078b2b0056032a007c00500560c341b9800f0192005c054400f8d96003c002802b00261a7c07783730d8a3d1c22083110455003e002802b00121b2c007814b04b24024957815080270b3c0024009800a0b3c004400f800a0dccaa940098d8a1b2c34f80ef00123964226955129a23fbc879834f1eed002636286cb019a431a002c6cb0d8a00140048ef50cbe431a004c0050d3e006c077806303ee01b4365814b0012195c0928ed88013001436580450261001636580630d8a0014036801b0d3e03bc004805b001e006c36586c5080244ec41785ab0026439c26b80e10a52023a02dc0c91e8e1134a688fef06863dda007c02d10623962002c58d0d9601b40a5869f00c6006c0fb8657000a003c89a80ef0d8a032460e9009215a0fc473c8057005e18547e586cd19e24cac80e885b0c7610e4411813b0ef213642bb8d1d0a5a08cc0b8850e801f006c03181f70d9601b40a5865701921a7c07786c50022003c60e861520121ad4249840f0b1a013472f81aa801f001400d8400800b006c03181f70d9601b40a586570d3e03bc06485a90b560014007913b00261b3435c84d8801f1b2c36295291839001603686cb0296006c064800f22760324365806d0296003c00d806303ee195c34f80ef217a402424986cb215a0fc473c8057005e1b140a5858d19e23f2c2f3901d05064cac055885b101a09840a1800500b63d3a007c5a90b4e006c03181f70cae1a7c077806d0d961b140078011052e11d4186868f09260abc366935100e230742f3804d02d21ad4479810080e3169c00782af26a2178496b850e80131b1484290710296120483f85f322764ecc004907c8037110c00d4023949e212c522401b893a018c03686cb0d8a008c14d809300e23d1c838802d0036151422a80370a1a086405a95f9076a212c186920d15dd01c607f806c8037024c0318023093a01b436586c51e8e41c401685450a5e3c9435c845503ca163418686cd011e01c40c588f30e2a006c4d980d7042e23ea049c06300460a6c24e806d0d961b140168455012604bc110812f10960c3412a4093a86e1b2c770407d80fa15fa038c1f1026a299c2c982a311c6523411d406388a201b436586c500c64bc40164063a5e2402424980c10146018ca1b807100da1b2c3628f470576025c9018a310186055c04981ec80db082c099842f20122cac186813300da032e5268af316a256ec0cd406d96561634099806d006b1b2c01a86c50d3e39641fd8fc30196009408440cb80f650dc76c932b10be2d4448292870b3901b63658133085e034c01a812300da1814215813d0e4a550c047868f01961b543b583cd293215e408a40cb8afe032c86041338b1a04cc01a86cb02b604fc770415b8d961b14863413f96560c34019849d006a1b2c34f8fcb194a2bcc5a4819b039a18e40fa4133a86e005cab39553006e278a092c69f01fe03bc2c6943700c61b2c362865f1f8639641fd814b1bf60104084c3431e9d03fe2c686cb286e018c16a830d0d8a197c016849d056a00f42028669233a023c2dc8e3d01fe0d6c05b40499cce01240b78e44809301242018e668093399c02480fd02120d3c73441099cce110caa88e6681e7130455b955d049d037e0ad8c1c81a700d401140c581e2074c0e880f2817b15d4099407d82f2012c1e68027061a236406287170e321c542c685112222488c0944075821201f403a842f009602f43ce8151201102f6217810d00fa027c06940758eb21d1404f842f0a16072c0e28075000210bc0258805017a037c3ce8a6f0d1e1f9206fc42f021a034e0138805074d02f601e8ed91e9e1ae40fc8a6f215501f603e802701be0004402875b0e2a254c21780bd00ea142c086804b076a034c0b6812506ea03f40cb81c31b3a0fea092c42f00ea012c1da80bd01a6485c58740df885e130c03e40d3a4be2da203ec07d085e009c40286cb23bd01f603e842f00960ed40138075017a21d40f4860901a61514537867f01be3a7454b40df885e02f494d804a81a70064013823880fb01f4217810d053a012c1da8075017a0e04a5c81ac818f1ae450c40bd966a2cbc03a810d0636012c1da855d02da164c47291a104060344a034075821a01ea030c027100a1ecc15584628097012c03082c5004e0e2c04f80751d7606643dd838f06e6251c1088bb30d6a554c2218f9e80c3009c0304075804e0434030c80502b9012e0138019018d009e05d80270366006402580df048a1bf437f8805053e1d4455a88f30eda01840698075017a0bdc95940d3917607ea030c04b01be009c3a8873d03fe0c1c1a6404b8dfe449439e804b02ca009c0d9404b8032201412286fd0022004c025804700861cf409287b90ed6135c551892f00f6563428e40278dfa1bfc01388f301be1d440b9812500c2100401188bb0ed62ad439e803d0d8a091448090ab01a657649ae40df824a1d4409f80df00c2402209fc2c7024a4ba412588f30eda2ad43a88805027e0aec7c588ed020d04fe09f824b0dfe1cf41478ab5034602ec12286fd100a107415d807484971bf437f8295004e04fe228813e848b1bf437f8245004e0a540d942458f2a23ca0b8c66d02e108d6125833480770db401d4231804a19020c1c267030505d61e08174844b1a7c13141ff8dfe07fa0f1c0e703c5)))) (q (q (ReplayFast.packedGroup 6 0xf9c3fb8b81076a012c5c140098d3e0034077858d000a1b1441d88b725b246349b3928908fe029400d4007800e01ec0098001061a575443c88b70012095411091f7053607dc1b9819b26ce11546ad820f24a6451c1394009abaa20ec000830d2ba6200c0e6801300020c340648009019e496c1b981f70536003c23f847d2486238c43b801f047647dc0f8401f8d3e0034077858d000a1b14394859b11fe219425c801b88863f32007c01306e607dc14d800700f603b434f800d01de0004186858d0d721b3400286cb0d8a26e413b80230abe1ca41bd8d670b36140c47f871b10ca1d6c22184b91f9206c481c4009800e004c34f800d00020c340028b4915e6293434483e90b3623f4419800902fe14841b9829b03ed00260178d6727624d9a003c69f001a03bc0e68001061a07bc007801b003e001c00b883b2ba60344ab380090095001e0f78b5f130a2bec4c48b51031e294c344818300f220dc43b88b323ee3b049b392892152191405980c5000d007e0f7801f15f62e0c0c7926b21e9007e0f78803250e2d5c57f812f2a2603e48ec401b83de0734000830d279620ec4478d15002e0c3400093cb106e21dc34f800d286e004c2c680050d961b145af8afb16a2063c19d91f71b4a38ac22c890318bd005e47488032486158409c40138d3e003422880ee801f09c40cd826f13264a1c1f483b504e6012c12e400d80ee0006186849d00660004007800d16762bbc12f8b3500ea03c459c841505ba03ac00b80ed01b50036000800d1706004c03d801b093a00cc03a80eb002e146200dc00d04e1005e01e830d0d9a00ac0128279006e086409b81f705d61e74818400d801a004c000925b24be005c01e8272802f0ed4000807b04e603ac00b400d930e004c03d80eb1006000424e8033061a006c57f80f124b60dcc25b800d12b6032410c401b807a043400b80db0056086200bc3730482051a009c00f03de07f4138800117061274019807500261ff45c0401383de12340f7818f056e003c18683ed1abe22441c38200801f2d44595800116ae06bc009830d093a00cc007820b1656163435c81f7006a26bc09187250daa05f2009c30d093a00cc007820b16561634015803703ee4efc01a400f81962caa000c49d00660c340008b2b01960004595849d002600ac00740138002082c595849d006616340fb8035024600dc007c07b250e2d42000c779093a1b2c18686c50002003c00982cf01d60aec02e9437003e3b340e38149257a124c06183690671004e000849d00661b2c3628013286e006a009c7790002003c0098017093a049a00dc779003e2c9476c4017801e00043bc849d005650dc00f935707aa3b42009c49d00661b2c2c686b90d8a005c285838f01be038c2bb857f020a0094009804d0515003e0008779093a00cc36586b90d8a043c02b83b5003639643098787001e23cc855857f036215dc28894a90a61006e24e810f000200cc36586cd0d8a123c00780171c4a24bc18881f306e6543c071400fa4de036a000c00f01d6006c1da849d29a2015c000802b0a91015e24e8033061a079402b8aef04be2cd48eb8a4880af1fdc92f83ed04e22bec529889101e220f4307400f801e1de424e80330d9601ec00f856b019a15fc97880888037003c2c680050d3e006c03d856b003e03343bc857f00f61de47738ed31d6e02941e3811724d5007e03d818f250e0b7200dc49d29a203ac007849d0d7255846a0822f0026033424d85f31f55004e0158140801f127494a400987aa0f343b68009040e0ed418680e70162003c4809406801f00241e683d5061a1db410380e7016250dc24e86c5001e541ca63899e801f0024a1b849d0d8a19a44cf400987aa201c18683cd0eda1274007857903d6031c00481cf0a1206ec1c48299066650ac0bb808703920514a83400f88a20f543d78807061a0f343b6849d076a07dc2768013001e01f40044013802601ec5958b4b242e2d42009c27f0af2070422194370d8a0acc06a852717523682004c3d5100e0024ab3400f8a8615e411a81eb14b90026004827f07aa1ebc1e69437093a0c341da844308a248dc159800f06e602a2007c76d061a1b140fb80d50a5e0ecc04c8d65010a095a004c3d50f5e1514a1b849d0d8a19a42219237133a3c141a3801f22e10016004800506e6003c064803d061a005c0548ac3001e00f4132800f286e001400186cb016e16340418ff106920a82007c057001e004c0f78009093a001436586c50d3e2d2416782c5061a30fc00d82cd15e6431c30f82ad2989006e167830d0035015e2218008801f1b2c0078009093a1b2c36280570cd2016a02bc00908761b2c031806d07e200242408451088639e480e80570b1a02ac31d8287005e1b2c6ed8009085e00141b986c5187e3f2c499932b0866044c088885b10c6203405780f7074a058ca58406d91a642b2031c0090d961b1422190c680371b2c362869f1dea38a475c92c50c7618e425d8ec28027006c00980090d961b1402dc4430059004e1868009093a11543658013001e01ec15b80d1031e095411088030ac2243c9b3401385ba1b2c007c1311dc10026365869f01de0024009800f286e016c0a5806305ba04c44148ed880c7003ca1b86cb0012016c0a5807b00261a7c0779009091e12344c982df02623b6202dc00f003700141b98b2b00f6) (q (ReplayFast.packedGroup 6 0x4b7c8298b27232a4172017c15f005d0246010809124de144c7a6824304d1024600b93e117661144081815f0a0e024c048805d291e2c3411140918682465201fc017004205e49f08bb308a2040c0af80910a0e00fc120827b0126025662282512101024e01b871b25420b6a01fc01900ba421c84486a3291e00fc0c08b0d006e1282048c2ed085e49bc28984eb1e9a00bc333843b20ed023e02e82c3291e5384aa0823f012a2cd2046c05d03ca49bc11b4085885e005a022c1e10aea03ea00ac019089e0054022804b004e254c2a283b5086e0bc46228d4f2101005600a808500ba089403d948f0586087c0468b0f16d22cd40c38166811b0174a1288d711ce2cbc58188451ca900fe01f93651669021610f8a66802b110c00a402f94ce021200ad11100420a9c02b803708a2113c0199437005e023400a8a672ace04bc766408d889e00640228027051a00442f382a8811744f407a85131ebe036438d861d222d00c6018805481130cfc05b80e9014e00c40d3834700aa400a038c64300e1020eae084671f2d007e1a180a6803710ec00b400f801e15fa009ca4d00ba294c13782750026296430d87c704b629641e28a488027004c0768a4907ee2942009c26f025e006c3308a5900f615841cb88e52342007c52b801314a1007e03d804b076a1efc101401b84de04bc00485ad00f629142b083970116042c47288b10105004e3948513011e1bdc394801b0026079c00f942511ce238c49088b3011228cc39281a126a2102c28c8581290628ea009c01b0e52025c049808d002603b492d809101da26b4526409381260c8418f871d02a608b204bc01301da006c39481d50a8a21545268093135a02463888a5e8037004c04c801b03aa2544932401b8026026407680910dee455c00d809701460c0a04bc729012e509447389210112154c52f870d03421a2c8b0401b81da006c051c3f714990266048808f03ce007c04b86d880271bdc04c826f0026239c46484b1149a156427140998e521fec37b8093148e0de44eb892511d6004c10d855b0b21004e13a94252422004a04bc38311ad024604885591499024639486f70ff6164447388c909ca12c449080890121024e44a93508123005c289843b26a2291a047c7fb02da157437b826b118d02261bc89d68107120c22a802e80fb0034929407992120b543e987e3030a20e203bc451002d01d64d2836a80ab168402a8c3280c350dcaec4045804e118a020cfc909023aca01dc43b0f7900ae236800880170a045ac800b16d100764898f56801b01f4010800d1216369c004849300464cec015850d0a12007401d800f00f100ee3d180dc803b00346d3802100fa0024249933b056a4b3c18f801d0c86011400c803a805701f40068009003a01146d3802109264cec0118dfb00820ad416b8643259e00640158a9d063e423c1b6803b8bce01da015c0ed01fa012c041400d804201f403a800d04a6076c0ee820903c202446b4802b06120ac41d6803a801b003403a802100fa4b3c03080a1017a009413c88e104521ebc00487a90bee008cad28ab9056204a2030c02100fa0184158808680c303b403a807d003202240af9237011e0a6c15c803700c20212047c0870041022603a802100fa00ec043d5a5001100ee076802100320ae401b82fd01fa020c030803b004e08741b28128810709a403fc16b291d01d6010807d259e0034041820500ea003c00485750bee008cad2933b00fd01d603a804b004208bc882815f06124cec14d808583ca32541c9408383b6094c025802100fa4b3c015830926760ac488685b9064e4b9c87f407d8d9e07548e74079804e084c2894077a4ca473c42082110012008c094407586e6056407640718f7a0022036c2ed004101ae0b5838103110006000811880c700041f5405d800201aa02dc00112c1016600085fa80af000417f403d8002093201bc001062500d6000850080670004183402f80020bd2015c00105cd008e00082e480430004144401f8002290200dc00114f5005e000812a8027000454d400f8002005c00981b30926123c095800f001a1ebc14494df061244448f186cf02aa073c13f4017801a009c0d44013801a1e843f484c10b52009c3834011800257dc0d9400f80021e843d7800f03be06cc249812b004e00343ca8cf100020b9c18984290a122ba2007c7a1004e00340c292e709821ebc07284770af200440108323040a05ec15c8106801b000424881b2801300040d94007839e0162002c7e9030a012ca84400180020c340028b2d15de097c59a8b2b04ea001c524800911d225f45974007800a1a7c00680ef166a00041868b2b0026001c0fb837307120e3c5818b390e2226b4597400784be09d45958aef165a0a6c286884b23ee2ce443d87fb11d620f4921847d2ba50016009869f001a03bc000830d000e001492d837303ee0a6c286800f04f20094039400f839a01ec0078255044247dc43c8016801f01ec0e68017107621e4ae9812f169247dc5794005800e069434f800d01de0734000830d0b1a00143628b5f04e22bec5a8801f001e224441e88b925b246349b3928908fe24f400d401f8d3e00340778b51061a2bec138800116be004c1b981f7053647dc43d883d030601ec28680372bf1001e0e68001061a001c5af827115f62d44004888f02c2003e0e683ef2846) (ReplayFast.packedGroup 6 0x29b2000c0390002001615e82c92222005a000c001056205bc002926f0022006400380091ec21c1400a800d0821002600c926f02de004c00481212a821e142a2805f2bb90016000816f05620b1c009806d003200442178507000e012c00f874901b2542403a80050102008c0058ccb0061007e04495410f0a00ec2a294b08023000415882c700224b54011401180920b0c13e94e08003000400f845105aa0064008401f811a000600c801f000e114401681fb000200dc011c2492101007e00f8027011e09ec04a803725a9007e009847b005a04a430e9009003e46cc0478f5f00464652004c015001a00ac004403ba022048201cc09f00070b44001403181fa00e40b58030807329d482e403194ca05bc82e402180e20082017c0b90041008e99d8020803b51bc010400b85f60082003c4510006007400382b1001e05bc005802301da0052011c0210a1a34bc0398ed704f2480c11e8f192555002e00783b50066002c0178da080170ed428685091a5e36840b6807b00fa134ca5287af0369001e00e800300420b54151800f00163b5c2868507004e110c00381d68017000c000c001001500761da8003003a008415880230a1a022c6d09195005f01fc0194023803a00841e783d505da0ac41da8003042a008c0f2926f010e0a1438683930586550437a803920422cd2011c00f085e06945618d2f005e099476b82a11ffa01240189086803b00041da800300420b5415180111042110c8ca8fa88023000401082a300063b5c005c4431f51001e000809b0251000e00b82cf000e008c15c8011003a0b1432f85e700460ae4007803b0a0e00041b98003128e012c26a94a316d2002c92d803d00a100ee21d8009008e00ae01d802080470074003850d058a008ca1692e700060024022919900760162011c1bb04f2003c0018009128e0e2400f8064803b0b142218023000e0ae421d800f003a0024248802b00231d44008942c8057000400785e7008e1d5c3a28959051e0b8c45285770056131a023c3911b12144c03192fd05c23a82011c1bb000e003c221804d0572002420f8317003f042c010401d800240e40238b4b02d62932003d437000d002e000811e800f0b140078443008e1efc00f800f0886007415c842f034a06ec286800b0712091c00382f900b1002e00090f7008e008402e807b00460894176863f12d205b402a800a80a300041a58ff2803b003c1628443008e00741b98050808f0004780401d8002011c08d850d08860b141da800f0712007407394a30be900761e889d30a9a15ec00e4051833a0afc02d88d70db1011e162801f8572110c00f800f05de1d446c4401f801e0b1422183730a12143418d838900ba01ec023804111ae0bbc37881be803b00047e4401b8ebe0082000c01d0002003c00f8293025202ec0294001801e0a4c00e80770c120b54000801f006e018402b80670e52247c00d805080cf3b5c813406180ae007c03b8049068638d202bc32b066e03f2028c01f1e460d0c814401d85a20ae4000800f003a007c03b819e803b007c042801d00ce3fda00ec01f171d00063b88001001e007200fc001003d00fe02e8051007e2c0a028c05d007e06e459d401f803e015c05d829305a200b200fc051003e01a434a93a900c2008402b81cf05f20474a16406980ae01aa030c00f00ae007c028939b00c1014600f82b907160e2402b8051085e01a41a4800f00dd01461b9805080df01dc7888f5700ce38ea034c07700d101ae149800f0139007e0078057003e03f41a4905c80c7144c20d846d2b09015e007801d01ce50b400e80e7052601dc0fd8057079e0e74056401d80c6005c217806b057201bc03382d1003901be803834f1e2101ae03b8e3b069e39f2031c293064a053407e405183ca0142030c2930139007e19e801e80a70a4c37d8f9a80a308dc02e4047966a2e04587818d16d1010612f8271044e3e0c140403f839a235c5c18b81161e2da43798cac8067003c07e402f804a09e40ca8adb29b100b60078db6805701047e6401186463622007c017002607640e080250032154491e800f008e4aec57291210b52094c0168011121a24ba008c02503822b9412981b701e64882007c013038a48f40128551003201ec286850903b2070c0e081b7034a00ac0a7802d0c1600bc019800f00221ea401f85411cbe083452e403f88be4442008c0191f3e00240088ab6801f15e48e08f6b001e5552019c12d1f92113c21d833d068a01440738060805f004c012807b005a182c91e850d158609942bf90c4805b004c2868509059500ae00981c5247a020c00981c50386076491e80090876113c00c802500f6143428481c1036e069497382cb0c1600ac2bc8ab7238255541828f8c805704b40378f471f920cac49e9046802748f4009802f06e6005c02e815f0056141c0168b6916e201ac59a402d80ba496c3ff8ad1166100aeab3802f058a027c0818c3f02f202fc1b9801708a2057c0199237005638947c68f9f207200b4378942d00a607cc16c833100121de4821904908323b12015c0330a2605e45d9802f058a027c00b81030d6a06f400685e700c615dc015800909220b02019c179005e02fc04f8017125e00341328705104e4312017c01708a2040c9f081790042024401f939f03f600cc3af829b00ae00dc437802f0a0e009c3a482310fd2))) (q (ReplayFast.packedGroup 2 0xb5400d802d020e00dc0f18008801b00d4000400b85621424050814102b2013c0c98021003a00ba004c0010a1202842868009004a05040838db7032251b2004c05d044a0c6c03d8041007e57e4ab491ff11ce239447788d11236224c0048b0316722cc459d802902ea2ccc6798b16801301ec92f8d15162a) (q (ReplayFast.packedGroup 1 0x1dc03680190002005c0038009056205bc00780791dae00cc008807b0016010c10c401182da0a446d0400f80021424217800f00322b0c00f4009801e) (ReplayFast.packedGroup 0 0x640018005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35334 : (runProg 6 (evenMask 217) (s35334,get4 s35334 0) p35334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h34 h44 h84 h86 h88 h90 h96 h102 h104 h106 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3273 63),Z7351,(R u1 Z3 1)⟩,⟨Z695,(R (R Z4796 u22 22) u86 86),Z695,Z695⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5736 u96 96) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),Z6626,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z163,Z3578,Z7683,Z163⟩,⟨Z811,(R Z5014 u106 106),Z811,Z811⟩,⟨Z1944,(R Z5915 u34 34),Z1944,Z1944⟩,⟨(R u63 Z2808 63),Z6871,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3810,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 Z1165 88),(R (R Z5340 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2231,Z6140,Z2231,Z2231⟩,⟨(R Z3012 u106 106),(R Z7043 u34 34),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z512,(R (R Z4294 u22 22) u86 86),Z512,Z512⟩,⟨(R u26 Z1406 26),(R (R (R Z5413 u22 22) u86 86) u112 112),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨Z3194,Z7179,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,Z7487,(R u65 Z28 65)⟩,⟨Z715,(R Z4864 u112 112),Z715,Z715⟩,⟨Z1808,(R Z5769 u106 106),Z1808,Z1808⟩,⟨Z2681,Z6714,Z2681,Z2681⟩⟩,⟨⟨(R u84 Z187 84),Z3651,Z7727,(R u84 Z187 84)⟩,⟨(R Z941 u20 20),(R (R Z5076 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2066 104),Z6006,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2860,Z6897,Z2860,Z2860⟩⟩,⟨⟨(R u88 Z382 88),Z3860,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1283 u90 90),(R (R (R Z5359 u22 22) u86 86) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2313,Z6182,Z2313,Z2313⟩,⟨(R u127 Z3061 127),(R Z7097 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4468,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,Z5482,Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R Z6454 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3215,Z7224,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,(R Z7596 u34 34),(R u65 Z66 65)⟩,⟨(R u15 Z737 15),Z4918,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u108 Z1853 108),(R (R Z5803 u102 102) u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2717 49),Z6749,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3701,(R Z7763 u34 34),(R u65 Z237 65)⟩,⟨(R u84 Z1005 84),(R Z5146 u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2102,Z6056,Z2102,Z2102⟩,⟨(R u104 Z2899 104),Z6931,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3988 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1301 26),(R (R (R Z5378 u22 22) u86 86) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2345,Z6212,Z2345,Z2345⟩,⟨(R u108 Z3105 108),Z7119,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4668 u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1510,(R Z5606 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6528,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),Z7247,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,Z7639,(R u65 Z117 65)⟩,⟨(R u79 Z757 79),(R Z4984 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1887,(R Z5846 u106 106),Z1887,Z1887⟩,⟨Z2767,Z6812,Z2767,Z2767⟩⟩,⟨⟨Z284,Z3756,Z7817,Z284⟩,⟨Z1065,(R Z5179 u112 112),Z1065,Z1065⟩,⟨Z2155,Z6106,Z2155,Z2155⟩,⟨(R u113 Z2943 113),(R Z6998 u34 34),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z460,(R (R Z4263 u22 22) u86 86),Z460,Z460⟩,⟨Z1381,(R (R Z5395 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2363,(R Z6255 u34 34),Z2363,Z2363⟩,⟨(R u63 Z3127 63),Z7143,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4744 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5710 u96 96) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6560 u34 34),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3256 127),Z7271,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3295 127),Z7369,(R u1 Z12 1)⟩,⟨Z703,(R Z4827 u96 96),Z703,Z703⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5743 u96 96) u112 112),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2647,Z6668,Z2647,Z2647⟩⟩,⟨⟨(R Z167 u20 20),Z3614,Z7687,(R Z167 u20 20)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5029 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,Z5962,Z1990,Z1990⟩,⟨(R u63 Z2826 63),Z6881,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3817,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1181,(R (R Z5344 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u108 Z2277 108),Z6155,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7049,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4299 u22 22) u86 86) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1428 84),(R (R Z5417 u22 22) u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6410 u34 34),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,Z7190,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z7569,(R u65 Z32 65)⟩,⟨Z719,(R Z4894 u112 112),Z719,Z719⟩,⟨Z1814,(R Z5779 u112 112),Z1814,Z1814⟩,⟨(R u84 Z2688 84),Z6728,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u1 Z199 1),Z3665,Z7732,(R u1 Z199 1)⟩,⟨(R u84 Z951 84),(R (R Z5080 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6024,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6901,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z390,Z3866,Z390,Z390⟩,⟨(R u26 Z1289 26),(R (R (R Z5363 u22 22) u86 86) u96 96),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2327,Z6192,Z2327,Z2327⟩,⟨Z3071,Z7105,Z3071,Z3071⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4538 u96 96) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1493,Z5487,Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6464,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3219,(R Z7228 u34 34),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,Z7603,(R u65 Z70 65)⟩,⟨(R u79 Z743 79),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 Z1858 108),(R (R Z5812 u102 102) u112 112),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2731 113),(R Z6754 u34 34),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,Z3710,(R Z7767 u34 34),Z247⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5152,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2108,(R Z6064 u34 34),Z2108,Z2108⟩,⟨(R u88 Z2903 88),Z6970,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4078 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1305 26),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2350,Z6223,Z2350,Z2350⟩,⟨(R u108 Z3109 108),Z7125,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4696 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u26 Z1519 26),(R Z5628 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2543 49),(R Z6535 u34 34),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3241 63),(R Z7253 u34 34),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R Z7643 u34 34),(R u65 Z128 65)⟩,⟨(R u15 Z761 15),(R Z4991 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1896,(R Z5852 u106 106),Z1896,Z1896⟩,⟨(R Z2777 u22 22),Z6828,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3761,Z7841,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),Z5192,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2162 u34 34) u44 44),Z6124,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u113 Z2953 113),Z7008,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,(R (R Z4268 u22 22) u86 86),Z472,Z472⟩,⟨Z1388,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),Z1388,Z1388⟩,⟨Z2367,Z6272,Z2367,Z2367⟩,⟨(R u127 Z3152 127),Z7149,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4757 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5718 u96 96) u102 102) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,(R Z6566 u34 34),Z2594,Z2594⟩,⟨(R u127 Z3260 127),Z7287,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,Z7412,(R u65 Z20 65)⟩,⟨Z707,(R Z4851 u96 96),Z707,Z707⟩,⟨Z1786,(R (R Z5749 u96 96) u112 112),Z1786,Z1786⟩,⟨Z2658,Z6700,Z2658,Z2658⟩⟩,⟨⟨(R u84 Z177 84),Z3618,(R Z7693 u34 34),(R u84 Z177 84)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5043 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2006 104),Z5970,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),Z6885,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z354,Z3829,Z354,Z354⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5349 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R (R u108 (R Z2290 u106 106) 108) u112 112),Z6162,(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R u108 (R Z2290 u106 106) 108) u112 112)⟩,⟨(R u63 Z3025 63),(R Z7058 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4306 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5454 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6426,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3203,Z7201,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,Z7584,(R u1 Z37 1)⟩,⟨Z723,(R (R Z4905 u22 22) u86 86),Z723,Z723⟩,⟨Z1828,Z5788,Z1828,Z1828⟩,⟨Z2694,Z6732,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z212 1),Z3672,(R Z7740 u34 34),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2083,Z6031,Z2083,Z2083⟩,⟨(R u104 Z2888 104),Z6906,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u104 Z394 104),Z3875,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 Z1293 26),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2331,Z6198,Z2331,Z2331⟩,⟨Z3086,Z7109,Z3086,Z3086⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4596 u102 102) u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1497,(R Z5594 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6492,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3223,Z7236,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,Z7611,(R u1 Z89 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5821 u106 106),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u113 Z2739 113),Z6761,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z262,Z3719,Z7791,Z262⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5160 u102 102),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2130 u106 106),Z6088,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2920 49),(R Z6982 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4126 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),Z1341,Z1341⟩,⟨Z2354,Z6231,Z2354,Z2354⟩,⟨(R u108 Z3113 108),(R Z7129 u34 34),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4716 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5652,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),(R Z6540 u34 34),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3248 127),Z7257,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z141,Z3517,(R Z7649 u34 34),Z141⟩,⟨(R u15 Z765 15),(R Z5004 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),(R Z5863 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2790,Z6838,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z308 15),Z3765,Z7851,(R u15 Z308 15)⟩,⟨Z1142,(R (R Z5317 u22 22) u86 86),Z1142,Z1142⟩,⟨(R Z2212 u44 44),(R Z6132 u34 34),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2965,Z7031,Z2965,Z2965⟩⟩,⟨⟨Z486,(R (R (R Z4272 u22 22) u86 86) u96 96),Z486,Z486⟩,⟨Z1393,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1393,Z1393⟩,⟨Z2371,Z6292,Z2371,Z2371⟩,⟨(R u127 Z3163 127),Z7161,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z678,(R (R Z4786 u22 22) u86 86),Z678,Z678⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5724 u96 96) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6588,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3265 63),Z7291,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R Z7424 u34 34),(R u65 Z24 65)⟩,⟨Z711,(R (R Z4855 u96 96) u112 112),Z711,Z711⟩,⟨Z1791,(R Z5756 u102 102),Z1791,Z1791⟩,⟨(R Z2671 u20 20),Z6710,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u84 Z183 84),Z3644,Z7701,(R u84 Z183 84)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5052 u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2019,(R Z5992 u34 34),Z2019,Z2019⟩,⟨(R u127 Z2850 127),(R Z6891 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3843,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u26 Z1241 26),(R (R Z5353 u22 22) u86 86),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u112 112),Z6168,(R (R u108 (R Z2294 u106 106) 108) u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112)⟩,⟨(R u127 Z3050 127),Z7080,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4340,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,(R Z5462 u96 96),Z1478,Z1478⟩,⟨(R (R Z2479 u40 40) u44 44),Z6446,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3211,Z7218,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3394,(R Z7589 u34 34),(R u1 Z43 1)⟩,⟨(R u15 Z730 15),(R Z4912 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1848,(R (R (R Z5798 u102 102) u106 106) u112 112),Z1848,Z1848⟩,⟨(R u49 Z2706 49),Z6737,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R Z7747 u34 34),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5139 u96 96) u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2090,Z6036,Z2090,Z2090⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6914,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3883,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u26 Z1297 26),(R (R (R Z5371 u22 22) u86 86) u96 96),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2341,Z6203,Z2341,Z2341⟩,⟨(R Z3097 u44 44),Z7115,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4620 u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1503,(R Z5602 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6500,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3227,Z7242,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3467,Z7631,(R u1 Z101 1)⟩,⟨(R u79 Z751 79),(R (R Z4951 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1874,Z5837,Z1874,Z1874⟩,⟨Z2750,Z6792,Z2750,Z2750⟩⟩,⟨⟨(R Z271 u22 22),Z3739,Z7805,(R Z271 u22 22)⟩,⟨Z1038,(R Z5173 u106 106),Z1038,Z1038⟩,⟨Z2135,Z6100,Z2135,Z2135⟩,⟨(R u49 Z2929 49),(R Z6992 u34 34),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1369,Z1369⟩,⟨Z2359,Z6246,Z2359,Z2359⟩,⟨(R u108 Z3117 108),(R Z7135 u34 34),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4732,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5673 u102 102) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2571 113),(R Z6556 u34 34),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3252 127),Z7266,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z152,Z3540,Z7664,Z152⟩,⟨(R u79 Z785 79),(R (R Z5008 u96 96) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,(R Z5871 u112 112),Z1923,Z1923⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6845 u34 34),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3793,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1158 88),(R (R Z5321 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2219 108),Z6136,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u26 Z2984 26),Z7037,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z4286 u22 22) u86 86) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 Z1398 26),(R (R Z5409 u22 22) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6312 u34 34),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3177,Z7171,Z3177,Z3177⟩⟩,⟨⟨Z689,(R (R Z4791 u22 22) u86 86),Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5732 u96 96) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6600,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3269 63),Z7331,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3274 63),Z7352,(R u1 Z4 1)⟩,⟨Z696,(R (R Z4797 u22 22) u86 86),Z696,Z696⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5737 u96 96) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2635 113),Z6627,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3589,Z7684,(R Z164 u20 20)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5022 u102 102) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1948 u40 40),Z5918,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2811 63),Z6873,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3811,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1167,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1167,Z1167⟩,⟨Z2235,Z6146,Z2235,Z2235⟩,⟨(R Z3013 u90 90),Z7044,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4296 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1407 26),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6406,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3195,Z7185,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,Z7488,(R u65 Z29 65)⟩,⟨Z716,(R (R Z4869 u102 102) u106 106),Z716,Z716⟩,⟨Z1809,(R (R Z5770 u106 106) u112 112),Z1809,Z1809⟩,⟨(R u84 Z2682 84),Z6720,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z189,Z3658,Z7729,Z189⟩,⟨(R u84 Z948 84),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2075 104),Z6008,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2870,Z6898,Z2870,Z2870⟩⟩,⟨⟨(R u104 Z383 104),Z3861,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1285 u90 90),(R (R Z5360 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2318,Z6184,Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z7098,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z562,Z4484,Z562,Z562⟩,⟨Z1490,Z5483,Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R Z6455 u34 34),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3216,Z7225,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3420,Z7597,(R u65 Z67 65)⟩,⟨(R u15 Z739 15),Z4919,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5807 u102 102) u112 112),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u49 Z2718 49),Z6751,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R Z7764 u34 34),(R u65 Z238 65)⟩,⟨(R u84 Z1006 84),(R Z5147 u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2104,Z6060,Z2104,Z2104⟩,⟨(R u88 Z2900 88),Z6943,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z415 1),Z4040,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1302 26),(R (R Z5379 u22 22) u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2347,Z6219,Z2347,Z2347⟩,⟨Z3106,Z7120,Z3106,Z3106⟩⟩,⟨⟨(R u108 Z606 108),(R Z4672 u106 106),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u26 Z1512 26),(R Z5607 u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2540 113),Z6530,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3235 63),(R Z7248 u34 34),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,Z7640,(R u65 Z118 65)⟩,⟨Z758,(R Z4987 u112 112),Z758,Z758⟩,⟨Z1892,(R (R Z5847 u106 106) u112 112),Z1892,Z1892⟩,⟨Z2774,Z6814,Z2774,Z2774⟩⟩,⟨⟨(R Z294 u86 86),Z3758,Z7837,(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),(R Z5183 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2157 u34 34) u44 44),Z6108,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u113 Z2946 113),(R Z6999 u34 34),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z463,(R (R Z4264 u22 22) u86 86),Z463,Z463⟩,⟨Z1382,(R (R Z5396 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2364,(R Z6256 u34 34),Z2364,Z2364⟩,⟨(R u63 Z3128 63),Z7144,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4747 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5713 u96 96) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2576 113),(R Z6562 u34 34),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3257 127),Z7279,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3316 u96 96) u112 112),Z7376,(R u1 Z15 1)⟩,⟨Z704,Z4836,Z704,Z704⟩,⟨Z1765,(R Z5746 u96 96),Z1765,Z1765⟩,⟨Z2652,Z6670,Z2652,Z2652⟩⟩,⟨⟨Z172,Z3615,(R Z7688 u34 34),Z172⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5032 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2001 u40 40),Z5963,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z6882,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3823,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2278 108),Z6156,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7050,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4300 u22 22) u86 86) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u84 Z1429 84),Z5435,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6411 u34 34),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,Z7193,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z7575,(R u65 Z34 65)⟩,⟨Z720,(R Z4899 u112 112),Z720,Z720⟩,⟨Z1815,(R Z5783 u112 112),Z1815,Z1815⟩,⟨(R u84 Z2691 84),Z6729,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3666,(R Z7737 u34 34),(R u1 Z200 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6027,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6902,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z391 88),Z3868,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u26 Z1290 26),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2328,(R Z6194 u34 34),Z2328,Z2328⟩,⟨Z3073,Z7106,Z3073,Z3073⟩⟩,⟨⟨(R Z588 u44 44),(R Z4553 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1494,(R Z5504 u112 112),Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z6472,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3220,Z7229,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,Z7604,(R u65 Z71 65)⟩,⟨(R u79 Z744 79),(R (R Z4942 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 Z1859 108),(R (R Z5813 u102 102) u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2732 113),Z6755,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z251,Z3713,(R Z7768 u34 34),Z251⟩,⟨(R u84 Z1010 84),(R Z5153 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2109,Z6068,Z2109,Z2109⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6971,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4106 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1306 26),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2351,Z6226,Z2351,Z2351⟩,⟨Z3110,Z7126,Z3110,Z3110⟩⟩,⟨⟨(R u108 Z611 108),Z4700,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1536,(R (R Z5634 u106 106) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2545 49),(R Z6536 u34 34),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3242 63),(R Z7254 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,(R Z7644 u34 34),(R u65 Z129 65)⟩,⟨(R u15 Z762 15),(R Z4998 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R Z5853 u112 112),Z1897,Z1897⟩,⟨(R Z2778 u22 22),(R Z6829 u34 34),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3762,Z7842,(R (R Z298 u86 86) u102 102)⟩,⟨Z1075,(R (R Z5314 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨(R u113 Z2955 113),Z7013,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4269 u22 22) u86 86) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1389,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1389,Z1389⟩,⟨Z2368,Z6280,Z2368,Z2368⟩,⟨(R u127 Z3153 127),Z7150,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4761 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,(R (R (R Z5721 u96 96) u102 102) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2595 49),(R Z6567 u34 34),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3261 127),Z7288,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R Z7413 u34 34),(R u65 Z21 65)⟩,⟨Z708,(R (R Z4852 u96 96) u106 106),Z708,Z708⟩,⟨Z1787,(R Z5750 u96 96),Z1787,Z1787⟩,⟨Z2664,Z6702,Z2664,Z2664⟩⟩,⟨⟨Z178,Z3619,(R Z7694 u34 34),Z178⟩,⟨Z864,(R Z5047 u112 112),Z864,Z864⟩,⟨(R u104 Z2007 104),Z5988,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2846 127),Z6888,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z364,Z3830,Z364,Z364⟩,⟨Z1235,(R (R Z5350 u22 22) u86 86),Z1235,Z1235⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z6163,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u63 Z3037 63),Z7066,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4308 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,(R Z5456 u96 96),Z1447,Z1447⟩,⟨(R (R Z2476 u40 40) u44 44),Z6436,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3208,Z7215,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,Z7585,(R u1 Z38 1)⟩,⟨(R u15 Z726 15),Z4908,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1839 u34 34) u40 40) u44 44),(R Z5791 u102 102),(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R (R Z1839 u34 34) u40 40) u44 44)⟩,⟨Z2700,Z6733,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3680,(R Z7744 u34 34),(R u1 Z213 1)⟩,⟨(R u84 Z998 84),(R (R Z5085 u22 22) u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2084,Z6032,Z2084,Z2084⟩,⟨(R u88 Z2889 88),(R Z6907 u34 34),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3880,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u26 Z1294 26),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2338,Z6199,Z2338,Z2338⟩,⟨(R Z3094 u44 44),Z7110,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z593,(R Z4604 u102 102),Z593,Z593⟩,⟨Z1499,(R (R Z5599 u96 96) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6494 u34 34),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,Z7237,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3463,Z7620,(R u1 Z90 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4948 u22 22) u86 86) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 Z1864 108),(R Z5824 u112 112),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2743 113),Z6762,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3722,Z7793,(R Z268 u22 22)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5161 u102 102) u112 112),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2131 u106 106),Z6096,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2921 49),Z6988,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4127 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1343,Z1343⟩,⟨Z2355,Z6232,Z2355,Z2355⟩,⟨(R u108 Z3114 108),(R Z7131 u34 34),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4720 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5656 u96 96) u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2568 113),(R Z6547 u34 34),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3249 127),Z7261,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z146,Z3524,(R Z7650 u34 34),Z146⟩,⟨(R u15 Z766 15),(R (R Z5005 u96 96) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),(R Z5865 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2800 u102 102),(R Z6840 u34 34),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3767,Z7852,(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2214 u44 44),Z6133,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2977,Z7033,Z2977,Z2977⟩⟩,⟨⟨Z496,(R (R Z4276 u22 22) u86 86),Z496,Z496⟩,⟨Z1394,(R (R Z5405 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2372,Z6308,Z2372,Z2372⟩,⟨(R u127 Z3164 127),Z7168,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z679,(R (R (R Z4788 u22 22) u86 86) u96 96),Z679,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5725 u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6596,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3266 63),Z7292,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R Z7444 u34 34),(R u65 Z25 65)⟩,⟨Z712,(R Z4857 u96 96),Z712,Z712⟩,⟨Z1796,(R (R Z5757 u102 102) u112 112),Z1796,Z1796⟩,⟨(R Z2672 u20 20),Z6711,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u84 Z184 84),Z3645,Z7704,(R u84 Z184 84)⟩,⟨Z917,Z5055,Z917,Z917⟩,⟨Z2029,Z5995,Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z6892,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3847,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1273,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1273,Z1273⟩,⟨Z2295,Z6170,Z2295,Z2295⟩,⟨(R u127 Z3051 127),Z7081,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4360,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,(R Z5463 u96 96),Z1479,Z1479⟩,⟨(R u49 Z2509 49),Z6447,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3212,Z7219,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R Z7591 u34 34),(R u65 Z62 65)⟩,⟨(R u15 Z731 15),Z4913,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5800 u102 102) u106 106),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u49 Z2707 49),(R Z6738 u34 34),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R Z7755 u34 34),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5141 u96 96) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2095,Z6040,Z2095,Z2095⟩,⟨Z2896,Z6915,Z2896,Z2896⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨(R u26 Z1298 26),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2342,Z6204,Z2342,Z2342⟩,⟨Z3099,Z7116,Z3099,Z3099⟩⟩,⟨⟨(R u108 Z601 108),Z4640,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1504,(R Z5603 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6504,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3228,Z7244,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,Z7632,(R u1 Z104 1)⟩,⟨(R u79 Z752 79),(R Z4955 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1875,(R (R Z5839 u106 106) u112 112),Z1875,Z1875⟩,⟨Z2753,Z6807,Z2753,Z2753⟩⟩,⟨⟨(R Z272 u22 22),Z3742,Z7807,(R Z272 u22 22)⟩,⟨(R Z1046 u22 22),(R (R Z5174 u106 106) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2142,Z6102,Z2142,Z2142⟩,⟨(R u49 Z2930 49),(R Z6993 u34 34),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4254 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z5391 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2360,Z6248,Z2360,Z2360⟩,⟨Z3119,(R Z7136 u34 34),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z645 79),Z4733,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5692 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6557 u34 34),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3253 127),Z7268,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z154,Z3542,Z7666,Z154⟩,⟨(R u79 Z786 79),(R Z5009 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1932,Z5882,Z1932,Z1932⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6846 u34 34),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3794,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 Z1159 88),(R (R (R Z5323 u22 22) u86 86) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2223 108),Z6137,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2986,Z7040,Z2986,Z2986⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z4288 u22 22) u86 86) u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1400,(R (R Z5410 u22 22) u86 86),Z1400,Z1400⟩,⟨(R (R Z2397 u106 106) u112 112),Z6314,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3183,Z7172,Z3183,Z3183⟩⟩,⟨⟨Z690,(R (R (R Z4792 u22 22) u86 86) u106 106),Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5733 u96 96) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6616,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3270 63),(R Z7333 u34 34),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3291 127),(R Z7356 u34 34),(R u1 Z8 1)⟩,⟨Z697,(R (R Z4798 u22 22) u86 86),Z697,Z697⟩,⟨(R Z1761 u102 102),(R (R Z5739 u96 96) u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),Z6628,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3591,Z7685,(R Z165 u20 20)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5025 u102 102) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z5959,Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6878,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3813,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1168,(R (R Z5342 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2241,Z6147,Z2241,Z2241⟩,⟨(R (R Z3014 u90 90) u106 106),Z7045,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4297 u22 22) u86 86) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1410 26),(R (R Z5415 u22 22) u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6408,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,Z7186,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,Z7567,(R u65 Z30 65)⟩,⟨Z717,(R (R Z4885 u106 106) u112 112),Z717,Z717⟩,⟨Z1812,(R Z5772 u106 106),Z1812,Z1812⟩,⟨Z2684,(R Z6721 u34 34),Z2684,Z2684⟩⟩,⟨⟨Z194,Z3661,Z7730,Z194⟩,⟨(R u84 Z949 84),(R (R Z5078 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z6016,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R Z2881 u24 24),Z6899,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u104 Z386 104),Z3863,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1286 u90 90),(R (R Z5361 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2319,Z6188,Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z7099,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z565,Z4504,Z565,Z565⟩,⟨Z1491,(R Z5484 u112 112),Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z6456 u34 34),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3217,Z7226,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,Z7599,(R u65 Z68 65)⟩,⟨(R u15 Z741 15),(R (R Z4937 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1856 104),(R Z5810 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2719 49),Z6752,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3706,(R Z7765 u34 34),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5148 u102 102),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2105,(R Z6062 u34 34),Z2105,Z2105⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6962,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4058 u22 22) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1303 26),(R (R Z5380 u22 22) u86 86),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2348,Z6220,Z2348,Z2348⟩,⟨(R u108 Z3107 108),Z7122,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z607 108),Z4684,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u26 Z1513 26),(R (R Z5618 u102 102) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2541,Z6532,Z2541,Z2541⟩,⟨(R u63 Z3237 63),(R Z7249 u34 34),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,Z7641,(R u65 Z126 65)⟩,⟨(R u15 Z759 15),Z4988,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1893,(R (R Z5848 u106 106) u112 112),Z1893,Z1893⟩,⟨(R Z2775 u22 22),Z6817,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z295 u102 102),Z3759,Z7838,(R Z295 u102 102)⟩,⟨(R Z1071 u86 86),Z5186,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2159 u44 44),Z6112,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2947 113),(R Z7000 u34 34),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4266 u22 22) u86 86),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1383,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1383,Z1383⟩,⟨Z2365,Z6260,Z2365,Z2365⟩,⟨(R u63 Z3140 63),Z7146,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4750,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5715 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2577 113),(R Z6563 u34 34),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3258 127),Z7281,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z7396,(R u1 Z18 1)⟩,⟨Z705,(R Z4838 u96 96),Z705,Z705⟩,⟨Z1770,(R (R Z5747 u96 96) u112 112),Z1770,Z1770⟩,⟨Z2653,Z6672,Z2653,Z2653⟩⟩,⟨⟨(R u84 Z173 84),Z3616,(R Z7689 u34 34),(R u84 Z173 84)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5038 u106 106) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),Z5964,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),Z6883,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,Z3826,Z349,Z349⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5346 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 Z2288 108),Z6158,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3018,Z7051,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4304 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1430,(R Z5439 u112 112),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6412 u34 34),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3200,Z7198,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z7577,Z35⟩,⟨Z721,(R Z4900 u112 112),Z721,Z721⟩,⟨Z1817,(R Z5784 u112 112),Z1817,Z1817⟩,⟨(R u84 Z2692 84),Z6730,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3668,(R Z7738 u34 34),(R u1 Z201 1)⟩,⟨(R u84 Z953 84),(R (R Z5082 u22 22) u86 86),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6028,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6904,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z392 104),Z3873,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 Z1291 26),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2329,(R Z6195 u34 34),Z2329,Z2329⟩,⟨Z3080,Z7107,Z3080,Z3080⟩⟩,⟨⟨(R Z589 u44 44),(R Z4561 u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1495,Z5508,Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z6480,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3221,Z7234,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z87,Z3456,Z7606,Z87⟩,⟨(R u79 Z745 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1860,(R Z5816 u102 102),Z1860,Z1860⟩,⟨(R u113 Z2733 113),Z6756,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z256,Z3716,Z7775,Z256⟩,⟨(R u84 Z1011 84),Z5156,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2121,Z6072,Z2121,Z2121⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6972 u34 34),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1307 26),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2352,Z6227,Z2352,Z2352⟩,⟨(R u108 Z3111 108),Z7127,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z612,Z4708,Z612,Z612⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5643 u112 112),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z6538 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3244 63),(R Z7255 u34 34),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R Z7646 u34 34),(R u65 Z130 65)⟩,⟨(R u15 Z763 15),Z5001,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R Z5857 u112 112),Z1911,Z1911⟩,⟨(R Z2779 u22 22),Z6835,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3763,Z7849,(R (R Z299 u86 86) u102 102)⟩,⟨Z1129,(R (R Z5315 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2203,(R Z6130 u34 34),Z2203,Z2203⟩,⟨(R u113 Z2956 113),Z7023,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1390,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1390,Z1390⟩,⟨Z2369,Z6288,Z2369,Z2369⟩,⟨(R u127 Z3154 127),Z7151,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,Z4767,Z669,Z669⟩,⟨(R Z1630 u24 24),(R (R Z5722 u96 96) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2596 49),(R Z6568 u34 34),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3263 127),Z7289,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,Z7422,(R u65 Z22 65)⟩,⟨Z709,(R Z4853 u96 96),Z709,Z709⟩,⟨Z1788,(R Z5752 u96 96),Z1788,Z1788⟩,⟨(R Z2669 u20 20),Z6706,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u84 Z179 84),Z3620,(R Z7695 u34 34),(R u84 Z179 84)⟩,⟨(R (R Z887 u20 20) u22 22),Z5050,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z2009 104),(R Z5990 u34 34),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2847 127),Z6889,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3831,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1236 26),(R (R Z5351 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R Z2292 u106 106) 108),Z6164,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u127 Z3045 127),Z7067,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4310 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1452,(R (R Z5457 u96 96) u106 106),Z1452,Z1452⟩,⟨(R Z2477 u44 44),Z6444,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3209,Z7216,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,Z7587,(R u1 Z40 1)⟩,⟨(R u15 Z727 15),(R Z4910 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1845 104),(R (R Z5796 u102 102) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2701 49),Z6735,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3682,(R Z7745 u34 34),(R u65 Z221 65)⟩,⟨(R u84 Z999 84),(R (R Z5086 u22 22) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2086,Z6034,Z2086,Z2086⟩,⟨(R u104 Z2891 104),Z6911,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u104 Z397 104),Z3881,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u26 Z1295 26),(R (R (R (R Z5369 u22 22) u86 86) u96 96) u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2339,Z6200,Z2339,Z2339⟩,⟨(R Z3095 u44 44),Z7112,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z594,(R (R Z4605 u102 102) u112 112),Z594,Z594⟩,⟨Z1500,(R Z5600 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R Z6495 u34 34),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3225,(R Z7238 u34 34),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3464,Z7627,(R u1 Z91 1)⟩,⟨(R u79 Z749 79),(R (R Z4949 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R Z5828 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6763,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z269,Z3733,Z7796,Z269⟩,⟨(R u84 Z1020 84),(R Z5164 u102 102),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2133 u106 106),Z6098,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2926 49),Z6989,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4128 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1364,Z1364⟩,⟨Z2357,Z6242,Z2357,Z2357⟩,⟨Z3115,(R Z7133 u34 34),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),Z4724,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5658 u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2569 113),(R Z6548 u34 34),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3250 127),Z7263,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z148,Z3525,(R Z7651 u34 34),Z148⟩,⟨(R u15 Z767 15),(R Z5006 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),Z5868,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2801 u86 86),(R Z6842 u34 34),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z315 15),Z3773,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),(R (R Z5319 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2217 108),Z6134,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u26 Z2978 26),Z7034,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z506 u90 90),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u26 Z1395 26),(R (R Z5406 u22 22) u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2384,(R Z6310 u34 34),Z2384,Z2384⟩,⟨(R u127 Z3165 127),Z7169,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z686,(R (R Z4789 u22 22) u86 86),Z686,Z686⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5728 u96 96) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6598,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3267 63),Z7321,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R Z7450 u34 34),(R u65 Z26 65)⟩,⟨Z713,(R Z4858 u96 96),Z713,Z713⟩,⟨Z1797,(R Z5759 u102 102),Z1797,Z1797⟩,⟨(R Z2673 u20 20),Z6712,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z185,Z3647,Z7711,Z185⟩,⟨Z934,(R (R Z5073 u22 22) u86 86),Z934,Z934⟩,⟨(R u104 Z2062 104),Z5996,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2855,Z6893,Z2855,Z2855⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3854,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1274,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1274,Z1274⟩,⟨Z2300,Z6172,Z2300,Z2300⟩,⟨(R u127 Z3056 127),Z7095,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4368,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,(R Z5464 u102 102),Z1480,Z1480⟩,⟨(R u49 Z2510 49),Z6448,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3213,Z7221,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,(R Z7593 u34 34),(R u65 Z63 65)⟩,⟨(R u15 Z732 15),(R Z4914 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1851 104),(R (R Z5801 u102 102) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2712 49),Z6746,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,(R Z7756 u34 34),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5143 u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2096,Z6042,Z2096,Z2096⟩,⟨(R u104 Z2897 104),Z6916,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1299 26),(R (R (R Z5373 u22 22) u86 86) u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2343,Z6210,Z2343,Z2343⟩,⟨(R u108 Z3100 108),Z7117,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z602,Z4648,Z602,Z602⟩,⟨(R u26 Z1506 26),(R (R Z5604 u96 96) u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2536 113),Z6512,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3229,Z7245,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R Z7633 u34 34),(R u65 Z115 65)⟩,⟨(R u79 Z753 79),Z4964,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1879,(R (R Z5843 u106 106) u112 112),Z1879,Z1879⟩,⟨Z2756,(R Z6808 u34 34),Z2756,Z2756⟩⟩,⟨⟨(R Z273 u22 22),Z3746,Z7812,(R Z273 u22 22)⟩,⟨(R Z1048 u22 22),(R Z5175 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2143,Z6103,Z2143,Z2143⟩,⟨(R u49 Z2932 49),(R Z6995 u34 34),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,(R (R Z4256 u22 22) u86 86),Z455,Z455⟩,⟨Z1371,(R (R Z5392 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2361,Z6250,Z2361,Z2361⟩,⟨Z3124,Z7137,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4735 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5698 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6558 u34 34),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3254 127),Z7269,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z159,Z3572,Z7675,Z159⟩,⟨(R u79 Z789 79),(R Z5010 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1933,Z5890,Z1933,Z1933⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6847 u34 34),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3799,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 Z1161 88),(R (R Z5325 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2224 108),Z6138,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2992,Z7041,Z2992,Z2992⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4290 u22 22) u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1401,(R (R Z5411 u22 22) u86 86),Z1401,Z1401⟩,⟨(R (R Z2398 u102 102) u112 112),Z6318,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3189,Z7173,Z3189,Z3189⟩⟩,⟨⟨Z691,(R (R Z4794 u22 22) u86 86),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5734 u96 96) u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6618,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3271 63),Z7342,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3292 127),(R Z7361 u34 34),(R u1 Z9 1)⟩,⟨Z702,(R Z4802 u96 96),Z702,Z702⟩,⟨(R Z1762 u106 106),(R Z5742 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,Z6660,Z2645,Z2645⟩⟩,⟨⟨(R Z166 u20 20),Z3613,Z7686,(R Z166 u20 20)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5027 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,Z5960,Z1989,Z1989⟩,⟨(R u63 Z2815 63),Z6880,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3816,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1171,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1171,Z1171⟩,⟨(R u108 Z2276 108),Z6148,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7047,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4298 u22 22) u86 86) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R (R Z5416 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6409 u34 34),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,Z7187,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R Z7568 u34 34),(R u65 Z31 65)⟩,⟨Z718,(R Z4890 u112 112),Z718,Z718⟩,⟨Z1813,(R Z5773 u106 106),Z1813,Z1813⟩,⟨Z2687,Z6727,Z2687,Z2687⟩⟩,⟨⟨(R u1 Z195 1),Z3663,Z7731,(R u1 Z195 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z6019,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6900,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3864,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1287,(R (R Z5362 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2326,Z6190,Z2326,Z2326⟩,⟨Z3068,Z7104,Z3068,Z3068⟩⟩,⟨⟨Z579,Z4512,Z579,Z579⟩,⟨Z1492,Z5486,Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6460,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3218,Z7227,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,Z7601,(R u65 Z69 65)⟩,⟨(R u79 Z742 79),(R (R Z4939 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1857 104),(R (R Z5811 u102 102) u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2727 113),Z6753,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,Z3708,(R Z7766 u34 34),Z244⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5150 u106 106),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2107,(R Z6063 u34 34),Z2107,Z2107⟩,⟨(R u104 Z2902 104),Z6967,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4060 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1304 26),(R (R Z5381 u22 22) u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2349,Z6222,Z2349,Z2349⟩,⟨Z3108,Z7124,Z3108,Z3108⟩⟩,⟨⟨(R u108 Z609 108),Z4692,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1516,(R (R Z5621 u102 102) u112 112),Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R Z6534 u34 34),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3238 63),(R Z7251 u34 34),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,Z7642,(R u65 Z127 65)⟩,⟨(R u15 Z760 15),Z4989,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,(R (R Z5849 u106 106) u112 112),Z1894,Z1894⟩,⟨(R Z2776 u22 22),(R Z6819 u34 34),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3760,Z7840,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R Z5189 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2160 u34 34) u44 44),Z6120,(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R u113 Z2952 113),Z7005,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4267 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1387,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1387,Z1387⟩,⟨Z2366,Z6264,Z2366,Z2366⟩,⟨(R u127 Z3151 127),Z7148,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4752 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1627 u24 24),(R Z5716 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2593,(R Z6564 u34 34),Z2593,Z2593⟩,⟨(R u127 Z3259 127),Z7282,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,Z7397,(R u65 Z19 65)⟩,⟨Z706,(R Z4849 u96 96),Z706,Z706⟩,⟨Z1774,(R (R Z5748 u96 96) u112 112),Z1774,Z1774⟩,⟨Z2655,Z6696,Z2655,Z2655⟩⟩,⟨⟨(R u84 Z175 84),Z3617,(R Z7691 u34 34),(R u84 Z175 84)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5039 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2004 104),Z5968,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z6884,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,Z3828,Z353,Z353⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),Z6159,(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨(R u63 Z3024 63),Z7052,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4305 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1440 84),Z5446,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6416,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3201,Z7199,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R Z7578 u34 34),(R u1 Z36 1)⟩,⟨Z722,Z4903,Z722,Z722⟩,⟨Z1818,(R Z5785 u112 112),Z1818,Z1818⟩,⟨(R u84 Z2693 84),Z6731,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u1 Z211 1),Z3670,(R Z7739 u34 34),(R u1 Z211 1)⟩,⟨Z969,(R (R Z5083 u22 22) u86 86),Z969,Z969⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z6030,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z2886,Z6905,Z2886,Z2886⟩⟩,⟨⟨(R u88 Z393 88),Z3874,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u26 Z1292 26),(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2330,(R Z6196 u34 34),Z2330,Z2330⟩,⟨Z3082,(R Z7108 u34 34),Z3082,Z3082⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4593 u102 102) u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1496,(R Z5587 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6488,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3222,Z7235,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z88,Z3458,Z7609,Z88⟩,⟨(R u79 Z746 79),(R (R Z4944 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5819 u106 106) u112 112),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u113 Z2738 113),Z6760,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z260,Z3718,Z7784,Z260⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5158 u102 102) u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2128,Z6080,Z2128,Z2128⟩,⟨Z2912,Z6981,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4125 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1308 26),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2353,Z6228,Z2353,Z2353⟩,⟨Z3112,(R Z7128 u34 34),Z3112,Z3112⟩⟩,⟨⟨Z618,(R Z4712 u112 112),Z618,Z618⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5646,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2548 49),(R Z6539 u34 34),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3247 63),(R Z7256 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z139,Z3506,(R Z7648 u34 34),Z139⟩,⟨(R u15 Z764 15),(R (R Z5003 u96 96) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,(R Z5859 u112 112),Z1912,Z1912⟩,⟨Z2781,Z6837,Z2781,Z2781⟩⟩,⟨⟨Z300,Z3764,Z7850,Z300⟩,⟨Z1141,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1141,Z1141⟩,⟨Z2204,(R Z6131 u34 34),Z2204,Z2204⟩,⟨(R u113 Z2958 113),Z7026,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z481,(R (R (R Z4271 u22 22) u86 86) u96 96),Z481,Z481⟩,⟨Z1392,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1392,Z1392⟩,⟨Z2370,Z6290,Z2370,Z2370⟩,⟨(R u127 Z3162 127),Z7160,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R (R Z4784 u22 22) u86 86),Z671,Z671⟩,⟨(R Z1631 u24 24),(R (R Z5723 u96 96) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),Z6580,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3264,Z7290,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,Z7423,(R u65 Z23 65)⟩,⟨Z710,(R Z4854 u96 96),Z710,Z710⟩,⟨Z1789,(R (R Z5754 u102 102) u106 106),Z1789,Z1789⟩,⟨(R Z2670 u20 20),Z6707,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u84 Z181 84),Z3642,(R Z7696 u34 34),(R u84 Z181 84)⟩,⟨(R u84 Z906 84),(R Z5051 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z2010 104),(R Z5991 u34 34),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2849 127),Z6890,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3832,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u26 Z1238 26),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R (R u108 Z2293 108) u112 112),Z6166,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R u127 Z3049 127),Z7079,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4312 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1470,(R (R Z5460 u96 96) u112 112),Z1470,Z1470⟩,⟨(R Z2478 u40 40),Z6445,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3210,(R Z7217 u34 34),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,(R Z7588 u34 34),(R u1 Z41 1)⟩,⟨(R u15 Z728 15),Z4911,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 Z1846 108),(R (R Z5797 u102 102) u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2705 49),Z6736,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R Z7746 u34 34),(R u65 Z225 65)⟩,⟨(R u84 Z1000 84),(R (R Z5087 u22 22) u86 86),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2087,Z6035,Z2087,Z2087⟩,⟨(R u88 Z2892 88),Z6913,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3882,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u26 Z1296 26),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2340,Z6202,Z2340,Z2340⟩,⟨(R Z3096 u44 44),Z7114,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4608 u102 102) u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u26 Z1501 26),(R (R Z5601 u96 96) u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2533 113),(R Z6496 u34 34),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3226,Z7239,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,Z7629,(R u1 Z92 1)⟩,⟨(R u79 Z750 79),(R (R Z4950 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,(R Z5833 u112 112),Z1873,Z1873⟩,⟨(R u113 Z2745 113),(R Z6783 u34 34),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3735,Z7804,(R Z270 u22 22)⟩,⟨Z1023,(R Z5168 u112 112),Z1023,Z1023⟩,⟨(R Z2134 u106 106),Z6099,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2927 49),Z6991,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4180,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1366,Z1366⟩,⟨Z2358,Z6244,Z2358,Z2358⟩,⟨(R u108 Z3116 108),(R Z7134 u34 34),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4728,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1553,(R (R Z5659 u96 96) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2570 113),(R Z6555 u34 34),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3251 127),Z7264,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z150,Z3536,Z7659,Z150⟩,⟨(R u15 Z768 15),(R Z5007 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),(R Z5869 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6844 u34 34),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3774,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 Z1156 88),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2218 108),Z6135,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u26 Z2981 26),Z7035,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u26 Z1397 26),(R (R (R Z5408 u22 22) u86 86) u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6311 u34 34),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3166 127),Z7170,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R (R (R Z4790 u22 22) u86 86) u102 102),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5731 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6599,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3268 63),(R Z7322 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,Z7460,(R u65 Z27 65)⟩,⟨Z714,(R Z4859 u102 102),Z714,Z714⟩,⟨Z1798,(R Z5760 u102 102),Z1798,Z1798⟩,⟨Z2678,Z6713,Z2678,Z2678⟩⟩,⟨⟨(R u84 Z186 84),Z3649,Z7720,(R u84 Z186 84)⟩,⟨(R Z940 u20 20),(R (R Z5075 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2063 104),Z5998,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2859,Z6895,Z2859,Z2859⟩⟩,⟨⟨Z380,Z3858,Z380,Z380⟩,⟨(R Z1282 u90 90),(R (R Z5358 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2312,Z6174,Z2312,Z2312⟩,⟨(R u127 Z3057 127),Z7096,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4460,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R (R Z5477 u102 102) u112 112),Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z6452,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,Z7223,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,(R Z7594 u34 34),(R u65 Z65 65)⟩,⟨(R u15 Z735 15),(R Z4917 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 Z1852 108),(R Z5802 u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2713 49),Z6747,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3699,(R Z7758 u34 34),(R u65 Z233 65)⟩,⟨(R u84 Z1004 84),(R (R Z5144 u96 96) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2099,Z6052,Z2099,Z2099⟩,⟨(R u88 Z2898 88),Z6921,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3911 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1300 26),(R (R Z5377 u22 22) u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2344,Z6211,Z2344,Z2344⟩,⟨Z3101,(R Z7118 u34 34),Z3101,Z3101⟩⟩,⟨⟨Z603,(R Z4664 u106 106),Z603,Z603⟩,⟨(R u26 Z1507 26),(R Z5605 u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2537 113),Z6520,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),Z7246,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,Z7635,(R u65 Z116 65)⟩,⟨(R u79 Z754 79),(R Z4980 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,(R Z5845 u106 106),Z1885,Z1885⟩,⟨Z2761,Z6810,Z2761,Z2761⟩⟩,⟨⟨Z275,Z3749,Z7814,Z275⟩,⟨Z1063,(R Z5177 u106 106),Z1063,Z1063⟩,⟨Z2146,Z6104,Z2146,Z2146⟩,⟨(R u113 Z2940 113),(R Z6997 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,(R (R Z4262 u22 22) u86 86),Z459,Z459⟩,⟨Z1377,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1377,Z1377⟩,⟨Z2362,Z6252,Z2362,Z2362⟩,⟨(R u63 Z3125 63),Z7141,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4740 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5708 u96 96) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),(R Z6559 u34 34),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3255 127),Z7270,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3575,Z7682,(R Z162 u20 20)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5011 u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1934,(R Z5914 u34 34),Z1934,Z1934⟩,⟨Z2806,Z6860,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3800,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 Z1162 88),(R (R Z5326 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2225 108),Z6139,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3002,Z7042,Z3002,Z3002⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4292 u22 22) u86 86),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1404,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1404,Z1404⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6338,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3192,Z7177,Z3192,Z3192⟩⟩,⟨⟨Z694,(R (R (R Z4795 u22 22) u86 86) u112 112),Z694,Z694⟩,⟨Z1754,(R (R Z5735 u96 96) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2633 113),Z6624,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3272 63),(R Z7343 u34 34),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35334 ok35334)
