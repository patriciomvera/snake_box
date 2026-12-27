import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s17326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102258876825628) (lf 57349) (lf 57349)) (node (lf 1564735) (lf 1008919574282502222) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 990873288056274964) (lf 16443580645) (lf 16443580645)) (lf 3342697)) (node (node (lf 5838921751) (lf 102262098051112) (lf 5838921751) (lf 5838921751)) (node (lf 6107553867) (lf 945860935041040404) (lf 6107553867) (lf 6107553867)) (node (lf 16846315699) (lf 107756703416356) (lf 16846315699) (lf 16846315699)) (lf 138549404860444)) (node (node (lf 100066766635142) (lf 98964100087860) (lf 100066766635142) (lf 100066766635142)) (node (lf 103367511432038939215151126) (lf 7248535612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007711) (lf 7969876246530466807864) (lf 1007711) (lf 1007711)) (lf 123156241842260)) (node (node (lf 134152566751380) (lf 1135017065582231616) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510321749) (lf 4026826760) (lf 6510321749) (lf 6510321749)) (lf 3260715) (lf 113254932676632))) (node (node (node (lf 4764803079) (lf 927851479636181020) (lf 4764803079) (lf 4764803079)) (node (lf 1630403) (lf 8265123247394833252438) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 8117396136133673811988) (lf 15503777959) (lf 15503777959)) (lf 3449251)) (node (node (lf 6107389979) (lf 113255335444520) (lf 6107389979) (lf 6107389979)) (node (lf 1695823) (lf 115461539381284) (lf 1695823) (lf 1695823)) (node (lf 138554908639412) (lf 1044953867785797668) (lf 138554908639412) (lf 138554908639412)) (lf 10939269166)) (node (node (lf 32438747488267) (lf 9298122882434240004148) (lf 32438747488267) (lf 32438747488267)) (node (lf 48934106603545) (lf 945864779774967878) (lf 48934106603545) (lf 48934106603545)) (node (lf 1958079) (lf 990893080339775544) (lf 1958079) (lf 1958079)) (lf 1135026963804553306)) (node (node (lf 9076653869361651826838) (lf 1008926169741606976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 4026875912) (lf 778331) (lf 778331)) (lf 3473729) (lf 963883575726948376))) (node (node (node (lf 1204243) (lf 7516880924) (lf 1204243) (lf 1204243)) (node (lf 118210990497927) (lf 12818571272) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 9002893894868871446548) (lf 1925227) (lf 1925227)) (lf 123156241842243)) (node (node (lf 221207) (lf 119854821228584) (lf 221207) (lf 221207)) (node (lf 7584096329) (lf 1044940128051331110) (lf 7584096329) (lf 7584096329)) (node (lf 113643749955257345633878072) (lf 7969822193439333613606) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1008913531129298998)) (node (node (lf 102816619602099) (lf 8265069186607118663734) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709622509769) (lf 972892974609006674) (lf 123709622509769) (lf 123709622509769)) (node (lf 3219847) (lf 7969885260326791331908) (lf 3219847) (lf 3219847)) (lf 117653515763736)) (node (node (lf 66524279119913) (lf 981894675970031688) (lf 66524279119913) (lf 66524279119913)) (node (lf 942181) (lf 111055640952840) (lf 942181) (lf 942181)) (lf 3211601) (lf 1135024762163740696))) (node (node (node (lf 15944596496389) (lf 819754091852234792) (lf 15944596496389) (lf 15944596496389)) (node (lf 4899512329) (lf 108858027065352) (lf 4899512329) (lf 4899512329)) (node (lf 131407344877774) (lf 882796790993436708) (lf 131407344877774) (lf 131407344877774)) (lf 100066497314844)) (node (node (lf 303139) (lf 123151745450030) (lf 303139) (lf 303139)) (node (lf 64327403610195) (lf 105015306715186) (lf 64327403610195) (lf 64327403610195)) (node (lf 114852675792889672658288700) (lf 945847188461338662) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963880284506996808)) (node (node (lf 33538930286629) (lf 9298059835337991585850) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410684874907) (lf 127556167499880) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 9003056054142271029322) (lf 3490077) (lf 3490077)) (lf 7516569624)) (node (node (lf 137451705688242) (lf 1135017065582559304) (lf 137451705688242) (lf 137451705688242)) (node (lf 1925283) (lf 1044946171204288520) (lf 1925283) (lf 1925283)) (lf 3440987) (lf 8053391388)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008908577555300380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 516143) (lf 981902372551442516) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 8117315071340380995604) (lf 1892455) (lf 1892455)) (lf 3441009)) (node (node (lf 14429642887) (lf 113254932676648) (lf 14429642887) (lf 14429642887)) (node (lf 128656686538946) (lf 1044916484390510612) (lf 128656686538946) (lf 128656686538946)) (node (lf 68727597867093) (lf 7248248868) (lf 68727597867093) (lf 68727597867093)) (lf 107214866432040)) (node (node (lf 1035927981061849222) (lf 8043681235024925491252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311441748119) (lf 945863686705791044) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138689183988937637950) (lf 7969885253729721565240) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 10939727956)) (node (node (lf 30239992635415) (lf 113257751363648) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 120952453365768) (lf 68725987057693) (lf 68725987057693)) (lf 3227955) (lf 123151745286168))) (node (node (node (lf 108862792450183) (lf 109958679560220) (lf 108862792450183) (lf 108862792450183)) (node (lf 5704851525) (lf 1008923971792142422) (lf 5704851525) (lf 5704851525)) (node (lf 62129453998121) (lf 882786895388966932) (lf 62129453998121) (lf 62129453998121)) (lf 3187075)) (node (node (lf 14698373275) (lf 113257214492712) (lf 14698373275) (lf 14698373275)) (node (lf 122059683872966) (lf 120952655151140) (lf 122059683872966) (lf 122059683872966)) (node (lf 7986798647) (lf 134148204101668) (lf 7986798647) (lf 7986798647)) (lf 10939662382)) (node (node (lf 10994736881380117200906) (lf 98964100481076) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526426882073) (lf 108858899685446) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658067569) (lf 1044946171204288572) (lf 8658067569) (lf 8658067569)) (lf 123158389522528)) (node (node (lf 31339772813337) (lf 1135030259721961536) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 882803388063301640) (lf 1827035) (lf 1827035)) (lf 3178821) (lf 113257751363608))) (node (node (node (lf 5570453523) (lf 1008923970718318620) (lf 5570453523) (lf 5570453523)) (node (lf 8486430125394151096454) (lf 12818571324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 8560199058696801173524) (lf 16040943819) (lf 16040943819)) (lf 109964249595928)) (node (node (lf 86441664369572614215221262) (lf 8053981224) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102158438020456222141603906) (lf 1098983323579875366) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255135803) (lf 9002839861568947552294) (lf 8255135803) (lf 8255135803)) (lf 1008908582051905594)) (node (node (lf 6863008549520194945170) (lf 1135007169977974838) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15034163400) (lf 115455969452114) (lf 15034163400) (lf 15034163400)) (node (lf 3350935) (lf 8560235113882099269700) (lf 3350935) (lf 3350935)) (lf 138546786828312)) (node (node (lf 66524816023577) (lf 1135017065582329928) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 127550328635400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195219) (lf 138546787516440))) (node (node (node (lf 46732801187861) (lf 963869282075574312) (lf 46732801187861) (lf 46732801187861)) (node (lf 5973286921) (lf 118753631862792) (lf 5973286921) (lf 5973286921)) (node (lf 7852679251) (lf 1044926379994693668) (lf 7852679251) (lf 7852679251)) (lf 109962102112284)) (node (node (lf 1368227) (lf 8053981230) (lf 1368227) (lf 1368227)) (node (lf 64327135158341) (lf 882806688410271800) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245789) (lf 1044926380263669798) (lf 139105067245789) (lf 139105067245789)) (lf 109964249923656)) (node (node (lf 64325255864357) (lf 1135009369000935482) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029609626) (lf 134148204101727) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490079) (lf 1098999263142969436) (lf 3490079) (lf 3490079)) (lf 1008905279020367896)) (node (node (lf 35738222026781) (lf 1008919572671791182) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 115455969345544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490145) (lf 837768490630152220)))) (node (node (node (node (lf 106663500726406) (lf 109955995140124) (lf 106663500726406) (lf 106663500726406)) (node (lf 11806492703664705601592) (lf 1135024762163740756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040927463) (lf 801722104780570644) (lf 16040927463) (lf 16040927463)) (lf 3178869)) (node (node (lf 84628054252200188107210772) (lf 8053588008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 893003) (lf 12818137124) (lf 893003) (lf 893003)) (node (lf 112434528969722038816768052) (lf 107759387836452) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 10939433000)) (node (node (lf 31338833174537) (lf 981883680853753908) (lf 31338833174537) (lf 31338833174537)) (node (lf 9076798002144061571270) (lf 990899676537126980) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105567) (lf 7969939296925250109496) (lf 2105567) (lf 2105567)) (lf 1008923975214694486)) (node (node (lf 101717107957927) (lf 7516880960) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 828753594659684360) (lf 8389369885) (lf 8389369885)) (lf 3424567) (lf 927851479636181016))) (node (node (node (lf 9740205152082650513412) (lf 963883575726948380) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15302435010) (lf 1135024762163953750) (lf 15302435010) (lf 15302435010)) (node (lf 108807751488355205487591464) (lf 990873288056471572) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3416479)) (node (node (lf 10478164982626875818004) (lf 119852807913512) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 794703) (lf 7248535588) (lf 794703) (lf 794703)) (node (lf 16577781943) (lf 990883183660974118) (lf 16577781943) (lf 16577781943)) (lf 837768497676632116)) (node (node (lf 1466419) (lf 100061195796534) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 990902975072010314) (lf 66526426865737) (lf 66526426865737)) (node (lf 8658034753) (lf 115455969345596) (lf 8658034753) (lf 8658034753)) (lf 138549404860536)) (node (node (lf 66524816023607) (lf 927851480038883400) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095537184) (lf 101159096745992) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3342661) (lf 123151745450008))) (node (node (node (lf 14161191059) (lf 1008926169741606940) (lf 14161191059) (lf 14161191059)) (node (lf 4899528773) (lf 12818677855) (lf 4899528773) (lf 4899528773)) (node (lf 13429788193594314408036) (lf 945837292856688660) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 123156241842200)) (node (node (lf 122058542629014) (lf 1135006070465789998) (lf 122058542629014) (lf 122058542629014)) (node (lf 133605361377491) (lf 115461539381290) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 1044926379994873894) (lf 16846250203) (lf 16846250203)) (lf 1135009369000796218)) (node (node (lf 8929061901273685835922) (lf 1008908577555349562) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 118760074477656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277077) (lf 1044942872938086468) (lf 3277077) (lf 3277077)) (lf 109955994943512)) (node (node (lf 1515702) (lf 8265123239698251857992) (lf 1515702) (lf 1515702)) (node (lf 1876163) (lf 909834881834975240) (lf 1876163) (lf 1876163)) (lf 3408215) (lf 4295295004))) (node (node (node (lf 1220754) (lf 98964099989544) (lf 1220754) (lf 1220754)) (node (lf 128107668906183) (lf 7248535560) (lf 128107668906183) (lf 128107668906183)) (node (lf 7718199347) (lf 97860561813540) (lf 7718199347) (lf 7718199347)) (lf 117658683621404)) (node (node (lf 10773348921001831055364) (lf 819754096281436212) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327672078421) (lf 107764957872188) (lf 64327672078421) (lf 64327672078421)) (node (lf 140754468946140) (lf 1098976173398392882) (lf 140754468946140) (lf 140754468946140)) (lf 981897981551394894)) (node (node (lf 64325524299797) (lf 1135009369001164858) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057755) (lf 909808493555515400) (lf 68725987057755) (lf 68725987057755)) (lf 3260709) (lf 100059853537304)) (node (node (lf 68723570860061) (lf 8043744299713359953998) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 1044956066809085960) (lf 7047258181) (lf 7047258181)) (lf 3195235) (lf 963869282075574300)))) (node (node (node (node (lf 4630683653) (lf 123151745286172) (lf 4630683653) (lf 4630683653)) (node (lf 565315) (lf 123153356161108) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 7305739396888977145876) (lf 16040911047) (lf 16040911047)) (lf 3252619)) (node (node (lf 1269787) (lf 1008916274136809512) (lf 1269787) (lf 1269787)) (node (lf 892997) (lf 107764957872164) (lf 892997) (lf 892997)) (node (lf 139104664461493) (lf 1098989367538040868) (lf 139104664461493) (lf 139104664461493)) (lf 10939662376)) (node (node (lf 57728185999397) (lf 1135006070466052148) (lf 57728185999397) (lf 57728185999397)) (node (lf 9076798001593970114710) (lf 107759388057668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056415) (lf 8560262128882793775160) (lf 2056415) (lf 2056415)) (lf 1008926174237950042)) (node (node (lf 135802102669463) (lf 1008923970718318656) (lf 135802102669463) (lf 135802102669463)) (node (lf 16913244378) (lf 990883183660941320) (lf 16913244378) (lf 16913244378)) (lf 3350935) (lf 109958679560216))) (node (node (node (lf 9814001136677396004875) (lf 1135020364117164060) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 98531217785703672605851654) (lf 9298167939321234718810) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 7748515297854340235284) (lf 128108541542600) (lf 128108541542600)) (lf 3359103)) (node (node (lf 10478164998020239958036) (lf 138546787287080) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 7584096335) (lf 909832139229970470) (lf 7584096335) (lf 7584096335)) (node (lf 113643749955258445950943288) (lf 7453286337776762372134) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 927848737836482614)) (node (node (lf 92484965266054652776169490) (lf 900819986669961270) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53332287234073) (lf 111063493083210) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249050849) (lf 1098999263142838332) (lf 17249050849) (lf 17249050849)) (lf 4295196696)) (node (node (lf 35737953542185) (lf 927851481917931592) (lf 35737953542185) (lf 35737953542185)) (node (lf 140752589668572) (lf 1044936275599491080) (lf 140752589668572) (lf 140752589668572)) (lf 3260743) (lf 981902372551442456))) (node (node (node (lf 14161240211) (lf 8053981212) (lf 14161240211) (lf 14161240211)) (node (lf 4899528713) (lf 105015708942344) (lf 4899528713) (lf 4899528713)) (node (lf 7449927727) (lf 9003056024455457079316) (lf 7449927727) (lf 7449927727)) (lf 10939072540)) (node (node (lf 4362346521) (lf 109956800512046) (lf 4362346521) (lf 4362346521)) (node (lf 1089988771729391762) (lf 134153237332010) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926889492541) (lf 882796793678037030) (lf 70926889492541) (lf 70926889492541)) (lf 13087146048)) (node (node (lf 64325524299827) (lf 7600959380553625829434) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 1044956066809110620) (lf 138003542139083) (lf 138003542139083)) (node (lf 3277083) (lf 990900776921169990) (lf 3277083) (lf 3277083)) (lf 123151745089560)) (node (node (lf 32439015923739) (lf 1008916275210747976) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 107759387836424) (lf 1892547) (lf 1892547)) (lf 3277145) (lf 117653515862044))) (node (node (node (lf 1677910035) (lf 100063611633704) (lf 1677910035) (lf 1677910035)) (node (lf 127556839325892) (lf 882810540257738772) (lf 127556839325892) (lf 127556839325892)) (node (lf 16443662515) (lf 972878680487821348) (lf 16443662515) (lf 16443662515)) (lf 123158389325852)) (node (node (lf 30239724216359) (lf 9297996781644673400884) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327672045637) (lf 118760074313788) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056887) (lf 1044936275599523896) (lf 1056887) (lf 1056887)) (lf 113262784872526)) (node (node (lf 134702322573461) (lf 981894675969933376) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398294557) (lf 81371108376584) (lf 51133398294557) (lf 51133398294557)) (lf 3326247) (lf 100063611633688)) (node (node (lf 68723570810909) (lf 9298122896727891165262) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 828743699055018004) (lf 7315693605) (lf 7315693605)) (lf 3178857) (lf 98964099989532))))) (node (node (node (node (node (lf 90117) (lf 900822184887795740) (lf 90117) (lf 90117)) (node (lf 532543) (lf 113257751642190) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 81371108507668) (lf 15638241477) (lf 15638241477)) (lf 3195245)) (node (node (lf 12282159251) (lf 102262634922024) (lf 12282159251) (lf 12282159251)) (node (lf 7181262859) (lf 972882532805312532) (lf 7181262859) (lf 7181262859)) (node (lf 16309182643) (lf 118753161871396) (lf 16309182643) (lf 16309182643)) (lf 138551552344092)) (node (node (lf 126456052375714) (lf 1135006070465888308) (lf 126456052375714) (lf 126456052375714)) (node (lf 103367511432038939215052822) (lf 891820491177246788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974959) (lf 8117450199120411656248) (lf 974959) (lf 974959)) (lf 123158389325908)) (node (node (lf 134152768102548) (lf 113255335444544) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725987057749) (lf 107756703219720) (lf 68725987057749) (lf 68725987057749)) (lf 3359023) (lf 5637668888))) (node (node (node (lf 11208417415) (lf 109956800512028) (lf 11208417415) (lf 11208417415)) (node (lf 1663171) (lf 981902374027870294) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 8560117993903508357140) (lf 1908841) (lf 1908841)) (lf 3473785)) (node (node (lf 85232590957988797898440714) (lf 963883575726948392) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 5302214727) (lf 115455096930340) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 1044956066809085988) (lf 2023543) (lf 2023543)) (lf 10939433006)) (node (node (lf 58827831894059) (lf 981883682867068980) (lf 58827831894059) (lf 58827831894059)) (node (lf 66526963769431) (lf 972886377539240006) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445859000902036996286) (lf 909834881834975292) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 123156241973344)) (node (node (lf 9076653868811560468630) (lf 119854284357696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 107756703268872) (lf 778327) (lf 778327)) (lf 3506497) (lf 981897974504865816))) (node (node (node (lf 3422724115) (lf 8053751836) (lf 3422724115) (lf 3422724115)) (node (lf 127008023109831) (lf 105013293342740) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 7453376399873705295892) (lf 7315742795) (lf 7315742795)) (lf 10938974232)) (node (node (lf 778267) (lf 123152819290152) (lf 778267) (lf 778267)) (node (lf 1513271053890732104) (lf 1044926379995160614) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 2056315) (lf 8117396146029278461990) (lf 2056315) (lf 2056315)) (lf 100066497790006)) (node (node (lf 100617462112403) (lf 100063075008566) (lf 100617462112403) (lf 100617462112403)) (node (lf 123159866687688) (lf 990907373118521426) (lf 123159866687688) (lf 123159866687688)) (node (lf 3252619) (lf 8560181070686570725444) (lf 3252619) (lf 3252619)) (lf 123151744991256)) (node (node (lf 66524279119897) (lf 1008916274136907848) (lf 66524279119897) (lf 66524279119897)) (node (lf 876647) (lf 115454224334856) (lf 876647) (lf 876647)) (lf 3244369) (lf 123152819290136))) (node (node (node (lf 29139004497941) (lf 837768490630152232) (lf 29139004497941) (lf 29139004497941)) (node (lf 48933166948361) (lf 111063492804616) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194665) (lf 909818389160312868) (lf 7584194665) (lf 7584194665)) (lf 107214597963804)) (node (node (lf 319523) (lf 7516880942) (lf 319523) (lf 319523)) (node (lf 48933972369429) (lf 97863783407666) (lf 48933972369429) (lf 48933972369429)) (node (lf 114852675792889672121417788) (lf 8560262118987189125158) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 981894680869027912)) (node (node (lf 33538930286613) (lf 9298086856935755857978) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407855771) (lf 127550597431391) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522845) (lf 9002984000946279481426) (lf 3522845) (lf 3522845)) (lf 819754091852234776)) (node (node (lf 1126004372998078618) (lf 1135017065582624840) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990851) (lf 111057922768904) (lf 1990851) (lf 1990851)) (lf 3490139) (lf 138546786926620)))) (node (node (node (node (lf 1204359) (lf 102262098051100) (lf 1204359) (lf 1204359)) (node (lf 1564859) (lf 1008923970718318676) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 747678909252026388) (lf 7047274567) (lf 7047274567)) (lf 3457393)) (node (node (lf 14429905047) (lf 5637668904) (lf 14429905047) (lf 14429905047)) (node (lf 128657491845314) (lf 105013293449236) (lf 128657491845314) (lf 128657491845314)) (node (lf 66528305913909) (lf 134148203708452) (lf 66528305913909) (lf 66528305913909)) (lf 10939269160)) (node (node (lf 31338833174565) (lf 900818889574252596) (lf 31338833174565) (lf 31338833174565)) (node (lf 135804250415303) (lf 945863680263340100) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105595) (lf 8560181064089500958776) (lf 2105595) (lf 2105595)) (lf 13087211604)) (node (node (lf 65424633258023) (lf 1135020364117164096) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369941) (lf 127550328438792) (lf 8389369941) (lf 8389369941)) (lf 3277107) (lf 7516717080))) (node (node (node (lf 22541666164743) (lf 109959216431132) (lf 22541666164743) (lf 22541666164743)) (node (lf 97926681115941660810297348) (lf 1008923972329013334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 891794094777925652) (lf 66527500509225) (lf 66527500509225)) (lf 3219847)) (node (node (lf 119859250946194) (lf 113257751363624) (lf 119859250946194) (lf 119859250946194)) (node (lf 130856783569098) (lf 127556167467044) (lf 130856783569098) (lf 130856783569098)) (node (lf 7986667575) (lf 91263491981350) (lf 7986667575) (lf 7986667575)) (lf 13087146030)) (node (node (lf 25841409253391) (lf 1135006070466281524) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287332425) (lf 945866978798223434) (lf 53332287332425) (lf 53332287332425)) (node (lf 8658067521) (lf 111057922768956) (lf 8658067521) (lf 8658067521)) (lf 1135030262339436640)) (node (node (lf 66524279136309) (lf 8053981248) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 1044932977064558600) (lf 1827031) (lf 1827031)) (lf 3195205) (lf 1135020364117164056))) (node (node (node (lf 10134659219) (lf 117655261069340) (lf 10134659219) (lf 10134659219)) (node (lf 8486466154191170060422) (lf 107764958093380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 909808495837659156) (lf 16846250187) (lf 16846250187)) (lf 13086916632)) (node (node (lf 1269911) (lf 138546787516456) (lf 1269911) (lf 1269911)) (node (lf 102158438002440724053245970) (lf 107764957872170) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599003) (lf 882796790993616934) (lf 16980599003) (lf 16980599003)) (lf 102265521045562)) (node (node (lf 8929061901273753084066) (lf 900822184887844922) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1794139) (lf 990910671653404760) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 9002956971651933814852) (lf 3211529) (lf 3211529)) (lf 98959536488472)) (node (node (lf 66524279021593) (lf 8043744296414825070664) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 7248248840) (lf 1892581) (lf 1892581)) (lf 3277139) (lf 138546787581976))) (node (node (node (lf 83417800140907063963435012) (lf 981883680853491752) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7047028745) (lf 120959097602056) (lf 7047028745) (lf 7047028745)) (node (lf 7852679219) (lf 91266713174052) (lf 7852679219) (lf 7852679219)) (lf 113262784528412)) (node (node (lf 1466531) (lf 138546787581998) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 1044940129259290680) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224719069) (lf 127550328635434) (lf 141304224719069) (lf 141304224719069)) (lf 109964249989192)) (node (node (lf 64325255864341) (lf 8265105217603160948794) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956382669815962) (lf 828743699054886920) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178789) (lf 1099005860212736104) (lf 3178789) (lf 3178789)) (lf 98963563118616)) (node (node (lf 68723839311931) (lf 113257214541902) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1098993765584617480) (lf 1876069) (lf 1876069)) (lf 3514795) (lf 98960341893148)))) (node (node (node (node (lf 2483101701) (lf 113254932676636) (lf 2483101701) (lf 2483101701)) (node (lf 96718788228421268288241696) (lf 1008926169741606996) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577798375) (lf 9002812830075578630164) (lf 16577798375) (lf 16577798375)) (lf 3195253)) (node (node (lf 84628054252196339615170568) (lf 138546787123240) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7315480645) (lf 6375686180) (lf 7315480645) (lf 7315480645)) (node (lf 112434676543674628493180980) (lf 1098986069003108388) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 119857706909736)) (node (node (lf 57728185999399) (lf 1008905279020630068) (lf 57728185999399) (lf 57728185999399)) (node (lf 8191327264458147414166) (lf 1044942878508122180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105535) (lf 8560235107285029503032) (lf 2105535) (lf 2105535)) (lf 1008923977362178134)) (node (node (lf 101717107957911) (lf 8053751872) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 91263491948552) (lf 139103322218715) (lf 139103322218715)) (lf 3359035) (lf 109956800512024))) (node (node (node (lf 5033287691) (lf 1008919572671741980) (lf 5033287691) (lf 5033287691)) (node (lf 1630279) (lf 1135024762164019286) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 1044916484390223892) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3441021)) (node (node (lf 85837127663781805736280084) (lf 123151745450024) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 925775) (lf 134148203995172) (lf 925775) (lf 925775)) (node (lf 16577650871) (lf 91266713206822) (lf 16577650871) (lf 16577650871)) (lf 98966985769012)) (node (node (lf 32439284441139) (lf 981884780365217846) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972287513) (lf 1004423676739420234) (lf 48933972287513) (lf 48933972287513)) (node (lf 8657969249) (lf 1044953867785797692) (lf 8657969249) (lf 8657969249)) (lf 2684583960)) (node (node (lf 31339772715033) (lf 7896134315027861192776) (lf 31339772715033) (lf 31339772715033)) (node (lf 141302345474265) (lf 882806686598234120) (lf 141302345474265) (lf 141302345474265)) (lf 3162439) (lf 7516880920))) (node (node (node (lf 12013723795) (lf 1135026961187029020) (lf 12013723795) (lf 12013723795)) (node (lf 57729259987013) (lf 81370235961352) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 9002956945263654748180) (lf 1957999) (lf 1957999)) (lf 123158389325848)) (node (node (lf 2214830105) (lf 100061195714606) (lf 2214830105) (lf 2214830105)) (node (lf 120410953375891) (lf 118760074313770) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846119099) (lf 91266713354278) (lf 16846119099) (lf 16846119099)) (lf 113262784528448)) (node (node (lf 1482805) (lf 102262098100282) (lf 1482805) (lf 1482805)) (node (lf 104576584825607806998102042) (lf 118754504335448) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293461) (lf 1098986069003436100) (lf 3293461) (lf 3293461)) (lf 113254932480024)) (node (node (lf 1515700) (lf 981894677446475848) (lf 1515700) (lf 1515700)) (node (lf 1876131) (lf 972885277557686280) (lf 1876131) (lf 1876131)) (lf 3424599) (lf 109955994943516))) (node (node (node (lf 12080816274) (lf 1135006070465789992) (lf 12080816274) (lf 12080816274)) (node (lf 128107668906181) (lf 134148203995144) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577896691) (lf 1098976173398310948) (lf 16577896691) (lf 16577896691)) (lf 117660831105052)) (node (node (lf 88255274414891845003001860) (lf 837768491032854580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 64327403610181) (lf 107758515421244) (lf 64327403610181) (lf 64327403610181)) (node (lf 139105000128732) (lf 8560172053591711318066) (lf 139105000128732) (lf 139105000128732)) (lf 1008919577168183374)) (node (node (lf 64324987297813) (lf 1135009369001230394) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555816989) (lf 945837291111350280) (lf 53332555816989) (lf 53332555816989)) (lf 3309861) (lf 927841584031383576)) (node (node (lf 35738221977629) (lf 8265105228598277226574) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258149) (lf 1098999263142838280) (lf 7047258149) (lf 7047258149)) (lf 3260771) (lf 981883680853491740)))) (node (node (node (node (lf 4630814725) (lf 7516717084) (lf 4630814725) (lf 4630814725)) (node (lf 581699) (lf 8053981268) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 7453313349478921994260) (lf 16040911015) (lf 16040911015)) (lf 3375481)) (node (node (lf 1946378251) (lf 109958679560232) (lf 1946378251) (lf 1946378251)) (node (lf 893021) (lf 107758515421220) (lf 893021) (lf 893021)) (node (lf 138554908754148) (lf 990907372917112868) (lf 138554908754148) (lf 138554908754148)) (lf 138549404860456)) (node (node (lf 57727112224777) (lf 8043744285419708792884) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777753) (lf 1098986074036666436) (lf 1777753) (lf 1777753)) (node (lf 2056383) (lf 972878681830260792) (lf 2056383) (lf 2056383)) (lf 1008926176385433690)) (node (node (lf 7010591510958326464662) (lf 117655261069376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16913268957) (lf 1044926379994693640) (lf 16913268957) (lf 16913268957)) (lf 3375425) (lf 109959216431128))) (node (node (node (lf 3154239499) (lf 117653516222492) (lf 3154239499) (lf 3154239499)) (node (lf 118211393167559) (lf 119854821408858) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108541542600) (lf 7969876226739257507860) (lf 128108541542600) (lf 128108541542600)) (lf 3383707)) (node (node (lf 270363) (lf 981902372551442472) (lf 270363) (lf 270363)) (node (lf 794697) (lf 945860936248999974) (lf 794697) (lf 794697)) (node (lf 113643749955258445950812216) (lf 8117369124431514189862) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107214598209590)) (node (node (lf 92487031319406406334308386) (lf 8043681236124437119030) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526963769369) (lf 111057922941002) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249042656) (lf 127550597431356) (lf 17249042656) (lf 17249042656)) (lf 109955994845208)) (node (node (lf 35737953542169) (lf 927851482454802504) (lf 35737953542169) (lf 35737953542169)) (node (lf 140752589668568) (lf 101162317971464) (lf 140752589668568) (lf 140752589668568)) (lf 3293511) (lf 1008923970718318616))) (node (node (node (lf 14161436819) (lf 138546787516444) (lf 14161436819) (lf 14161436819)) (node (lf 57729259986953) (lf 107764957872136) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 1098959680724369428) (lf 7449731119) (lf 7449731119)) (lf 13086556188)) (node (node (lf 6509830169) (lf 1008916274136809518) (lf 6509830169) (lf 6509830169)) (node (lf 1089990970752647314) (lf 882810542271004722) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329366077) (lf 7748542329347709157414) (lf 68727329366077) (lf 68727329366077)) (lf 138549404860480)) (node (node (lf 29140480991253) (lf 8265042167208377647162) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 120959097733212) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375389) (lf 8560235117180634153034) (lf 3375389) (lf 3375389)) (lf 7516520472)) (node (node (lf 94905178124558541550665754) (lf 1008916275747618888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 972886377069330440) (lf 1892515) (lf 1892515)) (lf 3342681) (lf 119852807553052))) (node (node (node (lf 1677910023) (lf 102258876825640) (lf 1677910023) (lf 1677910023)) (node (lf 127557845983430) (lf 882786897200971796) (lf 127557845983430) (lf 127557845983430)) (node (lf 16577880275) (lf 1044936275599491108) (lf 16577880275) (lf 16577880275)) (lf 10939662364)) (node (node (lf 30239724199943) (lf 900818886352961588) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132995510293) (lf 120952655151164) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056863) (lf 101162318004280) (lf 1056863) (lf 1056863)) (lf 117658683621460)) (node (node (lf 134702591025301) (lf 1008916274136809536) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369947) (lf 1098959680723648520) (lf 8389369947) (lf 8389369947)) (lf 3424553) (lf 102258876825624)) (node (node (lf 11658630518499585720348) (lf 8265123242996786741326) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7852564549) (lf 81367887282196) (lf 7852564549) (lf 7852564549)) (lf 3211625) (lf 1135006070465789980))))) (node (node (node (node (node (lf 155653) (lf 102260219002908) (lf 155653) (lf 155653)) (node (lf 516155) (lf 1135020364117442638) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 1098959680723779604) (lf 16443547845) (lf 16443547845)) (lf 3244397)) (node (node (lf 14429642899) (lf 1135009369000722472) (lf 14429642899) (lf 14429642899)) (node (lf 129207314800843) (lf 972858889748545556) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 120952453562404) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939121704)) (node (node (lf 126455045701766) (lf 7600959377255090946100) (lf 126455045701766) (lf 126455045701766)) (node (lf 119311441748167) (lf 891820484734795844) (lf 119311441748167) (lf 119311441748167)) (node (lf 974943) (lf 8560172056890246201400) (lf 974943) (lf 974943)) (lf 7516880963)) (node (node (lf 1499191) (lf 963883575726948416) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 111055640756232) (lf 53332555767837) (lf 53332555767837)) (lf 3522863) (lf 117653516058648))) (node (node (node (lf 13355901063) (lf 981894675969933340) (lf 13355901063) (lf 13355901063)) (node (lf 1728707) (lf 981902374564741206) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 828743702544842772) (lf 66528037642313) (lf 66528037642313)) (lf 3506553)) (node (node (lf 12550627475) (lf 981897974504865832) (lf 12550627475) (lf 12550627475)) (node (lf 131405532717255) (lf 118760074313764) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 1098999263142838308) (lf 8121147479) (lf 8121147479)) (lf 119857706909742)) (node (node (lf 10994520702000933650442) (lf 1008905280631341108) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53332287348761) (lf 1044943972181205062) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105473) (lf 1044942872669356092) (lf 2105473) (lf 2105473)) (lf 123158389456992)) (node (node (lf 1515577) (lf 123152819290176) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 127550328487944) (lf 778319) (lf 778319)) (lf 3522881) (lf 1008919572671741976))) (node (node (node (lf 5570207763) (lf 138546787287068) (lf 5570207763) (lf 5570207763)) (node (lf 118211393151111) (lf 12818571306) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 891794097328144404) (lf 7315742763) (lf 7315742763)) (lf 10939072536)) (node (node (lf 188431) (lf 123153356161064) (lf 188431) (lf 188431)) (node (lf 1728595) (lf 105014501408806) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 8560118003799113007142) (lf 8389615707) (lf 8389615707)) (lf 1135007172595253302)) (node (node (lf 133602945179827) (lf 1135007169977679926) (lf 133602945179827) (lf 133602945179827)) (node (lf 15034163414) (lf 1044950569250971730) (lf 15034163414) (lf 15034163414)) (node (lf 3260675) (lf 8560199085085080240196) (lf 3260675) (lf 3260675)) (lf 7516422168)) (node (node (lf 35737953443865) (lf 109958679658568) (lf 35737953443865) (lf 35737953443865)) (node (lf 942183) (lf 118753161871368) (lf 942183) (lf 942183)) (lf 3342673) (lf 123153356161048))) (node (node (node (lf 46731190542357) (lf 98960341893160) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729259970569) (lf 115461539381256) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161132323242088) (lf 972868784883023908) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 102265520603164)) (node (node (lf 352291) (lf 8053751854) (lf 352291) (lf 352291)) (node (lf 64327672045651) (lf 105015708975160) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852565098911132447113276) (lf 8560280133385698639910) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1008916278633300040)) (node (node (lf 64325524332597) (lf 1008908577555513402) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675210) (lf 1099005860212703327) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359007) (lf 1044950569519480914) (lf 3359007) (lf 3359007)) (lf 98960341893144)) (node (node (lf 137451705688218) (lf 963883575726997582) (lf 137451705688218) (lf 137451705688218)) (node (lf 1990819) (lf 1098989367538040840) (lf 1990819) (lf 1990819)) (lf 3539291) (lf 98959536537628)))) (node (node (node (node (lf 1597575) (lf 102262634922012) (lf 1597575) (lf 1597575)) (node (lf 1564855) (lf 117655261069396) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 9002758786880050085908) (lf 7047274535) (lf 7047274535)) (lf 3482023)) (node (node (lf 31337759285257) (lf 123151745286184) (lf 31337759285257) (lf 31337759285257)) (node (lf 614469) (lf 81371108990996) (lf 614469) (lf 614469)) (node (lf 68727329169461) (lf 909834881834975268) (lf 68727329169461) (lf 68727329169461)) (lf 13086752808)) (node (node (lf 22542605918217) (lf 9298059832039456702516) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311441649815) (lf 972885278027612228) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105591) (lf 7969903268128231079992) (lf 2105591) (lf 2105591)) (lf 138549404860500)) (node (node (lf 93696104730989123407855638) (lf 117653516222528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 7248052232) (lf 6241820701) (lf 6241820701)) (lf 3326259) (lf 8053587992))) (node (node (node (lf 40134926082057) (lf 1135017065582231580) (lf 40134926082057) (lf 40134926082057)) (node (lf 13423386818) (lf 9298167937122211463254) (lf 13423386818) (lf 13423386818)) (node (lf 108807456308923179341512744) (lf 909808493555843092) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375485)) (node (node (lf 33537051025429) (lf 1135020364117164072) (lf 33537051025429) (lf 33537051025429)) (node (lf 130856783569094) (lf 127550328922148) (lf 130856783569094) (lf 130856783569094)) (node (lf 16577880279) (lf 882796790993469478) (lf 16577880279) (lf 16577880279)) (lf 10939727918)) (node (node (lf 61026049810471) (lf 1135006070466347060) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526963769429) (lf 972888583004946506) (lf 66526963769429) (lf 66526963769429)) (node (lf 8658034801) (lf 1098989367538040892) (lf 8658034801) (lf 8658034801)) (lf 13087211632)) (node (node (lf 35737953558569) (lf 138546787516480) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 97863783038984) (lf 1827023) (lf 1827023)) (lf 3260741) (lf 117653516222488))) (node (node (node (lf 10403094675) (lf 117655797940252) (lf 10403094675) (lf 10403094675)) (node (lf 8486466157489704943750) (lf 115461539487826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 137454927306954) (lf 7969939277134040809492) (lf 137454927306954) (lf 137454927306954)) (lf 117658683621400)) (node (node (lf 1564827) (lf 138546787581992) (lf 1564827) (lf 1564827)) (node (lf 102158438020455122562727954) (lf 107758515421226) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980598971) (lf 972868784883204134) (lf 16980598971) (lf 16980598971)) (lf 107214866874426)) (node (node (lf 8929043885775664726162) (lf 927843783054721082) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104575551798932480008470554) (lf 1044953873624399960) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3293449) (lf 9002983993249698086980) (lf 3293449) (lf 3293449)) (lf 100059182333976)) (node (node (lf 12416630964) (lf 8265105225299742343240) (lf 12416630964) (lf 12416630964)) (node (lf 1925349) (lf 134148203708424) (lf 1925349) (lf 1925349)) (lf 3342675) (lf 98959536488476))) (node (node (node (lf 83418980840614172431630340) (lf 1008905279020367912) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 119310502125765) (lf 127550328922120) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986896947) (lf 1098969576328445988) (lf 7986896947) (lf 7986896947)) (lf 10939432988)) (node (node (lf 10773132748219717271556) (lf 6863008549512073887796) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 64327135158293) (lf 105015709368376) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754468946164) (lf 909834881834975274) (lf 140754468946164) (lf 140754468946164)) (lf 113262784577614)) (node (node (lf 33538661720085) (lf 9298122885732774887482) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 81367887151112) (lf 1810525) (lf 1810525)) (lf 3195173) (lf 98964099989528)) (node (node (lf 33539064504349) (lf 113257751412814) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 1044953867785797640) (lf 7315726437) (lf 7315726437)) (lf 3539297) (lf 900818886352863260)))) (node (node (node (node (lf 4630585349) (lf 5637668892) (lf 4630585349) (lf 4630585349)) (node (lf 11806492703664705601568) (lf 119854821228628) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257863) (lf 828743699323617300) (lf 15638257863) (lf 15638257863)) (lf 3277173)) (node (node (lf 84628054252200188107210760) (lf 109956800512040) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7315628107) (lf 105015708942372) (lf 7315628107) (lf 7315628107)) (node (lf 112434676557187076642734132) (lf 1044946171204288548) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 123156241842216)) (node (node (lf 57727112241161) (lf 98963563380788) (lf 57727112241161) (lf 57727112241161)) (node (lf 9076798002144061571222) (lf 1044942872669577284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 945857084065988664) (lf 2056439) (lf 2056439)) (lf 117660831318102)) (node (node (lf 135802102669491) (lf 138546787287104) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553499295962) (lf 882796790993436680) (lf 138553499295962) (lf 138553499295962)) (lf 3391803) (lf 981894675969933336))) (node (node (node (lf 2885902347) (lf 113257214492700) (lf 2885902347) (lf 2885902347)) (node (lf 98531217821735768226848834) (lf 1008926170815397978) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108541542600) (lf 81371108704276) (lf 128108541542600) (lf 128108541542600)) (lf 3506557)) (node (node (lf 10478164998020239958042) (lf 7516880936) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 6510207049) (lf 882810541465698342) (lf 6510207049) (lf 6510207049)) (node (lf 66528306077785) (lf 801731997163995174) (lf 66528306077785) (lf 66528306077785)) (lf 107214464286772)) (node (node (lf 32439284424723) (lf 100063611715638) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426865689) (lf 1044946177043005514) (lf 66526426865689) (lf 66526426865689)) (node (lf 8657969217) (lf 1044956066809086012) (lf 8657969217) (lf 8657969217)) (lf 98959536390168)) (node (node (lf 66524279136297) (lf 8043708267617806041160) (lf 66524279136297) (lf 66524279136297)) (node (lf 1153045214564942040) (lf 891813885987192840) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211591) (lf 8053751832))) (node (node (node (lf 14161207443) (lf 123152819290140) (lf 14161207443) (lf 14161207443)) (node (lf 5973286983) (lf 12818087944) (lf 5973286983) (lf 5973286983)) (node (lf 7584211023) (lf 9002983966861419020308) (lf 7584211023) (lf 7584211023)) (lf 13087146008)) (node (node (lf 4362346525) (lf 102260219002926) (lf 4362346525) (lf 4362346525)) (node (lf 1089990970954113218) (lf 120959097602090) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2072701) (lf 7453367402570055188518) (lf 2072701) (lf 2072701)) (lf 123156241842240)) (node (node (lf 33538661834789) (lf 102262634971194) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439179) (lf 122610042896472) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424537) (lf 8117477228414757322822) (lf 3424537) (lf 3424537)) (lf 5637472280)) (node (node (lf 1531963) (lf 981894677983346760) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 990899676335603720) (lf 1925351) (lf 1925351)) (lf 3178841) (lf 113254932480028))) (node (node (node (lf 1474709) (lf 100059853537320) (lf 1474709) (lf 1474709)) (node (lf 1044953874296258756) (lf 105013292908564) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16846332147) (lf 101159096746020) (lf 16846332147) (lf 16846332147)) (lf 119857706909724)) (node (node (lf 10773348927598900822020) (lf 837768492375031860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933972254741) (lf 111057050353724) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754468896988) (lf 882806686598266936) (lf 140754468896988) (lf 140754468896988)) (lf 1008919579315667022)) (node (node (lf 101716973740181) (lf 927851479636181056) (lf 101716973740181) (lf 101716973740181)) (node (lf 6241869909) (lf 990873288056143880) (lf 6241869909) (lf 6241869909)) (lf 3326245) (lf 981884780365135896)) (node (node (lf 68723839311925) (lf 963883577471844430) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 127550597431304) (lf 7852630117) (lf 7852630117)) (lf 3342691) (lf 1008905279020367900)))) (node (node (node (node (lf 1105927) (lf 8053587996) (lf 1105927) (lf 1105927)) (node (lf 680003) (lf 138546787516500) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 7748461254658811691028) (lf 16577781959) (lf 16577781959)) (lf 3408249)) (node (node (lf 3959660571) (lf 109959216431144) (lf 3959660571) (lf 3959660571)) (node (lf 7315628101) (lf 108864469516324) (lf 7315628101) (lf 7315628101)) (node (lf 138554908754100) (lf 115455969345572) (lf 138554908754100) (lf 138554908754100)) (lf 98966985670702)) (node (node (lf 57728185999369) (lf 8265105214304626065460) (lf 57728185999369) (lf 57728185999369)) (node (lf 53332287348821) (lf 1098986069003329604) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023663) (lf 9002983986652628320312) (lf 2023663) (lf 2023663)) (lf 119857707090010)) (node (node (lf 9076653869361651925158) (lf 117655797940288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 91266713174024) (lf 1826911) (lf 1826911)) (lf 3408193) (lf 1135017065582231576))) (node (node (node (lf 3154239495) (lf 119852807913500) (lf 3154239495) (lf 3154239495)) (node (lf 127007486189767) (lf 123153356292192) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638249672) (lf 8560172037099036901396) (lf 15638249672) (lf 15638249672)) (lf 3408255)) (node (node (lf 270359) (lf 117655797940264) (lf 270359) (lf 270359)) (node (lf 925769) (lf 972882534013272102) (lf 925769) (lf 925769)) (node (lf 113643491687329514818043960) (lf 828753594928267302) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 981884785264377910)) (node (node (lf 92487031301390908245950482) (lf 8265042165009354391606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426767385) (lf 122609103372362) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 1099005860212703292) (lf 3162371) (lf 3162371)) (lf 113254932381720)) (node (node (lf 66524816023605) (lf 9298086864632337252424) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 1098979471933243400) (lf 843877) (lf 843877)) (lf 3342663) (lf 117655261069336))) (node (node (node (lf 7748434236364146507923) (lf 138546787581980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5973286981) (lf 107758515421192) (lf 5973286981) (lf 5973286981)) (node (lf 16040943823) (lf 828753594659684388) (lf 16040943823) (lf 16040943823)) (lf 10939121692)) (node (node (lf 6510092321) (lf 113255335444526) (lf 6510092321) (lf 6510092321)) (node (lf 8929206034056095482002) (lf 882803389875388466) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68726792364093) (lf 8560199068592405823526) (lf 68726792364093) (lf 68726792364093)) (lf 927851487487967304)) (node (node (lf 64324987412517) (lf 900822187572265018) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139035) (lf 120953527591004) (lf 138003542139035) (lf 138003542139035)) (node (lf 3391773) (lf 8560280153176907939914) (lf 3391773) (lf 3391773)) (lf 8053391384)) (node (node (lf 138001260109979) (lf 9298167929425630068808) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 1044943972181000200) (lf 1990891) (lf 1990891)) (lf 3359067) (lf 123151745089564))) (node (node (node (lf 3691192343) (lf 102260219002920) (lf 3691192343) (lf 3691192343)) (node (lf 127557845983428) (lf 909832138022010900) (lf 127557845983428) (lf 127557845983428)) (node (lf 16577880243) (lf 101162317971492) (lf 16577880243) (lf 16577880243)) (lf 13087146012)) (node (node (lf 56628540203047) (lf 98961684168756) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327672045589) (lf 127550328922172) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007735) (lf 1098979471933276216) (lf 1007735) (lf 1007735)) (lf 117660831105108)) (node (node (lf 101167217918100) (lf 109958679560256) (lf 101167217918100) (lf 101167217918100)) (node (lf 6241869853) (lf 91262015537160) (lf 6241869853) (lf 6241869853)) (lf 3162411) (lf 1135009369000722456)) (node (node (lf 11658900736126696767540) (lf 981897976518230094) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7852564517) (lf 909808493555646484) (lf 7852564517) (lf 7852564517)) (lf 3260777) (lf 100061195714588))))) (node (node (node (node (node (lf 155659) (lf 981886979388424220) (lf 155659) (lf 155659)) (node (lf 516151) (lf 1135020364117508174) (lf 516151) (lf 516151)) (node (lf 134155989721284) (lf 7453232284685629177876) (lf 134155989721284) (lf 134155989721284)) (lf 3285391)) (node (node (lf 12282159239) (lf 109955995140136) (lf 12282159239) (lf 12282159239)) (node (lf 119860593516738) (lf 990896931314827284) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007157) (lf 127550328635428) (lf 2007157) (lf 2007157)) (lf 102265520603176)) (node (node (lf 1035927981061849222) (lf 900818887158333492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804250415315) (lf 909834883244310596) (lf 135804250415315) (lf 135804250415315)) (node (lf 909407) (lf 882806689282687032) (lf 909407) (lf 909407)) (lf 13087146068)) (node (node (lf 31339772796967) (lf 1008919572671742016) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 118753161674760) (lf 6510321693) (lf 6510321693)) (lf 3162419) (lf 119852807749656))) (node (node (node (lf 13356032135) (lf 1008916274136809500) (lf 13356032135) (lf 13356032135)) (node (lf 1613893) (lf 9298140915524447191126) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 9002839851673342902292) (lf 66528037642281) (lf 66528037642281)) (lf 3539321)) (node (node (lf 14698111123) (lf 1008919572671741992) (lf 14698111123) (lf 14698111123)) (node (lf 1071978770998051014) (lf 120959097602084) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 127550597431332) (lf 8121147447) (lf 8121147447)) (lf 123156241842222)) (node (node (lf 10994736881380318601250) (lf 9298167918430513791028) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 48934106505241) (lf 108864469827654) (lf 48934106505241) (lf 48934106505241)) (node (lf 8658067577) (lf 107759387836476) (lf 8658067577) (lf 8658067577)) (lf 123156242038880)) (node (node (lf 35737953558581) (lf 123153356161088) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 97860561813512) (lf 1843423) (lf 1843423)) (lf 3547567) (lf 113257214492696))) (node (node (node (lf 3422773267) (lf 981902372551442460) (lf 3422773267) (lf 3422773267)) (node (lf 8486466157489772093634) (lf 105015306608690) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 9002902902068126203924) (lf 7181262891) (lf 7181262891)) (lf 10939121688)) (node (node (lf 778263) (lf 1135030259721961512) (lf 778263) (lf 778263)) (node (lf 50033618231379) (lf 91266713640998) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615675) (lf 828753598149492774) (lf 8389615675) (lf 8389615675)) (lf 102265520652346)) (node (node (lf 133603213615283) (lf 100063612108854) (lf 133603213615283) (lf 133603213615283)) (node (lf 14564376776) (lf 115461539594322) (lf 14564376776) (lf 14564376776)) (node (lf 3285391) (lf 7969939303522319876164) (lf 3285391) (lf 3285391)) (lf 8053293080)) (node (node (lf 66524816023593) (lf 109959216529480) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 120952453562376) (lf 942187) (lf 942187)) (lf 3162451) (lf 8053981208))) (node (node (node (lf 46732801155093) (lf 98961684070440) (lf 46732801155093) (lf 46732801155093)) (node (lf 7047159881) (lf 115455096930312) (lf 7047159881) (lf 7047159881)) (node (lf 1990771) (lf 990883183660941348) (lf 1990771) (lf 1990771)) (lf 10939269148)) (node (node (lf 417827) (lf 138546787287086) (lf 417827) (lf 417827)) (node (lf 51132995624981) (lf 882810542673657912) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792886373586534460) (lf 9003001991155533185062) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 109962102440008)) (node (node (lf 31339638464533) (lf 102262098264122) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 134153237332076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473695) (lf 1044956067077619804) (lf 3473695) (lf 3473695)) (lf 900818886352863256)) (node (node (lf 35738222026805) (lf 981897974504915022) (lf 35738222026805) (lf 35738222026805)) (node (lf 1597603) (lf 990907372917112840) (lf 1597603) (lf 1597603)) (lf 3318163) (lf 4295344156)))) (node (node (node (node (lf 1335443) (lf 1135009369000722460) (lf 1335443) (lf 1335443)) (node (lf 11806208975238779568160) (lf 117655797940308) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 108203214782563847118569510) (lf 801722101559345172) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3539313)) (node (node (lf 48929945329673) (lf 7516717096) (lf 48929945329673) (lf 48929945329673)) (node (lf 761931) (lf 1098983322371915796) (lf 761931) (lf 761931)) (node (lf 112434676557187077582258228) (lf 1044942872669356068) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 109964249595944)) (node (node (lf 57727112241189) (lf 9298086853637220974644) (lf 57727112241189) (lf 57727112241189)) (node (lf 135804116164807) (lf 1004421477313478724) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 909828287046959160) (lf 2105583) (lf 2105583)) (lf 138551552344148)) (node (node (lf 93696104730989123407757334) (lf 119852807913536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 134148203511816) (lf 68725718556701) (lf 68725718556701)) (lf 3359031) (lf 138546787123224))) (node (node (node (lf 9740061028098481635332) (lf 113255335444508) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125357748953282) (lf 117655798153302) (lf 125357748953282) (lf 125357748953282)) (node (lf 108807751456828358694338600) (lf 972858889278554132) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391869)) (node (node (lf 33537319477269) (lf 117653516222504) (lf 33537319477269) (lf 33537319477269)) (node (lf 647241) (lf 12818677796) (lf 647241) (lf 647241)) (node (lf 16577880247) (lf 909818389160345638) (lf 16577880247) (lf 16577880247)) (lf 138549404860462)) (node (node (lf 11142328850567594819598) (lf 837769591886659638) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332287332377) (lf 972888576562495562) (lf 53332287332377) (lf 53332287332377)) (node (lf 8658034785) (lf 1044950569250865212) (lf 8658034785) (lf 8658034785)) (lf 138549404860528)) (node (node (lf 35737953558553) (lf 138546787582016) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 1098976173398310920) (lf 1843297) (lf 1843297)) (lf 3293509) (lf 119852807913496))) (node (node (node (lf 12013707411) (lf 1135024762163740700) (lf 12013707411) (lf 12013707411)) (node (lf 1646665) (lf 127556167467103) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 8560235087493820203028) (lf 8389533805) (lf 8389533805)) (lf 117660831105048)) (node (node (lf 1826971) (lf 837768490630152238) (lf 1826971) (lf 1826971)) (node (lf 102158438020456222074355730) (lf 111063492804650) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315739) (lf 990883183661121574) (lf 16846315739) (lf 16846315739)) (lf 1135009371618508858)) (node (node (lf 8929061900174174208146) (lf 963872580610555962) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 1044953867785855064) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457291) (lf 8560280149878373056580) (lf 3457291) (lf 3457291)) (lf 4295295000)) (node (node (lf 12416630964) (lf 963880278936961096) (lf 12416630964) (lf 12416630964)) (node (lf 1990885) (lf 891820483057057800) (lf 1990885) (lf 1990885)) (lf 3359063) (lf 102258474024988))) (node (node (node (lf 83418980840616371454885892) (lf 98963563118632) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 128106595147973) (lf 12818677768) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255332403) (lf 4026875940) (lf 8255332403) (lf 8255332403)) (lf 13086916636)) (node (node (lf 10773348927599102173218) (lf 819754092523339828) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 51133264076869) (lf 101162318291000) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153060609606975708) (lf 1044942872669356074) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 963883583041880142)) (node (node (lf 64325524299813) (lf 9298167921729048674362) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555817045) (lf 882786895388639240) (lf 53332555817045) (lf 53332555817045)) (lf 3227941) (lf 1135006070465789976)) (node (node (lf 68723570860085) (lf 1135020364117213262) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 118754504278024) (lf 7852597349) (lf 7852597349)) (lf 3162467) (lf 98961684070428)))) (node (node (node (node (lf 2483200005) (lf 117653516058652) (lf 2483200005) (lf 2483200005)) (node (lf 11806492703664705568800) (lf 123152819290196) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 7231952420594004721684) (lf 15638257831) (lf 15638257831)) (lf 3342709)) (node (node (lf 84628054252200188107194376) (lf 981894675969933352) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 761925) (lf 6375833636) (lf 761925) (lf 761925)) (node (lf 139104664576181) (lf 111057922768932) (lf 139104664576181) (lf 139104664576181)) (lf 123158389325864)) (node (node (lf 31338833158153) (lf 98964100251700) (lf 31338833158153) (lf 31338833158153)) (node (lf 9076798002144061472918) (lf 107764958199876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056431) (lf 8117540271112959230008) (lf 2056431) (lf 2056431)) (lf 117660831383638)) (node (node (lf 135802102669479) (lf 981902372551442496) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034196186) (lf 972868784883023880) (lf 15034196186) (lf 15034196186)) (lf 3277117) (lf 1008916274136809496))) (node (node (node (lf 5033517067) (lf 113257751363612) (lf 5033517067) (lf 5033517067)) (node (lf 98530627489893313900199942) (lf 1008926171352268890) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638249700) (lf 1098959680723976212) (lf 15638249700) (lf 15638249700)) (lf 3539325)) (node (node (lf 10478164998020038606868) (lf 8053751848) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7583948873) (lf 882796792805621798) (lf 7583948873) (lf 7583948873)) (node (lf 66528306077753) (lf 7231925408891845099558) (lf 66528306077753) (lf 66528306077753)) (lf 100066497396790)) (node (node (lf 63225878470707) (lf 7600959378354602573878) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769417) (lf 1044946171204460618) (lf 66526963769417) (lf 66526963769417)) (node (lf 8657838145) (lf 120953527566396) (lf 8657838145) (lf 8657838145)) (lf 102258473926680)) (node (node (lf 66524279136281) (lf 8265069196502723313736) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709958095064) (lf 972878680487821320) (lf 123709958095064) (lf 123709958095064)) (lf 3227975) (lf 138546787287064))) (node (node (node (lf 12013756563) (lf 1135030259721961500) (lf 12013756563) (lf 12013756563)) (node (lf 7047028807) (lf 12818137096) (lf 7047028807) (lf 7047028807)) (node (lf 7584210991) (lf 1044916484659019796) (lf 7584210991) (lf 7584210991)) (lf 13087211544)) (node (node (lf 6509830173) (lf 5637668910) (lf 6509830173) (lf 6509830173)) (node (lf 981902380672499858) (lf 12818677802) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727732019261) (lf 8560172046994641551398) (lf 68727732019261) (lf 68727732019261)) (lf 10939662400)) (node (node (lf 33538661834773) (lf 1135009369000771642) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439131) (lf 1098997069152944216) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490073) (lf 9002920943954426413126) (lf 3490073) (lf 3490073)) (lf 117653515862040)) (node (node (lf 33539064487979) (lf 9298140907827865796680) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 1044942872669356040) (lf 1990887) (lf 1990887)) (lf 3211609) (lf 5637472284))) (node (node (node (lf 1237015) (lf 100063074762792) (lf 1237015) (lf 1237015)) (node (lf 118760746303684) (lf 860285395295158292) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662547) (lf 882806686598234148) (lf 16443662547) (lf 16443662547)) (lf 123156241842204)) (node (node (lf 1368103) (lf 837768494790950964) (lf 1368103) (lf 1368103)) (node (lf 64327403610133) (lf 115455096930364) (lf 64327403610133) (lf 64327403610133)) (node (lf 1056891) (lf 891813885987225656) (lf 1056891) (lf 1056891)) (lf 113262784806990)) (node (node (lf 134702591025331) (lf 109956800512064) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605909) (lf 1044916484389896200) (lf 68725718605909) (lf 68725718605909)) (lf 3162407) (lf 100063074762776)) (node (node (lf 68723839311901) (lf 963883578008715342) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 801722100888141844) (lf 7315693637) (lf 7315693637)) (lf 3539303) (lf 98963563118620)))) (node (node (node (node (lf 2617319431) (lf 138546787123228) (lf 2617319431) (lf 2617319431)) (node (lf 1614019) (lf 138546787582036) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 7969822183543728963604) (lf 16577781927) (lf 16577781927)) (lf 3424633)) (node (node (lf 6107144219) (lf 1135017065582231592) (lf 6107144219) (lf 6107144219)) (node (lf 1495254456089526340) (lf 111063492804644) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 134706416615604) (lf 1098993765584617508) (lf 134706416615604) (lf 134706416615604)) (lf 102265520603182)) (node (node (lf 10920940896786378440712) (lf 963869284357554228) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 66526426882133) (lf 909835982755938374) (lf 66526426882133) (lf 66526426882133)) (node (lf 1958111) (lf 8560280143281303289912) (lf 1958111) (lf 1958111)) (lf 119859854573658)) (node (node (lf 9076653869361651925142) (lf 1135024762163740736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 1098969576328445960) (lf 794719) (lf 794719)) (lf 3440961) (lf 113255335444504))) (node (node (node (lf 5301985295) (lf 123151745450012) (lf 5301985295) (lf 5301985295)) (node (lf 113812943986823) (lf 138546787582064) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638233288) (lf 882786898073387028) (lf 15638233288) (lf 15638233288)) (lf 3506559)) (node (node (lf 778273) (lf 1008926169741606952) (lf 778273) (lf 778273)) (node (lf 925793) (lf 990896932522786854) (lf 925793) (lf 925793)) (node (lf 113643749955258445145505848) (lf 7231952430489609371686) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1008906383028650038)) (node (node (lf 92487031319405306755432466) (lf 900819988549009462) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103972048137830297584173128) (lf 972892981051457618) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3187075) (lf 134148204101692) (lf 3187075) (lf 3187075)) (lf 5637373976)) (node (node (lf 31339638497305) (lf 963880277192114248) (lf 31339638497305) (lf 31339638497305)) (node (lf 876645) (lf 107756703416328) (lf 876645) (lf 876645)) (lf 3490125) (lf 117655797940248))) (node (node (node (lf 1220629) (lf 5637521448) (lf 1220629) (lf 1220629)) (node (lf 7047028805) (lf 108864469516296) (lf 7047028805) (lf 7047028805)) (node (lf 16040911055) (lf 91263491948580) (lf 16040911055) (lf 16040911055)) (lf 98966985670684)) (node (node (lf 1335331) (lf 117653516222510) (lf 1335331) (lf 1335331)) (node (lf 48933972369477) (lf 972882534818578482) (lf 48933972369477) (lf 48933972369477)) (node (lf 114852675792889672658419804) (lf 909818391442309158) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 109964249694280)) (node (node (lf 64324987412501) (lf 900822188109135930) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 122610311331932) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440925) (lf 990902975944425546) (lf 3440925) (lf 3440925)) (lf 5637521432)) (node (node (lf 104466155454618) (lf 109959216758856) (lf 104466155454618) (lf 104466155454618)) (node (lf 1925315) (lf 972888576092618760) (lf 1925315) (lf 1925315)) (lf 3391835) (lf 7516520476))) (node (node (node (lf 5838675991) (lf 1008908577555300392) (lf 5838675991) (lf 5838675991)) (node (lf 1663051) (lf 909808494965243924) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 1098979471933243428) (lf 16846315731) (lf 16846315731)) (lf 10939727900)) (node (node (lf 88859811120682653817520134) (lf 1008905279020466228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135043605) (lf 12818677820) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007727) (lf 7453367412465659838520) (lf 1007727) (lf 1007727)) (lf 119857706909780)) (node (node (lf 134152768102578) (lf 109959216431168) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718605853) (lf 101158828146696) (lf 68725718605853) (lf 68725718605853)) (lf 3244331) (lf 109955995140120)) (node (node (lf 11658900734477227950108) (lf 1008919573745631310) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6778560549) (lf 945837291111481364) (lf 6778560549) (lf 6778560549)) (lf 3309929) (lf 100063611633692))))))
set_option maxRecDepth 524288 in
private def p17326 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86e10d8d78846b005c6c140f587fa03d210bc0e10c0904e6073813881db038407641278406085a072c0e5024d04a60728128840f086c11a418f840e063a07fc0e301fd04be104812e81e70384079412581ca049209fc0e7027d04ee073813a8427080c109421184060842107c203041d0b2e10e82ca846f086c11b4239843608e2164c21d05910b3e10e82ce869b0e841a6435187420d422d2c5a70b4916162d38584819317ac06445618bd615822dfc5eb0b7d16662f585e28aaf17ac2ab45758b3215d22c6c5990b1900e630680388beb183430545d38c42174a2f9c6310c5d177e31885de8b2b18c42ca45698c7615a22a2c63b0a89177631d85dc8b9f18ec2e745938c76164a2c7c63b0b1d028e30380a28be3181c30a45d98c0e17622cbc6070b2d170e30c85c28baf18ac2eb45c18c5617022b2c6290ac914f6314853c8b8f18a42e345098c7a14222f7c63f0a1115a631c8508881f17dc20743c98be60f222b3c5f1079115962f783c88ab317d41e440c98ad203222a7c567019115162b280c88147156405140398a9e00e2004c545001114f629e800883b708140ed435387420d4a1a7c3a1069d0c061d1830086070e8c18142cd843a0b321d8c39f076130ee06e8c3a8ee3082c3b84bf384162fca5f5c2251b3510862108d1c888f111c5f545ab890616aa1f3c403045d08c6111823086cb0ea41b2428784460a1a0d5c0eb03550aa61d682a8854f0eb415342ad875a0ab20cec20d0339068610681a0834708340d142d5844a0b520f0c20b03c1077e10581de820703a4081410981d204220a4c0eb02910536075814c85bb089416e42d7844a0b5a080c0e90201092e110824a86330eac18c431787560c5a18ac3ab0629066e106819a833f08340cf415181d605420a5c0eb0295053e075814e849b0884126424984420922123c221048d0a2611182888517088c14542db844a0b6a188c3ab06210c4e1d5831286d70ea41b5436787520d9a1b4c3a906d10ede1d383b6876b0e9c1da43b9874e0ee2006c3e70019351e1d58d80989b08346c545558c421552082c421020915ee310857a8b2318842c8422b843208aa61dc39f0a6e0ec261ccc3b05c20bdc1798c389877313417682e91875313662682ff1a8d0b6611282d89a9b03540f48d4b813a02ca2b1c5a70ac5041e06e810690eb028426482c7069d1dc626681e08e9b0cd4196831f0f75187e310861e8d131a243b8874f03621d323b8c1c9036e21d2344c1cb036a071c3b8465b8cb61a3434b868903d2041a49ac417086d21e66208d4d05c6352a16cc48305b11de643c877885b3016c16c4107873e14dc1d885e9042900361ec800d020d078e10581e290f324d40e281af10f124d644881b312691de63bc875d035a1e326cdc05105b5107e1d583a70689106e20f841b0a4504f6073813c97e713340f145ff844a0b622f3c5ff0a9b179c2a648f181d2105c08141e584160792477c20b099a07923b1c26507e208aa0d3c1a70ec62fcc47781c911e12fce0d781b712011d8e0d3876d0ec606c43b24beb81ca00dc09445af8bce16ba2a8c045002e05cc1768d830aa201b22a9c5e70aa52f9e5f382fd05ce2faa5f3cbe705da2fca24ec4210939365603480b285570e9c1554d8d8a56084a6a9c3f5002603d22c3c6290b0d31866a98117022231826a9ccbf021a31da649cc9307fa0fe46a94c9399220fd464945ab80b60b720c6c207031915262a485aa9a13080c684410581d2009c0824d1d8322127268dc59b0b0718ec2c1455d8c621572062c4a70189346622484609a2f03a4082449d81d21272688c401086d343622b80f9025d17a62d185eb0bd1342606e8216818b081c07c8457025e03140c74d018752082c26985228c0b0fcc07945fb821a17e6078854b806215b42a4c62b0a950d2e1a58d190806150668082991a350d2e5db854106963654686454381c215ac2d485f901e608ac245842e8a83004c63c434b87a20f341a5821d1a22346c14583550536345a1a5cbb707d631e468d811b01e215d42a485cd08c62edc13583d1079a0a2c1a58d8d1a3a0fac1e9856d0ade15042a185fb0c0a10b421983c3078a102c2068d091982009c00880410536345c1aa8d11059a12242284d9987a20f341454d97823603c26cac2911a3503be07080ee81eb03840b780f49b2718643024d9189b6124a6c7c4630859363668d8405053234026c5c4b30116067a6c4c0e101e9361e1f183cf04613616176804500dd360e1fe817301e93606259808b062915462b886070aa135fe03f84a51afb025425f8d7b8aae17ac3124ced840e01f4253818f097e163c31d861a87770e9c1dd422f843e09cc117404d809a012c06844f58b0e18a4308422d843e08b2279c4f30a1613d22e5c3ad055515e62a485788b77179c2dd45b3843e08c229fc53f0b65162610f85888afb18a42be4443888a110c67645478a8e172a6bcc40b047135de2a085fa8b17151c2c545b58a8216d26bac21f045d162620282308aef18a42bb457f8b1218642bf4d73810a022400844a1810e020c008449d804e041a10ac203042906ae0ba804f029906a625083cf0939069e0d381a9038606ac3b841a9834e24d40d4878c834f06f40d381bb0ef10c76197832d063a1efa078c0e101e135c667c846319f535be15e82bf056626da6b6c02301a1) (ReplayFast.packedGroup 6 0xfe458b403383ee21ea017cac5005e36e414c8aec805f12dc0da8db70262086c5258b0914f2005c2da808d005e00cc079810d14b500ce23482ed008a087410d80e3040215ac2b985710b8e154c2f882cb059a3614036849109260ca4252807f098a0dfc04f80d30a4e12fc3058625003e1664064853d00660d42017c017005e086a046c1310b6a005c10d829d163605dc573802f821603cc2b9854d14b6007c046802e8b6b054c0b9829c8b5f0bb42348d90836b06d425bc04f00e1085e25b8490836b179c10d810f1b6e082c1068aa1150206d41748a8f08f2052c0a9825f053216d20dac01b0436043c105820d036a2a3c23c814b02a6085a0dacdb71502006c10c821b081a043c071846914ea097c0da8565088a2a2a10bc2170ae616bc5534aa18bce2a8400d821b021e085c6db8aab05322d1a555c5730b5e0bac553c25f04552a862f3801b04361034087820b041a054c0b9814b08ce11e456c80f10432086c071856b0aca11145b345e78262082c10685e702a6052414e817314f12a7e2228b168bcf086c08780ef14b62c5c10d810f081a09ac2b68d771b1d08e601082388547102c2318257085900c601885e7085908e61518238953b075c0014a91881610b2537c103079635d210dcab51572086a535c16901e5152600a822b0a9200c210dcdbd0436299653283f307e22a62532cb1307fe2aaa10dcdbd04362ad2531c57501dd297e105820d14af013c0a845679af602420e7c20d034e073c573421b8416083410d856714ae002c0a883d70205295e10681008b6b2abc5a38a8b0036085c17580788acf2b6c204c29915c10a76105820d163636bc56d421b84362c4c5b0829d05262cd214ecabb0a42083408183d504a70ab4144421b8812296c537821b088a295a10dc29314c6086c238820d02060f54532828b06aa0a74535421b8526086454880e70ace16d455d820d0202040c00e83d514be298c14482530542086a548cabb0816297a204c0e715760834581811b0202040c54c8a9d155e00741ea83d7081208641328a91088a0a4c54f82890542086c2da856708e22a9c5504b03957637145818299164d37166e28dc795320a645574aa7841a0a74553835505b60a2c00583d50211371612d80210bf3004c2fc4dc38aea03c26decab5041a16cc1e581029593004c0ae821687630ec42174ac5841a178a560c56b01e52af61f7815f15792afe1d2803f01912af62358dbc9577083424e4ab9841a23c255acab5157e0a6c5624ab5956a14842c485b31b662b241e6822d158a2b04231829115720a2414582ad06aa09b455d8abd05c212d450d4dc18816081a6dfc355051536f625a82f709212ad65628299156936ee2018d749b7308340e84db7841608346dac05b090605426d9c4030b6536c61e783d7086d15fe6c984508007000c00281290afe04fa6d7c479029536b60f488f88fd31fac3f481eb0ff5367e2f885709b2b11ac2484d818c2e15d46c44d1d841a073247bc32911ed342610284c70ad1120668e80f088fb120423e492d898e138a494c0cb06d508f62e582ad050a08f204dc09b0169249604e81db898e076a0c7c4ab0102063a47bc07f094a0c02160c39105811866098848703010e261c488b8858307c430c42b991ee0b0415c89ba856b0b0415a883492470ae4414490b86520cd4505432b92161ed4195879a923f022c18c405580b20154068491786720cbc4e3490b866e0cb43c9490181b207d429581bb042523de4ef82b514051a2604086888b2b16542ce487188f2127a21fc09f06f2365221ec43d079610fa07fc01f01fd1fe603180d301651db6041819a8293013c0a446b581160c5a344c4ab031918de05380d08c63143c2e54619813a131c31b80b48b57158c27043b19aee159a1a7c34f076224941dc85390c6224b21d8c7f90c32240429b83b0869f24a46c089010ff21ad415f82bd124a242c29c8393069e0eec491891703d21db403a834111ee019448f84cd058e078443881d30b56071460e45ed8aaa167c09343b1922e1fe448080d50d120ec42f685a51a12367c4384d8192521fe448080d5125a14ac0fb836d089e360426184c7098a23dc49181e5815207926d5cbcb19a604346444da98152078a1a7c539069d369e200849e9b4b01940584da3842a368605a807b8ac2168a03ccd1d0455002603d8079027a162c0044d9f838a1db223ec47d0a4536766bb856c9b37132c1c984f09b1b02740f480b48c7b07dc31e4d8b880a35d26c1c52b1b0308546bfc4e31af317cc2ce4d1d8aea16c2676c4c905020d4243cc2130aae025243ac4a103411de6269836a8ec717742ad463789c6158e2b186368d130cbc3b6423d847a0fa231fc4171a2d18f629582148c77027c1bf8639898a0d42318c7f9120221c43b681d300ea245c0e28065071e3082317c065016518ae11d82ad0a3a0c5a314c0d50c1b14d410a434f8c1a0d3c3b64621880210ea30cc385122d183e2d2860e869f034c1dd83b906360d041c98917123e248c032807f013e0b1c059855f0ab6174c2ee830109fa0d3a2abc5570b4504be22d812e8b5b151c2d64615898a0d3a306c36d0771150e06485ee836b0fec2a140c5836a03122fdc0130bf5182e1948d7e8c0f30e443c4605836e33b22fbc3a110e917ae00a87628bc71a243bc45a7840636322a8c0e10aa1)) (q (ReplayFast.packedGroup 6 0x118255dc14103c52ae607480eb0339235646a80908a13177c2844ab5882210da557c41108692aae009854b06e1165e22f8596954f149c24484ba9543148428f8a8f809a01c2545c38d0a5a122422781f709ce35e4109440981b210223a6c067091629da204c06303e61022124cda10425022618a83110112092227cc22504420c42260c1b10e9912f626084f9097924be0f584c70912138218bc317125e0c42543c36b01960c62540c0670fad29f627085638ac602ca246c48d069d27b615789ec94f301940574a778ace12ea53ac08b03450206040830094b729d452d87f694eb018c032891494b7019c4204a439456277c1998a1a94570cf419a89c486730ce44ec833d147924c61a0864c925f021416d492582822fcc491c0cb0345063603e818c86d30da41b280a70bfd247e50182b114790c0e2528302922f015c068490b8152029416d48f581160682476c26117e915fe2bf856e8c0b0cf430240bd81aa02ee0fb85a6816f015416d40af816e02ec05c40978a2e143c0574093812e02f404948d5818202ca467ca3d0f8e0c94517487d83961e2a43cc0d910f121c606c883d8426201e2bc84be84970094186824a86730ce419d89de86571fac19542dd80aa0b723a6c4a7097d182630f860881f70f3c1e5819101f6002c0a8403988e200e2021c1570085085e1f7821681c70fb407145af82e216ba327c2f30c9d0c763a6831c89b30fcc26c4543802e150a104c209157d1fae19d89168f4f0284676477b84123432072c11501c918f60f889248bd7035431e4219843217aa35ac6b50ef61b3c0f486808ef707ac0fb86648d6b1b1c36d81f10ccd193e1fd82630455193625986b48c6f104420985228c3711e40bb849e831b129c0c6460b8c16098412c8d408c172f6c1288bd28bf7106412445ef8a420eac04480d08bd317bc2fd85e904ae2f5a2fdc5fb0bdf09842f745fb8bd22f3a2f7c26b04b2350a2f4c25f04a22f721d6c3ad01a1179e06c80908b9f193432783e88b770e7c1d18a2a8b6b16d42dd88fd00c61e0a2ddc06900ca1d922dac7390fd6019c40a431d863a1f1418e83211455165e22e83e88b1711e424d458186b60a2a1d4c3a90c6d156606a8d8c8a9f0a645aa41fd83fa20fa240c481045515362e7861a8a87059c079429d8b120a7228cc2b3114d14462dd857286e3004c1b844d9823603ca26bcd9f01e5124607084910aca0014560446f82362b22205c2e1141d1026048855704250e5600f85fa8277161c09d437187e6365a078c3f301e10d4e06e8537024e17a461d42fb846609e215ac1d7088d0a8e19d890a853b146428883a7075213b41ca42838b1213b211cc2bf0f4d08d61d483ad050d080629a821083ff05cc07941fd908a0dc441e41e589a607920fdc1f703e21dea0c5c2b5124620820c4c4b5067d04b626583648257038411a412587da0a8c6ce80f081fb102c12d823881f7064408440e5881a03fa071c26b1b1d032622789c4815f1264276406f8966247a01cc04902aa04fc01c8d888007000c1e080ef0ad615f42c3806e800704ec001858b0ae203b2021c01703ae010c09485810afa162c2b5813f07823622056c17910e1028e0bd8d1c80df04ec09c83c7000e04a2035c3ff00363622023c5310077084c2bc84ba8073161c2b5403581aa368a019c03315e20a6457f40339b8e00bc0198035005e2b6c0aa821b041608342a68aca806b29e400b8adb02aa292c0be8b1707f236242b585730ae215bc2be85870aa6364c5658597034a010c10d820103ae111401c813f0272039409484d909ae11b40c480f9025a04ac01a85ef00d6032406980468073010c10d820103ae11140728129027e07f40ff813908a204b4095803508da11bc29a80af0312150a019c5b502fa0604204801b07fe054c6c4856f1b2615c42cb856b0b0e15f42ba8039007629d40eb803301ca04941e38007027d00ce0eb8219151611140198129000e04e2019c21b01fa062c0c4812b025a075c52180e3040211140948559006a11bc019845103fa07fc29a80d50a8500ce10d80f903ae00cc0fd852b043603f40c5812d03ae111c53e8a4301c6082c100844509ba135c0948559150e17bc01a84710b322a041a98355100d00ce1058032808f075c2cb81fb01b214ac09385a30b3603242b48047006a1314051403b80360ffc0a98d890ae2165c2b585870afa086c02182eb05f600ec0eb8139088e04fc1e3846701ca04a40958035053201ba035c153041600cc035406f815a01bc24d40ad879a2d6c59c8dbf168d01be0d2815309aa07fc0578a51053900ee14c8ad68073054c1ff801b10fa182c6c4804302a6086410d80e3040208342b585730aa601bc05780ad0bce07a449888d7031204dc07e80fb0aca14f4141803b007229142a745e78436082c10685e68c17086c105820d0c1521f610d820b041a29d4305c1d70bcf24bc46a80f910f916d610585b50bce29dc0aa88f503ae29d22f3c20b02da23d447e81e90fdd16d620485b514ea0bac17f82fb0bce0a4c56b45e795b22b4456a8acf08ee36fc1e6849e8b6b055410d820b041a15322bcc5a50c4d15360eb88cf11da03e44314491827e16342ac43c58a620b2e25d86270b4a049a14ec21b0402062407c80c90b46082c43d8883036b14c4093408d8af216c2036c3c5027900be6e3802f07fe) (ReplayFast.packedGroup 6 0x2aa373cd970dcd146645482bf0a311f160e387c492b32564159895c8dcf208415988288cb71b9c32d811b021a339244dc89b1af52b566668bc5021a320a564ccbd1762043463a4751910e22740e48750957f05043b849bb857a230a2a5c3f304b600842a549b9937631f44dc8b8c937726ec4dc810b173926ee5dd810d198d26e608b811118d524965f68b97021e2e1a454c8a90562230a474c2b3140102260448ce9194e04345fa408981122e340878b9c8113046c044489b8c1e1ffa3a1c8c9111e07243ad4709805a025237dc42b0852286a373cb991712043c5f84697822e0434664468d822231b232dcca3022a319a221cc9b18020bb4652407980d60ffc00d8078856b1bec0e84097992a0454631408998d604546534025812e2ad42d9808904fa249404b8bcf156a16cc044824f04f22afc2d981530a3a2a8415a817d01d62f6c6ce8025167206842f18443113631da221c7610dce23a45d942b582a614740bb81d1034600941868ad9054a0ad444d8c910522323215ac761056a23a45b78bd9177e2f445d48ba308861d0a15ac013072a36242b5857d0e1232b46658cb7056a335206ec65b0d2e03743464925812e2ad42d989250111251e0c184b702fd245e0c186fb83220602208c61b08220ff41f98d6a8227245c37d8b8b16fa044c5bf46fb8df604640858b9a8df71bec5dc4917922e0474088811718d124960828278922f245c62e811518f5245e08d810d198923a6146829917c50fde1fb83f1194d226e1468299192d1d861f983f907fe3542384c299051a337a37dc10f17211b9e30d8cc7053232fa30dc10d0e1117ee18c8344897b11a4249441988322f245c0810f1725106620c8c87022a317a20cc10d02363342208c10d0df50ade21384bc8317003c07580710301022e5db8c79021a3302044c5170a1e022c04b84ed09e235d45648abf092e254c1b684111b3a02246a082b70a62363c0c584190a3f07a46c844199ade2572044c5e908320d240444411816e1b9415f86e6816f0aec15e87228117104428783b907260eec55f80970a2e143c2768497016e0c6c290851f0a3a2a841a3808b02fa03ac48b8d9d1ae6034418c80ab020a24942f185fb056625d441089b1126e26ec56a87908bf725f441489c50f32277c56a893e8117147430d81d100de022c08281a2882317ec2088097087117ee290851f0a1e0eec11685e90832092c0688105157e0ee41c985170a3a025c27684971132165c68c85fb001602ac4928761057a0abc4544899801e03ac3b880aa8bdf0ac44dc448391360afc44c4089848e17ec044848306ae17ba3bbcc3d04c22dda3b0c761057a1ddc215825f11d2251c07c8b948eef2f5c1468be08ec300b415e826b04c21ddc3b080f919ad350e6a18ba304be2e926a1c26b1a850c8e18e83228e13007c2a546fb803e0fe42a5c0130a9603ca191c7090e020c8c37d4bdb81d62f6a241c5fb0112002c16d405b8906016a6d1c01716dd367e1fb8c929457277c5158798880f12642034743806e010a06bc74301ad367628b850f09da025c24b85969a8335044bdc2bf057a25ea6cbc2bd055e20d26c8c09d00692b2628b850f03ca0e5c27848d1836e2b2206bc0d711a112f629884bd024d0b5e02a82d695ab019456a40898a3a1064044892a9b1f35bc4ec4d8d904e15644ad40b78a42147c05b4aed81b2035439d43338a2e1474576432b86560ccc3cb87b106621f126bdc535024d350e1308cee9a8325f415d89a49a1b034c6d246098c1211923ffc53508c90c9650783250f69183629a84650c1e18323f5c7eb0f611a263ff86891099276e212846492df088410f82768e87035c06c80d50e8520264b781eb03ee20224b7c96f03d2215a2b1c4c7013a0ae62b184e2856f0ae451e8a01056e276a676c2bf123d25ce4b981eb03ee20324b9c85d03d225ca25ec579097918be1c7862e88130ca42044c3b892e06020f7c1ed03de207a05cc06301712fce1ba84c889fb13f45eec5f309bd2f6e48b801080b7016c16d4bcf8a2e143c2764b6783ee20f2199c32b06660cf419a89c296c308fc0144a878a2e147454349178a42147c029891696b714d41094b5586760cf43724b478a62084a55fc221157d254640c895103e226a2028c05100e1200e0f58802919f233c5aa8b470f852d5619d832914512d1e19187bc95b310641264abf84460aa455f4871856620ca41ec5311079036e298887081af037406b80db0e71254e2008aae925710641234087810e00a2230c3cb08c1206e4d6881b03e2254a407c1e703e607d440748d18f12034c40c440980fe102205cc1f315b201ec05c4461879a11823fbc92b03ee1fda3f2c7e503ee234255fc3d9157d2ce622482889517035454547eb86461eb23b4c74300d21da2199c7eb14320ccc4ed4b2793060abc4bb4b1783920cd45674b13894a01fc2b3c567097d2c264bb806510211d3619a874c96071f3457fc06510cd2bb624b848495c303ac0d1443f83e610fa56cc0d503e6084a56bc0d503ee169c2bc8aa68a13018c0f988d489930e943d384c90a11235606988d504252b5606c85310a2e143c5648ad1890e13b2567c06501b207dc1c785a711ab167c2d185550ac22352564c07d094e29da560c1bb069d082604e8208828f051c6d4419d833e06740438d1694fb0e3c53e4abf87be))) (q (q (ReplayFast.packedGroup 6 0xe7420a841d149e148a123c39d048e24ac20a8a4e8b630064242c3a1074611be4e582bd144510b64e882bd1469104e557830d886a105415643058a0a02fc06384fb1af9089e28e82a50631006600c83050515013e18680d080330c1407985c506aa0d641ad841307f612141a083b3009e2d1400c80f3149e088c1ce842d1ae60342027c223003a013c113433f87f6293452082610455013e216833f1ae601c418c804f082a11ba113c227003a0e740198b908b5316c42ba85a90b8e0bfc164812b154500665448019045616de1308a6c890b17142098355090a0ba414c8b488abf2914523896503ae2922242c41305320d545a484130b8a0e6c16485c70c220fec26a84bd02a612141278348890b0fec1158015003201d4529446f890a0fa2209c35901e600741ce85b3162a292c209834107662e42216c00f00e1104e209801d01e60d542d98b15060a0e7c216846f016f02dc372446f84460cfc6b98319082a10d2216c23b01e6007458a8ab50559104e1828288867f104c25683e8860b03cc00e830506aa0a1419f829908de10b41d2839f13d111be19f829906da03cc00e842d06360e9406180bf018e0e7c50088330f4a01946d2855f0aaa0244217c1c9130d10b61a08d7517762c5219fc0f3003a17145b18b49045e2c641fd842d04c229c2182c33f01e62d8c1828396867f0f5400e85b301e600741cb8341086a06aa182c341177506ae14c8b1481e717140d5829901e60cfc217846f05222c1c18285b716150c1618283551b7e0f7416a45b78532118c1d2839f17ae17242e082c30b5b09ac52e446f867e03cc00e846e885f0cfc079801d085e11be1368d74885f06ac14c829b16210cfe19f825704d6298219fc1ab0532007419f85b316090cfe0d58463074a0e7c23740f38b8a06ac14c80f308420e8c1cf8b0d1616099c25a82e1085e0cfa079c1ab0b5a099c14885c505320a6c2108b0716220d546df83dd17d629ec0798a9a8b5b06ac14c801d0b662c322a1c3a107462822217cab3059106ae0d58421803a16ca0d5c1ab163217141f78421085b08ac00d8ab0884310841468b3a88430a5c13f8b4908462d745ed835507ba2fac4f38a8c87872cac0288a7e85ef0e941d083a3073e288411d89fa831314e41dd40f387de0bdc00b8173031217542ed85d70a7e15d43098a730a8603cc55e8b0515d2043c21041ab803a093c12f826b1aea297200ec5ad163a007209dc24714d20c14533401d8b5a171400e81ab08c610bc1e18a97074a0e7c54982c3088a1704301813a87870fac0d585b702360dc40d5846305220fac2b5856f0ada14fc2e38d931aee29cc219842d096a0f0c2e18b1f08222cba2e1c3cd07d636fc228813b09120b2457b45b788c60a6c554811b06e215bc2b68d931aee10b41e1813b15f510be2d685c5003a10bc00e85c5096a0c6c2d681ab08c6100c1d283a3073e16dc4ec8a29173227fa2dbc22d074a0e8c5018b9b145d10be0d58463074a0e7c217846f94e616dc2e182c2885f29a4530841184da08b20d5cab1079e0fac0d58ac316a506ae25a84110bb617642ba85fd15fa2a345388013023611bc535842f15c62bbc20681ab03222b1a57ec17309b229c2561c22d15620fac1368a711652004c08d8a731b8616f2556c00b00e110460c482e105ee2d240288a8c83130e8c1cf8188803b16b42018aad079617145b183a507462bf4536816f1aa610442b58ac30a7e345c082801d17c516b61e685c50b5a30f458c8291160e36fc5858bd70b9a15d454d8a5d1aa62bca535c11914d530f62d68b1118030a6c58c4bf585322d725f6c29716b92bd657a8dbf15ed279e17f89e696cb0d541468b368b5b17145b285ac93cf0e941d083a3073e27044f38a09142608ec1a082748b5b0a641f58ab1003608ac2d64be3846e2c922d6c2970b5908ae174822a8b5b0a345f1422b845616b41644be3879a2f6e5ae8b3b1b7e2d22164c3a1074611a41644b6596ca2c6414d829116222c1c1e68dbf16162f5c2e6857515360fac0958a7b00ea054c52e80131b112f5e23483a107460b3c020804516d301c453d442195ba108455b4b6584c20a645384b1d849e08b2559c5c70ba929ce1d283a31b81150e08c85428b8b2acc5eb8b1d074a0e7c6d98b6916ca08b4231824f058629cc1e385c497af0a645b4413d88e204f21e3c57506e104ee26d83f508a103b6085818701da000c2b583c702752f466b6810897770f541e6843a891b1224246447b88fe11ec29144c588ea11cc291412f898a0ddc26f403f807e04ba5dbc55d0b3a083a5d4c4a5065212fa5d1c23b05592e7603f84a50a62049c2cf85550ba6187c2f388f705da12ea181c07f06520c0a5cdc341173308ec13d45578aae35ea5cac21b154a043c5a64b8997122252495c247125610742914b918c6e10d25c4c8b7084a22d25bec1c7056d201e40381268c0b10ac3024a1983d61f3a4a8c813129a07c44c548f58fa2224c0f8887a90b707ac42d4809901225422d7c3f50b5d0fde1ff83f6831b06dc0c6414789a6051a327c0150c9d136600984d88fd712cc47a400980fa00223dac499087515ee0e281c70f690c961488cfe85470c74151832514310a8e15187ea823f047c2bd859e96731c5438f82c70e0d2b663038c3905ea0b7c629495d857a285a454c2bd05760abc4ff436186c2) (ReplayFast.packedGroup 6 0x32600e8085045614e42e280f3000204ec287824709162d8c06489c8848f0954153823b048635d421a82468277021411580010b8a0e941d1813b0492143c29c89f7146628bc22782ab076e0d545a4840b16a509260428001077504ee0428001077617141248489027602141158001003a0e941d1853913f20aac12ac5b304a909261d283a313ca08ac042813b000203cc2e28501018602fc27d83a3131a092429c8a0d14220af422789bf05560ab41db835506da2d8c5a9883b04de07dc58c8a71057216a432742498746263406180bf09f60ed41b68393107628443d681f70392092209dc0850002143c1dd408582760e8c1cf808505a608ec3dd85bb02760214169823b05a203cc19a834285a704ec2e2800104561084168825505510b4609d808507460e7c16982d1027600041d1839f05d10b4609d822b003a0e8c1cf822505a204ec04283a3073e0b4a168ca0b05a21c0421d42e98622282a169c23b141504ee00e85b302750b16053801082770e7c1d2822b000217144f4813b04ab095417982f105c22c441aa8b0a84ab2c3417482f916820d545a5413b87460e7c1d289f3045604ec16986f30dea021400082770482004209dc3a5073e0074000822b010a09f413b841513d21bcc37a830d06d6029c09d424785ee2d3a09dc2ff0b890216000801d074a0e7c04289b704aa0e7c1d28085136e04ec00080f3082a2d3c1348a6c82770e7c1d28085136e000400e85c5027628041cf83a5136e27a46ba833116820ba4586413b800200741628d750a4204ec1308b0c810b08ac00e839f010a089419f82d1048e1b942d8c5970876090c2bac3e9050a172a21dc5970559091e000801d048e09566ba825184aa2c341288b2284ab095412e8b04848f00746ba848b08760cfa042c3a3073e021412345438a422c341308a688a4309a412e8a5c810b08ac0008311010a1474237c517054a24a418a408580020c442908085048a08840088001003a0e7c37286511aea1c9c2378b5516191486000831104860884115801d073e0c5425685cb050a0fa46ba86e509160004188843b8486007421d43118622147415644ef9afe084a268c07b0425122e00080f3091508ae000822b077614e41cc83b689172d3c12e8b1484570e841cf822b085911be12e829916a50bde1798b1484570e7c1d083a513f60bdc00ac2a9055a11241454001873e08ac00a83a100020e944fd82a905ee10b2115c00101e6171411584d108de122c154446f800208ac15484d108de03cc2e2827104da2c5417c8b6516b1134611580010b960004079801d1aea2abc0d544cf81521de217fc39f074a20cc3d282ff00ca2da2115c01501e611bc1cf83a510660e7c1d2831b0f4a0194500842f045512161d0839f142511be00e8001002a11bc242839f12ba270a242c3a507420e7c4f4870114261c0c11d85cb150e0b442cb446f802a081e1d1839f14150056103831b01e60e841d18015144a150c3dc884700ca08ac0e48996859314e46cd40158002005421082c9160e0a5c59842c9851a0a3c58841ab966e0a3458a40158356081c2e2801500020aa413680f30b8a09c42458b65162906ae1038001003a0e941d182c9076612141c98d7508de06ac4f2446f899e1714244846e899f0e941d181ab13ed11be1d283a3035627e2164c00105920f0e31883b88593081c1d283a3059226ca103c207068200746ba80010b8a11bc17fc2e9051a0bfc1e1446f80022c1c1488b1884532a1c153420786820c6c0798229040d0c3626784d107d108a6186831b01e614141d280bf04520e4c237852113061e7c4f784ef105d1486000830d003a0d046ba83b3035706ac15544ef83922d9a0d5c0f3003a0e7428b8521172206ac5b1446f857a286a186c0f306360d04103801d1aea03cc00e83a5057a27ac277830d0771081e10389c6861b143c18642078a0a02fc27d8793040e25da117c44f16b9000600080f3045e2d64237801d046108be117829705360f9c58c422f803a08bc000856797ea2c42277cb5908df0a5c58a434387460e7c4cc8505017e13ec1034305899613ba164c3a3074a08de15e89f48457141405f80c709f6159a114c31b0a0a0e8405f84fb142a1ebc4c782078392201a07acb2504a22c5200cc02d01e9000600c85c50686000400a40f583960c1200ac3a507460e7c4f9839313ca27dc24489f8800308a42e2801d01e60d0c1aa85b1045e122c127827f074a0e8c14280011616299c5908015004208dc2de857515ea03d455140018b8a03cc114834306aa122c00e85b1045e0d641278019073a081c00085b90a8e0b241748a4b086e18dc1d98344840f2c142378a6080030e941d18207046e0ef40008021045629722d8c48b0b6609e2245c24f04da09c45368b15168a11be00a83fb04550d0e114801901e617141d283a1073a0e8c4f88543144a1ee4244848b144e246c4238065004a0ab41388a4f151e2a22114c01907420e8c114846e867f0e8c1cf8247867e2732114c247003200741d283a31aea0d0c4f289b304522c1412c8a5c868700641238355003a35d42e283a3055a0d0c4df82bd14190d0e1a1829916160bb45508a7a86872c641748b48848f00642d8824706850cfe15e8a28848f0d6c1ac8355003203cc00e85c5073a0ecc6ba8247054a170c12580d114960cfc00a8a408b87)) (q (ReplayFast.packedGroup 6 0x5e424d847708ce162c0d48153045e007424385050a020e8427d83a3050a0e2c425844f09be2d24571863300920eec30f82cf06361d0425d85cd036e163409e42e98c66187c55342b983622b5a142c28502f20004169849b08ee06a400e84870a02030c05f84fb07460ae458b82f503e2051c4a742b98002121c15c82f8850b05e42d9801d000205e424d83dd07420e8c511844f16320a341458b3a82f3000420082d3003a0e8c0bc884f1096113c5b184270fb105e6174828500021014169801d073a0e8c0bc87c104ea0194547833082f3000420281a9090e140406180bf09f60e8c09d835506b60d6417c8b1700ca0bd419881f102f2078c4a742f98a02030c05f84fb07461e143de81f7089e0be453e42e985a600741d083a3144e265c58b87b8850b0bfc000422f803a0e8c1cf828505d208bc424431185fe126a117c3a3073e28b41c783a3073e28b41178a2885d30e6c142c01d050a172c1d1839f0742288409d88490002132c38887130b2e367423b891d06d601a4053807306610a161d1839f003a00044248285080a1004203891d00d201d4198428587420e7c1d1801d14420004188835b1092132c18b83310b1202b40f1896b050a24740f68af305322c02142c3a1073e0e8c51082850e221c4c00084971b3a0ba41f44317873e0e8c00e831710910ba61d0839f07462884174841d05590cc60008a8d0532162453d431187420e7c1d1831114410c5e03287ba8623132c278430f81520c3626981e285f32d241758b1885a700742dd801d05a6000205cc1bb01710bce51287bf133a21341c982d114650b4e1d083a3144a366c1d1884d0f7e121c28080c3017e13ec51982f503ee2672168c1f705e909561d0839f146d094616882d28487049c2bc84b8844f00045a5829705e62c3200ec25504a2090c00e8349000208ec15482ad044e0f4c1f28025093d089e111800105f2089c23b83550b2e0bfe20282a485f3088c6b942b98b12000212ac2510002095411d82a905720bce202823085730e6c152c2b90acd095612a82518486007418d80010682362c12882f301e60a94156830b05d30ae417442a5844600040d481531b160a9407a895305720be424d83eb07a60bfc5ae835505ed0bfe00084870a0a02fc06384fb053209745828b15153620a43cc8a7300ca29dc2de81cb14c50be6111800107ca11dc17bcd73044d0bd61c785ab0c5d0bce164824284a3090c6cd801d00020d046c5825105730a5c6004251803a090c12880010682362c15c82f3055a03d44a9882b13be1e6c12e806515422a32179c30b054a340215cc01d0486094400083411b160ae4156830b05d309d41ce852306b2159a15cc0011b16140406180bf09f603d4415879b13c6257c03281f112a6277c12e82b884eb292c14c8a5084a300041a08d8b01e5090e121801d0742094413a85cb05521174110823b05d209be13789d485d30c6c1d082e902760af438e83e885d30e84174427584a2007400083a1073e088c13a834104761c641568597080a100413c42758002362c00e831b074209d44ea82e98f2a0bbc17442f18802126a177c1c912f10ba61d089d50002121c28280bf018e13ec53b80651049090e22f8243055909d607a82ad048609d207ac001054a254c07a825f04ae2c12169c5b7162909d613a82d184be16b213ac00104ea188458a4275800209843108a6c84ab0d2400e425184aa0942137c2bd147509561ee828a84a3000423b8479079e007418d84870a0a14041d080bf018e13ec2e582a904762abc0d5825113a6118c3ca89d504aa12ec3a6861d121217cc19989d70716137a12ac1a5036e313449d425184de094412a426f879e2abc0d5826b14e106ae1e78d75035509461e78d74803b00041d0839f003a09bc1288477062208ec1dd842c84a3147427c8001062e08ec1528d8b04a204ec2cb426f803a0ab411d826e845708ac5868267162909be0008d8b07760e841cf854313a109461d085430dc5032658c8b5305ea0b7c5468beb1691007600e85cb055a08ec1288d75010a00742e582ad0476094400082990b960ab411d8d750486088c1ce8a4b019203a406f80eb159a2adc54d8add088a0fe41378b0b061e0d7c291426f873a292c26283a1074608742388049059e151c1e4840d093e126c3da8b1484a300042028401010a09445868b1504ce118c51542518002101414c808596322d4c16f82ef16920d545ae401d80020e7c042801d080a100409d8355054a0ed4128827513b209745f68b1884bb0a642318b14803b000404284770a3a13e422e845f003a0fa2115c25f04ba2d3a09dc001080a03ce12a8b3b051a2c62042c51d08de0c4200ec5b30776117c000839f016e08ec688827480030004042801d0775032618685230b9612b414283e8803b021400083b7010a007429c80f30a0e0e9405f813b130627bc4f5882f089e032209dc22b010a0db400e85390b8a0e9406184fb04de04ec227898b107200d40f481e512c504ee1d285c5010a14e400e826f01e604ec4c58a07115a141c05f81c7113504ee1d285c5010a14e400e826f01e604ea137ca050912280a12ac29105322c1a09dc507074a02fc244844f131220dc064c1f70c19007609d801d049235d409d80c90493143c5d140c9803a000409d850d09f2091c21a80c8848f0f5c1ed82430875) (q (ReplayFast.packedGroup 6 0x2b401d849b03520db405b80f313622c9c4f681f703920b2a079c2d105ea051c4a840b793de281c4c581c9016d032600083a309f602fc06183a50a02121c00e804f010a02b411b89b2815b0d044fc883113ca1e841688984810b00042c48085003a0a1c07940858076013c056801d000214041d280c3017e13ec1d180c901ea261441889f913ca121c04240f5800211cc23b847507ba007418a80cb05120daa064c04f045602b629c83930769021616887a0809f0e7c1d2801d106600ec00080850f4a0e941cf89e914020e8c4f984870a0a02fc06384fb00ca02dc19a81a5009e2a144a080ad189902de032833514ed02161cf83a5090e141405f80c709f60c6c4f48a010f4a01942178a76809f06cc453403b82760f34144801d81ea00ec10380010802101400e81ab04920324027839f13b202dc12e8085138502de09d803b81ea007428681ab09f20924064804f0076143c1cf8247016e15d20d5c1ab074603241cf87110e26013c01d801d0a1e28a415e823d139906ae06483a3073e0004202804f01ea04ec505808505320c7458640f5803a0324287834917460d12064c03b003a000429c80c907660c42064c0c9009e007429c803b00020e8c24d8405080204ec07a8a111462097404240f580020a941aa84870a02030c05f84fb074606ac042844f0532212c4cd8b0b161a07dc1718a7c8193013c00e853900760004124849b1b16081c06489c713be278c227808502750326000803b003a14e4027849b0492362c06482a5040e000420084870a0202fc27d836d027603d44e48977104607dc16540c9800200ec00e8539009e126c1248207000210046c5813b054a0d546a380f5127206c44bb404f803a089c29c803b0002126c202804f07660a92027c01d0192013c1d083a3040e0b3c12482ef0f29089e1cf8226819300741d083a3073e0324510822904922742114c0c9009e0e841cf82291342090c51a4229809e08a431185f50192141c1d084fb073e276c51a42298002121c28284fb0976099c25c40c9809e0e8c1d080c91446265c1218001045e10045b184271175032600e83a1019208a412489d28453007429c803b0002126c000840508020942064c01d0a72013c01d8001090e14141d084fb01920c6c1a084bb0936189c20284010b4a08a41288978845302fc27d812681930074027803b00020e84124822912f208bc202824301922702121c001090e141405f84fb08c6090a117c01d0a7200ec115c49b000108a600e8539007608a4000404f809e0e841d18a24809f095401d801d00020e8429c804f04922754114c2070935013e1d08a3b06820af44ea403b803a143c00084870742013c114853904560c6c01d82ad047609bc114822b0002121c00e8479009e14e418d803b074208bc0d28c4d050a07240d88774850b1e1c0db8932845f00741148539000208ac243804f063600ec28782ad04760e8411789a3057a25e201dc505074202fc27d83a3144e265c51282d305fe00ea115c04f04560a12169c3a1074607dc42342cb89c235e45a3428587460e8451289970f720bfc1d183a1050a0cd45044285800208be2438505017e13ec165422b803a08a429c804f000211dc1e783d70a1e0ab411d8d47086a0edc1b6822f1b1608aa117c001090e141428083a109f627044ea89d313ae24ec3ca81b7066a12ec5a7861d08c62f72114c39f009e089e1d0801d0a1e0e8c51082ad047610b2027c00108ee0074287850b0a1a0e8c1cf85cb009e0d9c065822f04520c541138a0b10920e345a182df0b122c42114c01d0a1e00040278229055908be00e850f0002013c15683b704530a941368d8a809f007400084eb073600741d9801d000213ac027850f0b96000424385010742030c05f84fb074606ac1798229000211dc2438589045e0cd414c8b0c845f0e8c3e082f90e8108a62c4808483570e8c5088a0d131a20ec22781f71601013e00e800108ee0f941f1850f0a1a0ab40278d73062903d60008d8b0456021414c825d14562c32027c3b304760d2200ec39f003a013c07a8229079e08bc154823b0b96270c50b8aaf035610a4459422f809e00741d0839f14260004114847707ca0f8c07a804f003a0bdc117427580c6244a117c47308f20e741cf84c51a02157a114c0f5009e00741cf822f04521c042d8839f009e007400080f5080a100450b82bd138608ec13c4229844a088c1108228845f013c00e8484840f00042028401045503d6027801d040d013e02783b906da007400084870a0a14041d084fb074628241c98a11141a113c26f86330776187c3d68a0f063612ec0e588ae809f0eec00e83a106360d0402787af1382285400c88b0809f0d0418d83b906da007400084870a0a140427d8393009e208c3c989c7139203d40e5889481eb12ec30e85f309c207dc4bb401988560062027c341077203d400083411b160e741558275055a0d6c02740f58002362c07a80f282f3362c152401d82f208bc169801d07420e8c142831707260b3a18bc3b9045d0bfe1d083a3059f265c0e487b8850b05e4117801d07420e8c14282c9132d0a1628282d309f60004243801d045e05e414284bb0c4e169405f8126850b0e841d1831b066a0ed41c987b882f30e8c0bc801d109e0b4c00084870a0a02fc06384fb0f820cd40328a770392267a0bcc00105a6) (ReplayFast.packedGroup 6 0x21120d8c91903ee1fba06ec0d90aae179a040c4ab01010286163830101821852042c4a7036212ea006c0dd010a089411180a10d9a133c38f837505f2095433e809f040a1c9416886f70502003410f8b390e2a0d342f085d311ee195210fc341055e1ba2102c08505620b4437b4085843e088411182a9010a0bbc13c82b30db90376383822104460acc18a40a181ba0284337412d8522348a050c2f901ba0284096838b0a4e09541378663059a06c4174892e825b0a94110822500de02841c582f90a4e131c06e82050ce60e8c0968569062219f2152c2f901ba09ba096c5270c5a24bc16640a181ba028434140dd814203741c8838d0e1d037617c809d059a14c40f4803481430be412a80a1059604b41b682a501ba0b3406a81e9038e041c15c8725084e20f206ec0a1025a0db416581d504aa0372152c0a1059619e4110822305620c4a124c0d91af5028615285390772092433e836d05fe0be416681e90a62028401a82cc84930db417f82f90442088c29682e304920c5c2298455054e1bb2124c2f9044208941244317840a088411184c9062b0aa437642e385f214b41b682ff040a088411182e304de0c442648313855219aa188c2210446114c22a82a70cd50b8e166822104460aa40f480d506da0bfc17c85590ab615742ee859d0f4e17dc5a381b105c50bfe38f822104460aa415986f081030b1c0404249894a129c12442a585a20bfc152845508b61aaa152c2a506220ac438d43118562081417c82b917e61c0a17fc6f5057e1bda17cc72d0442088c15482b30df10bd60df81cb069d0ae61108225094a129c15c42f3839202f2176c1f11a950b8e11082250d7201bc377426f8442089425284a704dd0956171825505e60b8e18d82ed05c613e428683b50ca60bd439442ef843e08842f442e385c60bb617682ee85ef07dc09442e3863613e428a8223044a088418980cb06d60b8c1cb42f3865e0bda176c2f305d90bd619a82f485ef0cb432b42f58e160cec381407b83ee1fe403d890085df1bf41f183d107be0f64177871685e70ca418f864a85df0cd42e742ed8e160c8432b425584aa192a171c31b09f214341dd424781aa027c05942438b2a18f2067c0cf0a4504761238242801b087c110860b12de047400682e305da0bbc3478ce3021a3282177c68f0236045463242e392de1a3c1768924823b047417142ed92de0bb208ec96f0442089403786e1023a0b3432486eb01b22e7436f411d8d1e0f441ec8117023a10e465042ed87a20f6421c42e3843e088c5e98bdf05262fba16fcc5505d6358a169c51509d90b46110822305510b3e18d8ad8859b088411186d905660aa436942cb872604b20cdc19b02b50ae6360806f0e250a9615287290a661cb2152c52d0a5e1c92142c0890cb6137420c426f8cc601bc339412d84460894096425d828205fa12ac33b0e15094618d835284931aec03786fc848f07dc0bc424382f2203c6d64159986a32240b98d3e82af055c0b7815a82af055c602815917ed055e0ab817118e508f66118d0505d6344a11cc14103a508de0f5892c8387070c432420787fe081a117ca5b0e8a01a43b5422b903608ac40581f712e108ae0f4885a84530a646b242278ec20fdc64883ed191d081e00d848083c707e44ab41cf85320a446a241b3896629d20d5c44b06b20a2a0d4c47b05b5066e0ae816f02e6303a0adc19b02b605b4678419b986e0554609414783d218a209fcaf9027e000c2c4814682f31fa440781ef1001051e0a38a8302f2082c5ab8171154a005c1fe819b1b1215c42f88b5109b616bc47c8b3f1b6e2b7c0eb8ad28337146c28984ec828f051c5524149881a0ec20a3c20b02f208340a48adf02aa051a0c3ca630c2d05e657c819b16ae05e456f8db7167e054c09f800316a2136c0d48a83154a11a417681868353361c52f419b827e000c202823116a20a44596418787fa005c6c0849282f32a940a9814795f22b4c0eb813f0006086c28d820b0a262d442d983f9088a162420184ed16ae2d345ca846b09b610343688490827f0a645a8413d88fa054209dc13b0f860acc3d2413b856208e209cc0cb03c504a6295809f06fe00d207ac01f07e209942a440f3984a0bac68340ef81f21812076c0d90bd90126024813c81930ffc1f98d04818f071c43e40c38f8e07144d540bf817e0c7c19a87c0817f284419487b6816f0f541e68436810b0f641e88436809f0f6c1e98436800f193408287ea800b050c0cd400395e22b2c00181d70009000e0018005805e2b6a001c1cf02a62a6410d80051b722b9c085818701de0efc0014005839e054c54c821b0ad6161c002800715cd00160c380ed000a04e2003c56b153e161c2be81cf02a604a4019800702f604fc2358b1a808b08d4599829116bd00ee1fe84d70979007602282ed08d20b3200cc5df0ba100061d28001003a0e84042804f074627c41a089b5063627f43d180191149000601d804f000202b629c83b8800300ec0278085003a00042438501074a030c05f84fb074602b40bc403b8002013c1d184fb017e030c1d28501090e00740428393015a0c6c01d88210e7a20dc00c87d48077013c0428393019200041d28505003a0c6c01d858b016e1e7c3d587a90f022b5c15c81a5189a1dca05bc001009e0e4c1d184fb018e02fc06183a50a021414243801d010a))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc10d80d1026a09ba15ac2b5170609ac64742b584be09845c542a7856a074a152ccfd02e63052018c01f081a00c20b5c16b19150a7611a810883ff0ff400b81fe852b0fe41fe8c5a85270d8c067411f823e049a0d4c4cb01550296052801080bb020c02e419b83ca016a0afc19b02be2fea011c02301a1011602281a8827b011409e428f808a0b5a137c04517a109560228636846f011423e4055808a015211ac04508350136022804c842f011429140d1808a0342108c065066a23420ddc0d503d213446a6403581aa07cc5db8034835b011423d82dc81d703ac4744045883e06ec2a78b0f035a0a7402242058ada35dc54841fb84ee105421b41ef926a068a0ebc3c70c0100e60eb803883b3109421487e08333066441641bb874e0eac15141ad846a0a6c1478b3c8177071c21380ba8333200c408418b83f61cdc0f58738814318d42cc86330ba602820c3c0a909a62aea0afcc8b02be31c20bdc38706a504661fe81690232061c10b415b87b6105c20a814780520042040c433077a10c200cc0190101003600682c4826f003443a4135801a1282099c00d1ae500460068010824700341f4412183ee02f4087cd7904a900262368008819f033406741078a5608da06dc53101b50016041800481d70ebc67640e783e2158a004c0e70011037e4548d8e81b7072420440b981b202e2059c1c901b501ee0dd850880d7046c55540438236152a01bc1e703dd00d606a843e804314c4260400f809e00d4074800f08321962007c0350cce0084075800f0ee200d4332853901d219ec32c8113034a190c06c8043006e19a2021c429005a0a9201bc3bb068219b433f831b173a19c201ac035004203ac0078771006e1a1c345869901aa051c2d18561013a14e41dc836d0d2202cc0328644806f00d400780eb0ee21a1c0f4868a806b00840078539074e03ac3b883d301d201ac01a8025009e0b241dc8113113216cc0c584e902f600cc06885230332074201ac0350d8e07cc358403583d207b4359402184de084401080eb001e1dc40ad804301d6003c3b8802102b607a40d64021820e008401a82bf0d8500d60108205006a0844010403581d603a401b8cb5021e0764010853719a60a6c15f80350cf500de010803700f603e429b8659070e147a010c1070d7e043c03d80eb001e1dc436481210246190426a80e90d2a03e465a8c5f19a604dc09a813317260fe403d80f901be046c0098d890ad615bc29e85651b2600f40108459095211443bd8585081d041e083826f8daa19dc391853501d6003c3b886c90a3e0e3438041078422041c1c38042820f09bc083410f821e1b54108c2bf0dad043e108810f03d2010c33b410f821e1a541538ba0821f31bc0748cab07a60f6c149810f086e33aa149c2bf0d310846075800f0ee21b24102c0eb001e1dc40d6c2bf0d9500de03d80f90d15003e00780370d6a01ac32c4129865e0d4a021c2bf0cf500de01b800f0d6a01ac34580430d0d01ae1e980e907b610dc20c4043872214ac6c84037801e1ad43678037013a1b6c3978535006900de1c6870c801f03ac10281e103be0adc261850b0132003c36d869b0d8a1c8434081ad01aa00dc035804306a101ae2f285a5024e14c4398403780f6003c34d82b70d8a03e436d81ad01d6077c3408099006e07cc148806a80870db41b983b90e5500de06a80e9041e334c2d18561052a02d2007c2b700f604a4108829301f20b3433381ad001e199c0fa865f040a0b2c1cc80eb01d232ec6588c67198601ac222803709b6010c673817b1811003e0fa807b040a03e415c820503aa0f94075800f01d2337c6318caf19720fe4222803905b6336a165c2cb0ce90b3603d812904220adc14980f903f20b34035c20503aa0f4c0748c6b19660ae466f84470afa15ac2d9806b19b10b360fb844f0dad0ae61f0828a807311c454e803885271adc0fb866084231a2c0fb8658825301ec094821101f20a4a094c2b7040a1adc35e81290cc108461088293840a1a2c34981290cb1084610280eb03c2130c0ef80e901320f4c15c86670cea14ac0d682110b4616742cc85f30596138c31c82930b66332a165c3770cd90ae610282b9071e0dfc37f42b981d2333c1028398856f03ac07481e103be145449142a781d232ac0868c6e854b03ac152428182223192137c0eb01d206cc191415b8cee07a436440bb8ffe183c1004019803217da03dc65d00f609bc34f82a70d421aa429a80eb01aa056c0f4818102fe017c0d280ba82b71a74140807b04de1a7c350869d03e603543548535057202ee10985a30ac235341b6807b054e1aa415f837d0d4e1a9429c830480f70a9c35086af0cba07dc05d869d056e168c2cd85610b2601ec35282050d3e18f4166805f02be056a03dc6a1013e0dfc03d864681771abc350865d03ee035415380eb059602ec2d185610302017c166869f040a1a941bf8246859b1a841c88d4c85970a9c07581a502fd0ae635081bb0c8d0ade35089010c8d0a9e35484870d5a1a8c32386a101b2072419a82b70d090a965d281d717550a06031864682b703ac0ad8c8a840b02a4102426f81d61dc212ac4e709ee1392048c4a700fa15542c8861f0122063425d805f0c3108965d4854d0605088e61c8607059e0b7a110c379071e0e1451c421f83e2240a102c0eb061906c60d881f503e6) (ReplayFast.packedGroup 6 0xdc412d820483eb07d40fc81f710c907d63e681f50fa10b4e28682d284ab13ac2748255086d0cce19980d0829b2eb45d384db175d033e067814c87130e245d1439381b20ca425281c907890c9e03f83270e110e26287835386820eea189c9d906a625f2121c2430bd504be097831286f70ddc416429d842e065c14e437787220dec41243738f320afc3cb436b86e63202120c24106d50dce665861b177d0dbe415897f13aa0bdc4f1436b826600a2199c30905710c7e6d88da6863327ac1588a16861b1334182c53909d9007e00f8bb081d703ac48f41d983b21f4c41584271051079e5c486fb03cd0b461688c928033006443342fb96f2046c60142d795c20c32162c2b313590a96438885484fb20a415f882684df35441358bd884cf115c133426986b60a1a126c3fd0bf100e62228038846b0dac24142218ba60bec18141dd80520b120dbc41d049902861a787fb0fe21fcc3f78527091a1294050415f82be0f22097c1dd025e231a073c39101cd05ae0db816a83fb2db4619811b17f507ee64385511a5d078e603810d16e1037e45480de836f0e1c0f1417183920dca048c1b701210556074826e8073055401c416b83fa088411a4169847e0ab20b2c04b0631058e099834482c305a40b0816302d62fea0b1c16502c630120b4c2a506de31fc0b88bf882cf07ec13e416182ce05840b48c3680330f4400c415f82be22f4190875c82bf0c7c0af4267884e0b5a0f1c39103c5045e08b826704d22f220f8cc31190a05cc69c41e7938a109c4e341e182820e240f041e386fa28e20eec305062507560ea89c106fa208a0eac375071a20920ccc175061d037e06f82bf0bdd06560f387ce811b023407240cf832606540ee80cf01a105e60cc8333072607540f88198823b25f44f081f7105100de0f18179023a00da0f1c11d03c605e2167c2cf045504f6029813c85af14b430482d683bb03440ee838280332184431886910d60dd400c4361871a0e2c3f14333866626020f7c38b071a20b2091c12303dd0c4e18988b283bf05040e8405b83ca016c0f081df08fe242a11ac85706ee2142105c05906c1072e1da8842838f07941cc414d841605320cdc19b1b6906a60e3898903960f02080c103046a133407b821b020604041658235001606a21ecc8630f9a07a4432412d853204b2097c38f0fb90286050812e874b0a6461a4331874a0cc21ebcc9d05d6300a079c0f31a290f566828bb3023631da1e8c34f063e21a21e4c8af0eaa0ca445b436786ce15ec3c181cb13250f1e5e58299177d0f060e38780877f0d440e582de877b05fc52b818286bf16240c1432586be0c9468342df83160b7c3c781e90ef90d464b983508757002c1d543b5865220ea18ec5d3060608cc13d428185320c72045c28101150ec62018934875702ac011419d833a23c21d3c05302a10e8e0828276862b12541e0848e85030c54140439f8d2e31fa140c281170d0a961528c748707014c0a74301866e08ac1d1842706a10886110838306010d461cf895503e226ba0d8c1b106a223f21d2c3a5130207e440843a583ea07cc416421f83ee087a1d1c3370456109c4b943a1856627a20afc3350ead055e0ab815e873f25cc40e400d801a0e620a2c145187504e60a0813903410dae15d89ba86770aa4156845d0b010b3e15f8808858b00341b542938a3a0b3a029c0530675011614980448417015c029820b0295070e0e1828a856f1e4c48380631045070e22482b68127018c04941bd837206f40e181c91581070e0e18890818f083416240c38e86031c06142f19b620bc21cec88b117207dc3eb439383ee252a0ecc1d910b210ac3ef42ef85de1d421c4c51503410e0609181368423034c10840a186ee02821b9c0d906e50216298808486ab0d546cc423581ee08d21b9c31f17390dbe0b6816f184d0d7e14c828d1a1d0cfe1b7833e813b02743fc435986b20d7c0fa81f70fe90d8e0cf8ab902690b8e171836286df0a5c14d8d0686cf22dc44581c90ea9071e0e381c50f510b8e17181c50396269a1b1c88d118a07243ac435f91fe07e440c435990ae26a40f9892686a326540fc8814869b021c0084137957204da1a1ccfb053233d219fcd210532340a19dc05701a10ce63e9889f03ee221a19bc33711ea07dc0f48884866f1f8c50c87d0843f035429584ee83c7087c4794037806e078a199c1e912c10cc63f688fb03ee2432022c05500890cb607c832c822f2f141358d3282230cc408b811118bd0cc65c0810b17250cb668d803e8647086c191811102162952191c21b14b2043454a431d98c22eca18bc57f1b110c5608b810b172d08d610d823485df0bbc3bf81c70f3500c61f7803086270e243eb422385b2088a188ccf7176231d40218cf8861b083409a801101a2015c0d14305870a0e0c3f142f5838222cc1c687dc83830e1c1c087d683730bd418281b903821e32182c34f0396071c3b2420b84160342180c36f10a506860d0823903450bfe026807085f304d40e84031822a00c204bc09717090bbe0e581c512fd0ba6007801085c71f143c441bd8e961d3c0de875c85bf062c3a442dd80c60d3a16bc52d097d0b461fd83ff1b3e32a2167c515089a048a166c3390f8e1e6419b87c2845f296c11787b28597008c08042c58246085a15cc0550bfd048e25884af02450ade225821684df)) (q (ReplayFast.packedGroup 6 0x1be3ae82dd0fc101a6099862a80bb113c0df40598692006202ac529089e039a029c08d0431011603482b680870d241958018806f01d42da8254805f01d412a4029927e0afc49e40198a820d2c2d9401780b6315a009c5310a5628fa001c0130b12000a009c4110b6616241e98231128e06041538053069a0742001c075003213cc00180290b660f34145822d07ce104418d8017022a04fc01b8013068200bc021848d008a35a41c780a080871fec032876e8027045400984f30b660f3414583eb02d636242b5853f0086357c6ac80fd1acd010e148805b0086355201bc02f02da05cc01b8158802f13cc02a81b103e20a6c00b40558fde246448882f711f900a62d983cf04b60b6c184805901a100660018397076608b41a08399046216cc6c3858907ce104418284cd05a62f3c00c81830302008c09e80fb00520b5a00ccbcf00aa0c1426682d3042e074c1b18101003101560a980cf02c100be017808100aa016c231829117fa2dc40fc8c4280ab312c6018c5716f231140b7826301f9011602d829108c632646ab81f917c900de1488d2c8047060c0c0805303260542001c045046216cc1e983cd0796361c2c483e70822000c065858106ae0d7405481dd0206245c10b815703a6067c0de82d3006e0c42001c3e70b1216cc1e5823100aa0f4c00180230021000e6c380d1046216cc1e9858907ce079409a800300dd01560058055014e014c02e830f021201be0ab8181039a038c0898194808b08b40f2800f082216cc2c483cb079a13cc022806f068a0ee4285850f04a60d92037c13300de069c0818146808b0f3c092820d04160aa41a0830708c214ec0224017802e34fa08dc11b06fa0dea08dc37713ad005e6448d3b1796046c69b80170101038e040841901c503fe102875a802f322400b8d3080db15dc2c3806d01fd09b64f787ab066a281a12ac283182e309412a858904d90a0e14c8c2484db16cc2018c2302c2060c231891484ab09541418589005d09561418255183a0a6c61080cd0522306a12acbf9045a0b8460f827304da308c5b5825518310a0e14c8c1680d30a0c034873a851f13a4275819c80d3019403487668507019403387ec83ff228444488ab0ea605c4451403b8156034200ec0131b45005e00b81ff0ae6154c2b585c702e600ec00e837f1b0907b618d83ba832b0f640ca87d103da21ea0cac1f3032905de0bb81d28193044c06440018002342213ac0010a89099669084631a3d033e067815684c7144426c425b9b0e0b520d5c5170356172a00cc1130031096624383928043235c42f875f038a238c12485a10bea167c30f853501b20964470825b11ca109c5be8ba9097e008446f850311a6119413188d906a60d044988539020a239c26d8ad484c70af4471425b91ca1d7c471833d0652236446f83890566237212cc2bf11c5095e3d88275107d06fe29482c0812700b40df8092813b07b404e425588c607e209fcbe7005e04fc5ba400380060e9a126c00304a9033e00180ce8463000c17f421b80060a7209ec0030279085e00183828387000c0e140538006014a106c003057107f600182ca8047000c01141ad800606b20e7c003051d072e00183ac834f000c1d4405580060152026c00300990676001821681a3000c068412580060cca078c3810bc502160c6861901090206078808118660e946148403046103c661a82911859020621181fd186a118c5b6826b17f6004c1d28c290b1200bc07881250ada30ac6bb8081096a104461740f5834e06740e280f4833b069c06c87f70a6a35ec07a87e50b3e168422b861f0bea067415e8331069e109c1598465089e243c5d483891241069e3b781f70e69067615f835881db1ccc034874a806703b42f340039b720674001835f006506760ce80330a36144c141419d841a347419181a701ea2b920aac321146500ce00180328257072c19083351099043620b819c81471ddc13580a2818b160c2c780c4803f2ec463a8cbd003e33f4086824c819b0d542d9403987f200e202dc291053635740e780cd189216246b083f5166a08b42d98c95049e0f2c0b9812b17c215c4694861b0be233742d78d5b1a2e055402d83570755033659a82fe808b03340224207801e096a0fac319057e0e820ebc2a5057e0ac441a417f82fe342c12c8bb882ff095c1358bb4827f0b945b941158886045460282e7193d045617282fd17fd04460888ac881eb07d4449887303e61f8a071cb030e95028e5bb825f16dd00be62d80f5005e2dec05180e3181a045460240a39b7600be5bd802f01463162017cc59027e00bc623413f98b207e4602402f980a04140174115849e0a541ca40e38762038a07ac2991881038e620829918b5028e2318c5a805f303408a840d18b6075c07140038006028c017820d00ea07440bf40a3841a08b42d98075049e0fac0a981d10bc603d454a4003958a04fc0518aeb0b12000c171826514b104fe10681d1040e04fc10d85890006371c1318ac514b1098e1ff82630729081e1f380a30006371c21e831f07fe093c0a980f58436083430d85e314b103260648b7f18f631dc07a8c5c819303241038bb3072a32fa171c21b152a29645328394803f007c65e423785c60afc06140cf846e033a12dc0a511dd018e0318a810f99018e0318afe8413034c104420585661d4a0fcc3f30236) (ReplayFast.packedGroup 6 0xde1cd833e80430084011c001046d008600f8023004100ce07c809c8047003c0008947093216cc19f8325072e0d6c068816302cd0086000803b057e048a00fc2ef0002010a003c26f04be23b2002c39905160f0a000c001020a001400e8047126a0ec40098231128e05840de803701ea0d0a002c001020a10f400280b3013605fc53780c31b1606f412e808c800b00040748085020a0bbc002833b04d208b41924005887a00cc1778d71015a09941168339052e0f52000c007000200142f1807b04620954031894702fa011c2c4819b0101001603d87eb026e143428e84af0776024c01783470566007c0de8005004203fc0e4803e804305a4174401f80f60d1c159800303fe08c41568271010100061b38007003e222c00085350eaa1f5c15e80e7017203244338589128d007e01083e7003e0b241928023050e0a2c13883cd082500860c4801f8002001c15e8047073a007a003c113008e001c0dc85e3030600140384007822626e400383e70501001e4dc81890116013c003802109b60442010c0bf0f96055450f4007822610f44dc804f0222136c02b83bb0a4a062404580070712178c136809501b200840938949065a23aa04ac2b30f91008619a80d9000200844a28127018a166a02bc9b90312022c027811109b626543c78335135d013e0898047009e2ef404a8b8e809f1a5c027404997020f1c6d983c717962e84222805b07e6038414d8291178e2f04066858900062f0c5e68bc5022e087423482e1096a04645d88049083205245c94049979a016c1f980db030a06445d3815d00ae012206dcbcb05322efc24e8077803a08b2019c9df12fa14c4414806f00021e641778a4300ca05c40198255139e01f449f84b7189901be4be879913be036c4f0806f10520b244e9809f00020de403280d3034a06d42d18561016101be3cc89d900020694037807681b725f43cc80d90a56135408e82150b461584414800101970e3c53c40c380060622060c30b036d02ce08285e8814f353c1358bd4811f098412f829717e1020e15d8082810303cc231823c80b708c4040808f014e34ec14d8d350b1234f402d80cd03f5023e05380031a662f2404782310101029e69d82991a4902760d7818e813736ec0018116812b042c5cf40938fd60b643b685fe810b034409a81fc80eb041431f801c807701d412a803b04ad020e4d28a3d03921f0a03bc9d9065e0c4a034c2fb18ad019e1688047044d0146038805102ca0d1202bc4f500ad018600d8d8880af36540a68314809f1a341cf404780ae013c0234057806204246d9833e808f00c420080b7126a03c201fc1a9111100ee3b4806500ce1fd2018c00f080205dc49a8437082a0744053808701060042016c3f9062d008e00a8286802700b40e983cf002600c4011814e80630b4c086402d806200b40c04031802603ec1e7802301da053c48b802d955a18fa011c00b0c7d004e1e7843d002609c447780cb05a60c3448585fa802710f420183a28013060401181430075000604989911082000450680090026285c467817a802700b43d981891436287419484a5017a07dc059859f08460c72004c31b0f660004506884101a6002450d8013143a00c40f4896704b20c32018c02d14361294298831b0f66084c059859f0846000c11040138f66036c48a84a50a6201fc069802d049e0e4405e81f711aa167c43c80b3008e017c03085d30b22187c243808500620c0c4a181f9122e317a004c345000321040008a17070e0944000802d001e01a40fa4001908200b41a080cf071206241b6839913d628740fb87b301a6286c17985a30ac2026c2cd85830b3e1644010845b00261c1401f80f700ae259c0dd809d0486082400080610011015e50d87b3061e04c40c6894304721faa016c057143a264429587b301b2024c4e2802100f6049c016859f0b36155430f8593064e283450d8a4303ce03bc04a811f097e250c03b80c101ee128c0d081b312ce04c408a40938186264202bc7b31322015c4e281250a72024c01289c5055e062416489eb055a172c0e1812986160d1a049c9c51322210448a82bb142e024c29c81ec812707cc3d980d9041e167c2aa809300f5049615d8a16824701d41178254819f0d041db40c380f607143d94057838a01ea026c04d00ae060200ec01d04f501ee44788b50eb6048c461802f066a14c406187df019e019429c80e700f606ec4378881099a2afc43b8ad10421048e0618123070a1f7a091c1290eb504560f581da8213100412682f082071e2c159878081db0ef40a5406380c603b2080c2a3003103f60968d2b051a349a073c0e706c21f5c1c888b881cf0704073838d1166039c1be838d059222c2073c1c10fba1f5c1ba82c90fb5038e1c880bd03ee3682067c75b111e1f7c58b88ca814f02dc09140a184ee36cc13d401d800609e2009c5350025006e00d801c811b0efc19b406f875e0e1c15d827c805f2324046802f1192029c46287e1014214e445b875d00ca0acc4558189059200941568353118206b41188271117a0b1c6288463189d00be03781bd03a600ba053c2bf1191028605080a7119223343f080cf071e22da067c89103ee17ac06785a30ac21d7406a852b00f60d3c45b8065159e0bb412385e31106061c46040cf856622ac1c4815e814f232415f88c481432324046c2bd1139))) (q (q (ReplayFast.packedGroup 5 0x1400a82b30032003c006810301a601740e3894c801b000417c80d1067608fc0064019802a00040d280190e722074159844f10260e2440b8329094a1f9c13387d080330054227801f0e8e0054000836d034a1cfc1cc8489003207940c5401f802a000400b81a50566113c1b680d91af616742f981070b3e16441cc801f106e20341c4830f02620504344401f81b235ec2ce85f3020e167c2948021003e024424487fd030e2012010c12b066a0e24417401f8a5235ec1e284fd0b39005600a881f10ba1d2415988390712213c0b88844802b00040d280150f1e26bc069852d058a262c1c4899f065226540328b13084e224a00ac017002a14d4000836d0732147c00f877c802f074c0004015800200540f48399002e007e0ef830e802f0d444b482b312c60e240b8896c802b000406a836d034a2d6c2d185610ab229e41cc81e512d10016002844f003d001600a8005002e00040d2879d0492168c2b089c90f3a20b401081ef14f1007e00a8005002e2bb4014801f00461e4a014c3910716208a011c001034a1cec545879a803f007c010c1e502f1007e00081a51af6168c2b08d8309fe226c0ec80cb03cd005600b8015003e001415989b505ee1b9a00fc2b31379005600f844f0029007e00b8001000a06943ce89d70492168c2b0811b105a027c68689c8802b0ddc00a4019821e080200ac001087a00540028017034a00643e98105011100660fb82f7043e0dbc44b84ff017500163bf8b0900320acc4ba80171302113c3bf88110722034c02a894b000a09fc00f89790152072c010843d00d2221a010c00100960664039401f813e18ec3b180b0800b0aac154850f08be11741dd824b039602a40024017803214e40c480ad0592007c1188003002a10f40d58129033a070c0128045002e118c61f828d1895007e15980190dce0b240ea8189063600040d289b1136a1e444ba8065006a14d406e81bb120a01f44ac8abf126d006606f800f000225ec0d283730492167c2c882bf0032008446d845701a208d400f80a50152091400a401f84fa25ec1b982bf12b6007c0f4802b0091008615f89cd11b6115c1b9807f04fa00044bd81a50492167c2c8859b0406036415f80d1046a026413a80e3007a27740198029003e2afc0e9401f84fa00044bd81a506e609242d1856101b20afc4ad8d8d03d20a6c024860d00d6322200cc133026a273449e88db006608d2000c0010032093c15e82cd0106016200cc001003e04ec0118021006e0064075833503e900de0008003006d007e00f80210046000401d823b003a00fc1398036807f08ec050403b8046000401d8003020100ee01080230002) (ReplayFast.packedGroup 4 0xa3c149827f094614e417c80d10156002c274821b008205dc0188487030a054c1a081cf049e0db418d801708c6005402d401780020694044802f0a5a12ec31285bf053e006403080170ad62de4608806d1815006663583d7194e014c5c6401780c201e42b582eb0aee08a467080e517d10056231829919e63524647803919dd001e21e8005000e0ad405180191a86006c0b68445057a00b2006c00f001a0ee4287850b0a1a14941db8001002e005406781d303a2000c033801d003e08cc1388139004208fc17c82d6804300040d282df066e0d44180822b050a089415989f8803f08c400082ad04f200c405b8db103020a240a08369001100760a9824f06d60a5c14c8d36802b00341db843d0029005e00683b7002e009c001801d087a17a4002401d8002007c13c4017801a005c1db4005800a000200bc63f00ea00560018014800b0014037401580020054037808f000e0a6c0534015857a0012006c001001a00540378017038e08ac03d8153003a00c46d982d100420dac14c8daa8043000400fc03104620a9a00ec01d020a106200ac00d049e10f400c81c70455003600a82bd0019005615e801480330124135805a802b0db400081a5000a005400c8017017a07dc0a985a300921584057805f089e0484644848707fa186c1538cd2801b)) (q (ReplayFast.packedGroup 3 0x8c40fa81d7027601940f14005820a01dc002400b844607d2004c003059d001e00182f500f60afc0018519046a01ec003888d0eb21f744638535017221b401281690fba147c103887e800f000c26a812f000600040d280d7000e22343ee81f70b4e168c2b08559016a21fc04f81e5117d001e15f807a800b17a413c8004800700340c48003059202b429c84d5075e00040338231001e001c12781d303a20be40128145157e034400480ab006213a41478499001609e4063821b01821104150801500f60b0c04485c10c06114200ac001001a13540c4800300ce08c400381d103a60b240a28abf001212640078025015a) (q (ReplayFast.packedGroup 2 0x74c002803105f203440268011016e36cc21e81d103c22d84004828901f9001e0028001001e0be40e9803101a201340ad8437002236cc21e81d10006009400982d302d2021c12081a304e205d40054005801e00040e881d3000e000c17c80d1000a022420c81e100120a6c14880250cb60e5c1ad85cb012e) (ReplayFast.packedGroup 1 0x200140188db3087a07440018007032e041415380510745001e003800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17326 : (runProg 6 (evenMask 217) (s17326,get4 s17326 0) p17326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h72 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u86 (R u72 (R u70 Z276 70) 72) 86)
  have u66 := (R u86 (R u72 (R u70 Z285 70) 72) 86)
  have u78 := (R u86 (R u72 (R u70 Z287 70) 72) 86)
  have u102 := (R u86 (R u72 (R u70 Z289 70) 72) 86)
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u72 (R u70 Z382 70) 72) 88)
  have u68 := (R u88 (R u72 (R u70 Z391 70) 72) 88)
  have u80 := (R u88 (R u72 (R u70 Z393 70) 72) 88)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u118 := (R u88 (R u86 (R u70 Z1118 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u72 Z1211 72) 86) 88)
  have u96 := (R u88 (R u86 (R u72 Z1222 72) 86) 88)
  have u120 := (R u88 (R u86 (R u72 Z1224 72) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5127 u78 78) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1553,(R Z5833 u124 124),Z1553,Z1553⟩,⟨(R u113 Z2569 113),(R Z7049 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3800⟩,⟨⟨(R u15 Z531 15),(R (R Z5255 u84 84) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u38 Z1873 38),Z6146,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2956 113),(R (R Z7238 u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4186 u78 78)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5540 u96 96) u124 124),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2212,(R (R Z6527 u94 94) u118 118),Z2212,Z2212⟩,⟨(R u63 Z3239 63),Z7647,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4658 u106 106)⟩,⟨⟨(R (R Z1339 u82 82) u94 94),(R Z5716 u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u38 Z2359 38),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3522,(R (R Z5004 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5149 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5853,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z7114,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3861⟩,⟨⟨(R u15 Z634 15),(R (R Z5285 u84 84) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1977,(R Z6210 u82 82),Z1977,Z1977⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7284 u82 82),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,(R (R Z4326 u87 87) u96 96)⟩,⟨⟨Z1037,Z5576,Z1037,Z1037⟩,⟨Z2246,Z6579,Z2246,Z2246⟩,⟨(R u127 Z3261 127),(R Z7683 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4706⟩,⟨⟨Z1392,(R Z5743 u96 96),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6782 u68 68) u85 85) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3617,(R Z5030 u76 76)⟩⟩,⟨⟨⟨Z406,(R (R (R Z5175 u78 78) u106 106) u120 120),Z406,Z406⟩,⟨Z1800,(R Z5875 u68 68),Z1800,Z1800⟩,⟨Z2700,Z7136,Z2700,Z2700⟩,Z3959⟩,⟨⟨(R u15 Z731 15),(R (R Z5305 u84 84) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z2047 40),Z6282,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3097,Z7338,Z3097,Z3097⟩,Z4456⟩,⟨⟨Z1262,Z5628,Z1262,Z1262⟩,⟨Z2273,Z6655,Z2273,Z2273⟩,⟨Z3320,Z7736,Z3320,Z3320⟩,(R (R Z4915 u76 76) u78 78)⟩,⟨⟨Z1409,(R Z5769 u106 106),Z1409,Z1409⟩,⟨(R u49 Z2511 49),(R (R Z6831 u68 68) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3690,(R Z5046 u76 76)⟩⟩,⟨⟨⟨Z470,(R Z5222 u84 84),Z470,Z470⟩,⟨(R u40 Z1831 40),(R Z5995 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7178 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,(R Z4138 u78 78)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5490 u87 87) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2139,(R Z6442 u118 118),Z2139,Z2139⟩,⟨Z3200,(R Z7386 u118 118),Z3200,Z3200⟩,Z4568⟩,⟨⟨Z1299,Z5671,Z1299,Z1299⟩,⟨Z2339,(R Z6702 u118 118),Z2339,Z2339⟩,⟨Z3456,Z7816,Z3456,Z3456⟩,(R (R (R Z4963 u76 76) u87 87) u120 120)⟩,⟨⟨(R (R Z1495 u85 85) u94 94),(R Z5787 u120 120),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2536 113),(R Z6860 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3737,(R (R (R Z5071 u78 78) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5134 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z7064,Z2594,Z2594⟩,Z3828⟩,⟨⟨(R u79 Z556 79),(R (R Z5260 u84 84) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1920 u69 69) u102 102),Z6159,(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨Z2977,(R (R (R Z7246 u82 82) u94 94) u118 118),Z2977,Z2977⟩,(R Z4208 u84 84)⟩,⟨⟨(R Z969 u87 87),Z5546,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2219,Z6546,Z2219,Z2219⟩,⟨(R u63 Z3247 63),Z7655,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4666 u106 106) u124 124)⟩,⟨⟨Z1355,(R (R Z5730 u96 96) u124 124),Z1355,Z1355⟩,⟨Z2364,(R (R Z6760 u68 68) u82 82),Z2364,Z2364⟩,Z3557,(R (R Z5008 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z5154 u78 78) u120 120),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u38 Z1723 38),(R Z5857 u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2666,(R Z7118 u94 94),Z2666,Z2666⟩,Z3866⟩,⟨⟨(R u79 Z660 79),(R (R Z5289 u84 84) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z2025 u71 71) u104 104),(R Z6219 u82 82),(R (R Z2025 u71 71) u104 104),(R (R Z2025 u71 71) u104 104)⟩,⟨(R u63 Z3036 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R Z1048 u22 22),(R (R Z5584 u120 120) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2252,(R Z6595 u118 118),Z2252,Z2252⟩,⟨(R u63 Z3266 63),(R Z7709 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4716 u124 124)⟩,⟨⟨Z1397,(R Z5749 u96 96),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6808 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3632,(R (R Z5034 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5179 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1814,(R Z5911 u94 94),Z1814,Z1814⟩,⟨(R u113 Z2738 113),Z7149,(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4084 u76 76)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5310 u84 84) u120 120) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2104,Z6290,Z2104,Z2104⟩,⟨(R u63 Z3140 63),Z7342,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4498⟩,⟨⟨Z1282,(R Z5652 u124 124),Z1282,Z1282⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6667 u118 118),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3328,Z7756,Z3328,Z3328⟩,(R (R Z4920 u76 76) u78 78)⟩,⟨⟨Z1413,(R Z5773 u106 106),Z1413,Z1413⟩,⟨(R u49 Z2524 49),(R (R Z6836 u68 68) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3699,(R (R Z5055 u76 76) u120 120)⟩⟩,⟨⟨⟨Z478,(R Z5229 u84 84),Z478,Z478⟩,⟨(R u40 Z1836 40),(R Z6011 u68 68),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2920 49),(R Z7185 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4150 u78 78)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5506 u87 87) u120 120) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2144,Z6455,Z2144,Z2144⟩,⟨Z3209,(R Z7395 u118 118),Z3209,Z3209⟩,(R Z4580 u120 120)⟩,⟨⟨Z1303,(R Z5692 u106 106),Z1303,Z1303⟩,⟨Z2345,(R Z6711 u118 118),Z2345,Z2345⟩,⟨Z3465,(R Z7851 u118 118),Z3465,Z3465⟩,(R Z4975 u76 76)⟩,⟨⟨Z1503,(R Z5819 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2540 113),(R (R Z6872 u68 68) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3762,(R Z5103 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z5138 u78 78) u96 96),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1628 u24 24),(R Z5842 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2621 113),(R Z7105 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3842⟩,⟨⟨Z588,(R (R (R Z5266 u84 84) u96 96) u124 124),Z588,Z588⟩,⟨(R u40 (R u38 Z1927 38) 40),(R (R Z6174 u82 82) u85 85),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2989,(R (R Z7255 u82 82) u118 118),Z2989,Z2989⟩,(R (R Z4226 u84 84) u106 106)⟩,⟨⟨Z978,(R Z5567 u106 106),Z978,Z978⟩,⟨Z2236,Z6555,Z2236,Z2236⟩,⟨(R u127 Z3251 127),Z7673,(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4678⟩,⟨⟨Z1369,(R (R (R Z5735 u96 96) u106 106) u120 120),Z1369,Z1369⟩,⟨(R u38 Z2368 38),(R Z6767 u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3575,(R Z5013 u76 76)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5166 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),(R Z5861 u120 120),(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨Z2672,(R Z7124 u94 94),Z2672,Z2672⟩,Z3875⟩,⟨⟨(R Z693 u6 6),(R (R Z5293 u84 84) u106 106),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R (R Z6227 u82 82) u118 118),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u127 Z3062 127),(R Z7303 u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4374⟩,⟨⟨Z1235,(R (R Z5601 u96 96) u106 106),Z1235,Z1235⟩,⟨Z2256,Z6615,Z2256,Z2256⟩,⟨(R u63 Z3271 63),(R (R Z7721 u94 94) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4730 u124 124)⟩,⟨⟨Z1401,(R Z5761 u106 106),Z1401,Z1401⟩,⟨Z2477,(R (R Z6818 u68 68) u94 94),Z2477,Z2477⟩,Z3641,(R (R Z5038 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5183 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u40 Z1819 40),(R Z5947 u118 118),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2775 u22 22),(R Z7161 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,(R Z4106 u76 76)⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u80 80),(R Z5430 u87 87),(R (R u79 (R Z757 u71 71) 79) u80 80),(R (R u79 (R Z757 u71 71) 79) u80 80)⟩,⟨Z2121,(R Z6326 u85 85),Z2121,Z2121⟩,⟨(R u127 Z3164 127),(R Z7350 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4511⟩,⟨⟨Z1287,(R Z5659 u96 96),Z1287,Z1287⟩,⟨Z2319,(R Z6682 u118 118),Z2319,Z2319⟩,⟨Z3417,(R Z7766 u118 118),Z3417,Z3417⟩,(R (R Z4927 u76 76) u84 84)⟩,⟨⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),Z5779,(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2528 113),(R Z6840 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3718,(R (R (R Z5062 u78 78) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z507 u66 66) u76 76) u78 78) u106 106),(R (R Z5233 u84 84) u124 124),(R (R (R (R Z507 u66 66) u76 76) u78 78) u106 106),(R (R (R (R Z507 u66 66) u76 76) u78 78) u106 106)⟩,⟨Z1852,(R (R Z6023 u68 68) u118 118),Z1852,Z1852⟩,⟨(R u49 Z2932 49),(R (R Z7216 u82 82) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4166 u78 78)⟩,⟨⟨(R Z887 u22 22),(R Z5519 u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2148,(R Z6494 u94 94),Z2148,Z2148⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7587 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,Z4632⟩,⟨⟨Z1307,(R Z5706 u120 120),Z1307,Z1307⟩,⟨Z2351,(R Z6740 u68 68),Z2351,Z2351⟩,Z3493,(R (R Z4980 u76 76) u96 96)⟩,⟨⟨Z1510,Z5823,Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R Z6878 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3767,(R Z5109 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5144 u78 78) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5848 u106 106) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z7109,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3854⟩,⟨⟨Z618,(R Z5273 u84 84),Z618,Z618⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z6194 u82 82),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z3009,(R Z7271 u82 82),Z3009,Z3009⟩,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨Z985,(R Z5571 u106 106),Z985,Z985⟩,⟨Z2241,(R Z6563 u118 118),Z2241,Z2241⟩,⟨(R u127 Z3255 127),Z7679,(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4694⟩,⟨⟨Z1377,(R Z5739 u96 96),Z1377,Z1377⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z6775 u68 68),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,Z3613,(R (R Z5018 u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z218 u6 6),(R Z5171 u78 78),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1788,Z5865,Z1788,Z1788⟩,⟨(R (R Z2696 u84 84) u120 120),Z7131,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,Z3880⟩,⟨⟨(R Z697 u6 6),(R (R Z5297 u84 84) u106 106),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u40 Z2038 40),Z6262,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3093,Z7324,Z3093,Z3093⟩,Z4440⟩,⟨⟨Z1256,(R Z5610 u106 106),Z1256,Z1256⟩,⟨Z2260,(R Z6622 u118 118),Z2260,Z2260⟩,⟨(R u127 Z3293 127),(R Z7729 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R (R (R Z4910 u76 76) u78 78) u96 96)⟩,⟨⟨Z1405,(R Z5765 u120 120),Z1405,Z1405⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6826 u68 68),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3647,(R Z5042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R (R Z5190 u78 78) u120 120) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u40 Z1825 40),(R Z5982 u68 68),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 Z2824 63),Z7171,(R u63 Z2824 63),(R u63 Z2824 63)⟩,(R (R Z4122 u78 78) u84 84)⟩,⟨⟨(R u15 Z764 15),(R (R Z5466 u87 87) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2133 u106 106),(R Z6346 u85 85),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3192,(R Z7360 u118 118),Z3192,Z3192⟩,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨Z1295,Z5664,Z1295,Z1295⟩,⟨Z2329,Z6691,Z2329,Z2329⟩,⟨Z3446,(R Z7792 u118 118),Z3446,Z3446⟩,(R (R Z4933 u76 76) u84 84)⟩,⟨⟨Z1464,(R Z5783 u120 120),Z1464,Z1464⟩,⟨(R u113 Z2532 113),(R (R Z6846 u68 68) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3729,(R (R Z5067 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u15 Z513 15),(R (R Z5245 u84 84) u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6130,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2947 113),(R Z7233 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4176 u78 78)⟩,⟨⟨Z922,Z5531,Z922,Z922⟩,⟨Z2153,(R Z6514 u94 94),Z2153,Z2153⟩,⟨(R u63 Z3233 63),(R Z7640 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4644 u124 124)⟩,⟨⟨Z1324,(R Z5712 u96 96),Z1324,Z1324⟩,⟨Z2355,(R (R Z6746 u68 68) u118 118),Z2355,Z2355⟩,Z3506,(R (R Z4989 u76 76) u124 124)⟩,⟨⟨Z1519,Z5827,Z1519,Z1519⟩,⟨(R u49 Z2548 49),(R Z7041 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3793,(R (R Z5113 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5128 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5835 u120 120) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3811⟩,⟨⟨(R u79 Z550 79),(R (R Z5256 u84 84) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u38 Z1881 38),Z6150,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u113 Z2958 113),(R (R Z7243 u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4188 u78 78)⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R Z5541 u96 96),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2214,Z6534,Z2214,Z2214⟩,⟨(R u63 Z3241 63),Z7648,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4660 u106 106)⟩,⟨⟨(R (R Z1340 u82 82) u94 94),(R (R Z5725 u96 96) u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2360,(R (R Z6754 u68 68) u82 82),Z2360,Z2360⟩,Z3536,(R (R (R Z5005 u76 76) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5150 u78 78) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5854 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z7115,Z2647,Z2647⟩,Z3862⟩,⟨⟨Z643,(R Z5286 u84 84),Z643,Z643⟩,⟨(R u40 Z1978 40),(R Z6211 u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3018,(R Z7287 u82 82),Z3018,Z3018⟩,(R (R Z4342 u87 87) u106 106)⟩,⟨⟨Z1038,(R Z5579 u124 124),Z1038,Z1038⟩,⟨Z2248,Z6583,Z2248,Z2248⟩,⟨(R u127 Z3263 127),(R Z7689 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4710 u120 120)⟩,⟨⟨Z1393,(R (R Z5744 u96 96) u120 120),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6783 u68 68) u85 85),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3618,(R Z5031 u76 76)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R (R Z5176 u78 78) u106 106) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1808,Z5883,Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z7137,(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R (R Z4050 u76 76) u78 78)⟩,⟨⟨(R u15 Z734 15),(R (R Z5307 u84 84) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 (R Z2055 u8 8) 40),Z6283,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨Z3124,Z7339,Z3124,Z3124⟩,(R Z4458 u120 120)⟩,⟨⟨Z1264,(R (R Z5635 u106 106) u120 120),Z1264,Z1264⟩,⟨(R (R Z2289 u106 106) u124 124),Z6659,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3322,Z7738,Z3322,Z3322⟩,(R (R Z4917 u76 76) u78 78)⟩,⟨⟨Z1410,(R Z5770 u106 106),Z1410,Z1410⟩,⟨(R u49 Z2514 49),(R (R Z6833 u68 68) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3691,(R (R Z5051 u76 76) u120 120)⟩⟩,⟨⟨⟨Z471,(R Z5223 u84 84),Z471,Z471⟩,⟨Z1833,(R Z5998 u68 68),Z1833,Z1833⟩,⟨(R u40 Z2871 40),(R Z7180 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,(R Z4140 u78 78)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5491 u87 87) u106 106) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2140,(R Z6443 u118 118),Z2140,Z2140⟩,⟨Z3201,Z7389,Z3201,Z3201⟩,Z4570⟩,⟨⟨Z1300,Z5686,Z1300,Z1300⟩,⟨Z2340,(R Z6703 u118 118),Z2340,Z2340⟩,⟨Z3458,Z7836,Z3458,Z3458⟩,(R Z4966 u76 76)⟩,⟨⟨(R Z1496 u94 94),(R Z5788 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z6861 u68 68) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3739,(R (R Z5072 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5135 u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5839 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z7066 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3829⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z6162 u118 118),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨Z2981,(R (R Z7247 u82 82) u94 94),Z2981,Z2981⟩,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨Z972,(R Z5549 u124 124),Z972,Z972⟩,⟨Z2223,Z6547,Z2223,Z2223⟩,⟨(R u127 Z3248 127),Z7657,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4668 u106 106) u124 124)⟩,⟨⟨Z1356,(R Z5731 u96 96),Z1356,Z1356⟩,⟨(R u38 Z2365 38),(R (R Z6761 u68 68) u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3559,(R (R (R Z5009 u76 76) u96 96) u120 120)⟩⟩,⟨⟨⟨Z149,(R (R Z5155 u78 78) u124 124),Z149,Z149⟩,⟨Z1736,(R Z5858 u124 124),Z1736,Z1736⟩,⟨Z2667,(R Z7119 u94 94),Z2667,Z2667⟩,Z3868⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R (R Z5290 u84 84) u124 124),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R (R Z2027 u71 71) u104 104),(R Z6222 u82 82),(R (R Z2027 u71 71) u104 104),(R (R Z2027 u71 71) u104 104)⟩,⟨(R u63 Z3037 63),(R (R Z7296 u85 85) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4360 u87 87) u120 120)⟩,⟨⟨Z1141,(R Z5585 u120 120),Z1141,Z1141⟩,⟨Z2253,Z6607,Z2253,Z2253⟩,⟨(R u63 Z3268 63),(R (R Z7710 u94 94) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4718⟩,⟨⟨Z1398,(R (R (R Z5750 u96 96) u120 120) u124 124),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6815 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3633,(R Z5035 u76 76)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5180 u78 78) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1815,Z5915,Z1815,Z1815⟩,⟨(R u113 Z2743 113),(R Z7150 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u79 Z747 79),(R (R Z5311 u84 84) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2107,(R Z6310 u85 85),Z2107,Z2107⟩,⟨(R u127 Z3153 127),(R Z7343 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4502 u120 120)⟩,⟨⟨Z1283,(R Z5653 u96 96),Z1283,Z1283⟩,⟨Z2295,Z6675,Z2295,Z2295⟩,⟨Z3352,Z7758,Z3352,Z3352⟩,(R (R Z4923 u76 76) u84 84)⟩,⟨⟨Z1414,Z5774,Z1414,Z1414⟩,⟨(R u113 Z2525 113),(R (R (R Z6837 u68 68) u94 94) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3703,(R (R Z5056 u76 76) u124 124)⟩⟩,⟨⟨⟨Z480,(R Z5230 u84 84),Z480,Z480⟩,⟨(R u40 Z1837 40),(R Z6014 u68 68),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2921 49),(R (R Z7186 u82 82) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4160 u78 78)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5508 u87 87) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2145,Z6482,Z2145,Z2145⟩,⟨Z3215,(R (R Z7441 u85 85) u94 94),Z3215,Z3215⟩,(R Z4584 u124 124)⟩,⟨⟨Z1304,Z5694,Z1304,Z1304⟩,⟨Z2347,(R Z6736 u68 68),Z2347,Z2347⟩,⟨Z3488,(R Z7852 u118 118),Z3488,Z3488⟩,(R (R Z4976 u76 76) u120 120)⟩,⟨⟨Z1504,(R (R Z5820 u106 106) u120 120),Z1504,Z1504⟩,⟨Z2541,(R Z6873 u68 68),Z2541,Z2541⟩,Z3763,(R (R Z5104 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5140 u78 78) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1629,(R Z5843 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2622 113),Z7106,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3843⟩,⟨⟨Z589,(R (R Z5267 u84 84) u96 96),Z589,Z589⟩,⟨(R u38 Z1930 38),(R (R Z6175 u82 82) u85 85),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2990,(R Z7256 u82 82),Z2990,Z2990⟩,(R Z4234 u84 84)⟩,⟨⟨Z979,(R Z5568 u106 106),Z979,Z979⟩,⟨Z2237,Z6558,Z2237,Z2237⟩,⟨(R u127 Z3252 127),Z7675,(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4680⟩,⟨⟨Z1370,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1370,Z1370⟩,⟨Z2377,(R (R Z6768 u68 68) u94 94),Z2377,Z2377⟩,Z3589,(R (R Z5014 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5168 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1765,(R Z5862 u124 124),Z1765,Z1765⟩,⟨Z2673,(R Z7125 u94 94),Z2673,Z2673⟩,Z3876⟩,⟨⟨Z694,(R (R Z5294 u84 84) u106 106),Z694,Z694⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z6231 u82 82),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u127 Z3063 127),(R (R Z7305 u85 85) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4378 u96 96)⟩,⟨⟨Z1236,(R Z5603 u96 96),Z1236,Z1236⟩,⟨Z2257,Z6616,Z2257,Z2257⟩,⟨(R u63 Z3272 63),(R Z7724 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R (R (R Z4904 u76 76) u78 78) u84 84)⟩,⟨⟨Z1402,Z5762,Z1402,Z1402⟩,⟨Z2492,(R Z6819 u68 68),Z2492,Z2492⟩,Z3642,(R (R (R Z5039 u76 76) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5186 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1821,(R Z5959 u68 68),Z1821,Z1821⟩,⟨Z2806,Z7162,Z2806,Z2806⟩,(R Z4108 u76 76)⟩,⟨⟨(R u15 Z759 15),(R (R Z5436 u87 87) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2122,(R Z6330 u85 85),Z2122,Z2122⟩,⟨(R u127 Z3166 127),(R (R Z7351 u94 94) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4524 u96 96)⟩,⟨⟨Z1288,(R (R Z5660 u96 96) u120 120),Z1288,Z1288⟩,⟨Z2321,(R Z6683 u118 118),Z2321,Z2321⟩,⟨Z3418,(R Z7768 u118 118),Z3418,Z3418⟩,(R (R Z4929 u76 76) u84 84)⟩,⟨⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z5780 u120 120),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2529 113),(R Z6843 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3719,(R (R Z5063 u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R Z5234 u84 84),(R (R (R Z510 u66 66) u78 78) u106 106),(R (R (R Z510 u66 66) u78 78) u106 106)⟩,⟨Z1858,(R Z6027 u68 68),Z1858,Z1858⟩,⟨(R u113 Z2940 113),(R Z7226 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4168 u78 78)⟩,⟨⟨Z888,(R Z5521 u96 96),Z888,Z888⟩,⟨Z2150,(R Z6495 u94 94),Z2150,Z2150⟩,⟨(R (R Z3228 u94 94) u118 118),Z7594,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩,Z4634⟩,⟨⟨Z1308,(R Z5707 u124 124),Z1308,Z1308⟩,⟨Z2352,(R Z6742 u68 68),Z2352,Z2352⟩,Z3495,(R Z4983 u76 76)⟩,⟨⟨Z1512,Z5824,Z1512,Z1512⟩,⟨(R u49 Z2545 49),(R Z6880 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3771,(R Z5110 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z5145 u78 78) u96 96) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5850 u106 106) u120 120) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z7110,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3858⟩,⟨⟨(R u15 Z620 15),(R (R Z5274 u84 84) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z6195 u82 82),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7279 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R Z4250 u84 84)⟩,⟨⟨Z986,Z5572,Z986,Z986⟩,⟨Z2242,Z6566,Z2242,Z2242⟩,⟨(R u127 Z3256 127),(R Z7680 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4696⟩,⟨⟨Z1388,(R (R Z5740 u96 96) u120 120),Z1388,Z1388⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R Z6776 u68 68),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,Z3614,(R (R Z5019 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R Z5172 u78 78) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1796,(R (R Z5866 u120 120) u124 124),Z1796,Z1796⟩,⟨(R (R Z2697 u84 84) u124 124),Z7132,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3881⟩,⟨⟨(R u15 Z726 15),(R Z5298 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6270,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z3094,Z7328,Z3094,Z3094⟩,(R Z4444 u106 106)⟩,⟨⟨Z1257,Z5612,Z1257,Z1257⟩,⟨Z2261,(R Z6623 u118 118),Z2261,Z2261⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z7730 u94 94) u118 118),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,(R (R Z4911 u76 76) u78 78)⟩,⟨⟨Z1406,(R Z5766 u124 124),Z1406,Z1406⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z6827 u68 68) u118 118),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3649,(R Z5043 u76 76)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R (R Z5191 u78 78) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1828,(R Z5990 u68 68),Z1828,Z1828⟩,⟨(R u63 Z2826 63),(R Z7172 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R Z4124 u78 78) u84 84)⟩,⟨⟨(R u15 Z765 15),(R Z5469 u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2134 u106 106),Z6410,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3195,Z7371,Z3195,Z3195⟩,(R Z4550 u96 96)⟩,⟨⟨Z1296,Z5668,Z1296,Z1296⟩,⟨Z2330,(R Z6694 u118 118),Z2330,Z2330⟩,⟨Z3451,Z7805,Z3451,Z3451⟩,(R (R (R Z4934 u76 76) u84 84) u120 120)⟩,⟨⟨Z1470,(R Z5784 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2533 113),(R Z6851 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3732,(R (R Z5068 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u15 Z517 15),(R (R Z5247 u84 84) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1869 u68 68) u104 104),Z6131,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2952 113),(R Z7235 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4178 u78 78) u120 120)⟩,⟨⟨Z934,(R Z5532 u96 96),Z934,Z934⟩,⟨Z2154,(R Z6519 u94 94),Z2154,Z2154⟩,⟨(R u63 Z3235 63),(R (R Z7641 u94 94) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4650 u106 106)⟩,⟨⟨Z1330,(R Z5713 u96 96),Z1330,Z1330⟩,⟨(R u38 Z2356 38),(R Z6747 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3510,(R (R Z4991 u76 76) u96 96)⟩,⟨⟨(R Z1521 u22 22),Z5828,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2549 49),(R (R Z7042 u82 82) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3794,(R Z5114 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5131 u78 78) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5836 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7052 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3813⟩,⟨⟨(R u79 Z551 79),(R Z5257 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1911,Z6151,Z1911,Z1911⟩,⟨Z2961,(R (R Z7244 u82 82) u94 94),Z2961,Z2961⟩,(R (R Z4194 u84 84) u87 87)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5543,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2217,Z6535,Z2217,Z2217⟩,⟨(R u63 Z3242 63),Z7649,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4663 u106 106) u120 120)⟩,⟨⟨Z1341,(R Z5726 u96 96),Z1341,Z1341⟩,⟨Z2361,(R (R Z6756 u68 68) u82 82),Z2361,Z2361⟩,Z3543,(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5152 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5855 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R Z7116 u118 118),Z2664,Z2664⟩,Z3863⟩,⟨⟨(R u79 Z656 79),(R Z5287 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2015,(R Z6214 u82 82),Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R Z7289 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4350 u87 87)⟩,⟨⟨(R Z1044 u22 22),(R Z5582 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2249,Z6591,Z2249,Z2249⟩,⟨Z3264,(R Z7694 u94 94),Z3264,Z3264⟩,(R Z4712 u120 120)⟩,⟨⟨Z1394,(R (R Z5747 u96 96) u120 120),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6790 u68 68) u85 85),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3619,(R Z5032 u76 76)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z5177 u78 78) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1809,(R Z5895 u85 85),Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R Z7143 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R (R Z4054 u76 76) u84 84)⟩,⟨⟨(R u15 Z735 15),(R (R Z5308 u84 84) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2083,(R Z6286 u118 118),Z2083,Z2083⟩,⟨(R u63 Z3127 63),Z7340,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4466⟩,⟨⟨Z1265,(R Z5637 u106 106),Z1265,Z1265⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6663,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3323,Z7745,Z3323,Z3323⟩,(R (R (R Z4918 u76 76) u78 78) u120 120)⟩,⟨⟨Z1411,(R (R Z5771 u106 106) u120 120),Z1411,Z1411⟩,⟨(R u49 Z2515 49),(R (R Z6834 u68 68) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3696,(R (R Z5052 u76 76) u124 124)⟩⟩,⟨⟨⟨Z472,(R (R Z5224 u84 84) u96 96),Z472,Z472⟩,⟨Z1834,(R Z6006 u68 68),Z1834,Z1834⟩,⟨(R Z2881 u24 24),(R Z7183 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R Z4142 u78 78)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5492 u87 87) u106 106) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2142,(R Z6450 u94 94),Z2142,Z2142⟩,⟨Z3202,Z7392,Z3202,Z3202⟩,Z4574⟩,⟨⟨Z1301,(R Z5689 u106 106),Z1301,Z1301⟩,⟨Z2342,Z6707,Z2342,Z2342⟩,⟨Z3460,(R Z7840 u118 118),Z3460,Z3460⟩,(R (R Z4968 u76 76) u96 96)⟩,⟨⟨(R (R Z1497 u85 85) u94 94),(R Z5817 u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2538 113),(R Z6862 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3741,(R (R Z5088 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5136 u78 78) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5840 u106 106) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z7067,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3830⟩,⟨⟨Z579,(R (R Z5264 u84 84) u96 96),Z579,Z579⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z6163 u118 118),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2984,(R Z7249 u82 82),Z2984,Z2984⟩,(R (R Z4212 u84 84) u96 96)⟩,⟨⟨Z973,Z5550,Z973,Z973⟩,⟨Z2224,Z6551,Z2224,Z2224⟩,⟨(R u127 Z3249 127),Z7662,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4670 u106 106)⟩,⟨⟨Z1364,(R (R Z5732 u96 96) u106 106),Z1364,Z1364⟩,⟨(R u38 Z2366 38),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3561,(R (R (R Z5010 u76 76) u96 96) u124 124)⟩⟩,⟨⟨⟨Z161,(R Z5156 u78 78),Z161,Z161⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),Z5859,(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,⟨Z2670,(R Z7120 u94 94),Z2670,Z2670⟩,Z3873⟩,⟨⟨Z677,(R Z5291 u84 84),Z677,Z677⟩,⟨(R (R Z2028 u71 71) u104 104),(R Z6223 u82 82),(R (R Z2028 u71 71) u104 104),(R (R Z2028 u71 71) u104 104)⟩,⟨(R u127 Z3056 127),(R Z7297 u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4362 u87 87) u124 124)⟩,⟨⟨Z1142,(R Z5586 u124 124),Z1142,Z1142⟩,⟨Z2254,Z6610,Z2254,Z2254⟩,⟨(R u63 Z3269 63),(R Z7711 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R (R Z4724 u120 120) u124 124)⟩,⟨⟨Z1399,(R (R Z5751 u96 96) u120 120),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6816 u68 68) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3637,(R (R Z5036 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z5181 u78 78) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1817,Z5931,Z1817,Z1817⟩,⟨(R (R Z2750 u85 85) u118 118),Z7158,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u79 Z749 79),(R (R Z5312 u84 84) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2108,(R Z6311 u85 85),Z2108,Z2108⟩,⟨(R u127 Z3154 127),(R Z7348 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4504 u120 120)⟩,⟨⟨Z1285,(R Z5655 u96 96),Z1285,Z1285⟩,⟨Z2317,Z6678,Z2317,Z2317⟩,⟨Z3357,Z7762,Z3357,Z3357⟩,(R (R Z4924 u76 76) u84 84)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5775,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2526 113),(R (R Z6838 u68 68) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3706,(R (R Z5059 u78 78) u84 84)⟩⟩,⟨⟨⟨Z483,(R Z5231 u84 84),Z483,Z483⟩,⟨Z1846,(R Z6019 u68 68),Z1846,Z1846⟩,⟨(R u49 Z2927 49),(R Z7187 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4162 u78 78) u106 106)⟩,⟨⟨(R Z885 u22 22),Z5509,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2146,(R Z6486 u118 118),Z2146,Z2146⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7445 u85 85),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,(R Z4624 u106 106)⟩,⟨⟨Z1305,Z5697,Z1305,Z1305⟩,⟨Z2348,(R (R Z6737 u68 68) u94 94),Z2348,Z2348⟩,Z3489,(R (R Z4977 u76 76) u124 124)⟩,⟨⟨Z1506,(R (R Z5821 u106 106) u124 124),Z1506,Z1506⟩,⟨(R u49 Z2542 49),(R Z6875 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3764,(R Z5105 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z5141 u78 78) u96 96) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1630 u24 24),(R (R Z5845 u106 106) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2623 113),(R Z7107 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3847⟩,⟨⟨Z590,(R (R Z5270 u84 84) u106 106),Z590,Z590⟩,⟨(R u38 Z1932 38),(R Z6186 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2991,(R Z7269 u82 82),Z2991,Z2991⟩,(R Z4238 u84 84)⟩,⟨⟨Z980,(R (R Z5569 u106 106) u120 120),Z980,Z980⟩,⟨Z2238,Z6559,Z2238,Z2238⟩,⟨(R u127 Z3253 127),(R Z7676 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4684 u120 120)⟩,⟨⟨Z1371,(R (R Z5737 u96 96) u106 106),Z1371,Z1371⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6769 u68 68),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3591,(R Z5016 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5169 u78 78) u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1786,(R Z5863 u120 120),Z1786,Z1786⟩,⟨(R (R Z2694 u120 120) u124 124),(R (R Z7126 u94 94) u118 118),(R (R Z2694 u120 120) u124 124),(R (R Z2694 u120 120) u124 124)⟩,Z3878⟩,⟨⟨(R Z695 u6 6),(R (R (R Z5295 u84 84) u106 106) u120 120),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u40 Z2035 40),Z6254,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3085,(R Z7321 u94 94),Z3085,Z3085⟩,(R Z4416 u124 124)⟩,⟨⟨Z1247,(R (R Z5606 u96 96) u124 124),Z1247,Z1247⟩,⟨Z2258,Z6618,Z2258,Z2258⟩,⟨(R u63 Z3273 63),(R Z7727 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z4907 u76 76) u78 78)⟩,⟨⟨Z1403,Z5763,Z1403,Z1403⟩,⟨(R Z2501 u104 104),(R Z6820 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3644,(R (R (R Z5040 u76 76) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z5187 u78 78) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u40 Z1823 40),(R (R Z5962 u68 68) u82 82),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u63 Z2814 63),Z7166,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R Z4112 u76 76) u120 120)⟩,⟨⟨(R u15 Z761 15),(R (R Z5447 u87 87) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2130 u106 106),(R Z6334 u85 85),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3177,Z7354,Z3177,Z3177⟩,(R Z4538 u96 96)⟩,⟨⟨Z1293,(R (R Z5661 u96 96) u124 124),Z1293,Z1293⟩,⟨Z2326,(R Z6684 u118 118),Z2326,Z2326⟩,⟨Z3434,Z7772,Z3434,Z3434⟩,(R (R (R Z4930 u76 76) u84 84) u106 106)⟩,⟨⟨Z1447,(R Z5781 u124 124),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z6844 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3725,(R (R Z5065 u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z511 u66 66) u76 76) u78 78) u106 106),(R (R Z5236 u84 84) u96 96),(R (R (R (R Z511 u66 66) u76 76) u78 78) u106 106),(R (R (R (R Z511 u66 66) u76 76) u78 78) u106 106)⟩,⟨(R Z1865 u104 104),(R Z6110 u85 85),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4170 u78 78)⟩,⟨⟨(R Z889 u22 22),(R Z5525 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2151,(R Z6503 u94 94),Z2151,Z2151⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7633 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩,Z4636⟩,⟨⟨Z1317,(R Z5709 u96 96),Z1317,Z1317⟩,⟨(R u38 Z2353 38),(R Z6744 u68 68),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3496,(R Z4986 u76 76)⟩,⟨⟨Z1513,(R Z5825 u120 120),Z1513,Z1513⟩,⟨(R u49 Z2546 49),(R (R Z6881 u68 68) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3774,(R Z5111 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R (R Z5146 u78 78) u96 96) u124 124),Z88,Z88⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5851 u106 106) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z7112,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3859⟩,⟨⟨(R u15 Z621 15),(R (R Z5275 u84 84) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1941 38),(R Z6198 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7281 u82 82) u118 118),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,(R Z4314 u87 87)⟩,⟨⟨Z990,Z5573,Z990,Z990⟩,⟨Z2243,Z6567,Z2243,Z2243⟩,⟨(R u127 Z3257 127),Z7681,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4698 u120 120)⟩,⟨⟨Z1389,(R (R Z5741 u96 96) u124 124),Z1389,Z1389⟩,⟨Z2401,(R (R Z6777 u68 68) u118 118),Z2401,Z2401⟩,Z3615,(R Z5020 u76 76)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R Z5173 u78 78) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1797,(R (R Z5869 u120 120) u124 124),Z1797,Z1797⟩,⟨(R (R (R Z2698 u84 84) u120 120) u124 124),Z7134,(R (R (R Z2698 u84 84) u120 120) u124 124),(R (R (R Z2698 u84 84) u120 120) u124 124)⟩,Z3882⟩,⟨⟨(R u15 Z727 15),(R (R Z5301 u84 84) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z6274,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z3095,(R Z7332 u94 94),Z3095,Z3095⟩,Z4450⟩,⟨⟨Z1259,Z5613,Z1259,Z1259⟩,⟨Z2262,(R Z6624 u118 118),Z2262,Z2262⟩,⟨Z3317,(R Z7731 u94 94),Z3317,Z3317⟩,(R (R Z4913 u76 76) u78 78)⟩,⟨⟨Z1407,Z5767,Z1407,Z1407⟩,⟨(R u49 Z2509 49),(R Z6828 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3651,(R (R Z5044 u76 76) u120 120)⟩⟩,⟨⟨⟨Z455,(R (R Z5192 u78 78) u124 124),Z455,Z455⟩,⟨(R u40 Z1829 40),(R Z5991 u68 68),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2846 127),(R Z7176 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R Z4130 u78 78) u87 87)⟩,⟨⟨(R u15 Z768 15),(R (R Z5481 u87 87) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2135,Z6411,Z2135,Z2135⟩,⟨Z3197,Z7374,Z3197,Z3197⟩,Z4560⟩,⟨⟨Z1297,(R Z5669 u120 120),Z1297,Z1297⟩,⟨Z2331,(R Z6695 u118 118),Z2331,Z2331⟩,⟨Z3452,Z7812,Z3452,Z3452⟩,(R (R (R Z4935 u76 76) u84 84) u124 124)⟩,⟨⟨Z1492,Z5785,Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R Z6853 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3733,(R (R Z5069 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R (R Z5251 u84 84) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6138,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4180 u78 78) u120 120)⟩,⟨⟨Z935,(R (R Z5535 u96 96) u106 106),Z935,Z935⟩,⟨Z2155,(R Z6523 u94 94),Z2155,Z2155⟩,⟨(R u63 Z3237 63),(R Z7642 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4652 u106 106)⟩,⟨⟨(R (R Z1335 u82 82) u94 94),(R (R Z5714 u96 96) u120 120),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u38 Z2357 38),(R (R Z6748 u68 68) u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3517,(R Z5001 u76 76)⟩,⟨⟨(R Z1522 u22 22),(R Z5830 u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2550 49),(R Z7045 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3797,(R (R Z5120 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5133 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5837 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),Z7060,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3823⟩,⟨⟨(R u79 Z555 79),(R (R Z5258 u84 84) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1919 u69 69) u102 102),Z6154,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨Z2965,(R (R Z7245 u82 82) u94 94),Z2965,Z2965⟩,(R Z4206 u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z5544 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2218,Z6539,Z2218,Z2218⟩,⟨(R u63 Z3244 63),(R Z7650 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R (R Z4664 u106 106) u120 120)⟩,⟨⟨Z1343,(R Z5728 u96 96),Z1343,Z1343⟩,⟨(R u38 Z2363 38),(R (R Z6759 u68 68) u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3553,(R (R Z5007 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5153 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1712,Z5856,Z1712,Z1712⟩,⟨Z2665,Z7117,Z2665,Z2665⟩,Z3864⟩,⟨⟨(R u79 Z657 79),(R Z5288 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2024 u104 104),(R Z6218 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3025 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4354 u87 87)⟩,⟨⟨(R Z1045 u22 22),Z5583,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2251,(R Z6594 u118 118),Z2251,Z2251⟩,⟨(R u63 Z3265 63),(R (R Z7695 u94 94) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4714 u124 124)⟩,⟨⟨Z1395,(R (R Z5748 u96 96) u124 124),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6807 u68 68) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3620,(R (R Z5033 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z423 1),(R Z5178 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1812,Z5903,Z1812,Z1812⟩,⟨(R u49 Z2719 49),Z7144,(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R (R Z4062 u76 76) u87 87)⟩,⟨⟨(R u15 Z737 15),(R Z5309 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2084,(R Z6287 u118 118),Z2084,Z2084⟩,⟨(R u63 Z3128 63),(R Z7341 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4470 u96 96)⟩,⟨⟨Z1268,(R (R Z5650 u120 120) u124 124),Z1268,Z1268⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6666 u118 118),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3324,Z7754,Z3324,Z3324⟩,(R (R (R Z4919 u76 76) u78 78) u124 124)⟩,⟨⟨Z1412,(R (R Z5772 u106 106) u124 124),Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R (R Z6835 u68 68) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3697,(R (R (R Z5054 u76 76) u120 120) u124 124)⟩⟩,⟨⟨⟨Z475,(R (R Z5228 u84 84) u106 106),Z475,Z475⟩,⟨(R u40 Z1835 40),(R Z6007 u68 68),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2912,(R Z7184 u82 82),Z2912,Z2912⟩,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5493 u87 87) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2143,Z6454,Z2143,Z2143⟩,⟨Z3203,Z7394,Z3203,Z3203⟩,(R Z4578 u120 120)⟩,⟨⟨Z1302,(R (R Z5690 u106 106) u120 120),Z1302,Z1302⟩,⟨Z2344,(R Z6710 u118 118),Z2344,Z2344⟩,⟨Z3464,(R Z7849 u118 118),Z3464,Z3464⟩,(R Z4969 u76 76)⟩,⟨⟨Z1501,(R Z5818 u106 106),Z1501,Z1501⟩,⟨(R u113 Z2539 113),(R Z6870 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3756,(R (R (R Z5091 u78 78) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5137 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1627 u24 24),(R (R Z5841 u106 106) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2619,(R Z7096 u94 94),Z2619,Z2619⟩,Z3832⟩,⟨⟨Z580,(R (R (R Z5265 u84 84) u96 96) u120 120),Z580,Z580⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6166,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2988,(R Z7254 u82 82),Z2988,Z2988⟩,(R Z4216 u84 84)⟩,⟨⟨Z974,Z5565,Z974,Z974⟩,⟨Z2229,Z6552,Z2229,Z2229⟩,⟨(R u127 Z3250 127),(R Z7665 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4672 u106 106)⟩,⟨⟨Z1366,(R (R Z5733 u96 96) u106 106),Z1366,Z1366⟩,⟨Z2367,(R (R Z6763 u68 68) u82 82),Z2367,Z2367⟩,Z3572,(R (R Z5011 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5165 u78 78) u106 106),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R Z5860 u120 120) u124 124),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2671,(R Z7123 u94 94),Z2671,Z2671⟩,Z3874⟩,⟨⟨Z683,(R (R Z5292 u84 84) u106 106),Z683,Z683⟩,⟨(R u40 (R u38 Z2031 38) 40),(R (R Z6226 u82 82) u118 118),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u127 Z3057 127),(R Z7299 u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4366 u87 87)⟩,⟨⟨(R Z1154 u24 24),(R Z5591 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2255,Z6611,Z2255,Z2255⟩,⟨(R u63 Z3270 63),(R Z7720 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4726 u120 120)⟩,⟨⟨Z1400,(R (R Z5752 u96 96) u124 124),Z1400,Z1400⟩,⟨Z2454,(R Z6817 u68 68),Z2454,Z2454⟩,Z3639,(R (R Z5037 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5182 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1818,Z5943,Z1818,Z1818⟩,⟨(R u38 Z2767 38),Z7160,(R u38 Z2767 38),(R u38 Z2767 38)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u79 Z750 79),(R Z5419 u87 87),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2109,(R Z6318 u85 85),Z2109,Z2109⟩,⟨(R u127 Z3162 127),(R Z7349 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4510⟩,⟨⟨Z1286,(R Z5657 u96 96),Z1286,Z1286⟩,⟨Z2318,Z6679,Z2318,Z2318⟩,⟨Z3366,Z7763,Z3366,Z3366⟩,(R (R (R Z4926 u76 76) u84 84) u96 96)⟩,⟨⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5776 u120 120),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2527 113),(R Z6839 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3716,(R (R Z5061 u78 78) u84 84)⟩⟩,⟨⟨⟨Z484,(R (R Z5232 u84 84) u120 120),Z484,Z484⟩,⟨Z1847,(R (R Z6022 u68 68) u118 118),Z1847,Z1847⟩,⟨(R u49 Z2930 49),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4164 u78 78) u106 106)⟩,⟨⟨(R Z886 u22 22),(R Z5510 u96 96),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2147,(R Z6487 u118 118),Z2147,Z2147⟩,⟨(R Z3226 u94 94),(R Z7450 u85 85),(R Z3226 u94 94),(R Z3226 u94 94)⟩,Z4628⟩,⟨⟨Z1306,Z5704,Z1306,Z1306⟩,⟨Z2349,(R Z6738 u68 68),Z2349,Z2349⟩,Z3491,(R Z4978 u76 76)⟩,⟨⟨Z1507,(R Z5822 u106 106),Z1507,Z1507⟩,⟨(R u49 Z2543 49),(R (R Z6876 u68 68) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3765,(R (R Z5108 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5142 u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1631 u24 24),(R (R Z5847 u106 106) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2624 113),Z7108,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3849⟩,⟨⟨Z591,(R Z5272 u84 84),Z591,Z591⟩,⟨(R u40 (R u38 Z1935 38) 40),(R (R Z6191 u82 82) u94 94),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2998,(R (R Z7270 u82 82) u118 118),Z2998,Z2998⟩,(R Z4240 u84 84)⟩,⟨⟨Z984,(R (R Z5570 u106 106) u124 124),Z984,Z984⟩,⟨Z2240,(R Z6562 u118 118),Z2240,Z2240⟩,⟨(R u127 Z3254 127),Z7678,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4688 u124 124)⟩,⟨⟨Z1376,(R Z5738 u96 96),Z1376,Z1376⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R Z6774 u68 68),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,Z3602,(R Z5017 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5170 u78 78) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1787,(R Z5864 u124 124),Z1787,Z1787⟩,⟨(R (R (R Z2695 u84 84) u120 120) u124 124),(R Z7127 u94 94),(R (R (R Z2695 u84 84) u120 120) u124 124),(R (R (R Z2695 u84 84) u120 120) u124 124)⟩,Z3879⟩,⟨⟨(R Z696 u6 6),(R (R (R Z5296 u84 84) u106 106) u124 124),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u40 Z2036 40),Z6255,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3086,Z7322,Z3086,Z3086⟩,(R Z4426 u96 96)⟩,⟨⟨Z1248,Z5609,Z1248,Z1248⟩,⟨Z2259,Z6619,Z2259,Z2259⟩,⟨(R u63 Z3274 63),(R (R Z7728 u94 94) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R (R Z4909 u76 76) u78 78)⟩,⟨⟨Z1404,Z5764,Z1404,Z1404⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6824 u68 68),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3645,(R (R Z5041 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z5189 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u40 Z1824 40),(R (R Z5970 u68 68) u85 85),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 Z2815 63),(R Z7170 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5457 u87 87) u96 96) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2131 u106 106),(R (R Z6342 u85 85) u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3186,Z7359,Z3186,Z3186⟩,(R (R Z4542 u96 96) u120 120)⟩,⟨⟨Z1294,(R Z5662 u96 96),Z1294,Z1294⟩,⟨Z2328,Z6686,Z2328,Z2328⟩,⟨Z3437,Z7775,Z3437,Z3437⟩,(R (R Z4931 u76 76) u84 84)⟩,⟨⟨Z1452,Z5782,Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R Z6845 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3726,(R (R (R Z5066 u78 78) u84 84) u106 106)⟩⟩,⟨⟨⟨Z512,(R (R Z5244 u84 84) u120 120),Z512,Z512⟩,⟨(R (R Z1866 u68 68) u104 104),Z6118,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2946 113),(R Z7228 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4174 u78 78)⟩,⟨⟨Z917,(R Z5530 u124 124),Z917,Z917⟩,⟨Z2152,(R Z6511 u94 94),Z2152,Z2152⟩,⟨(R u63 Z3232 63),(R Z7634 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4640 u120 120)⟩,⟨⟨Z1318,(R (R Z5710 u96 96) u106 106),Z1318,Z1318⟩,⟨Z2354,(R Z6745 u68 68),Z2354,Z2354⟩,Z3498,(R (R Z4988 u76 76) u120 120)⟩,⟨⟨Z1516,(R Z5826 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R Z7040 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3792,(R (R Z5112 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z5147 u78 78) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5852 u106 106) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z7113,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3860⟩,⟨⟨(R u15 Z622 15),(R Z5276 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 (R Z1949 u6 6) 38),(R Z6202 u82 82),(R u38 (R Z1949 u6 6) 38),(R u38 (R Z1949 u6 6) 38)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7282 u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,(R Z4322 u87 87)⟩,⟨⟨(R Z995 u24 24),(R Z5575 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2245,Z6571,Z2245,Z2245⟩,⟨(R u127 Z3260 127),Z7682,(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4700 u120 120)⟩,⟨⟨Z1390,(R Z5742 u96 96),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6778 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3616,(R (R Z5029 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5174 u78 78) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1798,(R (R Z5872 u120 120) u124 124),Z1798,Z1798⟩,⟨(R (R (R Z2699 u84 84) u120 120) u124 124),(R Z7135 u118 118),(R (R (R Z2699 u84 84) u120 120) u124 124),(R (R (R Z2699 u84 84) u120 120) u124 124)⟩,Z3885⟩,⟨⟨(R u15 Z730 15),(R Z5303 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6278,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z3096,Z7333,Z3096,Z3096⟩,Z4454⟩,⟨⟨Z1260,(R Z5614 u120 120),Z1260,Z1260⟩,⟨Z2263,Z6654,Z2263,Z2263⟩,⟨Z3318,(R (R Z7732 u94 94) u118 118),Z3318,Z3318⟩,(R (R (R Z4914 u76 76) u78 78) u106 106)⟩,⟨⟨Z1408,(R Z5768 u106 106),Z1408,Z1408⟩,⟨(R u49 Z2510 49),(R (R Z6829 u68 68) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3677,(R (R Z5045 u76 76) u124 124)⟩⟩,⟨⟨⟨Z459,(R (R (R Z5215 u84 84) u87 87) u106 106),Z459,Z459⟩,⟨(R u40 Z1830 40),(R Z5994 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2849 127),(R (R Z7177 u82 82) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4134 u78 78)⟩,⟨⟨Z811,(R (R Z5488 u87 87) u106 106),Z811,Z811⟩,⟨Z2138,Z6430,Z2138,Z2138⟩,⟨Z3198,(R Z7375 u118 118),Z3198,Z3198⟩,(R Z4564 u106 106)⟩,⟨⟨Z1298,(R Z5670 u124 124),Z1298,Z1298⟩,⟨Z2338,(R Z6696 u118 118),Z2338,Z2338⟩,⟨Z3454,(R Z7813 u118 118),Z3454,Z3454⟩,(R (R (R Z4959 u76 76) u87 87) u106 106)⟩,⟨⟨(R (R Z1494 u85 85) u94 94),(R (R Z5786 u120 120) u124 124),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2535 113),(R Z6858 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3735,(R (R (R Z5070 u78 78) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R Z5254 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1871,Z6139,Z1871,Z1871⟩,⟨(R u113 Z2955 113),(R Z7237 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4182 u78 78) u124 124)⟩,⟨⟨Z941,(R Z5538 u96 96),Z941,Z941⟩,⟨Z2156,(R (R Z6526 u94 94) u118 118),Z2156,Z2156⟩,⟨(R u63 Z3238 63),Z7644,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4654 u106 106)⟩,⟨⟨(R (R Z1336 u82 82) u94 94),(R (R Z5715 u96 96) u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2358,(R (R Z6752 u68 68) u82 82),Z2358,Z2358⟩,Z3521,(R (R Z5002 u76 76) u96 96)⟩,⟨⟨(R Z1525 u22 22),(R Z5832 u120 120),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2551 49),(R Z7047 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3799,(R (R Z5125 u78 78) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17326 ok17326)
