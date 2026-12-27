import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s27170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087604776) (lf 57349) (lf 57349)) (node (lf 32438747504683) (lf 123151745351732) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092909203) (lf 9003001981259928535060) (lf 133605092909203) (lf 133605092909203)) (lf 16577880247)) (node (node (lf 11544002698) (lf 954842293356625936) (lf 11544002698) (lf 11544002698)) (node (lf 33538930286643) (lf 15033303136) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241869909) (lf 103361341259824) (lf 6241869909) (lf 6241869909)) (lf 9445872513900345000124)) (node (node (lf 5838675991) (lf 10469408796) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 846767995786592294) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990887) (lf 9002947957855609290808) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 1319055) (lf 11543314476) (lf 1319055) (lf 1319055)) (node (lf 7315529803) (lf 8560136001704948105224) (lf 7315529803) (lf 7315529803)) (lf 16040943823) (lf 3375445))) (node (node (node (lf 4764803079) (lf 1597552) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (node (lf 16443482325) (lf 7674692302657953431590) (lf 16443482325) (lf 16443482325)) (lf 16712130745)) (node (node (lf 1187857) (lf 1008892084880637976) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1008923970718318664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 105181121531399715726983196) (lf 1044949469739221040) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 2105583)) (node (node (lf 10330428900450345582600) (lf 981870486714122268) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138551150198956) (lf 13289119814) (lf 138551150198956) (lf 138551150198956)) (node (lf 6912794663) (lf 9002947960054632546364) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 6509830161) (lf 8265105209906579554348) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967695) (lf 1098953083654602760) (lf 131405666967695) (lf 131405666967695)) (lf 1990771) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 6715389541134645952528) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384971431) (lf 12483166266) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711868629) (lf 101166478721066) (lf 16711868629) (lf 16711868629)) (lf 16980599019)) (node (node (lf 1204243) (lf 138546787024920) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 963886876006727764) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135030266232471708) (lf 7674692309255023198258) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658034785)) (node (node (lf 1286173) (lf 11274715176) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 120953527591004) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 120960238452816) (lf 66527500509225) (lf 66527500509225)) (lf 3522871)) (node (node (lf 100617059377319) (lf 837765195719196718) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523123217) (lf 6936777493816350752788) (lf 44535523123217) (lf 44535523123217)) (lf 68727597867093) (lf 3375473))) (node (node (node (lf 1171595) (lf 9664266256) (lf 1171595) (lf 1171595)) (node (lf 62125695639569) (lf 123159127523406) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510733439131) (lf 936846584397054000) (lf 121510733439131) (lf 121510733439131)) (lf 68726792364093)) (node (node (lf 15944596496403) (lf 1008919572671741976) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124558541550665754) (lf 747672311309844488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305041) (lf 103366441533496) (lf 15101305041) (lf 15101305041)) (lf 3440913)) (node (node (lf 12684861589) (lf 7822347321140702724136) (lf 12684861589) (lf 12684861589)) (node (lf 57729259986953) (lf 801715503818473480) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 936859780415881290) (lf 16846250187) (lf 16846250187)) (lf 3260747)) (node (node (lf 57727112241161) (lf 12482723892) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027440272) (lf 115458653700116) (lf 14027440272) (lf 14027440272)) (lf 1135043461982863588) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 548916) (lf 155659) (lf 155659)) (node (lf 102816082665643) (lf 1008919572671742004) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206032956583854226) (lf 765703199339659302) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2039929)) (node (node (lf 5301739535) (lf 8265123208911926280208) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299827) (lf 16912449648) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241869853) (lf 13959299120) (lf 6241869853) (lf 6241869853)) (lf 1056891)) (node (node (lf 12282159239) (lf 100066027552796) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 12819185706) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 1098979471933669432) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 1564827) (lf 119858310889516) (lf 1564827) (lf 1564827)) (node (lf 182526178623562) (lf 115457848393736) (lf 182526178623562) (lf 182526178623562)) (lf 16040714415) (lf 3490133))) (node (node (node (lf 11208302727) (lf 774698303697911824) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 123157516910646) (lf 59927477755949) (lf 59927477755949)) (node (lf 1098999269653364884) (lf 11140956198) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712114409)) (node (node (lf 10035389081661512728584) (lf 954855485616750616) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135802102669491) (lf 1008926169741606984) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766869) (lf 1098993765584617520) (lf 139103053766869) (lf 139103053766869)) (lf 2056431)) (node (node (lf 6107389979) (lf 927827292662120476) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 13959422032) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 1098981670956924988) (lf 15638257831) (lf 15638257831)) (lf 3244337)) (node (node (lf 319523) (lf 1116987273641852972) (lf 319523) (lf 319523)) (node (lf 8781650092566125297862) (lf 801722100888240148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577896691) (lf 3473761))) (node (node (node (lf 79791760605869319544422404) (lf 774698308261478416) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071961176664260774) (lf 1008908578629353530) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15034138836) (lf 114360618450986) (lf 15034138836) (lf 15034138836)) (lf 16846315707)) (node (node (lf 5570453523) (lf 589848) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119913) (lf 1117009263874408532) (lf 66524279119913) (lf 66524279119913)) (node (lf 778327) (lf 108863597101106) (lf 778327) (lf 778327)) (lf 17249018081)) (node (node (lf 85837127663781805736280084) (lf 102265856147496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 6789068426640514777096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 120960372670546) (lf 136904835915945) (lf 136904835915945)) (lf 3350935)) (node (node (lf 127005875314855) (lf 117659421818926) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965257) (lf 7674674278363839266836) (lf 7583965257) (lf 7583965257)) (lf 112434676557187077582389332) (lf 3482023))) (node (node (node (lf 11476787339) (lf 119856431841296) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 119860995244116) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410684874907) (lf 12348489776) (lf 120410684874907) (lf 120410684874907)) (lf 114852675792889672121417788)) (node (node (lf 29138736029701) (lf 119854284357656) (lf 29138736029701) (lf 29138736029701)) (node (lf 138001394393267) (lf 9127583752) (lf 138001394393267) (lf 138001394393267)) (node (lf 17248821457) (lf 846777892263657528) (lf 17248821457) (lf 17248821457)) (lf 3293461)) (node (node (lf 8117414157133615939732) (lf 963862686750916648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663051) (lf 891787497708060680) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 8560280156475442823248) (lf 7584194667) (lf 7584194667)) (lf 3408207)) (node (node (lf 57728185999369) (lf 589876) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 134150351650836) (lf 1728595) (lf 1728595)) (lf 1135043461982748884) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 589859) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 1008923970718318644) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995624981) (lf 11140464678) (lf 51132995624981) (lf 51132995624981)) (lf 13872528070710259515448)) (node (node (lf 11745239183) (lf 1134986279256981520) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 113257214492744) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555767837) (lf 884784) (lf 53332555767837) (lf 53332555767837)) (lf 1007735)) (node (node (lf 13745439023113) (lf 117658213859356) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570745373) (lf 778288) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 115461338054716) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 1564815) (lf 138550008840236) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465414) (lf 134149546344456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 70926084186161) (lf 3490135))) (node (node (node (lf 11208417415) (lf 954842291477086224) (lf 11208417415) (lf 11208417415)) (node (lf 1417387) (lf 100063074910262) (lf 1417387) (lf 1417387)) (node (lf 16577650899) (lf 828755793683021866) (lf 16577650899) (lf 16577650899)) (lf 17249018041)) (node (node (lf 9731956873) (lf 11543085080) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 123152819290184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890928797) (lf 1099005860212703280) (lf 123709890928797) (lf 123709890928797)) (lf 1958111)) (node (node (lf 12550643867) (lf 981870488190664732) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 15570821224) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 127556637229126) (lf 16577781927) (lf 16577781927)) (lf 3309875)) (node (node (lf 1409192) (lf 981880382318608430) (lf 1409192) (lf 1409192)) (node (lf 8781650092016033906830) (lf 891794094777827348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880275) (lf 3195235))) (node (node (node (lf 92368641532038) (lf 79169669464080) (lf 92368641532038) (lf 92368641532038)) (node (lf 26941189365777) (lf 14362001480) (lf 26941189365777) (lf 26941189365777)) (node (lf 16644833492) (lf 8117477213021594533930) (lf 16644833492) (lf 16644833492)) (lf 9298289549712696230074)) (node (node (lf 14161191059) (lf 14630469656) (lf 14161191059) (lf 14161191059)) (node (lf 12416630952) (lf 9298167937122211463254) (lf 12416630952) (lf 12416630952)) (node (lf 1827031) (lf 134152364916786) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 10537361557) (lf 117659019165736) (lf 10537361557) (lf 10537361557)) (node (lf 127007486173319) (lf 8117233999950018412552) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117020816129425576) (lf 14764834908) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3227975)) (node (node (lf 1035923583082487942) (lf 136351119769646) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7583965201) (lf 9002839851673342902292) (lf 7583965201) (lf 7583965201)) (lf 139104933028083) (lf 3277173))) (node (node (node (lf 13624500363) (lf 138548129792016) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 138552693194836) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 101162317971504) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067245757)) (node (node (lf 117108525670547) (lf 756690502795198492) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109979) (lf 105013292957716) (lf 138001260109979) (lf 138001260109979)) (node (lf 827427) (lf 114361557975096) (lf 827427) (lf 827427)) (lf 3490073)) (node (node (lf 778273) (lf 95669054717996) (lf 778273) (lf 778273)) (node (lf 129207314800843) (lf 74774038839304) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194605) (lf 1098992666073202768) (lf 7584194605) (lf 7584194605)) (lf 3539279)) (node (node (lf 15637749927) (lf 14630469684) (lf 15637749927) (lf 15637749927)) (node (lf 102158438020455122562727954) (lf 7674755343157132083220) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8121147479) (lf 3359103)))) (node (node (node (node (lf 106662426919046) (lf 14228676692) (lf 106662426919046) (lf 106662426919046)) (node (lf 1053944579064430763) (lf 1135026961187029044) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1531287651155091476) (lf 1098969576328527910) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 136905775554793)) (node (node (lf 11745222791) (lf 10469212184) (lf 11745222791) (lf 11745222791)) (node (lf 11363716799950966136852) (lf 116555749425224) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8389369941) (lf 1044943972181000240) (lf 8389369941) (lf 8389369941)) (lf 974943)) (node (node (lf 10330320810210796666888) (lf 136349911810076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 139100906021037) (lf 12819300408) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892455) (lf 134153036005436) (lf 1892455) (lf 1892455)) (lf 3195179)) (node (node (lf 2214830097) (lf 7822347323339725979692) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967755) (lf 8560280116893024223240) (lf 131405666967755) (lf 131405666967755)) (lf 111225344864161882050265136) (lf 3490139))) (node (node (node (lf 1122313) (lf 7822122127965194256400) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 116560715481146) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650839) (lf 936842186350526506) (lf 16577650839) (lf 16577650839)) (lf 8389615707)) (node (node (lf 14026940553) (lf 4832264216) (lf 14026940553) (lf 14026940553)) (node (lf 1515577) (lf 954876378217087054) (lf 1515577) (lf 1515577)) (node (lf 1008927827197329564) (lf 7674674294856513683506) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658067577)) (node (node (lf 12550627467) (lf 94569274638376) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 884831) (lf 1630403) (lf 1630403)) (node (lf 62129454243913) (lf 120959835799626) (lf 62129454243913) (lf 62129454243913)) (lf 3522869)) (node (node (lf 1867948) (lf 6863008546213539004462) (lf 1867948) (lf 1867948)) (node (lf 7583965263) (lf 1044916484390125588) (lf 7583965263) (lf 7583965263)) (lf 16309182643) (lf 3211625))) (node (node (node (lf 11275468937) (lf 79172353818640) (lf 11275468937) (lf 11275468937)) (node (lf 62125695688721) (lf 16643981384) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357961242) (lf 828760191729549360) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70926889558077)) (node (node (lf 14161240211) (lf 16912449560) (lf 14161240211) (lf 14161240211)) (node (lf 16644513960) (lf 1135026961187209306) (lf 16644513960) (lf 16644513960)) (node (lf 12986944728738600452128) (lf 8560226096787239862322) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178761)) (node (node (lf 10805813397) (lf 136350717116456) (lf 10805813397) (lf 10805813397)) (node (lf 1035945575395639430) (lf 91268592222216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 16375513196) (lf 7315742763) (lf 7315742763)) (lf 3375433)) (node (node (lf 31339370061863) (lf 12214255668) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192721) (lf 9002857866071852417044) (lf 62128917192721) (lf 62128917192721)) (lf 139104933028053) (lf 3408249))) (node (node (node (lf 11611119761) (lf 7822347307946563190800) (lf 11611119761) (lf 11611119761)) (node (lf 133053390700723) (lf 138552827412566) (lf 133053390700723) (lf 133053390700723)) (node (lf 1810525) (lf 909830483788398640) (lf 1810525) (lf 1810525)) (lf 141304224522429)) (node (node (lf 116558702747794) (lf 7822194192156302082076) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227824150619963546) (lf 936830092729516052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 12348915768) (lf 1925349) (lf 1925349)) (lf 3440925)) (node (node (lf 778263) (lf 94565516607532) (lf 778263) (lf 778263)) (node (lf 1053955576127045770) (lf 6936804508817045258248) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7584211047) (lf 3195219)) (node (node (lf 15637749897) (lf 16912449588) (lf 15637749897) (lf 15637749897)) (node (lf 133605361361107) (lf 9002947938064399990804) (lf 133605361361107) (lf 133605361361107)) (lf 16712130791) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 13087637548) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 7516782644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 133605361344659) (lf 1044916484659019796) (lf 133605361344659) (lf 133605361344659)) (lf 16577781975)) (node (node (lf 11544002704) (lf 9298113855443775946768) (lf 11544002704) (lf 11544002704)) (node (lf 31339638579221) (lf 136354475212896) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605909) (lf 1098981670956531760) (lf 68725718605909) (lf 68725718605909)) (lf 1153060609606779068)) (node (node (lf 5838921751) (lf 85766739230748) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 12819152934) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 990893080339775544) (lf 1892547) (lf 1892547)) (lf 3440927)) (node (node (lf 1564833) (lf 113261241024556) (lf 1564833) (lf 1564833)) (node (lf 7315628107) (lf 108860778528776) (lf 7315628107) (lf 7315628107)) (lf 16040943791) (lf 3391829))) (node (node (node (lf 4765048839) (lf 16644595832) (lf 4765048839) (lf 4765048839)) (node (lf 33538393350187) (lf 12214403126) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832803989) (lf 846767996659007526) (lf 14832803989) (lf 14832803989)) (lf 141303956283625)) (node (node (lf 26939175854089) (lf 85769423388696) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 117655261069384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890978005) (lf 114356457701424) (lf 123709890978005) (lf 123709890978005)) (lf 2105567)) (node (node (lf 1269787) (lf 1008892084880998428) (lf 1269787) (lf 1269787)) (node (lf 138551150198940) (lf 13288333382) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040927463) (lf 990895279363031100) (lf 16040927463) (lf 16040927463)) (lf 3408175)) (node (node (lf 10805813393) (lf 8265123224305089069100) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 91269397528596) (lf 131405532717255) (lf 131405532717255)) (lf 7852679251) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 94567664025616) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384971407) (lf 136351925076026) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711950551) (lf 7674674290458467172394) (lf 16711950551) (lf 16711950551)) (lf 16980599003)) (node (node (lf 1812111379) (lf 12214255640) (lf 1812111379) (lf 1812111379)) (node (lf 66524279136297) (lf 981901274516242516) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 8560136024794692288562) (lf 1826911) (lf 1826911)) (lf 8657969249)) (node (node (lf 51131384569877) (lf 92363808997416) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768226848834) (lf 127550597431359) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487820872) (lf 127557308317776) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359035)) (node (node (lf 96218610196615) (lf 11677532206) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192783) (lf 7674647256766074994708) (lf 62128917192783) (lf 62128917192783)) (lf 68727597867061) (lf 3408241))) (node (node (node (lf 1269899) (lf 113259361976336) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126824) (lf 13825343566) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 138003542139083) (lf 990889780730806320) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672658419804)) (node (node (lf 29138736029715) (lf 113257214492696) (lf 29138736029715) (lf 29138736029715)) (node (lf 94905178124558541550600218) (lf 765686709819359240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248821469) (lf 7674692312553558081592) (lf 17248821469) (lf 17248821469)) (lf 3457297)) (node (node (lf 14832345237) (lf 7896161319033439420456) (lf 14832345237) (lf 14832345237)) (node (lf 57729796874249) (lf 828737101985349640) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 990902975944425546) (lf 16846250155) (lf 16846250155)) (lf 3391821)) (node (node (lf 31339370061833) (lf 102259413696564) (lf 31339370061833) (lf 31339370061833)) (node (lf 123159329751184) (lf 120956211920916) (lf 123159329751184) (lf 123159329751184)) (lf 1135043461982863572) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218878664843) (lf 113257214492724) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056095482002) (lf 801731996492890150) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528440393785)) (node (node (lf 5301985295) (lf 981863891120898064) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412501) (lf 138555109113976) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 14093533232) (lf 68725718605853) (lf 68725718605853)) (lf 1056887)) (node (node (lf 14429642887) (lf 102265050841116) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 11409285162) (lf 33538661785629) (lf 33538661785629)) (node (lf 1089999768121016514) (lf 108864268189756) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3162407)) (node (node (lf 1826971) (lf 123156845821996) (lf 1826971) (lf 1826971)) (node (lf 1495254456089575498) (lf 120955406614536) (lf 1495254456089575498) (lf 1495254456089575498)) (lf 1076488969238724782) (lf 3359063))) (node (node (node (lf 13355786375) (lf 79168327057424) (lf 13355786375) (lf 13355786375)) (node (lf 1351112876781576234) (lf 12214730806) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 12618104422856248672278) (lf 134151559610406) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 136905641238713)) (node (node (lf 10035389090458612408334) (lf 92366493253656) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 100617327796375) (lf 119854284357704) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733455517) (lf 120953527566384) (lf 121510733455517) (lf 121510733455517)) (lf 2056383)) (node (node (lf 85232590957988797898440714) (lf 8265096193911231774748) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516143) (lf 14966980688) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 114362497499206) (lf 16040911047) (lf 16040911047)) (lf 3326257)) (node (node (lf 352291) (lf 11677368366) (lf 352291) (lf 352291)) (node (lf 8191291231262545068174) (lf 828743699055116308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846332147) (lf 3490145))) (node (node (node (lf 79791760605869320014209030) (lf 9150359758868735950864) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1071961176664260750) (lf 1135009369001164858) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136354475983060) (lf 127554758180906) (lf 136354475983060) (lf 136354475983060)) (lf 16846250203)) (node (node (lf 10134659219) (lf 13825064984) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119897) (lf 1135023662652325972) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 114361155321906) (lf 778319) (lf 778319)) (lf 141304157634784)) (node (node (lf 10478164998020239958042) (lf 11274879016) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 98531217821735768159698950) (lf 6936642379230459625480) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 127557442535506) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)) (node (node (lf 100617059360903) (lf 119858445107246) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416017) (lf 8117396136133673811988) (lf 5436416017) (lf 5436416017)) (lf 112434676557187077582258228) (lf 3506545))) (node (node (node (lf 13624270987) (lf 123154966773776) (lf 13624270987) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 123159530176596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855771) (lf 891813885987192880) (lf 138003407855771) (lf 138003407855771)) (lf 114852565098911132447113276)) (node (node (lf 46732801155093) (lf 123152819290136) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399583387) (lf 1044909887320743944) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101206689) (lf 9002857885863061717048) (lf 15101206689) (lf 15101206689)) (lf 3408153)) (node (node (lf 270363) (lf 1008898683024703528) (lf 270363) (lf 270363)) (node (lf 6107553867) (lf 936823494652854280) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 990906274479308880) (lf 7584194661) (lf 7584194661)) (lf 3440975)) (node (node (lf 10920940896786848227336) (lf 13825065012) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 50033618231379) (lf 8117459186528457113620) (lf 50033618231379) (lf 50033618231379)) (lf 2023543) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 589891) (lf 1204363) (lf 1204363)) (node (lf 102816082649227) (lf 117655261069364) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 909818389160394790) (lf 64327135158293) (lf 64327135158293)) (lf 13872496543863466164280)) (node (node (lf 13892722831) (lf 774704900767711256) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299797) (lf 963886874261880904) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389402717) (lf 16375513136) (lf 8389402717) (lf 8389402717)) (lf 1007727)) (node (node (lf 18143619751945) (lf 119857237147676) (lf 18143619751945) (lf 18143619751945)) (node (lf 95509714816837451367415836) (lf 12819251250) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16443580645) (lf 120958896275516) (lf 16443580645) (lf 16443580645)) (lf 3326247)) (node (node (lf 8191210140627507527822) (lf 94565516771372) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 8560199052099731406856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129722499121) (lf 3359067))) (node (node (node (lf 13355901063) (lf 79172353589264) (lf 13355901063) (lf 13355901063)) (node (lf 12684992683) (lf 981884781841825846) (lf 12684992683) (lf 12684992683)) (node (lf 14430134423) (lf 846770192460939306) (lf 14430134423) (lf 14430134423)) (lf 16712016057)) (node (node (lf 14026940559) (lf 954857684640038936) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 1135030259721961544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 134148204101680) (lf 139103322218653) (lf 139103322218653)) (lf 1958079)) (node (node (lf 14698127515) (lf 9298140883638609985564) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 15570108511) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 13288439878) (lf 15503777959) (lf 15503777959)) (lf 3326259)) (node (node (lf 15302230184) (lf 1008901980485484590) (lf 15302230184) (lf 15302230184)) (node (lf 1712209) (lf 936830091722620948) (lf 1712209) (lf 1712209)) (lf 16577880243) (lf 3260771))) (node (node (node (lf 9664798854) (lf 927820693310439440) (lf 9664798854) (lf 9664798854)) (node (lf 62125695688749) (lf 14630469704) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794139) (lf 8117504234619358806058) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 12013723795) (lf 15033171992) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 1008926170815397978) (lf 16644513974) (lf 16644513974)) (node (lf 1827023) (lf 8117477217419641045042) (lf 1827023) (lf 1827023)) (lf 3227907)) (node (node (lf 103914386186389) (lf 119858042454056) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035945575865442498) (lf 666607518889443336) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355080093864) (lf 134155183489116) (lf 136355080093864) (lf 136355080093864)) (lf 3260743)) (node (node (lf 1035927981128999046) (lf 138550143057966) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62128917192777) (lf 103364025614356) (lf 62128917192777) (lf 62128917192777)) (lf 136905641320661) (lf 3309941))) (node (node (node (lf 10537279627) (lf 981863889644355600) (lf 10537279627) (lf 10537279627)) (node (lf 133602945163411) (lf 123159664394326) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675162) (lf 1098979471933243440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067049149)) (node (node (lf 10470203538) (lf 92369446043676) (lf 10470203538) (lf 10470203538)) (node (lf 7010609527555859234970) (lf 860288693830090772) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 115461069619256) (lf 942183) (lf 942183)) (lf 3244315)) (node (node (lf 221207) (lf 837764092583641132) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 1098953083654111240) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389500973) (lf 1044956067077619804) (lf 8389500973) (lf 8389500973)) (lf 3211601)) (node (node (lf 128105521160359) (lf 15033172020) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020456222074355730) (lf 909808495837659156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8121147447) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 14362894422) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981860438154) (lf 123152819290164) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832804051) (lf 6936804525309719674918) (lf 14832804051) (lf 14832804051)) (lf 16712130805)) (node (node (lf 13892706439) (lf 85766739034136) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 1117009263874179144) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 108858899480624) (lf 6241820701) (lf 6241820701)) (lf 115457138689183988937637950)) (node (node (lf 10330428900450345598996) (lf 138548935098396) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139100906021021) (lf 12348809272) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 8117504244514963456060) (lf 7047274567) (lf 7047274567)) (lf 3244331)) (node (node (lf 6509830173) (lf 8265069181109560524844) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300559) (lf 990866692060708872) (lf 114912858300559) (lf 114912858300559)) (lf 111225898279995991998988336) (lf 3178845))) (node (node (node (lf 13745036271623) (lf 756683905725431824) (lf 13745036271623) (lf 13745036271623)) (node (lf 91277957943850287122169870) (lf 117660227125306) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116164807) (lf 990885382684278826) (lf 135804116164807) (lf 135804116164807)) (lf 8389615675)) (node (node (lf 14027071633) (lf 119852807651352) (lf 14027071633) (lf 14027071633)) (node (lf 31339772813353) (lf 8265105228598277226574) (lf 31339772813353) (lf 31339772813353)) (node (lf 9298167940976811344028) (lf 8117396152626348228658) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658067569)) (node (node (lf 14698111115) (lf 783718697629237288) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 1826924) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 127556905664586) (lf 66528037642313) (lf 66528037642313)) (lf 3359031)) (node (node (lf 1368103) (lf 100067235512366) (lf 1368103) (lf 1368103)) (node (lf 5436465169) (lf 81371108605972) (lf 5436465169) (lf 5436465169)) (lf 9224480056519836713138) (lf 3309929))) (node (node (node (lf 2885902347) (lf 100065222246416) (lf 2885902347) (lf 2885902347)) (node (lf 26941055115281) (lf 16912449608) (lf 26941055115281) (lf 26941055115281)) (node (lf 104576584825608357357895706) (lf 846774590507466800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727329366109)) (node (node (lf 14161436819) (lf 116553870278680) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 1135030259722092640) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 936846586276347954) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293449)) (node (node (lf 103914654638229) (lf 138549740404776) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489704943750) (lf 9002758780282980319240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 909835983628353606) (lf 7181262891) (lf 7181262891)) (lf 3424585)) (node (node (lf 26940786663433) (lf 954863182198259764) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901350691461298454544) (lf 108861583835156) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 136905641205973) (lf 3424633))) (node (node (node (lf 94568470151306) (lf 8265069165716397735952) (lf 94568470151306) (lf 94568470151306)) (node (lf 133053122240658) (lf 123159932829786) (lf 133053122240658) (lf 133053122240658)) (node (lf 6510321755) (lf 936852081955274800) (lf 6510321755) (lf 6510321755)) (lf 139104664395965)) (node (node (lf 14228357269) (lf 783712100559470620) (lf 14228357269) (lf 14228357269)) (node (lf 9224227823600260169882) (lf 1044940126843371540) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 134152767569976) (lf 1990885) (lf 1990885)) (lf 3473693)) (node (node (lf 86441664369572614215221262) (lf 1135001672419278892) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173196812426) (lf 101164197019656) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7584211023) (lf 3227987)) (node (node (lf 128105521160329) (lf 113254932742196) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410819158163) (lf 945837292856688660) (lf 120410819158163) (lf 120410819158163)) (lf 16712130775) (lf 13087408144))))) (node (node (node (node (node (lf 286725) (lf 13087653934) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 138546787188788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206034056162730178) (lf 9003056024455457079316) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16577781943)) (node (node (lf 1171471) (lf 9150548910053085855760) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 138553498501216) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398294557) (lf 13288128560) (lf 51133398294557) (lf 51133398294557)) (lf 1139548161054572732)) (node (node (lf 12282159251) (lf 1008892084880834588) (lf 12282159251) (lf 12282159251)) (node (lf 33539064438813) (lf 11140849702) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 9003002001051137835064) (lf 1990891) (lf 1990891)) (lf 3473695)) (node (node (lf 1269911) (lf 116559775957036) (lf 1269911) (lf 1269911)) (node (lf 7315628113) (lf 111059801817096) (lf 7315628113) (lf 7315628113)) (lf 16040911055) (lf 3424597))) (node (node (node (lf 9597689991) (lf 16913031292) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 116560447045686) (lf 59926672416811) (lf 59926672416811)) (node (lf 16443416725) (lf 114360350015526) (lf 16443416725) (lf 16443416725)) (lf 17249018101)) (node (node (lf 26940249612297) (lf 92362466721816) (lf 26940249612297) (lf 26940249612297)) (node (lf 101717107957927) (lf 1117010363385823304) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 1098992666072973360) (lf 139103322218715) (lf 139103322218715)) (lf 2105535)) (node (node (lf 3959660571) (lf 85769423749148) (lf 3959660571) (lf 3959660571)) (node (lf 138551150084252) (lf 13556768842) (lf 138551150084252) (lf 138551150084252)) (node (lf 16577798375) (lf 1044938474891575356) (lf 16577798375) (lf 16577798375)) (lf 3506479)) (node (node (lf 15100813469) (lf 1008900882047959084) (lf 15100813469) (lf 15100813469)) (node (lf 113813078204559) (lf 93468420816916) (lf 113813078204559) (lf 113813078204559)) (lf 7852679219) (lf 3408225))) (node (node (node (lf 79790579942186610048679940) (lf 774698305577123856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131403384938639) (lf 138550948364346) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950549) (lf 103365502009386) (lf 16711950549) (lf 16711950549)) (lf 16980598971)) (node (node (lf 3422724115) (lf 981884780365135896) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 1008922872280514644) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 846774593728774194) (lf 794719) (lf 794719)) (lf 17249050873)) (node (node (lf 10478020867438799962132) (lf 1008898681950601256) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98530627489893313900199942) (lf 127550597431391) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807456308923179341512744) (lf 13959528528) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178813)) (node (node (lf 127005338443943) (lf 113261375242286) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 6936804515414115024916) (lf 62127843434513) (lf 62127843434513)) (lf 66528305913909) (lf 3441009))) (node (node (node (lf 1400971) (lf 116557896908816) (lf 1400971) (lf 1400971)) (node (lf 91882494582086001678942224) (lf 138552290541646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733373595) (lf 1044932977064558640) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792889672658419772)) (node (node (lf 29139004497941) (lf 1008922871206674456) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648939) (lf 74773166424072) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304993) (lf 8117414170323392626744) (lf 15101304993) (lf 15101304993)) (lf 3490065)) (node (node (lf 121508719730837) (lf 954855487496159272) (lf 121508719730837) (lf 121508719730837)) (node (lf 1477237857751474246) (lf 846751500763267080) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 15772246187) (lf 1098989367538319434) (lf 15772246187) (lf 15772246187)) (lf 3457357)) (node (node (lf 57728186064937) (lf 981886979388424244) (lf 57728186064937) (lf 57728186064937)) (node (lf 123159329751184) (lf 127553281785876) (lf 123159329751184) (lf 123159329751184)) (lf 1117027414004498644) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (node (lf 129204361732267) (lf 1008922871206674484) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 828753594659766310) (lf 1744981) (lf 1744981)) (lf 66528306077753)) (node (node (lf 9731956875) (lf 1008885488885170192) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286613) (lf 963883575726948424) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510321749) (lf 14764703792) (lf 6510321749) (lf 6510321749)) (lf 1056879)) (node (node (lf 14429905047) (lf 10469572636) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810925) (lf 105015977410608) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315726437) (lf 111063291478076) (lf 7315726437) (lf 7315726437)) (lf 3211559)) (node (node (lf 1237135) (lf 11543642156) (lf 1237135) (lf 1237135)) (node (lf 182526178721872) (lf 127552476479496) (lf 182526178721872) (lf 182526178721872)) (lf 62129722695761) (lf 3408215))) (node (node (node (lf 11208351879) (lf 9663873040) (lf 11208351879) (lf 11208351879)) (node (lf 1351139265865949226) (lf 136351656640566) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12618104422856248573974) (lf 1044926380263669798) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712114361)) (node (node (lf 82209907429036952849072136) (lf 1134999473395925016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968418983) (lf 1117012562409111624) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 1098999263142838320) (lf 139103053766813) (lf 139103053766813)) (lf 2023663)) (node (node (lf 10537361555) (lf 954848890426392604) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 14093639762) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 115462009143366) (lf 16040911015) (lf 16040911015)) (lf 3162419)) (node (node (lf 417827) (lf 95662343880750) (lf 417827) (lf 417827)) (node (lf 8781650092566125297806) (lf 846758097833033748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443662547) (lf 3514795))) (node (node (node (lf 79791760605869320014209028) (lf 95667175669776) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1071961176664227982) (lf 13825065032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16644751572) (lf 11409391658) (lf 16644751572) (lf 16644751572)) (lf 16846250171)) (node (node (lf 10403094675) (lf 14227767320) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 981902374027870294) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 127555295051826) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 10478164998020038606868) (lf 113260972589096) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 127008023109831) (lf 81372987424776) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093924) (lf 134154512400466) (lf 136355080093924) (lf 136355080093924)) (lf 3162439)) (node (node (lf 819750800968704134) (lf 123156980039726) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7584096337) (lf 8560117993903508357140) (lf 7584096337) (lf 7584096337)) (lf 112434676543674628493180980) (lf 3539313))) (node (node (node (lf 11476885643) (lf 9664593936) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 14227996756) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407790235) (lf 936849882931986480) (lf 138003407790235) (lf 138003407790235)) (lf 114852675792886373586534460)) (node (node (lf 46732801187861) (lf 136347495825432) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393259) (lf 74774039224328) (lf 138001394393259) (lf 138001394393259)) (node (lf 9445746397716005126304) (lf 108863999754296) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424537)) (node (node (lf 270359) (lf 1134999473396514856) (lf 270359) (lf 270359)) (node (lf 7181393995) (lf 990866690986606600) (lf 7181393995) (lf 7181393995)) (node (lf 8389533805) (lf 9003002014245277368400) (lf 8389533805) (lf 8389533805)) (lf 3457359)) (node (node (lf 12416524455) (lf 14227767348) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020456222141603906) (lf 891794097328144404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8121147507) (lf 3506557)))) (node (node (node (node (lf 1597579) (lf 1597512) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 1008926169741606964) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 990883183661023270) (lf 64327672045589) (lf 64327672045589)) (lf 13872528070710259417144)) (node (node (lf 11745222795) (lf 783712100156669976) (lf 11745222795) (lf 11745222795)) (node (lf 11363464596172608782356) (lf 981901273039798344) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6510321693) (lf 936857579513495600) (lf 6510321693) (lf 6510321693)) (lf 1007711)) (node (node (lf 31337759285257) (lf 123155772080156) (lf 31337759285257) (lf 31337759285257)) (node (lf 11658900734476825231388) (lf 11946156082) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1908965) (lf 127555966140476) (lf 1908965) (lf 1908965)) (lf 3424553)) (node (node (lf 1318945) (lf 1116987273641525292) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929432590) (lf 8560226073697495678984) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129454063665) (lf 3391835))) (node (node (node (lf 13356032135) (lf 702640710196887568) (lf 13356032135) (lf 13356032135)) (node (lf 1548461) (lf 12482838586) (lf 1548461) (lf 1548461)) (node (lf 16577650887) (lf 11408900138) (lf 16577650887) (lf 16577650887)) (lf 9445854497302812360888)) (node (node (lf 114908697059465) (lf 11677319192) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 138546787516488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053717661) (lf 6936804531906789441586) (lf 139103053717661) (lf 139103053717661)) (lf 9445859000902036996286)) (node (node (lf 12550627475) (lf 1008892085954936860) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 884799) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 134153707094086) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391797)) (node (node (lf 15302230184) (lf 95665028235310) (lf 15302230184) (lf 15302230184)) (node (lf 5436465225) (lf 945837291111579668) (lf 5436465225) (lf 5436465225)) (lf 16846315731) (lf 3342691))) (node (node (node (lf 92368641532038) (lf 954842291477315600) (lf 92368641532038) (lf 92368641532038)) (node (lf 26941189333009) (lf 15033172040) (lf 26941189333009) (lf 26941189333009)) (node (lf 67626206978123) (lf 1044928579286925354) (lf 67626206978123) (lf 67626206978123)) (lf 68727732084845)) (node (node (lf 14161207443) (lf 917528) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475176) (lf 9298167939321234718810) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843297) (lf 909824988512075826) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 12684861595) (lf 123156577386536) (lf 12684861595) (lf 12684861595)) (node (lf 963883583311200390) (lf 9002677715489687502856) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080077480) (lf 15570141288) (lf 136355080077480) (lf 136355080077480)) (lf 3293511)) (node (node (lf 1035927981531652230) (lf 8265069182209072152622) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750363153) (lf 7674692292762348781588) (lf 53331750363153) (lf 53331750363153)) (lf 139104664576213) (lf 3252619))) (node (node (node (lf 11611021451) (lf 1008885487811231760) (lf 11611021451) (lf 11611021451)) (node (lf 133603213598867) (lf 14362214486) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 12616958000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224719069)) (node (node (lf 116558702747794) (lf 774704901304713244) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227824150620029098) (lf 860290892853379092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 120958627840056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 221199) (lf 11543150636) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 97865662087176) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623630630956) (lf 1098999263142969436) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3244369)) (node (node (lf 12416524425) (lf 917556) (lf 12416524425) (lf 12416524425)) (node (lf 133605092925651) (lf 8560226080294565445652) (lf 133605092925651) (lf 133605092925651)) (lf 7986667575) (lf 3473791)))) (node (node (node (node (lf 1105927) (lf 14631329882) (lf 1105927) (lf 1105927)) (node (lf 1053944578930204810) (lf 1135030259721961524) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16443416787) (lf 8560118003799113007142) (lf 16443416787) (lf 16443416787)) (lf 136905775554745)) (node (node (lf 13892968591) (lf 927827290380009496) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 1135023662652096584) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 1098987168514752560) (lf 68725718556701) (lf 68725718556701)) (lf 2105595)) (node (node (lf 10330428896601853558792) (lf 927827290380369948) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100905906333) (lf 12819333180) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047274535) (lf 8560226102284798001212) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 2214797329) (lf 927836088755142700) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967751) (lf 1044909887589253128) (lf 131405666967751) (lf 131405666967751)) (lf 111225898279995991730552880) (lf 3244381))) (node (node (node (lf 22541666230281) (lf 92368640737296) (lf 22541666230281) (lf 22541666230281)) (node (lf 91277957943850287122137102) (lf 119859250413626) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798001593970114710) (lf 801734199408476202) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8255135803)) (node (node (lf 114909770817673) (lf 123151745187864) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772813337) (lf 963883577471844430) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135030266232520860) (lf 9002839868166017318962) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067553)) (node (node (lf 14698373275) (lf 6862972514117985091624) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 16376127604) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 13556875338) (lf 66528037642281) (lf 66528037642281)) (lf 3424567)) (node (node (lf 88859811084653856798556166) (lf 819750797209681966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412361) (lf 1098959680723877908) (lf 53331750412361) (lf 53331750412361)) (lf 2007157) (lf 3342701))) (node (node (node (lf 5033385995) (lf 102264245534736) (lf 5033385995) (lf 5033385995)) (node (lf 62125695672361) (lf 116562057658446) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510733439179) (lf 11945787440) (lf 121510733439179) (lf 121510733439179)) (lf 68727329366077)) (node (node (lf 7748434236364146507923) (lf 119852807815192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 1564767) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095471648) (lf 9002947954557074407474) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3375377)) (node (node (lf 12684894365) (lf 954855485617012776) (lf 12684894365) (lf 12684894365)) (node (lf 57729796874311) (lf 765686706665242632) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 945864780647383110) (lf 16040943819) (lf 16040943819)) (lf 3457353)) (node (node (lf 57727649128487) (lf 981884780365135924) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573265) (lf 111060607123476) (lf 123709085573265) (lf 123709085573265)) (lf 139104664461525) (lf 3449251))) (node (node (node (lf 10470162570) (lf 927820695592353808) (lf 10470162570) (lf 10470162570)) (node (lf 133053390676114) (lf 14630649946) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725987057755) (lf 990895278289027120) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606975708)) (node (node (lf 1237015) (lf 95667980976156) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 765703202493775910) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 8560226100085774745656) (lf 1876163) (lf 1876163)) (lf 3490077)) (node (node (lf 1319067) (lf 100067101294636) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 8560117987306438590472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7584210991) (lf 3293523)) (node (node (lf 1044936279962468488) (lf 116553870278708) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361377491) (lf 8560280123490093989908) (lf 133605361377491) (lf 133605361377491)) (lf 16712130743) (lf 1597464))))) (node (node (node (node (node (lf 90119) (lf 426019) (lf 90119) (lf 90119)) (node (lf 90068884532266470469812234) (lf 981897974504865844) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929188018558074372242) (lf 1098959680724369428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577650871)) (node (node (lf 3154255887) (lf 9298122862643030704144) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834773) (lf 16643981424) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389369947) (lf 13556596784) (lf 8389369947) (lf 8389369947)) (lf 1153060609204125884)) (node (node (lf 14429642899) (lf 85769423585308) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 860290894329774122) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 1044936275868319800) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 1269903) (lf 117659287601196) (lf 1269903) (lf 1269903)) (node (lf 182525104881738) (lf 114358336749576) (lf 182525104881738) (lf 182525104881738)) (lf 16040911023) (lf 3473749))) (node (node (node (lf 10134560903) (lf 702640708586242064) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723179) (lf 119858981978166) (lf 59927477723179) (lf 59927477723179)) (node (lf 134705007206549) (lf 127554489745446) (lf 134705007206549) (lf 134705007206549)) (lf 141303956283577)) (node (node (lf 44533509398537) (lf 11274616856) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957911) (lf 1135024762163740744) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890977949) (lf 990907372917112880) (lf 123709890977949) (lf 123709890977949)) (lf 2056439)) (node (node (lf 6107144219) (lf 8265069172313467502620) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 14966931530) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 9003056046445689634876) (lf 15638257863) (lf 15638257863)) (lf 3178801)) (node (node (lf 15100813457) (lf 9298167914032467279916) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717199) (lf 765693307761541140) (lf 131405532717199) (lf 131405532717199)) (lf 7718199347) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 8264916043329066860560) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 855780147877691534) (lf 102262098165818) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136354475983060) (lf 108863060230186) (lf 136354475983060) (lf 136354475983060)) (lf 16846315739)) (node (node (lf 5570207763) (lf 12482723864) (lf 5570207763) (lf 5570207763)) (node (lf 31339638497305) (lf 9298167936022699835476) (lf 31339638497305) (lf 31339638497305)) (node (lf 778331) (lf 9002857882564526833714) (lf 778331) (lf 778331)) (lf 17249050849)) (node (node (lf 10478164982626875818004) (lf 100066832859176) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217785703672605851654) (lf 666607514862911496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 134154378182736) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326269)) (node (node (lf 100616656707719) (lf 116559910174766) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223433) (lf 101165002326036) (lf 6510223433) (lf 6510223433)) (lf 68727329169461) (lf 3457393))) (node (node (node (lf 1663115) (lf 117657408552976) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 846777889042399280) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672658288700)) (node (node (lf 46731190542357) (lf 116555749425176) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648923) (lf 12818907144) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345474257) (lf 8560136028093227171896) (lf 141302345474257) (lf 141302345474257)) (lf 3522833)) (node (node (lf 14832607389) (lf 9150539916047970631720) (lf 14832607389) (lf 14832607389)) (node (lf 12101532530700077023240) (lf 9127198728) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1126030764498567338) (lf 945870278205522000) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3359055)) (node (node (lf 57727649128457) (lf 1135009369000722484) (lf 57727649128457) (lf 57727649128457)) (node (lf 15034097808) (lf 9932996628) (lf 15034097808) (lf 15034097808)) (lf 1135041812513980628) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 13087752250) (lf 1204359) (lf 1204359)) (node (lf 102815948431499) (lf 116555749425204) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045651) (lf 846767993437683750) (lf 64327672045651) (lf 64327672045651)) (lf 113643749955258445950943288)) (node (node (lf 9731956871) (lf 9298167898639304491024) (lf 9731956871) (lf 9731956871)) (node (lf 64325524332597) (lf 1008919572671742024) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057749) (lf 15570108464) (lf 68725987057749) (lf 68725987057749)) (lf 1056863)) (node (node (lf 963870385950048390) (lf 116558702215196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570810909) (lf 1564720) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 114361826410556) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 1564823) (lf 136350985551916) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 9127690248) (lf 1695823) (lf 1695823)) (lf 62129722695729) (lf 3424599))) (node (node (node (lf 13355835527) (lf 927820693310210064) (lf 13355835527) (lf 13355835527)) (node (lf 12684992683) (lf 138550679928886) (lf 12684992683) (lf 12684992683)) (node (lf 14430134471) (lf 9003056034351061729318) (lf 14430134471) (lf 14430134471)) (lf 17249018089)) (node (node (lf 10035389090458612408328) (lf 94561490010136) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 7010591510958326464662) (lf 1135026961187029064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218709) (lf 127550597431344) (lf 139103322218709) (lf 139103322218709)) (lf 2023615)) (node (node (lf 10537361547) (lf 9298113862040845713436) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 14764728412) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 120959567364166) (lf 16577781959) (lf 16577781959)) (lf 3195187)) (node (node (lf 15369347241) (lf 927837185984856110) (lf 15369347241) (lf 15369347241)) (node (lf 8781650092566125265038) (lf 9932505108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443662515) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 9664102416) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189365801) (lf 14227767368) (lf 26941189365801) (lf 26941189365801)) (node (lf 16644833494) (lf 134151828045866) (lf 16644833494) (lf 16644833494)) (lf 16846119099)) (node (node (lf 12013707411) (lf 14362001432) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297257) (lf 1008923971792142422) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 11946262578) (lf 1827035) (lf 1827035)) (lf 3187075)) (node (node (lf 10478164998020239958036) (lf 116559507521576) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 118211393151111) (lf 7674512142180183867400) (lf 118211393151111) (lf 118211393151111)) (node (lf 128108541542568) (lf 127558113624156) (lf 128108541542568) (lf 128108541542568)) (lf 3211591)) (node (node (lf 1035927981531660455) (lf 11677859886) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 6510223377) (lf 828743702544842772) (lf 6510223377) (lf 6510223377)) (lf 112434676557187076642734132) (lf 3178869))) (node (node (node (lf 13624369291) (lf 136349106503696) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 136353669906516) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 1044936275599491120) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067245789)) (node (node (lf 83418980840616371454885892) (lf 138546787516440) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816351084699) (lf 860280997248581652) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 111063023042616) (lf 942181) (lf 942181)) (lf 3473689)) (node (node (lf 270351) (lf 9298275998224501112872) (lf 270351) (lf 270351)) (node (lf 99740291233317385788735498) (lf 1044909887320358920) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 1044949470007853136) (lf 68727060930605) (lf 68727060930605)) (lf 3490127)) (node (node (lf 11342766217) (lf 14362001460) (lf 11342766217) (lf 11342766217)) (node (lf 102157552558725185994768402) (lf 9002902902068126203924) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8121147495) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 13826023502) (lf 1597587) (lf 1597587)) (node (lf 837765199746654346) (lf 119854284357684) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12544308438262509879316) (lf 91266713255974) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 13872528070710125199416)) (node (node (lf 13892706443) (lf 837755296490422296) (lf 13892706443) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 1008922871206674504) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057693) (lf 945864778902454320) (lf 68725987057693) (lf 68725987057693)) (lf 974959)) (node (node (lf 84626873552489231146975240) (lf 10469900316) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399599773) (lf 936853737799548978) (lf 103916399599773) (lf 103916399599773)) (node (lf 2007269) (lf 12617351228) (lf 2007269) (lf 2007269)) (lf 3162411)) (node (node (lf 2214830105) (lf 1135001672419442732) (lf 2214830105) (lf 2214830105)) (node (lf 114912858300615) (lf 936823496532164616) (lf 114912858300615) (lf 114912858300615)) (lf 111225898279995991999184976) (lf 3473755))) (node (node (node (lf 7305658333200028598407) (lf 85771570872336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 113262180548666) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 891806189405732906) (lf 14430036119) (lf 14430036119)) (lf 2056315)) (node (node (lf 10805715081) (lf 426008) (lf 10805715081) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 1135043453861691464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520916) (lf 101167015591986) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2105473)) (node (node (lf 14698111123) (lf 9298167905236374257692) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 1564780) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 114362765934666) (lf 1908841) (lf 1908841)) (lf 3424565)) (node (node (lf 1867944) (lf 1135002771930906670) (lf 1867944) (lf 1867944)) (node (lf 6510223439) (lf 990873288056373268) (lf 6510223439) (lf 6510223439)) (lf 16846315699) (lf 3178857))) (node (node (node (lf 11275411590) (lf 981863889644191760) (lf 11275411590) (lf 11275411590)) (node (lf 62125695688745) (lf 917576) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398212635) (lf 1098971775352274986) (lf 51133398212635) (lf 51133398212635)) (lf 68727732084797)) (node (node (lf 12013756563) (lf 16643981336) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475176) (lf 1117012562409291866) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450695248) (lf 8117504239017405317170) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3350935)) (node (node (lf 14832345243) (lf 11275206696) (lf 14832345243) (lf 14832345243)) (node (lf 1035941177349128326) (lf 6789149491433807593480) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 134155988795496) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 1384489) (lf 1135002771931398190) (lf 1384489) (lf 1384489)) (node (lf 62127843385361) (lf 846758101054357524) (lf 62127843385361) (lf 62127843385361)) (lf 139104933028069) (lf 3375481))) (node (node (node (lf 11611119755) (lf 79172353982480) (lf 11611119755) (lf 11611119755)) (node (lf 102266796662930) (lf 136353804124246) (lf 102266796662930) (lf 102266796662930)) (node (lf 9224371956382669815962) (lf 891816085010481200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719037)) (node (node (lf 14228299922) (lf 94568469331996) (lf 14228299922) (lf 14228299922)) (node (lf 9224227824150620029082) (lf 9932890132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 127555697705016) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 188431) (lf 954857684640104492) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 801715507710803976) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 1099005860212736104) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 15637881001) (lf 16643981364) (lf 15637881001) (lf 15637881001)) (node (lf 118211795902611) (lf 936830093601931284) (lf 118211795902611) (lf 118211795902611)) (lf 16712130803) (lf 3506559)))) (node (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (node (lf 1053944579064422538) (lf 138546787516468) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14295916693) (lf 103365233573926) (lf 14295916693) (lf 14295916693)) (lf 16712130793)) (node (node (lf 7600842263877932630150) (lf 981870486713761816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 981902372551442504) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 990906273405468720) (lf 8389369885) (lf 8389369885)) (lf 2105591)) (node (node (lf 10330428900450345598984) (lf 954848888547246108) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916332482716) (lf 12617244732) (lf 103916332482716) (lf 103916332482716)) (node (lf 7986798663) (lf 936852083834486844) (lf 7986798663) (lf 7986798663)) (lf 3391789)) (node (node (lf 6509830169) (lf 8043735273822407524396) (lf 6509830169) (lf 6509830169)) (node (lf 114912858267791) (lf 9003056017858387312648) (lf 114912858267791) (lf 114912858267791)) (lf 111225898279994892218925104) (lf 3293533))) (node (node (node (lf 40133852274697) (lf 756683909751963664) (lf 40133852274697) (lf 40133852274697)) (node (lf 96218744414351) (lf 123157785346106) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101255893) (lf 6936804527508742930474) (lf 15101255893) (lf 15101255893)) (lf 16980599027)) (node (node (lf 936836693155233928) (lf 7516618776) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279136309) (lf 9298167932724164952142) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135028616763703452) (lf 103366038880306) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658034801)) (node (node (lf 8043618171440365453450) (lf 95668786282536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 16375513183) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 115462680232016) (lf 62129453998121) (lf 62129453998121)) (lf 3506487)) (node (node (lf 88859811120682653817520134) (lf 102266258800686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434569) (lf 6789203541226405904404) (lf 62127843434569) (lf 62127843434569)) (lf 66528306159701) (lf 3285391))) (node (node (node (lf 5033517067) (lf 837748703044780048) (lf 5033517067) (lf 5033517067)) (node (lf 62125695672337) (lf 119860592590926) (lf 62125695672337) (lf 62125695672337)) (node (lf 138003542139091) (lf 891810587452260400) (lf 138003542139091) (lf 138003542139091)) (lf 68727329235005)) (node (node (lf 1220629) (lf 7516782616) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 127556167467103) (lf 33539064422427) (lf 33539064422427)) (node (lf 12987084341976450596896) (lf 1044932977333436466) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3408145)) (node (node (lf 14832378013) (lf 1134999473396187176) (lf 14832378013) (lf 14832378013)) (node (lf 44535120453641) (lf 93467615510536) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 990900776921169990) (lf 16040943787) (lf 16040943787)) (lf 3244363)) (node (node (lf 31338833174537) (lf 100063074762804) (lf 31338833174537) (lf 31338833174537)) (node (lf 15034097870) (lf 114359142055956) (lf 15034097870) (lf 15034097870)) (lf 9298276040563618513108) (lf 3473785))) (node (node (node (lf 11543904394) (lf 7896161305839299887120) (lf 11543904394) (lf 11543904394)) (node (lf 1089973376620322962) (lf 138553095848026) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555816989) (lf 1044938474622779440) (lf 53332555816989) (lf 53332555816989)) (lf 1153060609606975676)) (node (node (lf 3691192343) (lf 819740897712701468) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504365) (lf 801731999512805414) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925351) (lf 936849884811231288) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 1319063) (lf 102266124582956) (lf 1319063) (lf 1319063)) (node (lf 6241787979) (lf 103363220307976) (lf 6241787979) (lf 6241787979)) (lf 7449731119) (lf 3342675)) (node (node (lf 1400875) (lf 119852807815220) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 990873289130475540) (lf 120410953375891) (lf 120410953375891)) (lf 16577880279) (lf 13087506460))))))
set_option maxRecDepth 524288 in
private def p27170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c3bb469b8fea1a6a3d8c7f90d351c263fb869a8e0f1fc434d44f58f6613d2382c7b109e91c0e3da84f482f71c1c0bd47018e0a05ea37bc70902f51bce381817a8dab1c040bd412b8de604aa005c6d500151b4e369800a8d9b1b3400546678336131426e87a50fd61bdc09281490fd218ec33387a31d0b1fcc3a1828b05c30c9c17042e3864e0b8a22cc4c708b110ae264842a885b1324216439189960e421cac4cb07290fc619b83f089b7131426d44d7898a135a26cc4c509b139360f78e4c9d0707c40d94e5b865a396a6ddc4cf1b7539460f78e509c9f1aa47274e45865a391270ac1a11c2937fe19d8dfe9c030cec7004e078b72381a6f4c33b1bd1377e1938dde9be30cec6f84de7899e379a002c32d000936662568d9884930cc412443b189a60ec2237c4cf08dd0df619d837c86ef0cec1bb437586760dd21d5c4d307550ea626983a8875f134c1d742b1865e0ac215ac32f05690ade19782b6880b0cf420242fb865a0bea17ac32d05e90bce19682f288170cf4205435986720d6221ec4d108790abe19782ae85670cbc15945e9812a17a21adc33906b50d5e19c835686a70ce41a9435586720d521bcc33b06f10dee19d837a88130cf42044477899e11da239c4cf08e511c6267847088eb133c23a4d878676361a276c4cd09d939b619c8e6c9d03145c0db4dcb865e372a73fc0bf005a074273ec11b1cf71e9c376c7dd0dd939e6123809900a302440284e778a02178238ac7dd0e291e463d687908e7b1f7439e4e75839e39ce27b81b69ce3108c07d46e98dd21f4a737c6b5048a064a736c0350a660d6a735c099012a006272bcdf91cad360609c8d809cd3096c12e886c9ccf232451182c11295101e19e84069c9b3934732c4f7036935262098d489cc7104c6a54e61827602340c94e5f83361ebc0a486ff8e961bfa72ec1290c7a0fac22c4e5b8c8a0bd226fc4c509bd39663d387db8fba1f6a72bc4c50336124426d42c38586229c162894685870b3416188c29cab29b453a83eb14f9394e34f86a70cf9101e2dc8406945b28b446b440781b6101a17bc32d05ed39460148050945b25641608a2c9c9f1a843414e4d8052074a296c5310a5a1ad2725c20905e909ae0d6826a9c9309644e84e47867a03442034e458c8a0bda721c33d080d390628d80210a8e01243ddc7bb0db71e8436d4e3f8672149c1ab4e3d8a52073a17cc32d05f138ee196864505f138e62b28071043938de35c85c30ccd0936198824c9c6b145c0dc4e338492161e2c385830a1538c60f682b303a938be6c88e2f13b20b144fb4e2f9b2222da716cc1103c2323a715c32d0b5616bc17a4e29846a06e2713c5170bc11ba63d086e89c4b18b416c4e238cf610842f14e2189fe14043284e1f89f213ec3284cd381da0522628ccd305ba31421d6c4cd07ba024c1d64e1d87b2068404386e38f521f2437180aa9c3715f41958259010e08ea70cc6bb0c7215b424386690b36385e3f487eb0f85385626286c307b21372343c07900ee1a1c01680189c2708d463a4e119bea1b1435a4e0f834e37ca706c05f0409382e105820d06f51cb63f1872c9c13095c4264e0781b6102a150c3290541381619c802f013a0d6a701c0191b3609cc1594e0180ce0dda6ffc133025e0dda6fec4d11b3a006409681928e431fcc3904dfb898a13740a38df98f4a37de3f586f69beb190431f850a9be7024405f4df180ce0de26f7c643095a1a0a6f6c12708b537ae2be82570b3936be269809d1b5d37a6033837a9bcf191c1fc84729bcb12b46f1c31d0d091eae3d687aa9bc336c400c4ddf8c7a04a41704ddd8bb21a026edc5b901b609ea6ecc5a90a1617e42f24dd782ce02026eac65b082a17326e9c2eb0325374605c807e9b9f057405b807a9b9b19742e64dcb8c0e04341594dc98b6e193c13e4dc78c32188c35a4dc5820217c408f8dc38c2a370637887ad0fc136fe21280fa9b7b0ca407f85f30546185439d87f30fad36ee3218472836714540d94db980ca01ea6dbc61f1b6b18bc35a4dad867636b26d9cdb101e536b62b2807106f1308e67481ed1845001632682f4800700140018dac9b63033406581928f7307b40d8470b8f721c2a6d7c5890759092e198824a9af3134c2c483b08d0f05440ac80770326032c6bc46858d0a1a743434d7980fa00640a881591af136b62d2826a8eab32341c18c868e27134c1d646d78dae1c4a3a6c7110f421d52367c6cf0e991ee63f187b68ecb1f243b247178fc61c5a3a7c38319191b4636887b88e5f1b443a7470d8e1a1f943974dab8fca1c326d4c5151aa9091e19882469b4f1c343f287189b4b1f8c385471b8faa1c6a6d1c0d1083e03e26d0c7a91b3f1f243714d9d820e042c00c4d9b8212041400c4d998c8604cc2394d978e861fcc3f34d95819e09ea6c9c04f003117a635286a10416092a2f1c5e909f6178a6c8cd9105960afc4614d91945a0af446b4d8f85fe28e26c6c5950b26341a6c5c0cf1b1316bc13d4d87825e04cc1bd46a38d461a8419c833b076136166c28d8719720a246804d87851e0a0466e4d859982338c1428d209b07140413881d49b031a9434e820f05f135fe41087fb04b220126becd7d0b26163463f4d7d99021654692487b9afa21ec43bcab1079e21da43dc3c707960ed443d4d7d87920f341dc8a8e9af700b46bcc0310325) (q (ReplayFast.packedGroup 6 0x15f479d4f85864e18ec3834f8393d20c0c51a44018a020d5c200843c9dc316dc7704f81909e0f3c4f94f7f8c7619a2792c0191cd63c927bec5d50bba161a7bdc24b049a08340e2850a9dcb022c7724f79827a193c2394f77811a023c00c4f75863238ea7b9c605056d3dc60d083d509bd3dbe08085f108551fbe24f83090fdd3db63d387a90fb61efc30a86970b2d1ebe7b080188e83137c15187410f5d37860328de09ed70194040492987a60ef44944f6987862492748c19b024e11fc74884da9eb70b147ad42a3858a03fc2f982a292df14ec4b74f67821a10f27b2c6391c153d8e2f886109eb703fc7ad4f6181b203540c949338926125423d89329ebf15cc2b888ee925f0ec41ef448d89261254246892e9ebb003402b4f5b8d823b260cf8ec89eb300340404f57865a04c40c94f5582620be2780c03f1e013bf66c18efc9e23086c2c08f109ea7162404e83ae9ea3056c6d84f4f80ca086a77cc31b1df13a9e31e8ea69e9b04c47224f4b8b5e17927a4c127090a334a2aac1990d763b5a2a9c55309ee1552782c1311e091e862c48e4b013a09343d081c3038a0d641d84117824a0c9c0cc81450df21bd437686d50146045a7a3c01f037d3d161f08f2b8b123caa7a1c03f023d3d062b1821c9e7f03940cb81489e7b18e43344f3b84b2166a755ceab029d3ce608282ae9e6f1db43d44f3382063cca79ac0cf04ed3cce26483270bea09a415087410f613cc620584289c171af470542d5849a070c0e582d49e5f39ac1264f2d867a0cec2384f2b813a093271ccdaf1c72392a794c00f01e530062e380ed18013b3e767876a8def1bdc3b84f278d3e1a8479147ef824a18ec3f7814a8de71bb43794667892e199a66cc58f19b13c96105824a8da31b443824f218382092412386ad1e413c8e0e0824d1e43063415a4f1f8412392e04e8e4a9e3b00e40dd853703f93c6e35586829e3336c407b4f178c9a084417c4ee3865a3b8a78acded0031382670484da9e27061c05f4f118aca1c4a743c19701ce048474381469e1f033c07b4f0d89f214142f24f0b8f2a1e92784c08901553b5e2b68ed69d431b1c7504ead8d523ab2783c1cb04de00622a8c5150aa104be096812f1b253c161048e3a9e0704b409780189e0303fc08f4eff867e0ec277ec2ab04f53bee3ca87689df304c471d4ef7825a03c40b44ef589be39ec0904ef38d3e1a9c3414ef1884a03da776c6c71dd93bbe068841f01ed3bb632286829dd707c47404ee98bfe1ad2773c36b1dcb15fc1c94ee38c920bdc770c5b30d693b7e2bf823a9dbb00ac0294edb8c9a0be276cc643094a1a0a76bc0870afa375276ac4970d7a1372769c2090d3a1a8417c81871d59387612c8e1c9da31aa417c475d8eba1ea2767c78f085902b601f80ac9d9b19a43f687ab09ad3b2e0d0803f1d93137c73d811e9d8f091c126858304393b1637686e09d8737dc3d284d8815f00fc0578da109bd3b0631e836b08b53afe10685669d7b366c15a4ebb81160e5275cc64f08ed3ade03a80189d6b17d4081842c9d67066c7484e8f8af63a3a13ac649026a09d417d4eb1811202a2757c0911d5b08241254e978ada1aec24f81270c720dac3348e9708b53aae37c86ed02353aa63c986f48fdf19a437fc6ff0fdd0b8e094863d05c51bee37d80aa9d4f04a422d4ea580520742751c6bd092615cc705ce0b09b93a860d284b309d93a7e09984749d3b104c69f4e9b8a660d6274cc63908b53a5e3a487ec8d1b39bc2cd459f827a193c23a45998b3e1a342cc4e9583361372749c09104953a466fc814a9d1f02241c94e8d80ce0202745c14b1bf21372744c57b06820e52743cdf70dd539be72e84de9cc30fac22c4e5d8f561f2a3e6c7cd0159392e2c4824a9c8315fc11e4e338ece0e52718c5270aa1383611a81b08df7367c37d4e0b8cd238263da87a49c0736840564dfb8a2a06da6f6c025004e064a6eec17b0e113756055859b0f9b1b9c3e644f58f6613d26dec6390f3128b604480ac8ff3036c2dc827c8fef0cc473747f59c6207423f9c32f1c051fc61988e328fd70d8472047e9833637ea3f2c5111ba91f8e1628dbc8fbb10546a447d5899e39823e8c4c71cb91f261988e4a85870b0c51647c784c238223d6c55b1c191e8619d8e0a8f33131c6f6474b8d8a377211dc32b0475081e0d58206840b06ac102436f866a0dba26ec4c509b90d0e199834286930ccc1a442a386520a8a0dfc1a9037d06f60d481bc847b0cac11e42038356080a136c1ad04d90d161998344868f0ccc1a3434b86660d2a1f6c33707d90fce19b83f287df0cdc1f7445b898e116a1c9c4cb07251bde3a586f68e831d2c3a047398e961ce2373c74b0dcd05ee3d6817a8f131eb43c446fd8f5a1bf23b7c7ad0edd1d263d687988dcb1eb437246f18f5a1bc23a3c7490e8d1cae3a4872a8e671d24399400b8f42002a3cfc7a10f3d1df63d0877c8f7f1f243e3476d8f921db23aec7c90eb91e163ee87848e6f1f7439b478f8fba1e3a3adc7dd0eb51ed63f587e88f2b1fac3ca47838fd61e0a3b1c7eb0ec51cd63f587348e3f1fac38f47078fe61c1a36ac7f30da91e4e3f987928f171fcc3c547678fe61d9a3a1c7f30e851cee3f9873a8f671efc3e8412b8faa04aa3cec7d50f391dd63ea87748ebf1f543af47298faa1ca23b9c7e50ee51b363f186cc8eef) (ReplayFast.packedGroup 6 0x336c80d8bf6a10b0bdc7ab9083854e4206069827aa0ff0be47aa8139010141f61cc8df0a0f7256c1868940a0f300ac1ab426d8b4a0314136505795120c344fa4fe189f213dc7f0426b818a09aa7f0c24103a2003410d4f7b8b0e3dea77ac19f1de90b5604c82d4815f067405747f38a121fca2e4c5110b91077e0ef8fe09fbf14347ef4dcd852637327dec50d1f793d9623e8f649dfb00c477e4f01833a3c022aac3d10aa9300624e8c008ccf0c0c33346e383421b8a7eec50d1fb93b9e0458ee69d8304a47604e89877e3a227b3c10920ad3d1e3038f669e0b07847a34ed586323c126ccc19b1da91eb60d587ac899f133c6cc507786420c9409882faa0eb11741bd50739d8e085a838cdb101f141be29185250d690a862f982a0a0db14540fe506b84123da2834c06500c2092a833c4dd1e6e0e52832c15f00f9418e0998472a0c3140c27e854ca0bf00cc1aa4401801e041c200505d8aba0df282dc52b06ad41660178192911b0f1c1e583c91119415e0e382b4a0a7068c04781929a63097c4c04b839706414c1b08d30a0a72e0c5c3835d17192e0e8298b82a0ab07d402c50539a620d8c6954d319a62350a828c51d0379413e6998d350cb634ba698c36306be34c2826c1f91bf5412e770827c89a7134c0498192a0930ce42998df49ecf10747b350479a260e0c6865045a08a411c4f680e51199411e07680e7116d411644c890101d6243a14bc269052d410e2c0850a8dc7096404383d90dc63852820c089078a15ec1ca503f80de11941bd503d80ca087281dc6a10d5219f281cc47b1c2940de0cd8148a06b066c0a5426b8b4a09aa2f0c5af0bc140ce7b1878b0fad40c628b8fba9d231b047484055805202e40f78054a05f07d402b502d84123dd2577c51715dd40ae06780f89fa70a447e950298356088c11c87aca04f0a9413c502584f60bea2e4c65b0b91408e2e28acaa04308e43944ddd802603e237bc51d003e07840de44578dee0e4a22ac45708aa377280fc02900ad397672e859aa03b16bc80dc0cf04f9406616e89e0868f008c2908346899b133426983dea02f067c36084db202b396430a50138202067c35e8e7d09b5404611a8e34897719ec25d46cd8b5e09f200ec01d0d99403e210867ea01b0f3447146e98dd2173276fc08b1dbd402e26784d31c01402618e8682a00f39742ce5005847206f2801c0cf01e5381e19e8e06a00300ac1aa4fff8d7a19b27b4c64f027a0be274dc4930c22396426d4929806a3a6a48ec9291ed224727dec1e71f793ff601181bc9ff73de4239813306453fe6321846e9fef15941bd4ff589c20f7a7f9c4b7026613027f8c4b7098204cc23b4fef88a217ec2244fed8a360d8401083469fc70a940e94f478a3a3d1a2a3c51b06c2151a7efc3630b1a15127e2c2a504f53e863038f669f1313e427b839706ae3b2e00683789c47083c09c82f28e5306f413287290e1d2c360098080960f0f1c7654afb802601fa57ac32d063d2bce3168e2295e3144c2d686290bc90026004826c95df18b42f249d78c5a178a381c7330e051d163968744936f3e8418f421f9f8a0cb4197827909f638a47ef8fe3166e0cbc196827909f6141419882770026087c4eb89b70d561a9433f8aef1fda2c1a577c291039a27e432e8aef04722c32577c291066226aa4dbc1cd0d561a941988aef1c5219fc57a8af1051e26da4ebc32d065e09dc13c84fb0a0a0cc4009821f1f122cdc7f18fdf039a1aac3528fef15e62bbc71481f70cfe2bd45788afb0cba08e42c789d69fdf0cb4197827704f213ec28283310026087c59b8fe3039a1aac3528b091c5219fc58e8fef161d26de32e8239136d3fbe11c82930cba26da7f6c2931f393fae1188f8c9fd3003403f4fe7802601f27f2c32d064201e41914fe3865a0cbc7cf4fe1803e04540224dcd8826168c6e64fc584ce3f127efc32d065e3cd2131c23904c537562b68dd49dbb02e476e4fdd8a3616341ae85449fa3011c7dbc7bb0a8939d612889ce9ccb146c2a24b0384b222d210cc5ad1c850736581832f066208640e64e3d82c2020259eca23058a2962590c6290a9926a6050807c843307c471e41cd960607344d481ed1631073610c8b31039a3edc5908ae706c23f2c589823504622c747e88b0893530cbc1988e7484332cc410c8e6503da2c245878b190d4a1abc71a8b3d0c6a183459b858f044a26a27d9c4f703711b462d286d09ccb0cbc1988e65039d0866196832f066208647d982169fa30a047e841cd83de07327edc4e107c53f660808f631faf370408d4fd584b2271a7e9c60d13ed3f4619682dd13c53f3e28285e09f9b003c07b4fcb865a0cbc1988fc984f209dc2808fc7801e07527e2c32d065e2cf47cf8b129f8702e47e0c4e107cd3efe2b28071043d3ef62c785449f7707b40db4fb989fe0de27dbc32f06623ed6299803503a93ece27f800d03a93ec60298faf801a01f21a1c51b06853eb622e8de89f5700ac1ac4fa989c2112239fc73f0de2046a7d3c5ad0bbd3e9627084509f1b0cb41988f8c9f47045445b4fa182ce19f27cfc5af04f13e7632e89f89f3713842604f99802603da7cbc2dd04d93e5628985e49f2718b41694f9182c603e27c7c58f13e93e36032821686930d8428d802106913e2e06880f69f130cb419782791f0f13ec0db41cd865e0cc401481cc9e77))) (q (q (ReplayFast.packedGroup 6 0x213c426886f10c2162429d8d7710e219f446784b30105233e430886f10c60efc29d83e50ae235ba3c6c1d90b2206c40f6825304be145428b82b905fa13dc167878d1ab622d4464858919be232c8558443119e0d4c1a085711a65356e27b81d905fa164412f82530f1a13e435490ad0cae069c221844507ba13841a9903b01663f8483e8bd708ea413c6ad80eb17ca163c5f34d5b949e29745338a6906820dac2b88d5aa09f27ac4f489ef13f20d0482750ad89f213dc856858b1356270c4e689bb07a61b0c0cf80ff09be1e9c376811b01ca23f40b3903b185942b666f90aba14e0c7c1098080a1531e9c3d286ed1bee046c0b980ff02922422601c5950b26300a5facbf70b1e2fd2853c0910b12068c1ef80be8f1b213c426886110b620b42c480ff10c6429c221844510ce0d4c43283410bea2e0c075842d09c21e3481d873510e2171c14c50a790c2218c1df886b07ca1b0c0cf84df17061e9c1a986ed0882046c0758864a14b03ac2e28c050b1e301a851c0eb0b8a0a62850c3e1170535de2b785c31aed427e35c85c30c214276360909b833e137a84cc2fb063d425e0218938a12b070415e897ca12724e44ba82c7116101ee0aa807aa11f03fc7644ec78066374e7638dd3048d3aae2b689969baf0e7401a835697af018c0aa80808ebb1d7426f4657834e13e427b8e0f1bad01b6175806d1d8d182e3608bd68b23263475586570a2e076484788b112ea0b2c2c985910c15424607288f6a11f145428b86ad0d4218d44c7508d8d661ac413d827905ce034c0c9497b8ada25ea755c1d90cae06c42c885930a2e3aac4ba82b90c1622c2755c2b912ea263c1678eab1161182e17e86a90d42182c19288f70cfa065c0728479029e1be46fb87370f4a0a6426e85c5131612bc4c2508b80ca091a755c97d01fe3aaa844c0e520af39f426f4eab85fa1aa4350860b064a23dc33e819701ca11e4755460b82ce40ec3055025868210b280ac93904ae25c26d4c11b02e6051232bc6571b513f8635986b102c236ca692cd250fbd375e05f80930b1535c61b08d328caf195c4c64d658f76011a6b1c4af0cf9331622283e48caf195c66247f78d521a840e082410fee19f40b3831f16a60202662c5170a2a1ab435086351ac92d4e009806320491fde12086a90d621a843568321064a04c40ae8b530fed195e32b8d64985f0c841928073185d315627e84f90d62337c048903d00ca0204617c15d1eae366c169465783b206c415c851705fa13e427b86a90d420b3c32b858b133e30b433e847902ce25d44be88b111ee03fc07281971d5530b627d84f90d661aa4190832502620574269807304362d4e84082fa933f25c412c88428caf145c0ec81b103da195c4cf8cdf00ca375c28b903b1321267e35486a1132219f43eec1670105195e28b81b103ea35642c484fd09f613e435986a90d62194c190832502c2059c098815d0cae024403980bf032641f46ce84750fba26667b0840a8fbb10a43ee85c7133e2d4c4cc47dd92ee12643ee8bfe96a7121c1b58d628caf165432b844507ca351232bc9750b8e26120eccb530cae07625ebd01509bd2e7e4c78975059622c232bc5170cad23e607588f896ef10842284b458c5a11425a1c5f30c29096e12d89568caf145432b82291a29195e35486a10cfe195a4a6c65d1321196661781db173d195e4c6860b8ada26420eccb5317ae145c5bb86a10d5219fc27e86b30d6214546bb8d07051e07644ba905713f2088c12f8253060e0c4462a884f198a278448080650482068c121813120da064c17b80d31b25076668386ad0d4218d46bb8b43168a1aa433f84f90aee35c41118c5500ca3f8410d8c2d0b1207644a6895b12b2255c32c86570c161a6c1dc8d249ae3341c35686a10c6a263c49c82cd11612dde5a98bd716ee06c23e2c7db0f89337e048824696ef1aa4350867f09f214540fa8d7719be088c82b8c5504be019481e821b048635c44fc887106162ddc48d4d7186220c344808b77109d337e28a84fb19bd2dde0d18b77017d337e4c8897505260a242e18c0319be263c1678d949a4b1efc2cb4bf38c66154a5ebc5151a492d4e28b8bd716a62fcc35486a10cfe14dc35686a10c6a163c6b89087950e27d416588d49ae314dc35686a10c6a08a42c78d7119d542162b98a1e9ae32a2454385c313e92f5e28b8d7116a614dc35686a10c6a1aa433f8bd720ae42141868a8b0a76296a842c9f70a7627a2662c9ab061a274a5ebc5370d5a1a8431a84fd09f61aa46948ce90c1a07944ac89f7050a0a446628bd7019e406c13d8f67003204e417c821320ff2a1c6d3c25313a135c65a986a10a6e1ab428b8635131a35964c7853b130133564ba8c3d92fe0c0c4c84b5396a606c45f984f90d5207d461e8b7720fe019403f80810436315e04881a3017d30f6112822909f240f46224bf38b1e26325a9c51716a61aa4350867f17e62ddc68b90570b2a35125f9c4f91a2e088c81e8c4c96a72d4c0d84ba780ca01fa5d0c00d00a52d4e28b81ed03ea345c4c6859518522d4c6a28b7789f613e435486b120fe019410d808100fe090c09880bb21092d4e27d89751ae22e9c5d0828905262ddc80d8b52974f13ec27c903d20fa2fcc66a8c5705120a4c61e901b174d335611c90291b4e1bda5f9cd6505120a4c66a901b17e535c66b882890526) (ReplayFast.packedGroup 6 0x1f6c3da86110d2238da54ec31b0cfd01a6034821a940b2adc54e85c514091bfe7608efb1dcd17d60458103820617d20a4c6ff029142362e389f6a1170edc1e38a4c8f13126407585c71d9e10643c487ec9d9f12642e3866c8beb0d042fa8ece9d4b355c1ae8d349cff3a9473f504f89c235423c1c5171ab11bae0758499023a10643c186eaa0470c2c072849502993a7e2568e9ea02b3f5c3084fff892a3dc27fec6c109bd3f86009800f013d39f673e84d89ee3039416586c11d22415a4bbc0e512ed397e08682b69b3303941878d99092e1e9c3d286ed1bee04640b990369c1312545fdc30b01ca3b0c0a74977861e2fea496ce091ffd23e649688f9120d24b607280e7141d23e6075892c91eb25dc47c88f492ef0394073897693b7397c26e48ff91fe039c4ed47c58b2e1f1430b4f018de21f845a14ecf9d9e0e52215c3eb08553b1e34590249d63068c2694e9182e61fa273ac2cb128139b63da87d88e83067c3a04e698d86137a732c6c309ad38ce4f68dd312013816537891901da37e65ed8b4d06c22f926e9c49b01ce2f8a6e1c4f50b99370625284748fc714ec3f1499f919e267c4c6424f849e40544c64da78616245a6d0c0e5029935de46a8253116935960108d651cc935be6d8810e9ac70efc5304a7794ee14ec52846f38de6046a6afc0d7032535760498d5c823f370408f4d5d80c6019c26982950755356e330865d1a0934ce290834a98ab08e43d64c43827a04d42044c41823e37043084c2f821a0ad23acc7670eb11f8e35f87e2985b003c029485990b20f045054c1d8342137c6d080a8980314847fe425b81ae096a3fbc2d919ed05ae69184e11a3d05360a6816b029d05b62e186bb0df21bf43ed87ed1c6e19b434887f68243185c3f086f1023b04840b6811c97fb05cc0a44bfb892e36646fc814e8fef163c30746678d7a199a2c8ce6d1c0a091a0ecc3570132091a0cac87d04b901760d887f7032a164402e81d88e6f097c43240e984be21ba02ec4fd09f213dc28b851503de1cdc02780b9016202dc02e858b01d20554031831f16fb04d46c940e989fa13dc35986b1032603a40868d9b06b2019c1d540e989f23d3c27d86a90d4230b48468d7680bb02c405b80b90d5a1a8431a84fd0d661ac402e8cdf032601946ce86a1089e113427680e9128f059c192473783de233c39b8ba7048d23be4538947057a2502473ccff044a310a3fbc1950b22076447785150fed233e467825f04a621323fbc6ad0d42145c31a906d09f613e43fb8f4f11ce421c1298da7116a0b2c4d54b579b1a33fc2c78cfc95730b3446a4aa395462df40ee8b569547079c0ed8c1c91df38340ec48e799f2089462041958e16065243ec3c715011ec652b825f10c101ee031807a8f1b019c03f4739804e10f239bc09500fd1c2e0fa81b084bb295c12989c2849f093c129825d127d1bbe09e82fa8da715cc55a4657806a07422a2ca63077a2a02241c5f31b863c02173c095211505ee28e86f70e161512095c12b076a21f2095c3c114c503a635486a11ac5030e2e18f6280db170c811405d830e01b4123403b8b861ae404484cb033a18443f087d70de21dbc0bd8f850e0e046c08f83930186017431c80e501d200ec09586d2852b00cc21b835884cf1ce43d8425b85ce09f20cac1950f1a076428a85170b2213ec27c84f70d52096c32b81a71ab6162c83e8e0d01661fdc66f8c550dde2f5c81e8065088611140408fe109c20c6c23a840504ce1cdc14a88ef11ce12642414295852a2a8c5658ab9158215cc1a08d5e954703ac5c58beb06c22ff239bca1f1416284c50b8a0f0ae60d041f58d5c84cf237c5018a9915462ad455580eb0ae60fac5fd425b8a2a096c46781ed0b12295c13390a08907171c6a9429594da29f42418a8884cf145c27b86a90d421bbc0d2832509ca19f2128c8a311de3004473419583b2145c28a878d0b2206c40f682510e6e0ecc69989f5150235bc15c82d3032a13e427b858b0126145c27e86b30d521ac43508f4f17ae30bc0c9867d054e059c84c419585fa1aa435086ad032a05fc0d182b7064a099c14a867c9adf13e427b858b01260ae417e84fb0d521a841678d6f211a3d3c5eb8c2d1aef0bec4db4d6f832a068c46a891701ca125485484d88e6f07642c885170a2a1e340d881ed04a20ae417e84f909ee1aa43508d6f0b163d3c04980bf032a05f40d18325063e19f417d826713ea1cdc540829588f22a1c48b82951d2212a453e473789f60b3c586827a852b245c822814f052a1cdc37c4d6f99be429c7b5425184a20f942c488ce8e7b067c39e48cf9cea21b239ec5f301fe1b0439e46ef919e35da128c6ef10da15dc1288a8714ae2a044e786c117060f542c48f71067e298c3d180891c651bbe15c82cf10da094452b8a8111aa28ac4e781a107aa00fc78085890dde298c41fcd9f1d61093e4ab824f139d096e12d8e69107d1cf626f87a70dda1cf43ed8d6e9aef162435986b106b638140068ec69adf0a8408d828b0c21300e2c78d4497eb300c5fa4d338b120f7a467c5890d661ac421b905b001a02646e9478d8f1a07642c881b104a6097c28a851709f213dc35486a1119e31542c58da71356270c29d8d7713a619f423c8d5b1a6627326adc3dd0cad34ce29d86bf0aee0f4c26b87a90f7e15c42cb4c5583da3152467c6a90d42)) (q (ReplayFast.packedGroup 6 0x435c46450f781b6102287ac84f10de0b2c4164b0785962c1a874d0e9145543ce2918f5b035e1532878c91721df096447e50ed951209644e950e384b2438a699c0231a6543ae58390dca1d309644dd50e782fa13b2872c6bf10d942ee1a780369b5327d412c89aa983b096435f88fd13a642ec4d5416d832e03946d4414f906e213c432904510e2065c24e830f02da053a583c6c1007e0f5458381771839437686e8a56a1c715b44e950e1a1c2219a86fd0df10d543864e4825914e9437e86f8a809c9321bc7248a8696072354581882ca1bf09644e650dd84b2270a86bc2cb13d1433e1808a34a19b1acc35880d31abd42b635486a1063a1a0c33f84b50bc9402635486a1096640225bec13916f9429635486a10cfe1a0c25785e48ebb33a42c78ce68a0f07d40f782b486cf1d741b3406d80da02e428380b1016e3d6c03a80790d5a41340fa81ef046a08c46c990ad030a04d415a90a4a15b1acc35486b103260be46cd90a59c5e2d5c7decdd319c1141e19c85068f8b1afc3e24d1fa08a2fd268ecd1f0b1e3472719c56d1ec92e5e2b68e0a920f12544834b95972a16542c78b96972b2e542c98b9c9c0b27bc4f089f10fa227b25fecbfd13e9141e19d85071baf024c1d54dd393ea29041808916997b1b045404c238a363ef2603c49508f624c2602c19b033e22625feca89061e245a5f7c51321592f16009827c920f1b0c5fe48ff8a560d4a1fac08f021200da133c4f72199040e00681c71b3600da036cf5b0d661a841fa81a700da396478980bf09da01e4269808f219e416c5c18e71121a27a452b8bf501ca2322036cdd307ea0f748678507216a13841d981a71eb61acc35486b10d4215dc35681af00f201d40598e290462368c4ef8f610d063adc713806d081611d47b4818521ba1fe401b90d30376071c717826713ee22dc4f481030fc62762133c25104ce2f3c14987af850e32f2133ca89122e0c24520425199d62f141458cb480db3d6c1fa83dd0a0e069c6e986b30d6202cc7b08eb70d42138435481af1c521a0c03c8da300ea433c85a843f1b3a10bc20481930f5e435c09e81bb038e38bc03689f7116e27a44838bcf0fc623fa036d0cf1c0a3d6c71790b50d421aa43418e27035e433c2bb806d208a301c86f406d9846339c2c7806d04a223e45f78267180a0d845aa4dd39ba60fd41ee85071eb61ab46eb844d087a041c0858eb69baf0fd47ad83dd216a13840d38dd70d661aa435886a10d06389c2148079016636ca6ebc2351eb5374e1fa83dd219e42d42708f5b0d521a84295905b06a6375c2c5800f087e07f427c8e2915de03dc03c867f21b2411486f8e33180e24646e98a6e980f42942e1830f180e245a852ca71214a2a2286fc8b711320c3c46c50d9a08a2f4a541c197033e2452509ca8313e60b2c46943f59eb601d422786ad035e42b486f85850b02438472c83f506720d3c82190d903fa1fcc50950d9835e436416950b38d521a8485950e1812602ec1ce90d703fa0fd4085810d14250fd635683f4a1bf3d6c0d78e29215a08c403a8451089e1aa435690b50a0e0f7c6ce8f1305f2437421e83f70ff23adc8698f671c5e422c67850dd8d5a416c01a800f03fa09f486943f5887a0fd419e90428fe73d9c3f950d9a1b2434a86dc815076a205a86cc50b04e63ada72cc17f1cb1435e16981ed021a1eba86ac8d3032e2452869c2d321a307b415b50c5819e4312702ce0514b1040e50189b51416022c0814a778c263d8c53b8a74a19f1acc35486b10d4241bc85690cd89f2162a865c0ed17c543168628f768f5f1acc35886ad006e10f419e87aea18b142413d45078a06141a509c6b30d521ac435090c493bf15741bc41039416284c08189dea19316bc71350c780c601840c9402f805e0d5a457c063115d431629681d4a187054404050c1914203b445e4f1382fa3c4a85fc55d1be1422e8458a61076a29527ebd08b103d0c4618889f889b71ae424984da9d17124473e474581ca065c35c85c30e8935863fc82b2956f170c3608ab6952312547454a47820217c4518c2cb213118562f881011fae185250fc3b906d6358214bcfd9087e219a133ca91148e2ad451884cb064e18ec14b86b904cd241e4ef8907143e283c85ec6b9032e039c2e08744a17703942e1812087eb0fd421e50b9892a1fa2853c4ab214d42de16287409d4b3a946a350b58a0214142c5474581fe17cc80a43138e8a0c4a859c5d50cfd39660c680be8de704043794741833e3ff472c86c10e81349635f85c30ada349430750b181ce374c2708bdea09f413c6a245078a0e162a669c1250602334a780cf0102351cc602386db0e6142be20f8bfe980f301c2c790ae9a0b39643094d018d521a8433f4bfd832e136c3d387a50dda37dc5fe811a956f2adc26d4bcb9a0213846824bc9979613845e450af980a42b6291854ca08716148214e7b9cf60462855c6b30d6241c25e7cbcf0b1e2f32854c30f11ed429e1fc9062a14313845fa509981d6171480a508981fe067c15e90889eb701740dc4f1d83820b3c617446f87f211ba47ac1c1059e07f2459c2bd12e91d063a08f5b1e3a2d0a457c1570101224e31e812908b10fd61fa84508d170fa4214461791ea22bc45980ed1125184e30b868b0c253bee0998408813f027c0c942678be6099a71bc6c10b86135c55bc7a70f4a) (ReplayFast.packedGroup 6 0x35ec0ea4b5f988e312c1b08b5e914b20ec01f88a4807b22e401e8850a28314cc1ab40418086010441549958b8626527a0c2ed1e8144fe7708278940b281484689fd0b862a6a846c5c1211916c62da85b10d6944f60fb81b29c6318cc718513b8b5616a435a51398a2e179a89bc64505f53d0e6f4864d0aca0be2720c08b1c8139be2fc85f70a1538e61f38e389bd739bc6f5404d833a3d0a025c6c50cf900060268001009524fe49f895695e72bcc432496792ce257289ac35311fe44ce29786b4a26341bc2a6512f9f06296a86ed0dd10c144b66d4884e927f24fc12c883ca25724a4126858911fd216600c8e6b00520932392c72510b221441df885290b30f5c1e289fa8e4b2164501459d8d7e167211ec57f1dca1c9411e4e6d9cda1992894c6ad0569449e2d684049a6314042a648458a4e15323d8c7b1108a34c44c94d8f930a363c4f64737930a1cdc53640e9931e03a454351259302448e4f4830d14b544864fa825f109d447e280802e9ccb3994646496792ce14ec4b243758ac20dd288ec5d9223712d43424e9b8d7e0f4c74d51199d420f3444451179afa31ea76fcedf1dca1c963b78724a22b05d41c951138a462c82888c6c30d7a2a22872d0e512a9166629f85989ec73d8c67b41df8036077a6e6c5111b993bf60698efc8aab09642aa50a58d8e42923ebc19d0fad32f635f8cbc9b83190c6e04f1d8bfa3c7275dc57f1d7510062ff8400a14f191c8534e9f8c863a7a617c607185d195e2998656a0fb157483e4f4d86363d3222ac4c708a9115e26584569daf0f4476b473980561ce2887c0b9221d401e8038e68a21f3a84040510d870233ba885c1a709d939ee0cf8e7aa213003c02b437f86fe321a883c55d06e94416291858aa207252c52b825713852b161e48ac4a1ff01bc234813ea1e30f3460650aba1e22eba732cbaf082a324a72ec423215530363618e5d1cc92f263618bc896c72d8c63781e1181943f629190fb8a2a153a745c19b01ce3a2a73ec19f1cf92b262a0853f159143de67d841319e543ce5a68b9108262e22878cc930826322a875cc8916ce0d7c64250e984ae22d2872ca8104ae2732400c8011042095c40250e39912323c1b18b66a1ab396478980bf09a600ba869cb67191e0d8464250ad8b0237a46eb50a5895e13b2850cb5f18920d8c625509f96fe34541b18d0ea13316e487b4ffd9ffa245281bc381190d2fde6448bf7191d401e361900690fb21f47ffc3cd079229527feca3f060a262a7eac3b91dcd3d8e678835d19d91a36361868c980b301486a468d879a15c43464e9b9cd214ec803459d8a7616726b1c8f911a93076093847f206d15162a283d31ac52ff621e844e97ef0d746424bcf8d861a325e4ce5d09b121f643e8a5696ab11441fb844e89170824098831705f1052631d81250291116631c8127091611620a4c1490cd12d2e06885ba87f30fe42604a91863a37ba150d0ed061e43c20b9c2a102e60b8253bc4a90cf9291e0d08a9093ab21c4187884e80770b2c2f8810100751f163fc8fa0837f008c0df411f8202047c7b146f98ada3dfa375d0e910b51b8618083031235136e8238ce8829f022404389d48153127c542406d815201b41e590dc80db01b4436806d01520f2443041459a8e13846a940a989b601b47ad814521be40240368b03029e136c86f86f91b52392487689cf010e170c35c82cb033a437401f86eb015229b4370843f0fb629da37cc06d160639240a78da9059615dc87190ed0b861f1429d90dc829f01b487a886d1c9221c442790e50aee2fdc2e186130fbe1efc2b68596828b01b45818f5b1c92053c5238da90596067437c90f101ca2d2c17e8319028a29025a5c06d09b6053c5238b0321e21be47f380f321be1aa43508683095e42c453646f99eb601b487984db1c92053c7f380f31606291c6d482cb033a437c12c90f101ca2d2c17e8319137e051609281450df21bb408e803f21b92d2e07286a90d4242843414a479eb608d47ad806d09b639240a790df21ea3f9c07990e51606213c436883701ca2d2c3eb86ad16aa2194523849b10ce2f2408681af0d62434c2d790a496ab1aa43508b51895e1a0a5a5d0f305a62f3a579cfd514d91f5e0cb8836852f1f5c84f414f80da2c0c26d8e49029e36a416590df1fce03cc876829721e2039424f8bc8852f3f9c0798b031b520b2c86e8fb1007e0a5c5fe90ed0b8643c4072849f16aa2d2c5798b50852f00fc29d8c1c829f01b426d8e4921be43d4438884f0b862c0c872886d106e053c0cb80e5052d2fde29d88608d631aa435082350cfd136e87d806d1606136c3588da88e830c0c52046b1859643aa26dc6b100da2c0c87d8f5b0d5a3ffc03b884f21ea136c3a087f3035e42b23a0cf5b0d5201b487d90f3109e136c18e819f0d821a8442d85f301fe1d040d790991b1a19fc85685d511011ac60368b0321f60ae48758f5b21fe01dc15c806d1606067c87d8d7f05a6213c26d831d10da213487e8d9b1ffa1e9c3d187db0ece1acc35486b10d4219fc3418def0b7a055c0af84b502c621a4309819310ca3b9c2c780eb10c60e845fb44db833e1b0443688710b86136c2b684931d361e9434891018f6a198a87fc2b921f601b458190eb1fff01b487d8b031ffe43f61e6886c9fff213c0cf8fff106d43ee0368e48a1f33f9c07950d794b2)))) (q (q (q (ReplayFast.packedGroup 6 0x13240bc84430c522a342a1900106e505e61ed84a5094605e209dc4a51b7504de09d813687b705c42a243cb85961d120b8c17122a90e9e36486c70bc505c6060842102e2030431284e308a10d0e0728a0c82e313141a181710182455421083da868703048aa8421068605c4264888486874554060842102e20d0c2219155074e03021d2c13d0c9e0bda0b8c3a502e213242628a72874b05c41d283cb02e2030420683b30986113430d86290a860dcc7d584f70a0216142f38643094a1ad40c184ec8797132452843a582e2131c2648a9f098e05c4264877282e305c41d28093098e0f2a1b9c37316650e960b88181081a03041d983a5088613b41d3c4a50bc50e961d383b302e20e9421d83a906e20cec30181910986030489d80930182131428585130a8621d41e88ab088771a9c21d8872874b06440c684c307661ad423183a50ee9118e21e846707510e9e0b883a70ee90dce1b18ae882e316fc0b880c10eea1a5430d862906e6130c8a98add0d6a118c597437386e60cec26283a30a862ac48a9888b0bfd1a5620685bf08a117fe5a0845d1b3a17fa2dfc443081a03042f1817108860ecc252887f09da442c0be8dbb085e0ebc45d886107a2295a0bcc5e3018105c63ba88c5098e1d4c4ee85bf155a23740bc817115551a3e28985de82f30b2c4ff4171898e2ab420680c10b7a1a6434a817102f21a3c1d990150c22039c3ec89210f6a069475084ed0bbe2abc23c85131116198a2dfc753076622ec1d7834d0b7d22ee06083a317de150e2a18b328b7f10344628753018222ec2df8f95166516fe1d983af086a130c19786b50ac20d3c4ee836315d223a439585be91770ecc1d7834f13ba1d4c547836315d222ec474c1a700a522ee1d983af086a130c56e86b50ac210dc46280c1098e13b42df866f167219442c68f5705e223a456b893114662b6445d90bc951f0ecc1d78435118a03042618add16661ad42b0833b0a26142a534c5130a99277620684510ea7131c26284430ea523164628774917722ec16282cb13b923162828de891770ae46e588c5057e22ea445c58d166504de09b801890e7061c1d2847689070b1424143cb879621cc55543cb87960f24445487387a221ca3a9c753155126a61d483ab0d5a063421e48898c8611da443c13d1d7121fe36384a521ce3702060c0c10eeb2c941c08b388b83191c325850a8183454c0608b2e8687131c534426581260eba060c343098e132413280c10ee9099626484c5135103061a184cb0992030454683c9157903061a180c108ba128c1328b3f08c6138c25284a709ca13242e083a710fe221654983c9158121fe59684131cba2bda2e0c4c309920ecc1d7819101261ad430f887f110a0f2c55385c11549221644385c1110921fe54983cb10fd03061a184c9098a222406089a995420f2456740c188ca118c1a180c10986139427189a9074a0e8c547829515ba064a547c4c30a4e14bc56f86b49353130c1a991350a4e2b7a444c343098e13243baca9f0ee70f24566475387922b4a395c06f06f517fe35683a3087916fe21b83a503250d0e2df83431bd116fe23180c11352130c5998add0b7e138c22191308b7f15144d480c108ba2b7459984630686130c1b9833b0b7e367421e8527074636d42a64545899613142a245bf8a4a17fc28543db958a2a5a1a1c34306e203044d484cb098a0f6c2a2c545151d0f6e27f872a86872ce427f8343018226a41ed85bf0e57110c2a68b328b7f131c26283b3096e12e42b883d1223201e44d143db898e131421f83c915510d0e26384c515a6099427f89a908861532132cb3301832cfc26384c3098a2ce42c6834322aa2b741c08b2500ce099459680c107b610d42df85610aba1ad4271887b06e22aa41e588888b7f10dc0338add098637c46f483a508ca41940c943db964a019c1328b2d099213141ed8de90b7e128c56745bf8992131456784c9094e03d457b841315810f6e26584c9098a13fc1ed837106b62aec2538fae87b7131c2648acc84cb10bc20d845d20ea141420240c18b1a03040b1914b15ee1f3c209914e8183028426584c501821dfc3bc872b0ee60f6c1b18ae900563a34588822100ae075c0f7823104ca2c1411c8b0a86872ce48ab83430a870d74591434396462ce42c68381167e143c26584c50666146c1a187530ea21b3c39787b30eea1edc1ed8543014216fc5968b2500ce45622dfc50f08362c9422e8fad21322a542ab8b150b7e06b4382455b8996131c02f855b06dd26a64d48515166526a659f9155167213e41c08b251f5a2cb403380c10eee1f3c8a587790ee62b0c26584c50b1a26a41ed5159a29601f28abc385165d45565979153870a2ce28a8c1612005453e3bb83ec81eb3f9c07a4a95898e2a521f6c4c70992168c1f64ac38a2a2ccc1ae8b2306c62ba427b8fab20f200ac56e84fd1586014c0498073034637f2561c4f71f5610bc596907900560a5456e84fd098e130c2628fb1016e453458890c70b2a0064066813715ee2b4c209843f1585453605b84d2a297058c0b38af71b9a2c7a060c5a3098e13241f983ed0182031c2068f9115ed452603080670e250d0e26584c906850fbe26384c9018e0fba1a2c0210689451e36184dc847b022c11e51458ba2175c8215143865e17f435a4ff780e23fda8a0c035228135ee2fd8634988f) (ReplayFast.packedGroup 6 0x20940b7881d0ffe12241db882502de207422a86c706720cec240910b1bae13f440b4481876e20940b7881d08aa005440283b307ba205c773836b0ed21d8c1c3445588aa155400a8d7f191911561db88250cce207c2aa8b41103a005440288210afa1fec043832b00220cec2408819088a10fc4119061102a1ff4029881b163a1afc29d803f033a040422a8b928ccf0edc41285551682207400a8821100a1fec23d86e28aab20843fd8015100a11e42aa86e3103d15561db882502de207400a8d7f104220143fd808708f212cc25787ff10320f440cc812701561b7c6fb814701da202a23ec33b067a22221dbc5550cce207c1db87ff08f211f458c45558cce207c00a88050aaa1fec37188208aab15541db87ff00f215cc40145559042199c40f89a908f21e5c3f38015100a15f435e84c50aaa0cac3fe819f228e382c3d187a50e0e1ed458e86631016208c2e38293051e206480984411035287e1298c0c9353199c40f83b70ffe00544028ad9103a11f43cb80791006094c65547e786720cec1d983c31bae205a3cbc015100a15f43fd8d7f03420f645e444fd86d613f2333c3b70ffe199c25888191626207419c833b067a20842b684e1143e205c4d48dd710361fec1f583d11acd199e410856d076e1ffc589881d090e35422aac33b067a18ec58443b790420edc40f819b0d7a127c0a0865306760cf42b683db0f4a1ed4587880f110e12f46a843b7802a201419c833b067a0edc184880f110e1e5c40b88210aaa199c3fd4797903a127c00a8805071e0dac6de87970eda436c77343b7904200544028339067615543fd83b7102e199e1ee8dd6876f0054402857d0d76127c19d833d0996022c74b881d110e203c37c87ed0fce1dbc7c28b1d104620547448443103500564058c55002a0cf419d83b7110e20743ff8825061e2b9c40b8e9710410ede62a80150ffe20941878323076e005462a88250ffe2b9c40b8821093e15b41dc816a876f315400a880f104a1ffc573881f1fae199a00acc550ffe2b9c40b801502de20741b58489076e13f619d90db16610ede19d8d3882df12945a04015802a3154040881f18aa1ffc24a819b02de13f44078ae7102e0edc26c87a51bee1e8c3c98ec1103a2d042548cb59032334c40544fd8122142400b84fd04120c641238e5b036e070413d4c5582de01e4601c4fd03712fbe356824895631b0c09380e515612d0619d833d1ff12cde0a0807c9663138469b4b1d86720cf42f985f1101a3e8440d4b1995b220720b7c8210ff62c6412f880315ce205c2bd83c5163a207c1f186c3166e2cc45738817067a133c76a881d101e11ec0b74b37802a01f258ec7fb102e20841e283e1163a2cc6412856d1a892c7600a8ea100f92c663fd8ae7102e20841e283e119112c4e2538ad8961f0c247bf4ae78b122b9a584c80f0c72221c40e4ae786720cec04e83b095bf06140bf816895bb10445a64ad982663cb256bc3611a5d2b3e04e8d78959b1b343fc80d71b752b162da840495870f342b68bc895830b3446c4abd9e56416c1264abb8b621022558c19b08fe276a557c6c50c6a17642244a1b877a286a04fd0c7013d0afe2e382be891f123c4fa4aad914e0984416448f909e09844a042bf891e0afa47cc8f9114603b445f4aab9e06068c0c980731b352a9679589df15492a9e27c8fce954b36b41244a9f9456235415e89f4952b17442eb850a8b2b2a542ca8c02952b350c2c98d549527236418188c690df2564543826110dd2a3e7958dac951b09844a74a73861e291252fcd7d1a39085e3548248840b086c10b856305ed001e11282390ab241440038204948f31546244a3383ea3a021f8c3f1160524b64e3825714d91f1e282892c84ab1f1c4e7825510d92836049808d06f127fe834808093bb01dc6ee420784623d3a004c2dd0012081a4dec091049926e629f86c307a637aa49ec3d11e7524c63038e5e925b08343f8492183de407a475c397228123a67fb8e4b06ed238628084fb0a9923760e0824c8f8b1f146e548c592b6098443848bb92021b84485488b84721bda442c2351d1921fe1348cb489a3134477447538d7637520b7c36b0c7a04a476087530f2e05bc3b6839290e704343038dcb056e070416c46b39862316416e8c66875b069c03383ad0d6616146ae47d1834605a23bac3cd1c651dce3b988eb077223823b9c3b720191d4e26e8f0b08b51d161e78a468df31aec37c4173860605ca39dc45f08091a6687b8bc68d2b42647d0435d9a2a343c1ae8d0a8bff15242a5850a8beb35bc0c945bf8ae215cc565454589fe13e42a644c3865e04146af829d8bfa0aca10fc1cd065a0cbc1988b0f0a8a3fac58484c3043e2c4c2fa85bf15ce076c11a8b1d05ba26e449e829d03ee2c622fac21f16262c3c7f584c3166e0cb419783311662163c4e089bd04d226d22dfc5bf043e2c4c5878feb09862c242a2832d066208d40fc8b1d05ba24f22dfcb0f039a07748268b308a8b3e3459b8b0f1612130c112833112e1150e00980f28987073411c8b0888c715fc2fa443b885211221f8c2bd0dd50f6e1e69146857f1af44964297818e104c2d183f082e70afc13485f30c760a5c39d874302e50dce09981a5094e05a20bcc4851e923aa43e8411b81d6067c08d41718bb6174c28540c1898e132c0b88a5f22aa0f6c0b880c10996)) (q (ReplayFast.packedGroup 6 0x3d263668279020a325a79dc5c11e593cbe09b84729cbf08442b34c978e920ad4292854c866f0ccc19b8c969437397c13d4927877e249a500ca011e5e0efc50d4f2f9402282c1e98a089e5b15841be446b88d6062a792c7f90b3e381a500ca0313f60f0c5004f1982723c5609a80189e1739bc7ac4f0799123c0e81b8c909dd343548754ee7859e3c82771c1a31c6521fe15e887e9da3084c09c8ed1049500c6018802d03253b860c38dff1b0e16041d74ed9846238d2135c28b04d53b5e0a8819297c32f8c5f08eab881e2fa2369c6d31d56264a369c5710da535e61bc83770ac211ca698c0b701622cac0c945df9a62177a266c4cd1af114862668520902f133440b4ed5899a44fa04fc4cd013d2aee2668aba8023133400845f5899a17d2766c4cd1e3136de2668db6898713342614ebd899a412a75cc4cd22613ade26690c68b6313342d84ea9899a44ea74cc4cd2269311e2668c469d2f13348a14e95899a41c2737c4cd20a539ae266906e9cbf13347704e5d899a3d42719c4cd1ead2e4e2668b929c2313347b04b41899a2d026f6c4cd1dc5371e2668dec8a5b13342964687899a1a1a594c4cd165136ce2668dc69b6313346d94b3b899a36c235ac4cd0d69064e2668192933313342d88998965713340a88db2964f13346bc8356899b402c5938b3b099a0e045954e0b84623d3c6fec4f9037137d611881b09bd714042f24de184620be26eecb0301d62bca6ecc5151c51375e2138f0e9bab14540dc4dc18a2a07c40db4a29857a28a26dec94b058e23226dac5290a9d36863d48d9f1b25155608085549b3b161c69c4d5f846605746dc45cd8a2a357a004c5a50a2219742ac85cd0f9e1c5c39680089b37124c2438a14927b1aec2b6893c9b3324c41694d93834202aa6bfc4950dc5191e22280f68807191c20190628bcf144c2f34d79806641622b2c6c31d2901c60388565043535be1bd85610d05359e04d80189abf07dc0db4d5d8a52149c01b80189587190c33f4aab80c6430a3e6c6ad0d4218d22cec493158514ae0ce803f0f9a1672290c52b2265008e290802304720d2c3a68c00802300445554a9580222a5269cc0111e5d1f1e00887c68bff00442ff4171802205c22e0c0110b8104de008813690b3004442c4d2f80223c0a68ec0111cdd33b60088ebc99a700448a24b7d80222df2097c011025d040e0088102996b00448214c5580223df260ec0111e4930360088f76980700447bd4b93802237822c3c0110b0d2d460088f069683004478a4b3180223ada3f8c0110fe11a1e0088686965300447084b1d802237f258cc0111bb12c4e0088df4955b00446cd46638022367231cc0111b25006600880188a170044285447d890e15ec2b686bb0c7211f43f68662831706240c547e78d762ab20cdc19b0fcd0eb61ee83ac9373067c4dc4a778c8629da57cc5132225207e09a881e8e7716d439d40c181822be2587c0c116512c260088e6a82930c240a449db8336276a573c19b1b312b660cf8f70955b096476b4a8fa15a09923f9c6010fe525de0cb8976951b0b2c85140af87aa02ba2c8ce4b0b211cf6165873c943f1af476649a9a08e320249fc0930e2523763638ed891131af426f482f98c20b7461c4825a26e0c7a3a2c1250e891d4e22282d88d130f443a9466d8c861a02335c66d0d1219aa411c3410ece1e2c1ca8697204920865478cde903f09bc17d481d8b12277a40dc42f1251206617b82f30ac63d3a40bc61b0c4a1ad240ac163101f019c03e480d844a40822fcc5f90a690dfe644837f1919202e18489f884ab095449f480588ee11c432184c0900729b4546886490032ab446a47ff87a20ee441747fd96fe0d8468a45db8022174c2ed8f7a8ff70d8467647e78922334a3cbc5fd0a0d1dbe35486808e9317f415a47078d4e1a02351d0471a2d115635f84548ccf1b1c5a8457f81ca30722aac19f20ad142625a84288a070c2c6d044fd858e0b344fb44838122237223ec76f0e920ee41b591151d31115629d8482877b44043d243b787be0f9c19ec09307610cee2be8bc88317062c35a43398bfa0ac213fc13105e506fe26484c707e505be29081be802f18d400ac6a70cfd00460b7881f04fe1ffc0cd8011076600544028017092a13643d18767067a2074773881710160ce41db8819097203e4865433986721154049833b076215dc410816f103e09fc3ff819b102a00544118e9b00da20021dbcc03076e20941de880f0632115419c816f103e09fc3ff819b00220ecc24a84d90f461d9c00a8805067a2074773881701260cec1d886a90d46176433f43bd82de207c13f87ff033600441d9849509b20cf440e880b024e1e946fb83011e7e1ff219ec16f103e09fc3ff819b00220ecc24a84d90f4a37dc1db882506760cf44438b41095232d4407429f8afa094c346427f80220ecc0b7881f076e209400a880506763a7c40e88210afa11ec13f88030ae2287a13fc07908a9004640a816f103e11541db882506720cec6eb8817077a00443ff8e9f103a0dac69b401182de207c40a833908aa0cec6eb8817077a0054402808b0afe13141db88250656142400b80110a060cf40cd849509b21e8c3b383951dce0d0440e881b110e11f47d0827f0246075440686d5184a0a7c665416f88aa0054402816f00f220844018253090315c4648416f876e) (ReplayFast.packedGroup 6 0xc3448d4d2d9be23c1a000cfb7000102a60548914919f3664227473f816e233a151c0ff0e7e0a8a0a2c1451d3a2f7a5edd0f306be34d45ed84131a59397609289da9aef10545c54b178c020ada12fcea904bd2bd629490fa87f30fe425e48cf81622cec31c46ef933210a2324c5130ce23ae212ed06d1c5106461da83c914c5017602e8dd9032108a6324864d0bfd06563538f6e80bb017411081b0821b2e8403f405d832a043402e81910442233c02780b9016209747af82290d92111488581671d1a40443e686350e261a9c2fe8e5d208a39c45fa8a9e84533d7c02e8195119e097408680b1017202dc0278191044240443e681b9045213dc3778fab04ca3d8c75282850522422c5ef915102c22c5c6d846ef9af61b1437748e79c22102a377c3251fca10e60398b1c832b08847ad810d0322233c05c86ef032a3a8457a8438832b3d7c467810d017201740c882211aee08a47eb8b571abe06544734f6f8ace18027afc10d04421c2a7accaad05a510e605c80b7221e1b1c8528eb72216113421c8a28919f017446746ef821a07d405880b9016e01740c882211aee09740dc8fe504520c9419084f71fae01cc7b186ef1f552df60698a1a8ddf2df43318192832b01740ca464f8c9e1bba72ecf63043e414a6dcc5350a1535d675b80809abf3d3c27c8e2894eb003481249b794b627a42e18a5884a7357c50d422d9d52389a112c1d31d6e04fa086c19104422f5c4db832f00ba09744678221044a074c084810d155a01941168fb306b108964db832f1aea017412e88cf032208845c18229037213dc27c90d51e9e068c850831f1aee089489b900304a62f9a4dbc19104422f5c11081911aea404402e88cf04ba26dc0dc84f91e9e08b427b8db914e926de352832d0d5626da6dcc29503a529d60c8805d119e09746ba8221037213e47a7822d09f613dc0c190d5034629d26bac05d04ba233c02e819104423f941908325037204c40d1807309ee13e47a7822d21aa13340598b1d06b1357e15682a903f9094e072891704a623f253ac31f161a09ec89b4a298ce641620e9c0bb0166064a016c02d03a527fe0068f848f2313341aa4699898212f420d888680bb017470681908c231b1474b4603961a03ca2dfc607089d08fe11f82b689a3412c6ba433193e628a446942fb89a2180c28542bf833e0afa176cfef085210c422742eb85da0c8214cc19f1059097e2d8842880bb088402e825f04423d6c1258095044201fa12fcf5b1d2508b65af82251a39085613a82fb0c9a142a109c3e7170503a620e8aee80bb06442df805d1c5208840c8831b20a10176109819104420c8417682eb05ca085412f81b900ba34e400780e900a641b2074c22103720174126818d1a72402c89081ff03220bf415c833105a603a443982b70d72170c2f586110fb21cd414c80df01ba0fa42e186b90c221f843ec87910e3e3dbc116856f14e90cc611081b900ba410a109c19104420c8410a85bf03da07040e1823f201a084c11083310372006428b81911cba08846af81671c221a647ac45bf844236e410ac191044208542df831b0dd3414471445bf844206e4110805d13fd08561108091042a07bc37481b8842b02440c88221064a068c1908213042a0cc47ad901102ce05847bd89bd03da070c00c8e11085224a47af85bf17c243cc08a8698a0b716c4721ce111c85416633c86b48b7f293c2df8d1c9ebf23247af8d1ca0af33d420a8cfaa0a714841ab46018c0a18042854f3d8ac21ad212fc87104be2a226cbc2e31b2e3cf273dce7b2135414627c903c8c4f187431386b4a09710546a85043866206d2812c013021d408606e8b089ef70cc410e866305d6064a722c2d3036b188431886b480a306d402e8d39049a003c02846e980ba09320c8c221032206c2114c9f504a626aa111c9e914460af44644191844206e427c81911e9e408411182291899064611081b900ba41a403f82210372017483483310a2a13e427b89bd1d2602440f681ef0382070c81e8019026a0644374909f0ffa02ec7bd46e9844206e427c805d1d2640f409a80910662145471a86e91c8a02ec0c980d31eee0bda722ca5f14ad1ba659e8ce919ce163c52b4191844206e402e9069137a070c00c81ef032208a411081b909f20174749903d026a024483483310a2a34748958663032602ec0d18e8d2049064611081b909f20174749903d20d226f40e18019026a07b40e080910662145471a91230c8a391433f80d30d8a064c59e8a5701762d5a0c1c183032202fa077c6e901dd40de331905e9ae32df417c4d1d9aaa2ff66b88b8e96ab2d545fe4b3d967a2322685cd1d0c691ff63fe8d0aa04b1c4c8a08b82a04331141128d16a02b019410250138bfa18d2806ca9f2016097c42d82bd109d402e416825f11a937fe0338379010213fc6ff8fd09fd7201425c4fd7859641fa7e8c1bb039a064c5568c469f9f1b1433f4fad822a0a3445b4f85801e21627bfc44112513df60c3818102d13dee14a81929eef1a9c34e86349ee3057c0ab81929acb0d846b24abd8056450455e4f618132014a7acc4290e6d3d5e21b83549ad3007c28e8fd090730f544f948359d6e01fa418c0cf003120ae32d86611905209e4188835105603b4413483581ce03ac41a4831906221540728838993f35a46b5858f193d3d460c3818d01b9))) (q (q (ReplayFast.packedGroup 6 0x44260678ebca20301748694ecb86a60d5427f8ecaa1f7110c1aa507b80ba22c241cc839109d356e83d89389a130d342244d039ab6342432f8d02a1d3320c640865b18f942ee2ae8de88137042c04d50b1885e23fa82fc44104be3cc282bc16300f9026e04d90ba93ab275441b484b861e27a2420d057178d20a6414884b108e42dc4205051a0da06e21dec49307791fee67b87fb16f532de1458cb680d701ac1bd501f8c8a0c7a1bacf551ed20dd27aec4fb03712efe1448293177d23be4778cf89dc31a9c29a4e7981e2054426680189c43236418388c68bab17542ee850a99df01dc67648ef99ea0e0c677433986720aea202c5b108090aee15d88ee8c4733e48868cf0827f003c09f452fa28214ba30cc0d304f5162e35a8e6b0b1511ae23581928c0339ac285452f985e0d4c82f852f0569173e76d850a827f003409f80308b97180415844ef8b9e13bc2e542c18ae231c215dc2bb116e0b044ec45e78c4618645948ea90bcd34c62be8bce97c327e42b789f496f3024403449ff81a609f2491c4210981239e25e88e708510c3e52d830f121921e652c853d14ad2166211910a8613243c53883091471015e02b83588e7328fc1818a8488d30ee41e88878826f04dc82840579c421482028c21f00ae009c02c8d3100a111965f08c6e8877387c13381b480a3413402c80b700ae371c21d80b910b21b24276815708f211140918027005602c480f846513fe1ce47b18051124608c42348e791a9234fc2ca90b1076a298a39cc059203e00e415c805121d21ce24ffc059203e43ec028446580b202dc05c86c909da015c01580b108d2119478347399a922de469f4469875609942c0903e887710ec02c89ff00f202e480f82311cf235248818d3f21ca0f1c5ef825781ca095a21dc05900ae00ac05c843b209a2fda21dd01f00b202dc02b8dc710b2009c05c8f5d1dc228cc3108f071cea0dec81f84690e7210ea770c7491cce31a242ccee100b227fc2a98057005602e480f82d910b20b0c7b190fba20643a61188cde90b3015c02c80b90aa600ac7ae885922060b247b14ee180b2154c02b802b01722fdc7ab82d918d127fe02c80b700ae371c01580b91eba27fc45780811dc20dfa84bc13708ed248e15c87491245085609a8214a0f316345dd506f98f632946308c390012328a7dfc15d02aa064a79cc32f01a63ce20cac6ad032939de27b8e769d0f2eb4641828b18b535365d982931949352645390e911a92de6743892681a7034c5bc4be18b1a31c22b1cd4917c210546a6425784ae25020b8c56302e115062a08fbe88d711ac83750619b1216bc7b7c0d701a63dbc13c4e9d8aba0dea461cbab18e60a2c62c42bb858e0aec461425793ea095c4d549fd8d8a18d248fce9d17c9236e46d89fd01ca247a79ed0b51d5115762ae8f3c88bb1174732427384e60ada127cf5b1d26093a08ec0e5023939d62ae85610369117622e90aa93ff3d6c4ff824e9b7b36f44f442c98592229c73a89589edb175c59445638ac6157c31345418a823db45434fbf9eda255a7dcc3971f7241e2768c6c50d0134fe7688916828b051469f840f1a8d2ae64ab8ab9150d153e27f84f90a9d24b66d68e92924f24b44a7405180a2093a3decff7074a3efa3a3c7470f79248e4a78a250582233248ec91d1246249c49a4859a2122ab480f912910b13d5e7ab894a9edb14fc29d89589da323cc12b88fc9d3b355c20a8d4e9d1f180467645918cae14cc2c8400985120022346c05d0d1925ee2b8897a84c701741314d5f9d3a41825bec2351abd063e0c78b7c8dd308cc37447c789f21f1a115c05d04552e9e1188ba6978b025476842e5878a3a3a10ec2e509f608bc27c8bc5043914b60dd852c91f31afc7b6472980ba1ca20f0c40d11f105e6180817882f707840bd4fa7883a3e9a49bd097093224da87bc48d212e24aa861d0c319e9414e2d79052a1cf049479f50bda17a2a1286dc8d313e60b1c4aa50d5858e2362866c109020a2cc2865caad0565431e46480e512193e1e7c3901a9a9b10446a650c399e20e1467c50bd93e60c3c48a50ad93da29c4187890ea1530b2c53750a3801a38fa6f0cf131bc1339e292852708a2113c331843d07ee35725bcc0d7032524ce09a81d2815324cc0544b6399ce319c0f38b78901b007c28e880c95472a8c5b150a1922a27cc1808a3ea12f126c24f8ac6880309dc2008278a0ff1a1456184b88c1f1ae42e1860ea0eb17042dd4a7386022882405c80b13c11b863708a72943f124c50f4d499aa635245f050718cc610bc01b506f9c222aea1dec6bd077a1372237c47908de24ca832c5af227102f605e80b503250bee17d86b4a0c342a44c85059a19a09da829c5ad01b941460378376a09700c44578bd70d09410e01881d0a04b01cc00c4b8587022e12806c49313213b8e1928ee3064140068008f629a23104c6884825904a0c92805c607088d073e0dd81cf0a5b07342964fe5a12e22c27abcf5711913f5e2878d689f6f2dfc670811517a53e1609b84709ef73a744804305860a2402395c2f9026a286c17a44fd865e2ab400c819301ae0ada166c1370e550b2627e82cd0592235a166c9f7059a22da7b7c32d03253d7e54a867e85af2ab416b4d6983c235a2232c06708ca0dda7abc2cd14b1096e12d82b69d7313347ab81929d4b2b0c2604e9d8616) (ReplayFast.packedGroup 6 0x3a9425c48798c52456a2a0c8790a82252a88bca5f222d457e3698c80a2bb1b1c33f43598a420d62615cc2b13d1456e4708f949ebb34340f390f2959302842ca8dd31abd259e0f68231048d01be1cc806e88db0ec4037c06f08da062a309c53b0c2514f64b38ac90a791a5634a8dca929b1ff48698cc71a3a01744a642799eba09e28acc6750cde062a8a9c3851a2d433e0378378a03f19f480f8684a0df18a42a9446d88da0dea6f5c4f71bd51abe357843c959f337456746a580f2059c7df8ee30d4a1aac33e4d278516349a807c69f0d4e403c7794d6d9ada2dc278dcf1b1aae14446aa4f1b8a1a3c6a7a4cc751abf357c68b4f1b8a1e35626dcc1fd12521ff25d1cba3189f36e45f34c2ba19e24325d2c6a51e352e8e615829317ca2e945a6880d174530ae6158d57172220346274db9852635626afcd1516fe307c4068c448623357c1884c7b888a422a188c31112e914c615782b30a6239fa631ca77133130664bf830111ed2ad634f86a71de6109c33f42ff85fe0c12231c463130d2496492849f156921e60eb854110f1305e3548db895a7122456944d589aa12547a44c0ba2a606744354009992630d462e8009192103760c680dd012d30266058c17183200246044c3b98fa32b46558c63001230ea61ccca318f630e4113906ea2af08c412451538532234a770c67f1dc244325c2cb85171d35b65ae8b6516e600245b04cd7a2a63452629cd1b1ada35ac66b800918a5454e6ab8ccd189600246aa511580ba263a7bdc1c11e550c461888f7a88f7124c23d429983420a6254dcafb01ed286e54d8a1aa1ef01744c24d359a6a020a238cd7908e141d685589ec99e7454c2144a1d882233ca50cca1914393c5615e8a2e9b373fa487c447b88f629fa50ccd9b08f6286249bc2f31c463c52246d0f7091a24da7f4c0f10d0d0fe625e83f920e924d660389349e93245423d89129e1724441808a3a911b09bc4464dad81f63662510ca9306060af4510480d83b62032595cf0b1fd106260c48b2a800f07740034c3d8c5244521bacdad06e9002611380088abf455c61e40698abe01a2129c69f04a53ba62d78f488307060c7744225817608927b0c0b11ec10046197801088df11bc246480d8b1e2032324c6770c91177e28985de965705f4595452b87ae14aa6b7c0671add3d7e3628f5e85ff0c2c17f890aa2af0bfc1868a44a2ab03c400c515382d204b4099840a9b4f369c4c649a59eb609244cf484984f609e406b8e3a860b278418289748cdb1b1c252866c848701744ba4069848601a2423c847079a0f3c4244847908e0f444d2514f838230ba8a5cb090b0e092a417c82f18f544de12c885c8d0f06ec0e68686977b26ac89b89f28d5f1a7c3574bab94260f3c87a4283977a2eaa128c28304a1451635f859698b3319c639828918b12ef68a28bbd051a320a8a2c28f05222eb2895ce4905962c0a5d5cc6718e60a4c5d5503381a609da2c2c713075616141ac4d81a0d2092c7be807c994f004c06e83fb06f5001676d800502fa061c09c82a9006e13f2446cd81003110b62f88101206610b243ac88d10e923164628a88976f329c5db8413195922460e18c1c82570f24095446b886610c423542e985520ba435a488f911e0f341e78890875f025c1d74a9b865a09da54cc20b178514f654c853d15351e46269879092670cb449951238d8e442a876d1330dc141664848eb51221026e04d844e9f9307647da480b9016351a798d0ed10e1076672581d899bb44ac04c809d06a909d63f882751785076666e914109ee076273cc90d0912294a690c43f1e6133060ac8e7884e309c4891492f816624ba5eacfc91daa091482c4bc39612091a5adcbc317aa34841458cc090ef07740f38b5a90eb21dc1e883cd10e9135e6d084d693ab13842b142a1a25a0a844ea51439916324c2078c8ca27f06940b44fbb92963eec4304acf9c963fdc567513b991a104464551379a6227d289ac077003144ce0799003019a0bca898c0f3225343e406580cd03a53cf679e85e4a23f27b451c8301121d3eee1308a5699bb392c8a087f1223e091a5fccfbb16952f0e5fc8bc3052633725fcc28705122fe26ccd0ad0dc2310c2b1444b9b32112a891ce231fc535366a68c7aa043400c07980cb056d2c5e5538b1705a52fbe1238187031a4082139cbef04e52d2e12487f1048e1ab43548b09019e2d2a6b3cb09049522ee7cc80f7155a033c15b42738fe2091c0c682731611202e5c883631aad1b8640586e11175202e40588ba95b715f4384488f911e0f4456d4097812e359a501c3cd1ba51dbe350876e8e0f1a7c383485194060f4442843099ed20c22890cf351b2a418e2db8f5485e3064c17889fe9fc72ab415b4405885e1012562c64315890e8613b8ed504f2034c1d090b492df003c7f1496d92de25b26e4cdc920c51ce639c89f298873da484c82f505e616d46214a1d9b36287288cc6451da943fe84c8f690ff11cae06c90fe8c33186413c90b51da9186617c872b030e42d430c474d8e9a05ba357c6a70d5a1abc17d4f6f9ede09ea75dc5611be1398e4d589d1059622d269ac159106934366ab8e6317c9331e5c88d3506c2355a5ecc3811a192f064b88ebb13050a0e1418291050a2f02141cbd90506331a88ac4251f29444e1cf8b26a21b2c4c33f4ded80ba26022e7cded0b9d)) (q (ReplayFast.packedGroup 6 0x13ec1ef8d951e56206480a8f49224a440466a4ac980f229ce89886ee87ef0fdc4f94a0581fe065c35f8f00933b069c85249939ce21a1249ac4af0d09233e6bc819505a50ade2e688ce832b065415b48cf932624d437788cf0c06058c342807303462aac72c8b2b09a645540dc84f7164e2e0c3698a050f05233e3778079132607b44ce9003119d267607d885905a61a7c81049938dde02cc05d91310312064c0398f58926b1bbc0b088ff846a180a473c3a501ca41ea410cd210899201602e898a8ddf07dc10d45cf834e024c1ee80be8b6b1a5c305456187920ed44ce45358d8a340488c8fce896f12dc4c544fd80ca3c42266c56108ce37a225bc3cd131911762b88a8887ef067c45b42a5854a3dba1e1c43f21310d5649a8c0715a50ba68228df884bf1384732425b8b1e2e6210dc21b04b607b412f8f1305d20d548718c7507861f4425a912487873a347834355837213e427b8e591e263d6c4de820706aa0f0c0d187d1017e134c25a802f170644921e1c05d12ea0c441d28e3b060225fa1aac05d213e297c4c942e984be086c12d81ed00f206bc11882e91e260d5437083f686ab3da47a182f305f21a9c34e86a90b9e24fc29a82f7097a069c266843f06a90bde214842f1e490ba603c82311e263dd417490e3185631d2174c2311e263dd40f680791591097e10d825b03da0ecc05980bb05d2097c0dc84f909f60f0c7a7903d00ca26f43548f5b18ea0c440988e3305ee2ab484043c389f6337c1e18c7506221174188855f19aa388425b84b1087e33ca25bc739033e2f845de43c389f601741e1831119aa117613f90831c650f0e02e897520f63d6c27d84f917a603941d2807308ba3dc4556908104fe0f0a22ec7d11b0e1a8a1e1c4ab1ee2387c5568e44874b017447b425f846201e417480bb0166086c12d81ed04be31d43708f6907860f7442590d309c210fc27488ff0ddd097e0598967046201e417480bb0436096c0f683a50dc23da41e184e1085210fc22284e91c22102c036825e87873da403a8079097a10a47088b3120e2239c70385b505e90e96050825b046207b46af42e98436096c34284b505d222bc04080651c760e9463a830585fe306418243a580ba41ec4ba8c1900ba42445e942e9846201d40d7821b04b607b405d80b3081a11741749033074a002463a43a580ea0f0c1d2445d8462086c12d8685095e07b471d8645026a3f3c04d8b3087871a1425784b5180a11e468083b321420ba46e986c309ba0b4c3d386c508821e3c770833f078627bc75a89d887873c2c82c8eb514e5026e04d83de85d31a1425a84a9017602cc5568225001e403c27e421b84b60ba4789821b0d0a1f442468f130fa21a141188dad08ba31d210dc2e91cb2096c0f683c3096e06e427c848d00e63dc462b821b141a20140508bd7213e343c6be882118fe2eb46078b651906006c7eb482180ba41ec4108974891b0c4424644b780f208c425f8f690dc2384c22eca5f1ac62f4a1e1c2e91cb2096c0f68d01137a11740dc84f9040e0f0c75081a71ae90f0e7898e3b1a0239641e1815f1ee2134c50684b7100b3c1c050805d174625d225bcbd71a1e45c43b98a0101d62eb21e1ce8d127e12347fe82ff1ba60c144c18d1f07863532246cbd71a1e35f40f08bd288bb07b412d82e91cb23c4c03c807504623dd422e81a70d8e1294269867f1e5a2b24783445d9cb23c4c25c8ea50d3e1b1416982b721fe20142468dd31a3e117488f448d959231d2174c25b05d21a1425b81b909f213ec24683dd1be2318c3e88373025a04c420485631b1e2f5a631c68506221a8a5ebd0f718e912360dc84fb09f212343e88d87025a04cc098840917ae158c6c789a8891b0c442468d12896f1a140f68079046236641fbcc75074b02846af42e984b60ba41fb84e1115e074c0dc84fb017602cc26084b700e6198c5568e431ede0e945eb90ab1b1e31d25ebc05d21ee41ec4ba8cd5104303ac5e943f780f23e6a174c4e105d222bc12d81d31f4a1b148b080730cc61122174c4e100f2096c75286c51f49096e11a8e2909ee096c174882117ae10a472c8f13064a3b8c7378093181a0fdc1ad8b830da637b46484bd790420ba412d8e591c5213e411a8ee3141a45c41bf482185d2096c71484fb046a07b405980bb17ae10a470883251dc60c840398663155a102c7b7859f0c9e20840384bd785d2096c71484fb09ee08d405d80b3064a3b8c03986631c86158c87b829522d90ba612d8235128d096e71484fb09f213dc11a81ed05d2394c81d89bd040e2f5c214825b2246396478984291656318c0ae902509a60fdc1ad8b83211637b46444c638852209404080671e4a10bc5c18ded06fd096e05980bb04b611043188c6297af0ba471484f9046a2f5c72c8f1322e245cc0ae807309a60de41bf51738102019c1bf517180ba41ec4ba90f701d62fd44c6425b85a645c40c2825aa2e3074c1538aad00e620925ebc2e91c5213ec11a8bd6a2df158c87b916da1a6293a5ebc0bb01662f5c0e986790ac645a64c28a6d00ba120233cc4331c850ba671484fb046a059c74686790ce602045eb806522d20c7c4128b5305d245ae7ad8f06a2d308d4040806517ae38a427d81d3063e20941538b52a2cf197c4158cb2995b32ac32e8cac8fd7006c3f551658a22143465851638aba28328b0c4e11d4b) (ReplayFast.packedGroup 6 0x33040848f3111fe2efc0fb86ef088a084c86e409f846208d413f807702b2054412a912d035e087c0c683f103da07dc0fa844b1e62100c312800f01e2027c57989d7073e171c66390dc8c4b063477780f7012e33144674403843e100c07b8cc117064372201cf31225a03c457985c713ae202c86e43f1831a095411a8077225a06bc10f80ab1e620fc42128c630bc644e407b90cb0c4a100c47f8e9d11dd0fc65df83f1053a44aa631c69f0d4e1ab42fc4c1982c6108c5f1cfe71f212f7632f828f13f12f460b08824977f340c6758ce50cb633a25d5c9f9063a2402120c20b04821ab4676432d865a05f40c381311d29157e0488b98860f157c4fc865319aa0c1c4f04ba598ba2ebc1458c9288fb21b4434847d10c50eae098912105e50ea666e8f5280d30ea403483aa970300cc16c4b279e3238ea0cdce5703351f2675687c896332d8c0f281e317012b7e71a842500f203ea4b7c96f036d2abe2898b209557107c7234a958bfa27f2548c9291b963f224cbc51503ee38c243bc1f500a106267948025031205646e3465983ea00ca0aec15d22263efa32bcc93198e075c32c865703b2075c6fa465990ee19624cac7f91f421002347c995132d0ec6289862908420ec4347444b81ba058c342862d2062109480e844a91d33a740098aba8bf31ad440b8f0d163102ae06e85f900f202ac1f390c30c4612d4256866f1bd2380478685810f5f087c40b46a581ba0f9a2fcc12d063a00544fe86a4870f2efc3d78bd0815704b418e80ab1c5e1b141c38016879b278475389f0870f0c740558e2f11d219043628683057617e406e8479153e0cc403c829911fe0f6c1e687a50ec618d41b4838691d302ac15d8e2f0bf21b1454880dd00f237a447f863587ce3c1a2fcc5d10bae300c04a85870d8a2a4409688e9065e142c0e28f6103f90cbe3208ebe81570c7406e832f096a446c2ee8ef30bb20b245098cef03922c4c34186b700f20a645d584df0f52367c0e090f51cc6021c2fc80aa865f0374228812d0d8a17f431a85d7065e2c4c34a81c9036d1a562fe8cee865f04b436285fd0c6a17442eb8a91065e037435a8cb5155e1a548588be0906b233485489ec8bf344ac6d4412d863a17e4096883511c31b142a4854b221920d618e812d0d4b446c06e84508d03341484e467d8156364c60541fb9bba44b2096c62900f204b425a915a825b037403b85130a9a23842fc831d0cfa07ec3408c3d15be04b40b446818302339a33ec0dd07ce144c2a685290a4a33bc300ce2f218517e683785f8802b1a7c00a45f9863a340403c82310bf2095428a8db5049117e66f2807901ba153c1f38de91e0d12ce2478f06876319d43378ea90c010d466f483b0825b061c0968d5c81bb3a8434085f909d61b1c25980dd0d4a19f4548831d201205a43418d6f030e34bc32083b106a20d3c54a85d508991a9625986a5174919f63408ea107ba17e427584b30cfa2b7c41a467da02203763408ea107ba17e436384b30d0a40ec729867d063a0c6c35281550c8618fc57d90bb1a423af455d80dd073e3efc14a84f71c51037606e83b095372f9c5f1838317b91a0675083e109661a04342882180f238d2377c2d302060b62340cea107c21a0418e85f91d4213ac25981550d4a02cc05c8eb910420b6480886ee90431b1c22284430c5a18cc33e8ac522dd1a06750868107c11c1e33e8c570c8218fc2ff46a58d8e12cc35590110cf91a062fc84b31d4201cc05986c7202238a46ec867d0d4a315c27d86ab0c86198c275844d104210a40598e108cf319e40c945f98bf21b1c259816111ba35ba2fcc5f90d020c7436384b30d0a1a0c2128deb0a2e2c4a2fcc4b30d8e1a0418e86831556175c3838ba520122ca475084450c523f3454d85f920923a040e281c900f2014c47788ff21a6088a2fcc4451f9a13ac2fc90fb073e3b32555c4b31bc61a0254dc31d0d8e12cc8048ba50d0a10947548aee8d03306454d86811d4201cc169832f155a2c9a340cea118321b1c25984450c5a058434086ab15552a6e0b084b30d0a109454d47078c361c1a60ccea1096630642228161174a2aae55580f71536032c0e94c579eee19f260cc1610d8e12cc34286831c9e2e942128645221211346e58e2f11dd2f862978fa097af18b47a5464f827a193c77e819285af02e401982d703a525be27d84f712de3f125dec6851e82012a5d6c1271cc107360dd81cd1ed903be1b582e4818b169406280ee823703fc15e811a809b0404026452b810e15f412c852a84cb0f741324a2d811228b441186dc9747013c0284b9980a202fa595c16322612c9e059818903a52b4e22283de8b1715742c5433986720b22564ce790dfd118e4c1898112e2118c4be4a739a8a34dc1c18d40932738bc3114925a1ae31a247fc3f12259177e31485de84db0a2c1364819830e03723ddc329144511760cc8146856f15cc22e4033856e18cc01944d382c244c2019c6ef0f7623fc019843b82c61a12019c2b70c4218c437787bb02a2058c03c8033034637cc47f82cf1cb202fc59584d3181a43148b180d110323e1421d81b891ff1eec0b086ee8f7700cc37788ff132639c447f8543010208c48769117213e24946894547808e1eec2a34033959229cc0d182b7059e1bbc05080b3031201cc0b081631676074c34280f7003200cc22280310372))))) (q (q (q (ReplayFast.packedGroup 6 0x431c464890d032e270c195912307ba126c5268a4f0996022c222843f21ae1bcc528414d921a127c52b86bb0ca6232448682fd0ada27a4863814d1d9e19ac52789b7088a295420fc87d12ed05363f686fd0299100e11c8c1a87872b2452943ab8112049c1b5845d0dea1d9c3c983930d261e621bfc3c31c0d0df60cb819910590dd601982d0866f0194887432f9b06142c0e4827a865b3f8c16942e7996a24fa155c09118050aa652a83d914ad0a1602981fc84e32c9c6e94245872e3fd2109c4450aa506d60eb80508353036c6534195a1463cea0c4c3231c5e1b846714151884a2d1407d80dd13ad042650c8c5281eb43a48b38cac813f04241574031974e001457d8031000a06c40f68e3521f2058c0b0868502b2054410f8bc3013e064c4cf8c75060e09fc15383aa813f001410f818d1a6900c60028e351baa06e427d90f902c605840c481b120da00c407a901b1dde027c3e6807f21f205840028e351f3241a42068445133e0f9c43a8c388063087c0a881590062058413f83ab1eaa20c4155806105e103d65df8685203606d402e8cd519c1027e10f815102b200c40b181610d0a38bc5cf805d228620d48aa80671d6e0aac351827f060d002662d8c83050a319a002c231046a087c07a80050012027c0ca80fb1e1e03dc7c58159065a2cec042844b13ae450c61d8a3903522b2c5078303105632020d4c9c7119a29c4432857d033a1a220cac00506f90026002803701ea07b40d78231046a2fe412482e720ae393c4eb4005806e03d40f681af046208d4002809f12ce392c5fc82730fe209241738375030e109c6c585d31bce41740ca4005992203d42e68c8f1c2600dc07a81f50b9a08c411a800505a643e410f807719820eac88e841e800b07d40f685cd035e08c411a821f059e09140b180771982001486981a916d2084c0044005955a103460a8271000a3f8c6048ab5162d09c628290a706f60e0c60941a9843e08d4118824500ee330414d850d0b9a06a428e8f051b56002400285a10b720cdc10987050ab230da122d021156a43b2004c40d046208d410f80771fc61a7c3568ab5045a0022109c33f0462173411a82a9200600142d78271223644ba002c2a70552406c0028c171ea903d610980f5084a0dfa109c213065e02ac4fc89ab13ea213c45b819d0fcd084e1bf8403048a1094787821305023172201c2451c250dfe122823506fe319c6408c830806316c14290f902c61a1463e882b13f111ce49b827f1e51100e01b81af046208d47878403019e00dc79a827d0fe601dc2a1437f86fe3c3c1bf823508e6446c8014473819e00dc2398f3504fa1b8403b87f288e700dc0d78231046a100e801815100ee44847f48edb1d1d0dfe118823506fe09fc899437f846a08c4122847d06fe103420186e102c630ec4fc86610cbe32ca201d11b21f10dfe11a824508fa27b4122837f0dc2058c7c5914286ff08d4342837d82c62f8a196c32d05e50cbe11a8231065e0dd487c432f8462392c11b8245006e06bc0eb8235044211cc5a587c70fe22f0c17385ad0a020334201837d065e30cc63c8c0f0f5a1c646d58c0103b231da197c473046200dc0d787f10a022d2c13a823508ee0cbc370818906fd11de5a5824905ce178c82b8e4e88e700dc1188e4b048a08d40f881ef1e1e03ec7c589dd0132058c0a880ab1af226a40ec841fa1a644ba197c21f16260e7c7af88150b060cba201c5c108ee20542394245806e08c404f8f211c9608d412290f902c6054403b83ab015627e41ba8f8b042635e43518f1515250dd60ac81631fd23bdc5e1421380ee05640a88163043e084a122c09f06ea43e401b82310ca6087c0ac818906fe3fa412285e286ff07f45e180f10bbd062610f818900a509167669139048a16ac40b43758ca600dc118809f1e42392c0d78235169607c40e1837521da058c0a8807722420eac7f48bbf1f1628846bc8f8513d627b44f089f109320dac62843759e42392c87c8163177e2a7c1f09116806f3a041188235036e13ec01b8d9521f2058c1d5868505a20aec5df88c5036b316435989e6806f00dc0da82c906ea087c87c816302a2056403b840284273b347c5821286eb06d416480371bf601447408231046a2a8c1ba86ad0492027c20f8c7318e2197400a895a836b00dc6fd8e810bfa27f40da859106eb33bc81041b59e1e27748654037836a366c0da82d90bfa01441188235043e40840b1815900ee3bdc3a9915519822ab47f18bc3006e3e1c04f83e7012e0dd41bf45919bf6014411882351fd243b422085910ffa3eec63a41b585b217f40db84fb09f213dc7408231046a087c78780fb01ee3e2c4ee8fcd1176058c0a8815904fe032c59d87f50d0a392c12284710ca206d223ecc5905020a3c668441f96ca319c63f8c8303d218344ac4099926e02643e444038d0e03441098b3a87e30b4c16c81ed1175027e04f83f104aa07d415c80cf225a08c411a821f01be3c3c2128423083e2c0c079911b1b9201dc890915519823cc416781031f42392404b90e10d72170c7ec819d08f90fc604f80cf225a08c411a80f30156058c89086870d2a43248958685177e3cc21cfcef31c9e2ca21cdc91721de20da0cac0f305a6032c0ca421391de430c1cd8d78813f306412a8235043e43e40a8815900ee027c59d8ecd032600645a084252236) (q (ReplayFast.packedGroup 6 0x2d82000c26700022dc45b58b6916e62d848b28fdd06661b42000c001194632546368ca5176645941154267995e32c42d28bb9193231948b2826b06661c0a000c00122ca143c659400186c6000c64d8c6b1762163408a80008007000c6388cb3177608ae08a860d0fd5000e2c68fdf1aca1edc00d872d17d2000c5d442279e9e089a100c2fd00ba09bc87189ad13f6278c72082010e461c7c1154245843e06040c38fb3188d089e1138b7116de2dac5b48b7316c22d748b2855906663f740d686d0844f3c6c6478c93175e006c6348c850c1a151a101c05d18ea08840de87b90122382c02e8203043b087c3dc8c0d0162024c04880b3031a06040c381b11c6a06e40f890e309ee099c62390d7053a3ddc308826f060d080e02e8c71044e30c20dec2211c6a044605881b103721454052c21f0cb207f2051c37d0fae2262024c30110b9011e270842108923fd41ce824509c210842178437086a0d340238feb00923ac41f3404988422d145bb8feb0d563fc433d80ab1ebe3e342b34047a2b23fca01bc049006e011c10e8d171d02313a024c049171e011c2e68d551922079c4a0403781463134023821d1a2e06c40db8e810f06029401b9003199e0b740888f29126d04467388110806f029402381b70f063a040518c4d043a345c01b8ccf04fe0b740b181119a2e3544342865f13cd00de02380370361029602381b70f0606c410e8d170512333c01bc03700f2400a051c0471be901260288047843e17346aa81d703da07d46488c29171e007c28e8049008e313405282370e52165476c8659014502960238e0b1899016e2108bd6808f01240fa8b8f04da006c06f85cd1aaa07b4614851d003e324402e81d7043a087c11c888b0e521c4438785950db61c6c02387ad1a3a34f41cb80671be2044481b8f8906ee0f7c73a865911ba11d2024c26d01be17346aa81ed185214740fa8b8f003e324402e81d7043a345c05080a71a8a012462780a31c16313411c888b0e1e1c6c3d68d3d0222016a051cc29046e06f4387871b01462e9c62640a3846e324402e81ff0f5a092483e8d3c80b7382c6268239135901260fa8b8f1922029c6a280a3014a028413680df03da30a400f805d03ae087468b8b39166a17346aa8ed9189a08e444587110e1e1b6c38d87ad1a7a044402482df00b6080a088c6871a39012600d804902221c043b2838884db2f9c16d81af04da1a2610f83f18c5a109463183f084db2f9c10f826c85b7087c71a826d8cb200c210ec21d2022356210ece0d192201740fa8b8f03da30a410f85cd1aaa16f432c823500622f9c10e8c4d0472222c387871b0f5a1e3469e421d9c522df4374821d046e0b6c66786f70e1a09b2189c65d044e0c4a343c067072e01f41ef837306ed0c4e16e83128ca308c47b540c580360312189c31304d918c64b6895e8c4b344468c45a599621694632454786c200842a345d38cbe2ffa2a8cbe517be0d8c5a6438183ee154219ac19f200d0b5e3fe8cc7052637e210dc41d08a106ae0918e3a81c713840b385d281c32c4c341404580ca059c1198080803b44a407c400b9a760e0c6a78d3b0702087c6a1800b16562f92005cd3b0702350c7e083811a86189468a8335014202e40598b8d191e006c10d823100ea01e462581ab00be007416b90311d02309c12381d7003e40a411c871d0db6002c02280e101c623ea16bcd151f5a33da00ec0b9171a006c05980bb1a2a355c149801d05ae3e8c67b42d7843e0b5a00ecd57189606ac06f8d15043e34346a58cd7018e373406987cf003a006216bc4e10836458425c863108c20b5a10dcc8f20f638d405c8b8d01be087c08a8cf7043606c2312c21f02ce404411a8591161a02e46478b8d01e62f9483d811519ee086c70644e789ce19d426045e7846a020a2e9c67b124516e62dc84c1097211447f786c514522b0a2dcc421124619d43378fef0d69164611a87dc8b07087c39f455f8abe39fa2a1c21f165512162428bac85ff088417f42f18d560bc223bc21f17250a6614c8c0a82b3056410f8ed688eb178458b443985fa366220fc5130bcd094e35682528787144c77442c5834610e20a2c9d502890a8e16282a2868f3f2c5ea42f18b6e0bc20cdc21f226105363a6834682934374881805d1302295c0bc814d149a27a40a48a5313863f543b48df714a6232403c890d218e39e40cb8127028d05360d385cf01260f74826804f03ea07bc5988f3904462d5a0a4d0dd14ae01744c0814d02f2237452d86bb13d223242b68079046224348638f69032e127c0a48a3482f3053486e88c914ae01744c08a550d8605e452d8079121a0f0c321841f146a27a461590c70336293c254874b21ae241a213d0c713d1107e02e8981078605341188f688787437402e898100f227a4863890d14a6049c52a8a570d8621f485c4179a1ba01744c0807913d2232452a841f1219053602e90dd130201e417e88c914ae01744c0890d032e053452d831913d228d48638125084e3cfc37a8df70f4a0f6c52a83c30cf612bc2528a4f01f6294c0bc8be914a217142218a5887871b1c3b3890d024a4374464819713860cac881912307660f7452684cb01160f0c77286d50c860da408084751ff22944218844300da062a213c90d00ba26040a68a5b063228d40928427092a2952225c5d90095109e23c90dd13d2) (ReplayFast.packedGroup 6 0x15ec1e480fb208a2ec45f58bed0706163c1c8875906c91c762218a668e3301742b78bc88ad315a46e1470d976e1c347558bb485c304941704717931e22c44c6845512f91c365db8411082a32a21bac0eb17d1087e10f83748b73087c2dc4705843e318a381c21f17010e7e10f839e82bb087c0ae45f9843e17e232cc21f0cb10ec610f83b08e03087c474458b843e162a327c21f0c9d00ce10f803289a7087c2694535843e14d21acc21f06b11bde10f8f3c8de7087c74a4171843e05c2377c21f20651b6e10f90428dab087c3c8446b843e11aa202c21f08090e8610f83a08da3087c82f46b5843e42ea359c21f1ee1015e10f8056883f087c20f46ab843e27fa09fc21f027d1a5610f8e9c81a7087c06942c5843e0b1233cc21f1f7d157610f855c817b087c05e42fb843e0bea32fc21f2095192610f8eb88c4f087c5144623843e1922112c21f044908b610f822c84a7087c12941d3843e074a30cc21f0c4d17d610f89988a43087c29045b5843e3b522d8c21f1575169610f85f48b3f087c766455f843e45322abc21f1d79151e10f8ea88a63087c74c452d843e384228dc21f0fa9143e10f8dc689e3087c594447d843e2c72239c21f1b6511be10f8db0886f087c35a4193843e064a201c21f20b50fc610f86788747087c85a85b0873303b41c4c5c517d10df61808bd286bf15ec74488230ed61f043c78ec70b3502b60ce80ac86b7212472d433396e204545dd4289850e0a245f4432b843e36da00ec21f00390b7e74d853b07a616d216ec31d22350b6e0f681af0401080e18c8202855f315468042038122080a120cf21038209044de4275834a12c403b8ef7003109c60098a9884df45046e08b8284db224469c426b80862d22133c53b0d01091613790ca8457087c735852d03f9062e10f907d072e07741ef8ebb1d7210d4274818a83bb0e5c76541db83ae014411581dd03ce076c61341dd84562e340ee8b58845738b45b340e98b5a03a20a8c1ed12dd01c60a88ed900e240446874071989233c471a82fd00e2332c16e828108e62782038ce810a2e16bc6c580cf1bae452c0388f670bfa3bcc7134071819e362c2d7901b1d0238d428b8f19164e3b6c864832f0d2a400a034cf5300e201a2003c7171b4a001a113cf2b19ba110c1f2421d9eb61ec47498148841f02441048b51048d080e104824b0d5204e2100c20904e9030e16580c2837b08441078e8e835b220c2b6888083130cac56d40998412026209cc209178a0be409a818100310446370831105fa37ec10f86a902220be409c813502fa0bd435086ad0032060430c81f71ecd06060e18bc2822308241089104811b0234354831104621b8417e82f900c601f2046c6a9011a0e641ee90bd0b0243f42c486e10a6e15dc1d98c05022201b42ff846f0b9a2be434c88ef1aa635441478f9c82231a64803859f180e3232046c589209a212c35486e106220bf40468de10541023687583a31e0d00be0178e35021230340c6818720a601e40488e0b0002023c04980b3011a173431685171c4e1794210841d1af23c1c351859504e100be10f85cd016202cc01981b709ee13e45068093012200bc5c181491e0d000610f80b1202200040198e0c8003087c8088235181a000404780b1012602440598181030e3764714811109ee311c0c4826f044e0004059831f173e059c86141899b960d6c5c18980821306f4068c22b000206b456f8c0d019e024405981871c160bcc0688dd5022225cc10089790d6620bc10e8d7c81a3303406781870122382c179822b035a2b7c05880930166023403c80fb01a2111442c899d0d3e1b8486581891c5e30fc6748c670b26080c20189b481a310340678e0b01a22804211868508e20422115c21f0456087c60680cf016202cc046818104cd06b610f8c0d019e02c4059808d030206b41228267806606dc27b855f05a22e042fe8fe2848b087c0d6822b8a2e0fc20d6cadf035a024460680cf0162024c059808d037a3614100807901f6080c122822b03f909160db833909f22834311422b816602c40d681bd01223034067820100f2063404680931b0a03ec10182af0456145463d854c845713dc27f81b7141a07f42a489928407370410190cb1f6a2e0c0a442038d3e21648454201843e06040de8c0d019e023c0588093012206340c381b91baa044427b8c470fea372c00a835b129a05220dec0911c1630340678187046a2f420d6cc0d019e06b456f81bd022106b60488c0d019e02c4059808d031a06040c38adf035a06f611a800988fa00220d6c21f1b8206e487184f7188e0a7471e90d718b1000604881870442017460681bd0f723a0c1019011048a000470581ad02c2454441241ad816202cc0d690e3031a080414e90d71185080606d826f055a3e841008227952a0c82100c0b3031a11345aa8429133a251a0d6c0932281000e6508c6d194a3f4c5d94001812606f48a080b30122024c0588221181a06f410182451d061ee40dd808d031a060410085311c7a075c0c680a10166024404980b10442017460681bd040609143dc81bb1d06080414e829b202200040d6800316de146c5b441ad9942146c64a40038142000c6588bb91932319400d826b06be008439840038a36326c6358c9d1762163408a860d11d9000674187b9044e155c00081ad09e2317c6328c610006))) (q (q (ReplayFast.packedGroup 6 0x1744028491131a0ae44c586c31d223a2a022c41d043100860aa815c803f007c01080450047144c2938b2080430084591401f8042007c5998b23004601545744023808a404458f8b0f004600845918047165e050c58d828d022a2c4402e88b104622c2c59c85590a1a163c33085750e8e0c5200fc04514663a0481881d71db2007c5758ae5012e2b845718aed0e4e163c131401f8182011476c90310a2e404426384c90192103459980e915de2f5c2d08b2d018e0fcc3bf86d70e66007c57f8afd16020a1c7cb401f808a3b6474081d7003e147458890051615032606480c18046011428b86890181008e0118af681932ccc0228ed920622c145888b0b01d2222c59687110efa0fba04bc04520623b645708ae515c6001c57640559dba2c3a011c045006238d405d80b300f211ba010c023164a2c3c02a8b39008a008420e85df0c52144c04b8383165d025e022841d0b5a13847fa866f0cea03dc2234055961e025c2c580b900462c9407187510ebe0322011c021012e008c2c58045083a2bc2011cb0f00ce37440108045099613240da8b1100aa2c1455285bb00461d5c58586d7046605bc3de829b01b63622010c0211659025e0108097165903262ad8ba71615025e587809715d2056459c86cf0f6e011420e85ad099213145888c231666144c2ef80c9164a0e0c59784e11fea19bc33a8aa101ef32d40ca40c9899a011420e8b0f012e2ba40ac907d0d9e1edc59c8b1118462ccc2d687af1f29025e58780b91742011420e85ad00fa025c2758053185a3bec2874097819202e45d0807d008a107426384c9098a2a5c5598aa107be2aa424c843307fe2cbc04b86b2819302e45d086a500f9008602280c915ee109401040c981922c3c26583ef0ef21cbc2dd8b05037e03dc59980b91fda2ba207bc5bb160a06fc071c5bb160a132c5998fed1ca22ba2064cb0f008a1314206802115ee104459784e101c62c7c0648b150b5e03dc7e18ae915de2c6c08a88bc81ef01141468aef16350326206802115ee104459780c90ef21cbc58784e1008a13247e18ae906922ccc3148b7680432c3c07b80c90ef21cbc2dd8b05004201545744021808a132c264802106920d2c5998519155d03de06f8b15019e03dc57b41bf9dd601120cac431086d03262d380c9037d011e023804482b3132c2648344808b2cfc022819502b22cbc20a803115ed05660ca8045167e131c2628b39165e196c1c18b2500ce05643cd81de82b32cfc59c8045165e0e0c59280670cb6065426384c502b2077e59b84a082b306543cf87d300622cfc3bb83ed165a1b3c5878b39008a2cbc1c18b2502b22bdc0ef842f1645077e26584c900423fb41a58b330a3213cc3f285c9052218241c08b1a82b306540228b0f167e131c2628b39165e2ba432d815907062c940338fb9101e2c8c0a084a10f361b3c2dd8e51160905665748045165e065459f8415081e2bdc59680531b46009c0128158832b06540228b39165e2bdc0ef82971dde2cb214bcb3f0cb62c3c26384c507da1dec3ce84a10282066a0efc195161e2bdc05980bb081a167a0cac297058e045459f829116722c440ca8b330b1e22fa0cac297058e028459c8045165e2c3c588805d0572370428a8b0503be1b6436785bb07062c8c0ca8b24858f0a5c01c8045167e2ce45978b1b082a00cc58883f1166618cc16343f1899213142c781e712d6259421f8968852f2c3c05c8ae8808b2cfc59c804502ce2c7c32e8b0f0a862bdc27084cb098e13242628b1100ba0a5c03b83f1157e2b5456884ab0cc62b1c3598413012e0ffc59643f1898e13142568a7a852f131c26289a3095a269a022cb0f0a862bdc59c8b3f098e0fc420d8b2d052e1dec3bb875f0f9e373458f80451616156c4428b2487e32c3c27084b90982190c3a683f1001a425c1f384c9098a02ec28d8075162210cc02e89a087e32c3c27084b90a862bdc59f84c500fa02ec0598a6b08262cb423083f107fa3ea23a6cb0f09c241f42dc45bb89961324699458b96660d84574442f885e07720cac5270a9a187c3178295192e132c26283970aba0d4c0ca850b085e110c2c585bb1336080420042f18d4e0bc41594119807e02b476281188e9725ec84289788e7f38cc3554731953e401c198472d8986040c59847298d3a41da024c8370092213a101c9270406200a1afc10106bd041e0838b30868723941a1892a84b72e6c12d8b6c8e3f18b410f46158cc63ea21c8c6bb0fdd0b1e82680330aa509ae4e38203858e1c7c48780fb208a0e444c28a6d14de20d40488a4f040614ec8ad8bcd12ce0b62101c729119a065c1c8898514da29bc35f8835149e14ec30a8a0514ce28944398203129e0b64028826a840702441018f7b229e265455e80328e5329bc4f685e314e2170c5f4471f858e0e4403c8984872329bc41a8a6d119a01741c88a6b033e0b7c5274391872201745378a6d13da03742f18a710b8615bc659439180ba29b407d90450ae22eea163d16913da0e44535871f0766293c1638079121d0b1e4668a6d0d86426c3d386ed21122894163894f059e0902163c043058e0472391c30121cd1c7e53689ed00f2243c07d904514d61b0c4668a4f07a6422451284491e3a253c0288043169d0e465368a4f07920e4403c80fb208a2f7a1c8c3dd14ba293c53684e10886299c66e834100f2) (ReplayFast.packedGroup 6 0x18e405880d2873f178c8468be887131a7c35386ad1eaa155a1c1c28f051a2fa21c0c8cd13da0af4512437b943a33d20add045178d054e0a9815b03250dde71782d306af380447743558d8a29da0aac62f0c3e0552020c04111490d2e195854c8693064452b834587722932196c493156d0c765798e49225a37741c4427b84ee418c13d431b8ffe238c1dd8832862b2f4c32e85d285df08a419541038a5e040a176c8bf0ada2302173c8ad0ada22aa168c58f00150b1e2e38be8854f01744c642a580ba264214ac3d31cd106260c3846c82f305e40c4889a80430a54010429b9582256a14bc749057509e6080842a849f19bc33a843683bf068c77b9024836b04040ce803f036906fe2338700836b0f0451641958eaa32420c4c0e701da22e20bcc0e701d6240a0b7c05116dd02366e0810b02de3d6c1ef85890a4601d403c80bb20fa2be435086ad209a43f4019906d04ba33b465a8d01011a1a8c1fc8699074105be87e810b07be0e746e080b301762be41d985230aee413429b803320da09742a681b91a0201e4396808d180a1cc463341618b020f7a088c0fb0346167a085caf909c240ec0b083dd217e01e411a81110d45041e085810682c30f742708f5b19221d3c85f8c8681c73ebc01380e282bf11ec39c415d8d4e17ec1ac41598f8e3a3a0aac4370b821a520a6c65b0cc23462071c0250cf102fe37086a280b725044798301129100be28b802f02fa05fc0e9805b0b5e1914321866f0d3a00bc0d39011000617346b782e701c6055452f83552116346a02dc02f034e05f48088003017e016c362867505b207dc76c82f9159a05340aad0a11ba6280c64f84d52141053668791531a2502fe017817d02fe074a02dd01100b61a0a017c5af202200bc83080d30d560a94153864503260bbc0a680bf037206dc59882cf0bca199c04d414d9ae20142096c44f0896112208bcb8b15ba2e22078c5931319007e00f8188818b007c08b4097803e1a6a04ac01f0e1101ce33b8671086d00164c782df1301000e0028e35000500160558003000a12d4577807303da025400280030cea16a42e8854700da09c406240739d02000a002c003206201cc002405580aa3df2039c31d1c9e455a002c31d012a01dc00180730a2e001404b86c50bb20e7c6f781fb09fe0dec54d409780e6025404b8e48818b16bc2e8832c812f000c04a8073160644b415c85bd01ba437c0bc8875160e1a0429d886c812b0254055812d063a000c03b823120623be404b8e4f1de603143218acd0c320cb2062c517036e075c51983771ade0e3c36282d3053603141cb80e3992203266448385191903168698c11029a321204bc4ad096a19d46f486950c3a3c3204ac07301ba18d2001c0c501e201cc4cf80c9012e000c0b284b5012a3c3c00440c980e603747c080e28007025c0b3807301ba0254078899f05063e0400a81b90a2a27f41f38002812f03c404a80c900e6025c0a1899f1c5e31a204bc09701e2025406480730d0a394c0a1831b133e39940dc84fb18d205546e582b3219620d4082806708523a7c20541558ff2142441a40f79062432a078c0f1207603dc07880950192394c79140f7812a02ac064807301ba03dc18d81551c5e38e41f2887b18da01743d887171051055604a80f10192050e362870681ef1a14078c0c502ce01cc57d8ba71612340412540c58156025603980dd07ce01cc06e8875191203240f681f703ea025403980dd018a2e0c078831d22361142078c99f174e0762062c07301ba05e43d8831d1a02455a04ac63301920b3c362809700e6037404a831d035e379488d8d011f9e14d4886863f03da3b842028d0907c621ec5ad80c5225a41d2062cc031ea209b204ac6c501ee0324167809700e6194c0a081f503da03c413c8095133e399478d8b67175e324c62e8ba50189025681d8249049a02545de40f78c8a2a72078c62101920b3c04b807301ba09e4078805d1eb6090c42383e70c4e2d6a078c07301ba03a643a80e387ce3222064c1b100e60c7409680ab05a20b64342911b002a3f3c32280970192095403b815702be06dc27b86db03b63f8c4a780d18ff242aa064c0ab05a20c7416c8fcf012e1904322863f0d0a3794680807301ba01dc0ab815f1bd22ab40c9809d07c621ec5d38249204e2d6c259408fa2762eba039c8210192023c0598073017201e40d1868520760c6c0aa867901a21ba40dc8e0d1d2613dc7e8906c81a302e4556821e8193023c25a80730166185435940c79fde189a060c663159d025e0b0843a811f031c03c808f1bfa2de2047c0c700f20304606808f031a025c71f80c91e0e093c7ad80d10a92152c30f84f081a3068c06e845116aa12d477b80f10c460bb2064c073141a0ddc75d89df0a8a12b4239804a812f031c04780c100f2025c1ab853309fe2834064824f1e0d0326058802f03f9025e06380b1012e01e45c1821d1911031e063807303462e6405f80790c72034c7a6804f0022393483940c783462e6405f8073012e01e406086390a5a133c1bb804f08fa0044063805d1911031e231916b1d2503060d180c0812f068c04b80c181262e6405f80c702aa059c027809300e6068c31c847d0a5a16146dd80c0818f013c04980730346160c097847d0fa2161425680c19bd22a3c27f8faa812f0374845405581a200c2023d07b01ce)) (q (ReplayFast.packedGroup 6 0x430a096c6a70d3e10d42908fab0a62173c0964341858a394c77986230d5a0d0405c87fa868331a40a4806904663a4a162c2c50842404477942c5853612bc729429b889e181c7174251800623da0bbc1771c0502f61a08250816b02d405e41a383320b1208fcd0f17b2345a07ec3b9000603f424c895a81fb253c4ad849312aa256c07e8445034610fc4ac88a712a220f40ce86b91282170c08f803f1295068e22282c881fb256c07e849312a903f607e829b034618c424c853c85370a6c4ac81a392b60ee40d184790d9213b41ee83b3088603f424c826b12ca22a4101895d12c625842b6835e853703f414d8499129d0a6e14d86090aa61fda07ec95b077211142a08445077a252c4ab83c912b20b2407e8940877b01e46ad43b991e60ee424f895a87730ee44aa88f30912126c23c83bd129e1b1c885805107ba1d4c4a58953088a154c21f86c70c8614c416487fa86bf022c1af43bd91e6126c4a788a7088a252c21f8951107a00fc4ab80a312b2150435f82c91b890ee624a88f284f312143488278875b18a45578e770a4a148c03943ab8a0e01421d0ce4b14c10a5e14b82c887230a4c5d4428985123a1a1c6c28905162f4a1c4c38919860a4c6684389850e349a1c3c25519110d762ec8fce86ab193472f431f87760c7a1a0c383070d0a5614a8050839b19340e643398bb20d52071cba301c5091600982448213042401842f39eaa04c42db82f2866f3a4c6c0431f89120eaa183c2b906710bfe3628c5680df157403742f588d6100a13dc27b07123d9a020c493172d00f6020803d12850bae1908003063d0b162b68390852b02dc1d042678472273a132c52f058508fe3649012831b063411f421183e600cc3158a6905a639dc0178f72840b27c44fc84591201073610882f482e3152420f414d9a023aba035d03f0d2a01ac53a81928243399439d90aa818717f467640bd8746102205acfe10a5901ee0068dcf174601ec28740af996e33ea026c6bd008e02bc0cf8047009a424c15e897d108626341e9856d0b3a34c42bb848312e101360cf8047131a0a541e987a910861efc2b6859d0b3234c43498577127225c41de84830b7a004410f8c70808f01744c681cd0596170c02e8047016a262a023c171036201743298b9f039a1ae42e1804d130e10fc2f180c305fa26144c680eb0a7602f409087df007200fc3df8843008e173c0198971130615f41df9145029a2f2a061c05d009a261c21f8171039a01745cf8985131a02f43ec8735151901360e685c30d7201740b88b9f1eb6030c21687e1067e0d043788983009a099442141cda22a05c60e68171088a081424c8736840b05c415383c90ada413a0e6c171088a0174329804721ee00442e380eb0b9e12642b084190f021e1c3b387bf131a25c45e086bb0afa15b419f8bfd0b2d05c63298805033e01744c682950f4a1d8c1e9900d0ada0e32034c0471eb601a4749415d8d8a24a40ae81cd1af501a60018650808f011c83d8f5b040a26f40dd80691bd904467fa88ee80d301744c687e3131d011e83d8047088a011c0d88f5b137a07147498069022205c401941119eb626f4741804700d2081402e84411302337445987fa80d304447ad89bd008e0814749805d1efe01a48458266822308141d9805d02222012133c98b022300e407f911111663b22023c091022237b411b826b04ce08140d88f5b137a070c0488047058a1122023c05d096e23dc073804700ba22cc5e342679eb63a4c76c823704d61b240d38f5b1d26024402e8443080633744ea814500d21582102cf5b0362120c02e897c82b706c471a8658825f0144027902e81fb15b435d85c3025e34942cb869101f904be2e186970d2639b430740fd9c2e199205ec5c30c2502d61e98266810343ac28a884480cb03ec5e3806382f2236a02bc0fb02b5004602b805d002221f403189f50ae20192031c05700ba0044031887d00cb02e46514063856e000c43e8571180a245c46a8e091501015e3858011096e018c03288b112ea014401c898d0d86015c00188f701ca422473d897d01fa1e5a02bc19f131a39a43d287b50d86013c01c8991201a15b457388f700ae0af44be85fd01021dd433587890cd2262414889850c6e12ac8578f2e810300e41468e7b01fa141a02bc05719fd0196008898a80c7004425b870b173e26344c0898f209a14ec05c8cfc80af00e47648ef501fa039405e812f11ed0046385805100c6015c05a81a7009e02e40589025058a0044296806505d6251c7fd84ed1fee1b242c2837680cb018c05c8051016241340278011034e015c03283a1058a11dc09780b506e608145678abd010244948008bf7043b165454f4081a09a445c54f8ce080c73dac02bc0b500a2069c02780b90162015c03184b1204a13b40ef80d30e51018e05c80b1016a069c8268311064a020403183ad043a19241ae4057816202e405a8051209a013c08880570d920bfc192848c85ff02c4162844c80af02c408880b9016a014482681a7009e442c4a388af091a129c81282c501a60bcc183805706ba087610e915e816b014482680030d8e02d418f8645066e404480f84af221e06e427d8b5303de30bc54a844c816b0cdc02880030d8e02d4027904d164e06e428b8935002a27f41dc805d05fe31d21dcc617173e2f1a05ac1a701f611bc05a88588743) (ReplayFast.packedGroup 6 0x35c09680bf07ba02e409a8111017e042c0d8807501ae1b2405981a7026e2ab41788e96826f02fc15d413580162e7468381e301fa3fd46b9412d8d9202fc1ee80b920fa019c75d83790206157474b854f0bf60774096814905761fea096d0d31cce31ba06bc0bf07ba02e42a98135025a035c7ab8c6e825b02e405f8553025a040c05981a702920b240c587fa826b02fc2a0412d817e154c1ee80b9025a04d41618f57157214bc1688d1c826b0f74088412d8aa6035c7ab8c6882070f7483e892c81af434c1328c68817f040c05c80d7017e414206bc0d7017e3a0a06bc0b9020602fc05981a707ba07f48a0812d1bfe06e471a84f701ae069c869813518d208fc86b413584460754638865f0da504b61ee8103017207f48a080bf00d20704869822318d1040e05f815a81af05241af8d1c817f02cc1ee80b900ea02fc01980d712ce08d40d7862d05a60e9c5568475201e00bc7f140d7817e02e48188032817f01e405f80d700ae04b427484e10166069c21f841d020608d43b7866d0be9040e21f80b90166069c096852d166213a403c83dd0206097419182330386193c1d1840a820704b420e80b907ba02cc0d3852d1662040c6ed80bf01ae01e423784e1017a2efc4fc412d80f202cc0d3846f017e035c27080b907ba015c21f8429004607f480889290ff604b4553884b1be2136a096c4e100f202cc0d3846f07ba02fc06b80570852404446e8356817f01e405981a708de02e41ee8445047204d487d80bf046a01e4096805705d2088a09ac0b907ba069c059844500f211bc05f823500f2015c096826703f904b601188e0817f111403c80bf00ad035e03c80bf09c201d415c80b901660f747178aad0206074c59880d901ae2f84159812d089902fe15c80b9016613841ee81f700ea098c7178aad0206074c5988135026e0c8c05f426381720f740d380b3057207dc03a819b088a110c11a826303fa099c4948b3105d2130c11142678572040c111803505d1098e270810b0a92152c0aa82ef017d08e6297872c846f130c59841f789c20c441928e8d0d4505de01f817682f7000c07d4071854e05ec03880a184620762038c07102f602844cb8cf0814308dc038c2a7046205ec0ec8070800f098c003872680e30a9c03882351a1d01c611c8c89014244b42ca807119e207b461281f717be0a4c6a38ed904ce31220fbc0a1006101c6147828d1a8e01c45ef417b991202840bd81f704a908e6050838683ef0cbc0fb8cf102f608de0508c89225a02840118d47052200c45ef417b991208dc1e08d45047207dc0fa81ed1a8600a42ca8b87184a14340bd4239847201445c343c1878233c405082a7191208d40188d0f17be0a344a081e51bf6350a1e0cf53046e34ac1538c8900ba075c19781f1184a1f1c600870f0e3608c46f883c0865f322414ec0290b2a295a050c0a107e22e1c11ccc89047233c42e68d430b2a079c4ab423983c6255c6fd859481430a9c1f882351a1e01e47898e59191206bc05081ed03e233c42ca8a9f210e374c47a81c7053a17f478b8245065d028615383f10462312472c8b871a8a02846448c2519be203411c8d4303ee33c473188b513561d241e943f1854e322402881ef209a30942ca82311892337c13343d3857a26ea153cd451baa32241538d4285cb0b9479b8e1487770eec78443418682421a1e1c6e104020a821d8c58f11bd013602e814920f6201402682a4875f245407289f2875b263c4c082df13150dee32283191f9d0dde4df913714810d4607582c68597240444c82b1857a2422108c90111320b2c48c412b8bc22a9c09541cb84460f4c1984189a182039c075890482770dec5e3412b8b9638ba082ca57078a2182011c12b027618a42a9904d155e14a40118f9304220fd40828b31227904ee1d6812b0c522abc29185450a020ec42948525004621e473b813b03120f7446e8eed07860ac41bb41898c52008c55785230a8a14041d8812b10f239dc09d841d0a260edc22786af030a36ec6f4413ba246113c7a3860082570eb45578501187a0fcc55785230c52151428083b1004604ec29185290a0215142898fe700fa36741d78067039629cc09590dc82770fc455785230c521514292802309d20f840c483f90c522abc29185450a020ec4294802310f239dc20e813b1dda0f0c40c835087f318a40fb855287e30f9c1f98aaf0a4618a42a285010762008c7f383af07e10fce5578629000639da1f8c87b1be229ca1d3c3a70ded0fbe700811e81e3017407843ed970a2e1a1eacde9023d05de0d083d5213605dc73d43c19a6e291c61243bf809a26421dec91f198e37e420a8ad7198e35dc6fc43b989d20bd2182c3050c8a0c421cfc653073d0cce02e856f066509ee320863f0bfe3dda00bc6c511c2005a10ecdf1032906f628b9065202238d43828d890d9a3d9c0de8b2683970f84696400d801a072c676410d843a04345c1402997ee0ee45c1887717060094014821d174e091c071800f174201f47b1825504f6027c47f43b9843a014c5c1435f854e002a10ecb8300a2013c008835f043a02c405b8b3112423ce210ecbf7077208747b143b9825e2e0a1afc877170502d627184e5086e117c05a434187a243d2153c58f054d0566790820b02b1095e6a482571a7d0b1646a891701ca27d20a9c1531e5104b6162812d0682)))) (q (q (q (ReplayFast.packedGroup 6 0xce448941358766007460284d90f4a37dc73e8101026a1c8c48c8441122104d652184411475047626a84950672246204ac91912160ce475389128017024c1d9836900160d940468efe80870074602840d009a194c1d989e9116e2024403890113c227d424a83270d860f6c3d387a30f561d6c3c980d513ee0ce44f883cd112618f41b6811d008604d429c8579012a147c1b2404393d222dc05c8cfb006625040218b90826b13bc2d184f4823b15ac01b8cf881ab1e9c3ed86130a76035480b40d99ece22346e540d591f217b42f785110ad102463618e5c809b0134001801d00e70ebc469404d809a01cc0818bc680e701340018005003a02e4381807306f6428404880d50096150c5d740d586721b1435486410ce6134c36884291536035406c81a881231a142a18bd280e7013405c8703067200cc0018005003a43940398319029901ce00e90e5214227cc4698a3f122a29ec09284891e7e1bd43a1879305c63b040ff83a0809b00740018005017201cc38186c520fe08bc001801d017201cc0198005009a439404886b104950136001801d01f60132037c06f219d0136001804d175d040e21184d30d0901ce07d8bc7009b06241a14005803a00144698163075e2a044c581030ae22eec02680030c05001600288b100e62352002c00512ea27d4039c103090100160268003023a0134362816d08f2407c09b85fd0bb203ec822818b00e615dc09a8005033e1a320c5c683060a2f4a0b6c135023a00140cf804d0766451c3d3878502da0bf4182830b1f9e0d7448785bd208a10620b6c135026e0474002819f009a05b432181dd0c2105b61d9819f026a451c3d18743026e04742fe8005009a00740b68e710316066c31381dd8aee1a320cdc103009a3f3c5e9864501ca244c4858ddf071a15c4659418b8bb212ec86c416d809a1b1480f85d91b7e41148088bd2826b067c1d9813514fa058c6d389170afe11fc76141638006013209ac04d00060474026833914da00140cf83b3122e12445fd411d809a0ecc08e9087150e42743d387a50dda37dc0018da702da245a08ec005033e01341d98e690f4a37dc0b1818b026a067c1d98e690f4e1bb4081804d05be047400189188317067c1d98e690f4a37dc09b8005009a058c14f868d0316270c2bb848305b104d60cf83b31cd21e946fb8137000a040c026804302c60b7c4ac829f0d1a04d44e841638006408c1084137800a0ecc09b82d31b22058c0c5c1030581058e543873d145504de05c871f026e00140cf804d0766058c00182bd05622a7c5128e6909221e946fb850282c7062c0264137800a013419c81370766000c15e82b1153e289c1858ab0826f01342ec86c50206000c638901f1ce22f1c2b882c4800b01341d9898d0d8600144be908904a100164c6819f020601341d980050bfa39a43d38785026e25c42be90070a6e058c0cd82cf127226e44c0419b93fa17640c5c00300ad058e29b82b9000627f447b85bd0bb203944c28491083104de00280b9026e424c47a808d090504de002898d020602e41d98981026e15dc046833511ea14fc49c4137930226340cf83b31cd21e9c38a8103090624e47f2853f03d500164c6819f02062e7c0024103809a00741d9805d1eb6090c4c6907b000620140cf83a50d86125426e87a51bee1c8c4bf8645020625f43088ad9131d040e02e8243131a41ec00e8805009a000c1d283b311ce1b0c7ad8495033e13743d28df70e4625fc32281030aaa261c3d386ed0e7a046c4c7844121ed040e5cf82bd0c2225f2026c15b009a090c3a58c71009a27e402682430e96040c00e80b913e627d445b813709260ccc0b18caa820725d4026c01d020601a402641038206062c0ad82b718e1040e0c5810321aa00741d982b7150a256c54488d9033e0af45178bcf151215dc2be848313a5040e00e810321b60cc4540819b0aee15f424189cc8337066c00e810315021aec50983310bfa436c0ad8f6703160c342b983b31c32166c53d87cb0f861bf43da8ecf14d6077448a849f0a0507760ad84ab03be0c8412290248207066c0c5830d0ae60ecc249819f057e04dc75188891eca040c349863b0f4a1c643da908714fa290433590a7095611047bc829115562ffa0cdc18b061a15cc00e83b311a623540cd8693143d066e46984930ae643c20c5c01d130222c41df898a826f0adc02e83250622320209ac577090504b6011803282231624757410b913223f44dc890c820729b419d826a8137071c04d40d7803a0f7a05fc08d0f99007605f81b100f2066c00e844501ae02fc16c401d820602fc00e81b100f2080c085907d025a243424d811109c2247c54d84d101ce0ec2096c10b017e3a0405f801d0406040c1ee80b913aa138485883bc8217042c088c0bf1c4a035a085c01d017e080c05981a707722752081c0bf17e6035a00ec0d7017e2fcc06b801d00f2056a00ec0bf01ae1d4c05c810321a602fc00e8a4f1d02097a081c3dd017e45040ed80fd09c2323206bc0bf0172042c29b80d7025a040c0f289570b1e34746de4103825a035c085853707ba02e43fd814902060442096c0bf01ae042c29b83dd0a5e45040ed89570576163c67c40d781720f7405f80d7021614dc63486c9025a434c73385fd09c208742ae8194825b110c1a984ff09c20872085c10b01ae04b427081948217) (ReplayFast.packedGroup 6 0x1a9c34f8057006608ac0528005035e16cc156825305563f1a037c0f3019a032c0e9401d803a0a6a00fc01d180a02e401786a70d3e015c019822b014a00140d785eb00160ecc2fb85fd055607547da8f2900de2a7c198911109be1eac0398cc71bf2347414889f90caa007c4d54073805e17f4111806f805e1a7c35685fd0172015c0528005035e17dc15586a7006608ac0ea800f14363ca47da87fb0292230c4f44057805e1ab4353869f00161ebc116404d84ae31a2021c00b0dc20c8c05c87030592010c633404b86461b845e9404396c6016a017c005046a00bc021804b000a01e400586e100ea007405c8023124601343168e251f262ab4499809b166101360028079001602cc05d846f003a02e402680a91bd223bc54d828d116e0b1408a825a809731d40028079005e02cc05d846f17a6010c0259045000a01d4005801d0c5a3e4c21086cb155a1a8c03781d2809700140598079017611bc5e98043005e02e4670804b0d4637c41cb805700461ff202bd0d71b7a018c2ed81488097001403c8043003a002c4914043805e00140598079017611bc005801d0086012c02b807319c202e40488fb7011902460eb8dfb163102365e98005017602cc00588b7017a0a4411880d31a523da459882e71ece1bba039cbd3001602e41418b651902319c08a82ec80af12f46f486a28097010c00280b300f202ec237800b003a0ecc85e9111009a12f46f4804b15350136002807900161b8483582071ed1012e85e8c05097a02a46f484dd11de1e8c1c18793208a1a2c1024043800a02cc03c80bb08de01d4005801d017200cc10f8aad03a6010c370813d097a37a40ca8a9b04ae083c04c4043800a01d405c821f155a074c0598079017611bc005801d17a641140218479015210a409e872b0d45010e00280b300f202ec2378bd300ea02e410f8aad03a6048c00e8c0500160ecc1628073222213743d28df70ec61ed481a891b0ada1be41c58d2312160da434c402f89f206dc0058043154e18b4021802f01720132021c4f9005e13fc05c804b006607f42a680b9009600cc05f8042809713e40db40438a0a13e4059802f09fe00740028079017601d400580b9006633b40fe82311ede073437081550ace1a8c32584bc805f012c28284f909fe00140598079017601d4005801d017206dc0198c031fa2061401786cb02c2157427f843706aa192c178813f03a900be00280b309f214140db8c03017200cc0f880bb0f9a010c017404b8a0a13e400280bb0166002c00e8aa7036e40c4601804302c200ba021c1c7046d00be28284ff000a01e405d80b3003a3ed47b781d5039a04fc1ef8371125d002e00580430c5a010c16c82d3001600bc002804b219a4342025c04305a600742df4043800a010c02582c90156002c02b85dd036d016e4ab805b0eb9012e00585d7036e010e005801d0122176402580430891012e0468170808702e40258091008600740fe8095087a0f7c00585d90bae1b14669833d037e17e204ad141073a0d3c1a6815c8123002c0118043000a02e4005801d03fa145c227809111d645041ce834d209211442ea82310acd0246025801d043610f2025c1070009010e00e804b0536010a026c02303f9010e00580050156012c0218bc70d3e001405c86a7045616a400e8a69089e07f4303851705563ed43fd84268097186c0054043801600140558dbe8017035c025801d089e012c005800505920ae402190cd0006372c61781c9038e06bc589804d0632223433f404d9b96024c3e287f9072e425c05d80d30449012e00582b9008602fc308827b152a00148668dc1052d010e021800b00060ae4002801d01720ecc71782cb153e0cc415d837b067211040a1827b092a15943d18793017e088c1ef8acf08460cac0fe8fb51bf20edc663836905220f32021c04b0006010a025c00b000603ec15c80050632012c7178835219a01347298d610ac50136005804b000a38bc15c82c90482433441a8319000603ec00e900b0c4e0acc03680d08097012c00582b9003a02fc063404b80160ae400e84490096050c15d404b85fe30bc0a18af4801702e406b800b000603ec0268057043e1c0c2fe86c50122012c32190450d6a2a6a048c0fb0172189c0468589073a41146fc8149175d0136001800b008700743428d010b71002e00282dd081a035c0268653000a02e402183190c8a0dec34280150cfe1c0c23c84a908462f1c21382c50766007460284d9001622dc404880701aa27da005c427058a001400e844f022230141d9800b12322264085873d11e60364484400b876613643d187930f4e1d6c07288d711a214ec093860b11f2002c348845a808701341d98043012a243451a8a571856431c24a8090812b010c0268103023a025409b8d588207010c00e8c0501ae013405c83b30c1232f4381844f09be040c3d387a3178e1f6c3a182c50c2614ec149828b0c162d0c348813501ca0b844634135921624246ef8dcb0f8a244c1cb84a905ed0256021801d180a035c02680b90766047409b814d026a136416280e50f4e1e8c3ad8793012a002c67d853f006623ca0a6c01d180a235444c88c707b60c040928eb2826f007460283b3026e235c46a8899118e0ce436183db0602049446887a313b618f47424137803a30141d984d90f461d0c09a829301ca0a2c48c890b1bbe)) (q (ReplayFast.packedGroup 6 0x8d400f87b90002269200fc2350002007c3ee878d11dd007e11a801f00f606c40f78dd900020a1200fc2350002020c00082350362007c0b3805700ce065202bc235000201fa00fc25d00ba267c121909520f5000600280110012007c7898e59046a00040ad8193034e375402b81cb153d015e02b8c68803f00140088f13000239640c981a7046a056c808805b001237540dc81b104ba0bac54a84f90382071c3228207103e0064033801f127e01b4781406999f203c4634405b846a000400880051cb23b8a02bc05d1b1a2632027c04f00662492027c04d009e00cc00880050101013e027804d0a9200cc0088005030601340bf8dc10e91013e02681b30bfa0134004807500f2030c8658db50a260f2443e8011088a110c203902b14da24a45ed404d80660106008800521c500460088009006602dc0588ba3025e24845988f3918d2088c1e48a9e8077210410c813a806b2e2c56b8d4e806700cc0348009000a01d40208f2b1c9636bc7a983a9006a083433182cd0abe00ea021c92104dd00ce0218033036201340969051009a00cc741404d80860014019804d0362013c8a080931eb6452427e8fb5038e41ec02e898d172a015c5ab8a91022a20c45fa405783621ee4027c15b03f901360198005021a0072021c0110067002402080330b9e21f2019c009003a0f2401989570082024c05b8075052a013c004801d079201e40978235124208c431c8f39126e2a7c7de40418012064400e4033803a075c0288009078e0ed41e490e50b9e298a00ec01d0066052411880688077383c43e4033803a05240028cdf1c96007c4908e0e803f422c004401d8082007c511801d14b217cc52b86bf0f7621843d88fbb029223240ce80ff008627a45188a4f0066296c01d8173078a28d478f8a4c8067007c00e88c913d22cf43d8814900060134019890c8077204c408886114b605cc51a8f1f149a15ec01d843f14a1010e52a82a9216d010600e8a59003e288c3d88fbb029227a40218a5b02e60b6c51a401d9f76015c0f6805b146a007c5118861119203fc020890d13d2088c00e40418006296c0208a55088a293c00f805700b628d424c81a50d92232451189e9225e088c1a3826901d621fc65d8165178d010602d8a350006296c31d88611192067452b83d91f06010202dcfbb0292015c0e2801f0f62082402d81f30a9608a42458223084e2f1c07980cf0429016e02d81490f623c7c00f8a5704460f845ab405b9f7607b402bc7b11f76052402d82db14ae3eec00f805713d2016c0218a5b0d760ae40a48f2b149a15ec0828a23146a09a431d8f3314a21004039844507ca336466d4073803e3eec0a48f2b00b60ae451a8a5713d2010c52d86bb144629342bd863b1e6629442008269149e171c4eb8cd080b73eec3d8805713d205247958a4d020a007c51181fd035e080451a826900b60f941118c2d04ee32e202dcfbb0f62015c4f4801f144606bc0a48201146a09a43e381fd1e56293408286c90886342c1118c2d088a01143238f9f1972293c7ed813a80af05243d88fbb0a963cac00f8a2313d2015c1008a351e6a09a402d8223149a04141f08cb880b7007c511826914ae29342bd8fbb0572008c0218cd114b6171c35d863b149e3ccc2208a5080af27a40a487b11f76295c7958a4d0af6007c51180570572008c02188c914b61aec02d90c701d601bc5278a35088218ec7998a5080b7295c52d86bb13d205247958a4d020a2fa42e38a4f088229442aa844514a9015e00f80570446109c5e3405782921ec47958a57000601bc52d8a350d7618ec4f48a57149a15ec00f8a231192088c5e38f3301d629442208a4e803f1ec47dd8149003e0b3c017401f82921ec47dd81c100ae01bc51a8327003e23240018a5b14b2295c7bd8a4d0af60414409881110c227a401d8a51126210fc5278f0f01d60e7a02bc1490f623eec0e08f7b10c2243402b8a35119230ac21390d7018a04045288931132a400c0ec822f17a5015e3d8814900b63eea00fca591f7605247bd8a4d020a1ec452a89e900e6243402b8209003e3c8452d830f0572125c71b407390c229540d08fbb02923dec526810503821ec452b800314b601bc51a912f0c760102037c209042e122a02dc20905b63c8202bc90d14aa295c52c86bf10c228d46158744809b40b418c864502fa061c04c8ed320c219fa021c0030f62052416d82b9121a2324019c861146a007407f8a22803f000c3d88149003e07b4138807c803f1ec40a4801f000606bc7f38e29055e09b2017c1af0382056200fc149003e2cf45d38f20803f293c0018fe701f205e45e3401d81ca0c04062400b8c4a2f4a004c071000b00bc004861f005e002429286ad0d4e001400581af0695002e2a98009803a007c02b8009008600cc07980cb1265002602b801f003a00bc35686a70d3e002c00280b90bfa087c15d800903b6073c75783230dc22d8a004c057017200bc2fe821f003a0aec026801f0d5a002c002894100de3abc191805b001101be01785fd003e01bc00e82bb0172015c10f804d003e2f1c12b88c2809b0074740801f200600bc356869f006617f42da8a1b031e24ca019c01f003a00bc356800505b20b240218bc71d5e013200fc07900090076002807900e602e401780570066007c00e806f178e33dc0578c691f1e33e2039c0b9005e) (ReplayFast.packedGroup 6 0xc48040118006176407d85d10bae047465a811101ce00440158a0100722f7a015c079094a441c01580cd06d613845f84011832e044407385d10bae04742c38cb508f20044252813f010e051412c8125140e049c06686fb08b904962eb85d1023a32d42c3811101ce129409f81450cde19ec23c8259063e03e436e86df0e4237dc70d845d03fe048c09282f913c90516505831f142d00464fa85d70ba2047465a8111000617642c3867b1402039c23c80b3002228244d990a1028a1b7407c41458e421d9c3c587931c3641040ff833f1ed2310c1ad8a151f4209e450840118d86004209fc9b1063e26ba090c8cb009e0c7c468411991a6013c45a86c30231047633787ae822304443d785d90ba2175c65a8587016e04740408a5d119a293c0da871c823b17642e885d714da29ac3618587016e000c0409045119a05dc52741199c3a1372088c0030bb2191433880fb027d03e60cc83ba801f003c0c040c5801a0312036c06d017503de0ce8118818f103409040c385260c4a05ec80b0aa20a4c84f40a18a0a2a9c679409f9b720072026c3eb009901ce53683d7013d01960f083d7018d018e0398b5f0ffa0a0480c402d8ff60192009c605002606dc0e48cec80231fa40ba84d6801b02ec0068633036200b41188010805b007400680bf00a218b431981b1040600b400181090b8e0284663402d8406007400680bf00a218b431980fb005a255c47980ed0aa22f9c6fc811d0b1e206c686402d803a076c7ae865702a2206c05e400d9d0237ec3e681b122ae37ec0168a9502121f342fe800d0362018c05f805101860d441018f7f0022007411782d6805b37ec3e68df5049639cc01640bd80e60a2c6fc407596fe079c68a4063983a004c07b4029805218b4014805301ba01d425780a501f2020c25286c706f634048ae85b10c821384319800b80c6002c68690f318560d8c0a2406387aa0fb461588cd007e0202014c4af01ba0294014807501f2020c088837b0d8e340400a80170aae27f405e8dc1007a0c1c5bd4029888619d433780dd01620d6425784e1004600a452b801d014a03e40318be520f232220a1c0ed17a504fe822911f17a5001600280b280af016c43e807080a7015c02940e38156036419680a880a71734029813f01c6438c86983970075038e0008003192208d4369405381c6014a09fc00102ce065203dc01d1f9200ec5c140119c962b4c0084005800a01ea074c00501d104f60028340826f00141bb4135800a0f0a01ec005007902d600280b4825f001418e4049800a0122096c005063504ae00281ac823b00141134115800a1a1a088c0050b21043600281fa821700141cd4109800a2312018c0050061041e002867c820b001447f4103800a0a62079c005185903c6002912a81b3001479840d7800a223a06ac00510a1034e00282a081a3001441c40cf800a11a2066c0050e49032e0028ba6818f001441340c5800a21ba061c005100102fe002848e8177001412a40b9800a1baa05bc00515e502ce002912c816300147d740af800a2c0a055c00521bd014e00280528153001472440a5800a3f9a051c0051f0101f6002807c81070014041409f800a215204dc005109d0266002883a812b001442f4093800a2172048c00510990236002886281030014432407f800a21b203cc00510a501a6002885a80b3001441b404f800a20b2026c00510cd0106002886a807700141f04039800a0f8a019c00510e100ae0028856804f0014434401183b20a72004c005088a0f9a002c011001200140264011800a00cc0208a56800b0014008812d17e5002601380110b9e0d1400440279ffe0022002c00510fa0022002c005004e01a4004400580660044002802b0076020401c403b8056009c01981a70072004400281b30a92060a01cc005005600cc00890e28057009c86b8dd51c6a08fc11140278066069c0088005005611142218079004e396478986d521d6018c5d7402b809e38bc0198c68804f0424379402580fe00ac01c801120aa014c490803b01d231a428b8025004e13ac2228e2f02560bc480886668077004402c803900a60234616807f1de241546348921037a027c01d808f070100ee00890551242014c03f8c2d00b200e40de809f18d2011401d84431c5d01fe008807f007201640fc8c8e80ff00e4008905500b201fc04681f91eee31a46498c8d003e31d47688bdc811b3f0c015407f8072004482a8053004e00946348c930c1a27dc7e9828f175e054c63a403b802200e4074402b802201640fc8053005600a452b80391912415401d90d708c900ee008805903f2014c015802914ae00e4644905517422484061822308c900e60088053005601640fc801d005200444908f45002241540298027185a2484581912d0072000c079839b01ca2f1c47f8749225500e6008905500b244b458183b300a630b45d089211e6201fc27084eb0a1e00e447f86eb011a39242228647088600ec579408d82e60f2c1bb8131073500e6008912d160600940138039185e027c3a483ab0fe643848958e490bd61cfc08086b90b86028c620407f8022415402980271242437c888807f185e1d24227407f80222c0c01c88ff211e1baa03dc39b15e60ddc076837c80eb00447d84073999a33241b08b7480b700141f340018002179a010d0d30042438a02bc001174e))) (q (q (ReplayFast.packedGroup 6 0x93c0368e4b17860704020c1ef03e201ea002c6830bd20012016ce81002900ae8328e230dc1004600980150a2e08c411a811f0d4613840084023804603a2014ca49149602541e786bd1912135c83e8085010e092c4e04011898212e4273866f007202940589097002208642d68cb505f5008e00a8023005208d40188025149e438c86984e1022a0652013c00b0a2e009a014c029046a0054018808f0056110c893804506e60292015c015046a145c7d380031c9e1b1c46e80a50b6100a601284e1002a008c8718a5700463224648858d191d005601480e9002a05040148c91046208d40188373005631d4855837f192630d45d780c318b900ae00a800300523244536812b07a201046444015802a08d41188029005a00ac11a82310052005401684bf061231d2016c6851a0202940098d671e0e271c270847914da29ac3718080802b00a41188235006200b43428d01002a029403e80131ace010c02d8f06808742ac12f9149016900b60188029046a31d411886e118863da425f870c805308c411a8031005200b40d78049009a011c822804317a6012c007813505b63c640f88f7705f101360188235046200a40168d01001604bc124904503da07047178bc68093012400580491a0202dc1249045106a07b45e34049a08a42b45e9402d805200c40628203017e17145f480ed11e6245c13080588053000c0188029016e043406c82c7016500a6014802d0462392c7fa8070808f00b4038845100831384014403585e601bc76d81c50a1500b6016823500620104001800b006a02cc08583990151010e05980d30286042a020c02d046200c41a48e4b01b202cc1a880ae806b08c411a80031a0202946b3402d94da08c405b8e4b019d00a611a8685006200a4732802b81ea29c2014c2350d0a08c40188029003a08d4118803100ee0154015810d1c96091c01d804280571a1454d8be9062a036440e8336805310e486c40279c56179200bc2a520f6011c121401380ce01f2008c5810acd003604d89f5001a0f141c7803b00e100364fa809b07a227ac013809b13d2004445b8017088a004c01489ab0166021c221800c802727b44fc89f5002615b424c84a71aa100a64f689f913ea240482280fb093a012c78f8975064a0c442b7816a802f005c4f4402793d627d44fb89e90a76026c45b852b08aa00fc4d589d91ef602fc2a9816e802727d401389f901360f4445b80131356021c49e87cb0dca02b44f440138026032c725402793e227e424389f50ada1aec00982430166392c78f81ff13c2009c17e8d96804f27d44fc809b0166090c00980bf1e3e27840d189011c96027479581c3041627c401387931a5e1e8c81c89f3034a03040c940278166090c00980bf1e3e27844fa809b034624047258ff70b1202743898f2b0386009c4f880b30486004c05f8f1f13c2121c4fa809b034624047258ff70b1202743898f2b0386082c702847d09d6016a013c27500b5004e04d89f113ea27ac07787670f4640e44f987710dce1da43ca87631bee0dac1e8802713f2037448080830332122409380f902960f3405f80b305fa004a013c56d090e0e2a00bc0e90136005c01f88b6802f02cc4fa89f3002e03441fb802713d6016c7a9833f06ce14dc0128b94804f03444f9801707ee137c04d883f0f51005e36086bd13ee00444fc40138c8a04e2008c0030002002a006c9ef208a040407b400b802600340fa8057001a004c0088685002a23840018e711f9e190432286c515860b3c49a844309c21394562806b0015004e0068011002d0036008868500260144001844501f6110c006801109c2322401382830c663f3c87180c7149d009e02880fb01aa00f40398065168d004e00680e88023008c80880110d8a1a0c80886c50022175c2e880e10c5a009c0db81b9004a04442ec80030d5219143218029002600ac5628405088600b419882230596124401a402b8d521b14322862d0bae404400885d101c2000c2ec8111004a06dc0dc80270c8600a400985b50276088c09d86451db207f48248062805309b42048005011d009e2ec817a8023004433d85d9000603ec5e980030bb24112008c5d10bae04740088cb5094a441c0144011804e00ac0018a830022044407585d10bae04742c38cb50aee19ec23c85d90b7a0104180908b009213643d387a30dda1e3c3c287670f26046c20b83e9009a273c4df89bb138a0b948208369067e221c7d089cb04f22722026c3e909b21e8c3b380fb010e013412c80050172298c1ca8ee5067e0da47d088871ca901360438da109b101262eb85d1023a32d400885bd0006044423c85770b0e00ac013804121162a0c075867b029e02ac85089cd020e1b7436f87211bee08ec0a381ff03550106541891d122a03ac26c87a70f0a1062013c02b002217442eb811d0b0e32d42bb84790222000c2de8059150603ac020807f21160124048808d0d861364844808b0f4e1e8c03490670f0a1d9c19f841707260fa41b488871f420134013402b809e00442e885d7023a32d4088802b094a04b403c80ed024101e62e885d70b0e32d4356867b08f2000c4518895113a227c12c86ff06d6225c76f823d03fe06ec1ad8e3b030a18b415a402b8ba2175c08e858708f2000c01588a111461b8c44a402b91aa06642e885d7023a32d43b9858708f20462008c8b70022) (ReplayFast.packedGroup 5 0x2c05880a5006206dc6fd84f709f6074413e81db0022255c4788099128a35fc49d40139d021a12007c00b000e000c0028013001e12bc0ca400f846a0014003800b035e000c009807d00c2016c644908b0e2642cc65a400b800e000c1188235006202940588b27001202bc059810b026e03941be4009800e00141188d6718aa1ac2003c023001608d4018801517a6001c004800f027a3382007c3b30b9a07b40fa8d151afa2dfc84f8037183e006c053850d1ad100260038005088a21f2003c235002a008c00581d7000a08c400c800f01b2009c2e681ed1a2a00dc2b6800700123082007c0150016001411882351c96003c014801315a6047a014c005046a01dc22291351a5e00e401e83ee804f08d400a8023015e009c0828ce0804f002c11a802304623b9c05985fd00622f4c00280e5021633bc0f781f10882027a00cc0150046002c0d78005046208d40188019004e00bc05980f119c1009e5e982b903da07d41398b7f015e00dc05980e50226042c07184b1034a411c21f802880330b4c00c4007800e311200cc015046a38bc6704015804e01dc011800b000a08c411a802b002a392c0078275003234bc39c908b007200f40af8041005a0032020ca65151200cc53f836b05c900f625583fb08e100b63a08493060615b451b80931ad60b94255836b14790056059801501b100ae0138005046a00c40988057096244fa013c023046a01f43708bc501a5008e0138013032a03a42708022804f001411a8031004e03a2014c1690142361a013c4b1088a06941b981951bd210fc050402399220014118823519123c1c00980c9070a384c25884ab02ae035c0518f430ada0c0c0144015860604da005c00b01763a040028231046a00c400a8dfb017e008c2148031004a02ec725801d1fea02f2011c0db0ff2376c5e18bc516a1005600a800b1d0208d40188dfb017e33445f48389050e34a42c7895700a201d200ac00b017e002c06285c30211002e0188baf1d02324c0058e13046a08c40028015004601dc0338015004e12f42708f06804f30d4643805f1922156422984a31ed23c1c01c838f06de1d843d98dcd0ff2322a011c07d096203a200ac025002a32345b38c8f01fa076c0f4815118d1005610980e880173a0411a803100160046743828907223342005ce81046a00142068231004a00f46b64005846208d401880150046001403b8e810006419413f91390b5a002c3f980111c9601045f7401181b204dc05980b9060609a465f400ba27216b4832903117de036409b810d01660c0c5e940058046005428b8231046a00c403e80a5002200ac0058027005a17942d485ab000a)) (q (ReplayFast.packedGroup 4 0x2364001803f0065002e005802516cd002e00180d902120a940058e4b1e56004c0e18a71046609d2005c00300662a2406c8109054a29940058479094e29fc00880ef145e1da40e0879500de3b04522400b8006236406c8109054a002c34f869d0d421b24545848b148a00545388011145e07047938249049a063400685e3001e3c3c1ba4015864e1adc001803314ca2a242bd801514fe03bc31e876d012e17c421f8a78802b17a43508133007a09b2009c00311b200cc0ce8a8901b2042415281a502823dec04e8f2b0b1228bc0dd81c301fe00540098133002e2a2c35f85f3054628c406f8bab02d1005e0d28193081a1b2417a8443003a1694087803f01e6045a009c0d90212004c15240158006036408482a51ef628bc01988d91512129c009c01d0f4211542218a8a8023000c46c80ff06522a2401983d1033a036408482a514ca15ec0448011094e29fc1b58457024604a45228317041206bc01a401180062a2446c803300161b2454584550039003e006800301b204241528a8b05a617147bd8a71001e1a8416a805304e9003e258800b834a00ec2764009802e0072003c0030105000600085cd003e0a0a000cc93175e0a4c63a8025000238a427b8020800b08d40028007001e004c2578007046a003c7408231000602c459380a50012) (ReplayFast.packedGroup 2 0x28001000e0022000c0050062004415c8003001a004c007800b1c6a00140018c9300021a3a009c00500620044001800d0c5a00044c04011806200340028003130200448088000802331d45d7828d18d1003e08183ad1319002e06e80050105000e110808300ba32442b9805d01d2000c52d800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27170 : (runProg 6 (evenMask 217) (s27170,get4 s27170 0) p27170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h34 h38 h70 h76 h82 h88 h90 h96 h98 h100 h102 h108 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4212 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,(R (R Z5547 u90 90) u100 100),Z1025,Z1025⟩,⟨Z2125,Z7169,Z2125,Z2125⟩,(R u127 Z3057 127)⟩,⟨⟨(R (R u70 (R Z298 u66 66) 70) u102 102),(R Z4886 u120 120),(R (R u70 (R Z298 u66 66) 70) u102 102),(R (R u70 (R Z298 u66 66) 70) u102 102)⟩,⟨Z1289,(R (R (R Z5747 u32 32) u96 96) u120 120),Z1289,Z1289⟩,⟨(R u38 Z2353 38),(R (R Z7520 u88 88) u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3226⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1506,Z6251,Z1506,Z1506⟩,⟨(R u113 Z2531 113),Z7672,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3460⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5363 u32 32) u96 96) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1927 38),Z6836,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u127 Z2846 127),Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1076,(R (R Z5587 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u108 Z2174 108),Z7346,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u108 Z3107 108)⟩,⟨⟨Z353,(R Z4917 u76 76),Z353,Z353⟩,⟨Z1364,(R Z5775 u100 100),Z1364,Z1364⟩,⟨Z2371,(R Z7549 u88 88),Z2371,Z2371⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z591 u44 44),(R Z5152 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z6534 u34 34) u98 98),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),Z7717,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩,⟨⟨(R u15 Z767 15),Z5404,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2013,(R Z6883 u118 118),Z2013,Z2013⟩,Z2912,Z3756⟩⟩,⟨⟨⟨Z160,Z4786,Z160,Z160⟩,⟨Z1168,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1168,Z1168⟩,⟨(R u108 Z2271 108),(R (R Z7424 u34 34) u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z406,(R (R Z4978 u76 76) u90 90),Z406,Z406⟩,⟨Z1402,(R Z5840 u120 120),Z1402,Z1402⟩,⟨(R Z2400 u102 102),Z7581,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3270 63)⟩,⟨⟨Z671,(R (R (R Z5224 u32 32) u90 90) u96 96),Z671,Z671⟩,⟨Z1770,(R Z6695 u118 118),Z1770,Z1770⟩,⟨Z2667,(R (R Z7750 u34 34) u98 98),Z2667,Z2667⟩,Z3579⟩,⟨⟨Z948,(R Z5451 u120 120),Z948,Z948⟩,⟨Z2037,Z7096,Z2037,Z2037⟩,Z2977,Z3826⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1201,(R (R Z5728 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2328,(R Z7494 u88 88),Z2328,Z2328⟩,Z3197⟩,⟨⟨Z460,(R Z5032 u76 76),Z460,Z460⟩,⟨Z1470,Z5967,Z1470,Z1470⟩,⟨(R u108 Z2491 108),(R (R Z7633 u34 34) u98 98),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3394⟩,⟨⟨(R u70 Z714 70),Z5285,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1828,(R Z6793 u88 88),Z1828,Z1828⟩,⟨(R u113 Z2743 113),(R Z7801 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3666⟩,⟨⟨Z980,(R (R (R Z5521 u32 32) u90 90) u96 96),Z980,Z980⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z7131 u34 34) u98 98),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R Z3013 u90 90),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4379 u32 32) u90 90) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1051,(R Z5562 u90 90),Z1051,Z1051⟩,⟨Z2134,(R Z7293 u88 88),Z2134,Z2134⟩,Z3071⟩,⟨⟨(R u15 Z309 15),Z4894,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1295,(R (R (R Z5751 u32 32) u96 96) u120 120),Z1295,Z1295⟩,⟨(R u38 Z2357 38),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5116 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R (R Z6310 u34 34) u98 98),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z7687 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3467⟩,⟨⟨(R u79 Z749 79),(R (R Z5368 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 (R (R Z1947 u6 6) u34 34) 38),(R (R Z6842 u34 34) u98 98),(R u38 (R (R Z1947 u6 6) u34 34) 38),(R u38 (R (R Z1947 u6 6) u34 34) 38)⟩,(R u127 Z2852 127),Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4735 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,(R (R Z5604 u32 32) u96 96),Z1091,Z1091⟩,⟨(R Z2187 u98 98),(R (R (R Z7360 u34 34) u98 98) u118 118),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u108 Z3111 108)⟩,⟨⟨(R Z375 u6 6),(R Z4930 u76 76),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1371,(R Z5779 u100 100),Z1371,Z1371⟩,⟨Z2380,(R Z7556 u88 88),Z2380,Z2380⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z634 15),(R Z5169 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6543 u34 34) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R Z7732 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5415 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2024,(R Z7082 u88 88),Z2024,Z2024⟩,(R u113 Z2940 113),Z3761⟩⟩,⟨⟨⟨Z165,(R Z4796 u120 120),Z165,Z165⟩,⟨(R Z1177 u88 88),(R Z5702 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z7446 u34 34) u98 98),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1409,(R Z5850 u120 120),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7588 u34 34) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨Z694,(R (R Z5247 u32 32) u96 96),Z694,Z694⟩,⟨Z1789,Z6736,Z1789,Z1789⟩,⟨Z2682,(R (R Z7755 u34 34) u98 98),Z2682,Z2682⟩,Z3613⟩,⟨⟨Z952,(R (R Z5458 u32 32) u96 96),Z952,Z952⟩,⟨(R u38 Z2042 38),Z7111,(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z2986,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4854 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R (R Z5733 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2339,(R (R (R Z7502 u34 34) u88 88) u98 98),Z2339,Z2339⟩,Z3201⟩,⟨⟨Z473,(R (R Z5048 u76 76) u120 120),Z473,Z473⟩,⟨Z1480,(R (R Z5991 u34 34) u98 98),Z1480,Z1480⟩,⟨(R u108 Z2497 108),(R Z7641 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3418⟩,⟨⟨Z720,(R Z5300 u120 120),Z720,Z720⟩,⟨Z1871,(R Z6797 u88 88),Z1871,Z1871⟩,⟨(R u38 Z2756 38),Z7827,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3682⟩,⟨⟨Z990,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z990,Z990⟩,⟨Z2083,(R (R Z7136 u34 34) u98 98),Z2083,Z2083⟩,(R Z3017 u90 90),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1058,(R Z5573 u90 90),Z1058,Z1058⟩,⟨Z2143,(R (R (R Z7310 u34 34) u88 88) u98 98),Z2143,Z2143⟩,(R Z3094 u44 44)⟩,⟨⟨(R u79 Z334 79),(R Z4902 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1304,(R (R Z5765 u100 100) u120 120),Z1304,Z1304⟩,⟨Z2361,(R (R (R (R Z7529 u34 34) u88 88) u98 98) u118 118),Z2361,Z2361⟩,(R u63 Z3237 63)⟩,⟨⟨Z567,(R (R Z5142 u32 32) u96 96),Z567,Z567⟩,⟨Z1520,(R (R (R Z6363 u34 34) u88 88) u98 98),Z1520,Z1520⟩,⟨(R u49 Z2546 49),(R (R Z7691 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3505⟩,⟨⟨(R u79 Z754 79),(R (R Z5372 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1998,(R (R Z6847 u34 34) u98 98),Z1998,Z1998⟩,Z2874,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4744 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 (R u70 Z1108 70) 82),(R (R Z5614 u100 100) u120 120),(R u82 (R u70 Z1108 70) 82),(R u82 (R u70 Z1108 70) 82)⟩,⟨(R u108 Z2218 108),(R Z7399 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u70 Z380 70),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1389,(R (R Z5783 u100 100) u120 120),Z1389,Z1389⟩,⟨Z2387,(R Z7565 u88 88),Z2387,Z2387⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z647 79),(R Z5184 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6558 u34 34) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z7738 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3560⟩,⟨⟨(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R Z5426 u90 90),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z911 u66 66) u81 81) 82) u90 90)⟩,⟨Z2029,(R Z7086 u88 88),Z2029,Z2029⟩,(R u113 Z2952 113),Z3767⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z4816 u90 90) u100 100),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,⟨Z1185,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1185,Z1185⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7464,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3175⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5859,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7596 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3320⟩,⟨⟨(R u70 Z702 70),(R (R Z5262 u32 32) u96 96),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1810,Z6744,Z1810,Z1810⟩,⟨(R Z2697 u100 100),(R (R (R Z7764 u34 34) u98 98) u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3645⟩,⟨⟨(R Z966 u81 81),(R (R Z5462 u32 32) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z2046 38),Z7117,(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2992,Z3847⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4858 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,(R (R Z5737 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2343,(R (R Z7510 u88 88) u118 118),Z2343,Z2343⟩,Z3210⟩,⟨⟨Z492,(R Z5059 u90 90),Z492,Z492⟩,⟨Z1492,(R Z6114 u88 88),Z1492,Z1492⟩,⟨(R u49 Z2513 49),(R (R Z7645 u34 34) u98 98),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3437⟩,⟨⟨(R u15 Z730 15),(R (R Z5316 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1911,(R (R Z6804 u88 88) u118 118),Z1911,Z1911⟩,⟨(R u38 Z2769 38),(R Z7832 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3688⟩,⟨⟨(R u82 Z1000 82),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2108,Z7145,Z2108,Z2108⟩,(R u63 Z3024 63),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z4528 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1071 u81 81),(R Z5580 u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z7319 u88 88),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,Z3099⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1314 u18 18),(R (R Z5771 u100 100) u120 120),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u38 Z2365 38),(R Z7536 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z587 u44 44),(R (R Z5146 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1535,(R (R Z6454 u34 34) u98 98),Z1535,Z1535⟩,⟨Z2594,(R (R Z7696 u34 34) u98 98),Z2594,Z2594⟩,Z3519⟩,⟨⟨(R u15 Z760 15),Z5390,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2006,Z6878,Z2006,Z2006⟩,Z2882,Z3739⟩⟩,⟨⟨⟨Z141,Z4761,Z141,Z141⟩,⟨Z1130,(R (R Z5656 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u108 Z2225 108),(R Z7404 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u70 Z392 70),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1394,(R Z5820 u120 120),Z1394,Z1394⟩,⟨(R Z2396 u102 102),Z7571,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z5197 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6563 u34 34) u98 98) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2653,(R (R Z7744 u34 34) u98 98),Z2653,Z2653⟩,Z3570⟩,⟨⟨(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),Z5431,(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u90 90)⟩,⟨(R u38 Z2033 38),(R Z7092 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u113 Z2958 113),Z3794⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),(R (R Z4823 u90 90) u120 120),(R (R (R Z193 u66 66) u76 76) u100 100),(R (R (R Z193 u66 66) u76 76) u100 100)⟩,⟨Z1192,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1192,Z1192⟩,⟨Z2318,(R Z7489 u88 88),Z2318,Z2318⟩,Z3190⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5867 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2476 u44 44),Z7615,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3351⟩,⟨⟨(R u70 Z708 70),(R (R Z5266 u32 32) u96 96),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1815 u100 100),(R (R Z6769 u34 34) u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),(R (R (R Z7768 u34 34) u98 98) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3652⟩,⟨⟨Z975,(R (R (R Z5510 u32 32) u90 90) u96 96),Z975,Z975⟩,⟨Z2050,Z7127,Z2050,Z2050⟩,Z3003,Z3859⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4876,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5742 u32 32) u96 96),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2348,(R Z7514 u88 88),Z2348,Z2348⟩,Z3219⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z5081,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z1497,Z6143,Z1497,Z1497⟩,⟨(R u113 Z2526 113),(R (R (R Z7650 u34 34) u98 98) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3454⟩,⟨⟨(R u15 Z737 15),(R (R Z5337 u90 90) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1920 u102 102),Z6818,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u63 Z2811 63),Z3699⟩,⟨⟨(R u82 Z1012 82),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2115,Z7157,Z2115,Z2115⟩,(R u127 Z3049 127),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4272 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R (R (R Z5548 u90 90) u100 100) u120 120),Z1044,Z1044⟩,⟨Z2128,(R Z7170 u118 118),Z2128,Z2128⟩,(R u127 Z3061 127)⟩,⟨⟨(R (R u70 (R Z299 u66 66) 70) u102 102),Z4888,(R (R u70 (R Z299 u66 66) 70) u102 102),(R (R u70 (R Z299 u66 66) 70) u102 102)⟩,⟨Z1291,(R (R Z5748 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2354,(R Z7521 u88 88),Z2354,Z2354⟩,(R Z3227 u118 118)⟩,⟨⟨(R u15 Z531 15),(R (R Z5105 u90 90) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,(R (R Z6254 u34 34) u98 98),Z1507,Z1507⟩,⟨(R u113 Z2532 113),(R Z7683 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3463⟩,⟨⟨(R u79 Z745 79),(R (R Z5365 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1932 38),(R (R Z6839 u34 34) u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u127 Z2847 127),Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4548 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1078,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1078,Z1078⟩,⟨(R u108 Z2175 108),(R Z7351 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3108⟩,⟨⟨Z359,(R (R Z4918 u76 76) u120 120),Z359,Z359⟩,⟨Z1366,(R (R Z5776 u100 100) u120 120),Z1366,Z1366⟩,⟨Z2375,(R (R Z7550 u88 88) u118 118),Z2375,Z2375⟩,(R u127 Z3251 127)⟩,⟨⟨Z618,(R Z5153 u100 100),Z618,Z618⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6535 u34 34) u98 98),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2621 113),(R Z7728 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3538⟩,⟨⟨(R u79 Z786 79),Z5408,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,(R (R Z7058 u34 34) u98 98),Z2015,Z2015⟩,(R u49 Z2920 49),Z3758⟩⟩,⟨⟨⟨Z161,(R (R Z4788 u32 32) u96 96),Z161,Z161⟩,⟨Z1171,(R (R Z5661 u32 32) u96 96),Z1171,Z1171⟩,⟨(R u108 Z2274 108),Z7427,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1403,(R Z5844 u120 120),Z1403,Z1403⟩,⟨Z2401,Z7585,Z2401,Z2401⟩,(R u63 Z3272 63)⟩,⟨⟨Z690,(R (R Z5225 u90 90) u100 100),Z690,Z690⟩,⟨Z1786,(R Z6701 u118 118),Z1786,Z1786⟩,⟨Z2668,(R (R Z7751 u34 34) u98 98),Z2668,Z2668⟩,Z3589⟩,⟨⟨Z949,(R (R (R Z5454 u32 32) u96 96) u100 100),Z949,Z949⟩,⟨Z2038,Z7100,Z2038,Z2038⟩,Z2978,Z3827⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4851 u32 32) u96 96),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1204 u32 32),(R (R (R Z5729 u32 32) u96 96) u120 120),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2329,(R Z7497 u88 88),Z2329,Z2329⟩,Z3198⟩,⟨⟨Z462,(R (R Z5033 u76 76) u120 120),Z462,Z462⟩,⟨Z1471,Z5971,Z1471,Z1471⟩,⟨(R u108 Z2492 108),Z7636,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3395⟩,⟨⟨(R u70 Z715 70),Z5292,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1837,(R Z6794 u88 88),Z1837,Z1837⟩,⟨(R u113 Z2744 113),(R Z7813 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3672⟩,⟨⟨Z987,(R (R Z5522 u90 90) u100 100),Z987,Z987⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z7133 u34 34) u98 98),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R Z3014 u90 90),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1052,(R (R Z5563 u90 90) u120 120),Z1052,Z1052⟩,⟨Z2135,(R Z7307 u88 88),Z2135,Z2135⟩,Z3075⟩,⟨⟨(R u15 Z320 15),(R Z4895 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1298,(R (R Z5752 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2358,(R (R (R Z7525 u34 34) u88 88) u98 98),Z2358,Z2358⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z5127 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1517,(R (R Z6311 u34 34) u98 98),Z1517,Z1517⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7688 u34 34) u98 98),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3498⟩,⟨⟨(R u79 Z750 79),(R (R Z5369 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 (R Z1948 u6 6) 38),(R (R Z6844 u34 34) u98 98),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,(R Z2855 u120 120),Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4737 u76 76) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1097 u6 6) u18 18),(R (R (R Z5605 u32 32) u96 96) u120 120),(R (R Z1097 u6 6) u18 18),(R (R Z1097 u6 6) u18 18)⟩,⟨(R Z2212 u44 44),(R (R Z7361 u34 34) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3112⟩,⟨⟨(R Z377 u6 6),(R (R Z4934 u76 76) u120 120),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1381,(R (R Z5780 u100 100) u120 120),Z1381,Z1381⟩,⟨Z2381,(R (R Z7562 u88 88) u118 118),Z2381,Z2381⟩,(R u127 Z3256 127)⟩,⟨⟨Z643,Z5174,Z643,Z643⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6544 u34 34) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z7734 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3551⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2025,(R Z7083 u88 88),Z2025,Z2025⟩,(R u113 Z2943 113),Z3762⟩⟩,⟨⟨⟨Z166,Z4797,Z166,Z166⟩,⟨(R Z1179 u88 88),(R Z5706 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z7450 u34 34) u98 98),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,(R Z5851 u120 120),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7590 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R Z695 u6 6),(R (R (R Z5258 u32 32) u96 96) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1791,Z6737,Z1791,Z1791⟩,⟨Z2688,(R (R Z7756 u34 34) u98 98),Z2688,Z2688⟩,Z3620⟩,⟨⟨Z960,(R (R Z5459 u32 32) u96 96),Z960,Z960⟩,⟨(R u38 Z2043 38),Z7114,(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z2988,Z3831⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4855 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1259,(R (R Z5734 u32 32) u96 96),Z1259,Z1259⟩,⟨Z2340,(R Z7503 u88 88),Z2340,Z2340⟩,Z3202⟩,⟨⟨Z475,(R (R Z5051 u76 76) u120 120),Z475,Z475⟩,⟨Z1481,Z6019,Z1481,Z1481⟩,⟨(R u108 Z2498 108),Z7642,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3433⟩,⟨⟨(R u15 Z726 15),(R Z5307 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1873 38),(R Z6799 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2765 38),(R Z7828 u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3683⟩,⟨⟨(R Z996 u18 18),(R (R (R Z5534 u32 32) u90 90) u96 96),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2084,Z7141,Z2084,Z2084⟩,Z3018,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4515 u32 32) u96 96) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,(R (R Z5574 u90 90) u120 120),Z1063,Z1063⟩,⟨Z2146,(R Z7312 u88 88),Z2146,Z2146⟩,(R Z3095 u44 44)⟩,⟨⟨(R u79 Z335 79),(R Z4905 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1307,(R Z5768 u100 100),Z1307,Z1307⟩,⟨(R u38 Z2362 38),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3238 63)⟩,⟨⟨Z576,(R (R Z5143 u32 32) u96 96),Z576,Z576⟩,⟨Z1525,(R (R Z6410 u34 34) u98 98),Z1525,Z1525⟩,⟨(R u113 Z2569 113),(R (R Z7693 u34 34) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3506⟩,⟨⟨(R u79 Z757 79),(R (R Z5379 u100 100) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,Z6860,Z2001,Z2001⟩,Z2875,Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4748 u76 76) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u70 Z1110 70),(R Z5644 u120 120),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u108 Z2219 108),(R Z7400 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u70 Z383 70),(R Z4945 u76 76),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1390,(R Z5785 u100 100),Z1390,Z1390⟩,⟨Z2390,(R (R Z7566 u88 88) u118 118),Z2390,Z2390⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z648 79),Z5186,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6559 u34 34) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R (R (R Z7739 u34 34) u98 98) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3561⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z5427 u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z2030,(R Z7088 u88 88),Z2030,Z2030⟩,(R u113 Z2953 113),Z3771⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),(R Z4818 u90 90),(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨Z1186,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1186,Z1186⟩,⟨Z2295,Z7470,Z2295,Z2295⟩,Z3177⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5863 u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7608,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3321⟩,⟨⟨Z703,(R (R Z5263 u32 32) u96 96),Z703,Z703⟩,⟨(R Z1812 u100 100),(R Z6746 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z7765 u34 34) u98 98),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3647⟩,⟨⟨(R Z967 u81 81),(R (R Z5463 u32 32) u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2047,(R (R Z7118 u34 34) u98 98),Z2047,Z2047⟩,Z2994,Z3848⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4863 u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1277,(R (R Z5739 u32 32) u96 96),Z1277,Z1277⟩,⟨Z2344,(R Z7511 u88 88),Z2344,Z2344⟩,Z3213⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R (R Z5062 u32 32) u96 96),(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨Z1494,Z6122,Z1494,Z1494⟩,⟨(R u49 Z2515 49),(R (R Z7646 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3445⟩,⟨⟨(R u15 Z731 15),(R Z5328 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,(R Z6805 u88 88),Z1912,Z1912⟩,⟨(R u38 Z2773 38),(R Z7849 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3690⟩,⟨⟨Z1005,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1005,Z1005⟩,⟨Z2109,(R Z7150 u118 118),Z2109,Z2109⟩,(R u63 Z3025 63),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4532 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u81 81),(R (R Z5581 u90 90) u120 120),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2163 108),Z7332,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u79 Z344 79),(R (R Z4911 u76 76) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R Z5772 u100 100),Z1341,Z1341⟩,⟨(R u38 Z2366 38),(R (R Z7537 u88 88) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z588 u44 44),(R (R Z5147 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1536,(R (R Z6455 u34 34) u98 98),Z1536,Z1536⟩,⟨(R u49 Z2597 49),Z7714,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3521⟩,⟨⟨(R u15 Z762 15),Z5393,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2007,(R Z6879 u118 118),Z2007,Z2007⟩,Z2883,Z3742⟩⟩,⟨⟨⟨Z146,(R Z4770 u90 90),Z146,Z146⟩,⟨Z1153,(R (R Z5657 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2229,(R Z7407 u88 88),Z2229,Z2229⟩,(R u63 Z3128 63)⟩,⟨⟨(R u70 Z394 70),(R (R Z4974 u76 76) u90 90),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1396,Z5824,Z1396,Z1396⟩,⟨Z2397,Z7574,Z2397,Z2397⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z659 79),(R Z5208 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6564 u34 34) u98 98) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,(R (R Z7745 u34 34) u98 98),Z2664,Z2664⟩,Z3572⟩,⟨⟨Z917,(R (R Z5432 u32 32) u96 96),Z917,Z917⟩,⟨(R u38 Z2034 38),(R (R Z7093 u88 88) u118 118),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z2961,Z3799⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4827 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1194,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1194,Z1194⟩,⟨Z2319,(R Z7490 u88 88),Z2319,Z2319⟩,Z3194⟩,⟨⟨(R u65 Z452 65),(R (R Z5014 u76 76) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R Z5870 u120 120),Z1447,Z1447⟩,⟨(R Z2477 u44 44),(R Z7616 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3357⟩,⟨⟨Z709,(R (R Z5267 u32 32) u96 96),Z709,Z709⟩,⟨Z1817,Z6778,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z7774 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3654⟩,⟨⟨Z976,(R Z5514 u90 90),Z976,Z976⟩,⟨Z2055,(R (R Z7128 u34 34) u98 98),Z2055,Z2055⟩,Z3005,Z3860⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4879,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5743 u32 32) u96 96),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u38 Z2350 38),(R Z7515 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3222⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u90 90),(R Z5088 u90 90),(R (R (R Z511 u66 66) u76 76) u90 90),(R (R (R Z511 u66 66) u76 76) u90 90)⟩,⟨Z1499,Z6158,Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R (R Z7651 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3455⟩,⟨⟨(R u15 Z741 15),(R Z5339 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1922 u102 102),(R (R Z6819 u34 34) u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z2814 63),Z3701⟩,⟨⟨Z1016,(R (R Z5543 u90 90) u100 100),Z1016,Z1016⟩,⟨Z2116,(R Z7161 u118 118),Z2116,Z2116⟩,(R u127 Z3050 127),(R (R Z4008 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4328 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,(R (R Z5550 u90 90) u100 100),Z1046,Z1046⟩,⟨Z2130,Z7171,Z2130,Z2130⟩,(R u127 Z3062 127)⟩,⟨⟨Z300,Z4892,Z300,Z300⟩,⟨Z1292,(R (R Z5749 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2355,(R (R (R Z7522 u34 34) u88 88) u98 98),Z2355,Z2355⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z550 79),(R Z5111 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1508,(R (R Z6255 u34 34) u98 98),Z1508,Z1508⟩,⟨(R u113 Z2534 113),Z7684,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3464⟩,⟨⟨(R u79 Z747 79),(R (R Z5366 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1938 38),(R (R Z6840 u34 34) u98 98),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u127 Z2849 127),Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4552 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1080,(R (R Z5601 u32 32) u96 96),Z1080,Z1080⟩,⟨(R u108 Z2178 108),(R (R Z7355 u34 34) u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u108 Z3109 108)⟩,⟨⟨Z370,(R (R Z4923 u76 76) u90 90),Z370,Z370⟩,⟨Z1369,(R Z5777 u100 100),Z1369,Z1369⟩,⟨Z2377,(R Z7551 u88 88),Z2377,Z2377⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5154 u100 100) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z6539 u34 34) u98 98),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2622 113),(R Z7730 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3542⟩,⟨⟨(R u79 Z788 79),(R Z5412 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2016,(R (R Z7072 u34 34) u98 98),Z2016,Z2016⟩,(R u49 Z2921 49),Z3759⟩⟩,⟨⟨⟨Z162,(R Z4789 u100 100),Z162,Z162⟩,⟨Z1174,(R (R Z5662 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u108 Z2280 108),(R (R Z7434 u34 34) u98 98),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u1 Z414 1),(R Z4986 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z5847 u120 120),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7586 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z692 u6 6),(R Z5231 u90 90),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1787,(R Z6703 u118 118),Z1787,Z1787⟩,⟨Z2670,(R (R (R Z7752 u34 34) u98 98) u118 118),Z2670,Z2670⟩,Z3598⟩,⟨⟨Z950,(R (R Z5456 u32 32) u96 96),Z950,Z950⟩,⟨Z2040,Z7107,Z2040,Z2040⟩,Z2981,Z3828⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4852 u32 32) u96 96),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1205,(R (R Z5731 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2330,(R Z7498 u88 88),Z2330,Z2330⟩,Z3199⟩,⟨⟨Z471,(R Z5038 u76 76),Z471,Z471⟩,⟨Z1478,(R Z5975 u88 88),Z1478,Z1478⟩,⟨(R u108 Z2493 108),Z7639,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3397⟩,⟨⟨Z716,(R Z5295 u120 120),Z716,Z716⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z6795 u88 88),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u113 Z2745 113),(R Z7817 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3675⟩,⟨⟨Z988,(R Z5527 u90 90),Z988,Z988⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z7134 u34 34) u98 98),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R Z3015 u90 90),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4428 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1053,(R Z5568 u90 90),Z1053,Z1053⟩,⟨Z2136,(R Z7308 u88 88),Z2136,Z2136⟩,Z3086⟩,⟨⟨(R u79 Z328 79),(R Z4898 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1300,(R Z5762 u100 100),Z1300,Z1300⟩,⟨(R u38 Z2359 38),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1518,(R Z6358 u88 88),Z1518,Z1518⟩,⟨(R u49 Z2542 49),(R (R Z7689 u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3500⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5370 u32 32) u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 (R (R Z1950 u6 6) u34 34) 38),(R (R Z6845 u34 34) u98 98),(R u38 (R (R Z1950 u6 6) u34 34) 38),(R u38 (R (R Z1950 u6 6) u34 34) 38)⟩,Z2871,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1101 u6 6) u18 18),(R (R Z5606 u32 32) u96 96),(R (R Z1101 u6 6) u18 18),(R (R Z1101 u6 6) u18 18)⟩,⟨(R Z2214 u44 44),(R Z7395 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u108 Z3113 108)⟩,⟨⟨Z378,(R Z4936 u76 76),Z378,Z378⟩,⟨Z1382,(R Z5781 u100 100),Z1382,Z1382⟩,⟨Z2384,(R Z7563 u88 88),Z2384,Z2384⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z645 79),(R Z5175 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6547 u34 34) u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z7735 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5421 u90 90) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2027,(R Z7084 u88 88),Z2027,Z2027⟩,(R u113 Z2946 113),Z3763⟩⟩,⟨⟨⟨Z167,(R (R Z4802 u32 32) u96 96),Z167,Z167⟩,⟨(R Z1180 u88 88),(R (R (R Z5709 u32 32) u96 96) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R (R Z7451 u34 34) u98 98) u118 118),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,(R Z5854 u120 120),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7594 u34 34) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3317⟩,⟨⟨(R Z696 u6 6),(R (R Z5260 u32 32) u96 96),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1808,(R (R Z6738 u34 34) u98 98),Z1808,Z1808⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z7758 u34 34) u98 98),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3642⟩,⟨⟨(R Z964 u81 81),(R (R Z5460 u32 32) u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z2044 38),Z7115,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2990,Z3832⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z4856 u32 32) u96 96) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1260,(R (R (R Z5735 u32 32) u96 96) u120 120),Z1260,Z1260⟩,⟨Z2341,(R Z7505 u88 88),Z2341,Z2341⟩,Z3203⟩,⟨⟨Z478,(R (R Z5054 u76 76) u120 120),Z478,Z478⟩,⟨Z1482,(R Z6023 u118 118),Z1482,Z1482⟩,⟨Z2504,(R (R Z7643 u34 34) u98 98),Z2504,Z2504⟩,Z3434⟩,⟨⟨(R u15 Z727 15),(R Z5311 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1879 38),(R Z6802 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2767 38),Z7829,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3684⟩,⟨⟨(R u82 Z998 82),(R (R (R Z5535 u32 32) u90 90) u96 96),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2104,(R Z7143 u118 118),Z2104,Z2104⟩,(R u63 Z3019 63),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1064,(R Z5577 u90 90),Z1064,Z1064⟩,⟨Z2155,(R Z7316 u88 88),Z2155,Z2155⟩,(R Z3096 u44 44)⟩,⟨⟨(R u79 Z340 79),(R Z4906 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1309 u18 18),(R Z5769 u100 100),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u38 Z2363 38),(R Z7532 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3239 63)⟩,⟨⟨Z579,(R (R Z5144 u32 32) u96 96),Z579,Z579⟩,⟨(R Z1526 u32 32),(R (R Z6411 u34 34) u98 98),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7694 u34 34) u98 98),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3510⟩,⟨⟨Z758,(R Z5380 u100 100),Z758,Z758⟩,⟨Z2002,Z6866,Z2002,Z2002⟩,Z2878,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4754 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 (R u70 Z1119 70) 82),(R (R (R Z5653 u32 32) u96 96) u100 100),(R u82 (R u70 Z1119 70) 82),(R u82 (R u70 Z1119 70) 82)⟩,⟨(R u108 Z2223 108),(R (R (R Z7401 u34 34) u88 88) u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3119⟩,⟨⟨Z386,(R (R (R Z4955 u32 32) u76 76) u96 96),Z386,Z386⟩,⟨Z1392,(R (R Z5787 u100 100) u120 120),Z1392,Z1392⟩,⟨Z2393,Z7567,Z2393,Z2393⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z656 79),(R Z5187 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6561 u34 34) u98 98) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R (R Z7740 u34 34) u98 98),Z2645,Z2645⟩,Z3564⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R (R Z5428 u90 90) u120 120),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨(R u38 Z2031 38),(R Z7089 u88 88),(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u113 Z2955 113),Z3774⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4819 u90 90),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1188,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1188,Z1188⟩,⟨Z2303,(R Z7486 u118 118),Z2303,Z2303⟩,Z3182⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5865,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2454,(R Z7610 u118 118),Z2454,Z2454⟩,Z3325⟩,⟨⟨(R u70 Z705 70),(R (R Z5264 u32 32) u96 96),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1813 u100 100),Z6747,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R (R Z7766 u34 34) u98 98) u118 118),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3649⟩,⟨⟨(R Z969 u81 81),Z5484,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2048,Z7121,Z2048,Z2048⟩,Z2997,Z3854⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4864 u100 100),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1280,(R (R (R Z5740 u32 32) u96 96) u120 120),Z1280,Z1280⟩,⟨Z2345,(R (R (R Z7512 u34 34) u88 88) u98 98),Z2345,Z2345⟩,Z3215⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z5074 u90 90),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨Z1495,Z6126,Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R (R Z7648 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5329 u32 32) u90 90) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),(R (R Z6808 u34 34) u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2775,(R Z7851 u118 118),Z2775,Z2775⟩,Z3691⟩,⟨⟨(R u82 Z1010 82),(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2112,Z7155,Z2112,Z2112⟩,(R u63 Z3037 63),Z3884⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4536 u32 32) u96 96),Z88,Z88⟩,⟨(R Z1074 u81 81),(R Z5583 u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 Z2165 108),Z7340,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3101⟩,⟨⟨(R u79 Z346 79),(R Z4913 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,(R Z5773 u100 100),Z1343,Z1343⟩,⟨Z2367,(R Z7538 u88 88),Z2367,Z2367⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z589 u44 44),(R Z5149 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1546,(R (R Z6494 u34 34) u98 98),Z1546,Z1546⟩,⟨(R u49 Z2598 49),Z7715,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3524⟩,⟨⟨(R u15 Z763 15),(R Z5394 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2009,(R Z6881 u118 118),Z2009,Z2009⟩,Z2884,Z3745⟩⟩,⟨⟨⟨Z158,(R (R Z4773 u32 32) u96 96),Z158,Z158⟩,⟨Z1154,(R (R Z5658 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2241,(R Z7421 u118 118),Z2241,Z2241⟩,(R u63 Z3140 63)⟩,⟨⟨Z397,(R (R Z4975 u76 76) u90 90),Z397,Z397⟩,⟨Z1397,(R Z5825 u120 120),Z1397,Z1397⟩,⟨(R Z2398 u102 102),Z7577,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z660 79),Z5210,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6566 u34 34) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,(R (R (R Z7746 u34 34) u98 98) u118 118),Z2665,Z2665⟩,Z3575⟩,⟨⟨Z940,(R Z5440 u120 120),Z940,Z940⟩,⟨Z2035,(R Z7094 u88 88),Z2035,Z2035⟩,Z2965,Z3817⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4838 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1195,(R (R Z5725 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2326,(R (R (R Z7491 u34 34) u88 88) u98 98),Z2326,Z2326⟩,Z3195⟩,⟨⟨Z455,(R (R Z5016 u76 76) u100 100),Z455,Z455⟩,⟨Z1452,(R (R Z5915 u34 34) u98 98),Z1452,Z1452⟩,⟨Z2478,Z7617,Z2478,Z2478⟩,Z3392⟩,⟨⟨(R u70 Z711 70),(R Z5270 u100 100),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1824,(R Z6779 u88 88),Z1824,Z1824⟩,⟨(R u113 Z2738 113),(R Z7785 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3656⟩,⟨⟨Z977,(R Z5516 u90 90),Z977,Z977⟩,⟨Z2065,(R (R Z7129 u34 34) u98 98),Z2065,Z2065⟩,Z3008,Z3861⟩⟩,⟨⟨⟨(R (R u70 (R Z295 u66 66) 70) u102 102),(R Z4880 u120 120),(R (R u70 (R Z295 u66 66) 70) u102 102),(R (R u70 (R Z295 u66 66) 70) u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5744 u32 32) u96 96) u120 120),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2351,(R Z7518 u88 88),Z2351,Z2351⟩,(R Z3224 u118 118)⟩,⟨⟨Z512,(R (R Z5091 u32 32) u96 96),Z512,Z512⟩,⟨Z1500,Z6235,Z1500,Z1500⟩,⟨(R u113 Z2528 113),Z7670,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3456⟩,⟨⟨(R u79 Z742 79),(R (R Z5341 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,Z6826,Z1923,Z1923⟩,(R u63 Z2815 63),Z3704⟩,⟨⟨(R Z1021 u88 88),(R (R Z5544 u90 90) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2121,Z7167,Z2121,Z2121⟩,(R u127 Z3051 127),(R (R (R Z4080 u32 32) u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4377 u32 32) u90 90) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1048,(R Z5561 u90 90),Z1048,Z1048⟩,⟨Z2133,(R Z7172 u118 118),Z2133,Z2133⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z308 15),Z4893,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1294,(R (R (R Z5750 u32 32) u96 96) u120 120),Z1294,Z1294⟩,⟨(R u38 Z2356 38),(R (R (R Z7523 u34 34) u88 88) u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z551 79),(R (R Z5112 u90 90) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1509,Z6306,Z1509,Z1509⟩,⟨(R u113 Z2535 113),(R Z7685 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3465⟩,⟨⟨(R u79 Z748 79),(R (R Z5367 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 (R (R Z1946 u6 6) u34 34) 38),(R (R Z6841 u34 34) u98 98),(R u38 (R (R Z1946 u6 6) u34 34) 38),(R u38 (R (R Z1946 u6 6) u34 34) 38)⟩,(R u127 Z2850 127),Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4733 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1085,(R (R Z5603 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2181,(R (R Z7359 u34 34) u98 98),Z2181,Z2181⟩,Z3110⟩,⟨⟨Z372,(R (R (R Z4926 u32 32) u76 76) u96 96),Z372,Z372⟩,⟨Z1370,(R Z5778 u100 100),Z1370,Z1370⟩,⟨Z2378,(R Z7553 u88 88),Z2378,Z2378⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z622 15),Z5168,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6540 u34 34) u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z7731,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3545⟩,⟨⟨(R u79 Z793 79),Z5414,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2019,(R Z7080 u118 118),Z2019,Z2019⟩,(R u49 Z2932 49),Z3760⟩⟩,⟨⟨⟨Z164,Z4795,Z164,Z164⟩,⟨(R Z1176 u88 88),(R (R Z5669 u100 100) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7444 u34 34) u98 98),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1408,Z5849,Z1408,Z1408⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7587,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z693 u6 6),(R (R Z5236 u32 32) u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1788,(R Z6734 u88 88),Z1788,Z1788⟩,⟨Z2671,(R (R Z7753 u34 34) u98 98),Z2671,Z2671⟩,Z3604⟩,⟨⟨Z951,(R (R Z5457 u32 32) u96 96),Z951,Z951⟩,⟨(R u38 Z2041 38),(R (R Z7108 u34 34) u98 98),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z2984,Z3829⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4853 u32 32) u96 96),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1235,(R (R Z5732 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2338,(R Z7501 u88 88),Z2338,Z2338⟩,Z3200⟩,⟨⟨Z472,(R (R Z5039 u76 76) u120 120),Z472,Z472⟩,⟨Z1479,(R (R Z5990 u34 34) u98 98),Z1479,Z1479⟩,⟨Z2494,Z7640,Z2494,Z2494⟩,Z3399⟩,⟨⟨(R u70 Z717 70),Z5296,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1843 u44 44),(R (R (R Z6796 u34 34) u88 88) u98 98),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2750 u118 118),(R Z7821 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3680⟩,⟨⟨Z989,(R Z5531 u90 90),Z989,Z989⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z7135 u34 34) u98 98) u118 118),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,(R Z3016 u90 90),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4472 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1057,(R (R Z5569 u90 90) u120 120),Z1057,Z1057⟩,⟨Z2142,(R Z7309 u88 88),Z2142,Z2142⟩,Z3093⟩,⟨⟨(R u79 Z331 79),Z4900,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1301,(R Z5764 u100 100),Z1301,Z1301⟩,⟨Z2360,(R (R (R Z7528 u34 34) u88 88) u98 98),Z2360,Z2360⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z562 u76 76),(R (R Z5141 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1519,(R (R (R Z6362 u34 34) u88 88) u98 98),Z1519,Z1519⟩,⟨(R u49 Z2543 49),(R (R Z7690 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3501⟩,⟨⟨(R u79 Z752 79),(R (R Z5371 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,(R (R (R Z6846 u34 34) u98 98) u118 118),Z1977,Z1977⟩,Z2872,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4743 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1107 82),(R (R Z5607 u32 32) u96 96),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u108 Z2217 108),Z7396,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R Z379 u6 6),(R (R Z4938 u76 76) u90 90),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1388,(R Z5782 u100 100),Z1388,Z1388⟩,⟨Z2386,(R (R Z7564 u88 88) u118 118),Z2386,Z2386⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z646 79),Z5177,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6555 u34 34) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z7737 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3555⟩,⟨⟨(R u82 Z903 82),(R Z5423 u90 90),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2028,(R (R (R Z7085 u34 34) u88 88) u98 98),Z2028,Z2028⟩,(R u113 Z2947 113),Z3764⟩⟩,⟨⟨⟨Z173,(R (R (R Z4815 u32 32) u90 90) u96 96),Z173,Z173⟩,⟨Z1183,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1183,Z1183⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z7452 u34 34) u98 98),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1429,(R Z5857 u120 120),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7595 u34 34) u98 98) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3318⟩,⟨⟨(R Z697 u6 6),(R (R Z5261 u32 32) u96 96),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1809,Z6741,Z1809,Z1809⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z7763 u34 34) u98 98),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3644⟩,⟨⟨(R Z965 u81 81),(R (R (R Z5461 u32 32) u96 96) u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z2045 38),(R Z7116 u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2991,Z3842⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4857 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,(R (R Z5736 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2342,(R Z7509 u88 88),Z2342,Z2342⟩,Z3209⟩,⟨⟨Z484,(R (R Z5055 u76 76) u120 120),Z484,Z484⟩,⟨Z1490,Z6110,Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R (R Z7644 u34 34) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3436⟩,⟨⟨(R u15 Z728 15),Z5312,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1897,(R Z6803 u88 88),Z1897,Z1897⟩,⟨Z2768,(R Z7830 u118 118),Z2768,Z2768⟩,Z3686⟩,⟨⟨(R u82 Z999 82),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2105,Z7144,Z2105,Z2105⟩,(R u63 Z3023 63),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4524 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u81 81),(R (R Z5578 u90 90) u120 120),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2159 u44 44),(R (R Z7318 u88 88) u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u79 Z341 79),(R Z4909 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1311,(R Z5770 u100 100),Z1311,Z1311⟩,⟨Z2364,(R Z7533 u88 88),Z2364,Z2364⟩,(R u63 Z3241 63)⟩,⟨⟨Z586,(R (R (R Z5145 u32 32) u96 96) u120 120),Z586,Z586⟩,⟨Z1534,Z6422,Z1534,Z1534⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R (R Z7695 u34 34) u98 98) u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3517⟩,⟨⟨(R u15 Z759 15),(R Z5381 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2004,(R Z6867 u118 118),Z2004,Z2004⟩,Z2880,Z3738⟩⟩,⟨⟨⟨Z139,(R (R Z4757 u32 32) u96 96),Z139,Z139⟩,⟨Z1129,(R (R Z5655 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u108 Z2224 108),(R Z7402 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3124⟩,⟨⟨(R u70 Z390 70),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1393,(R Z5788 u100 100),Z1393,Z1393⟩,⟨(R Z2395 u102 102),(R (R Z7568 u34 34) u98 98),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3264⟩,⟨⟨(R u79 Z657 79),Z5189,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6562 u34 34) u98 98) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R (R Z7741 u34 34) u98 98),Z2647,Z2647⟩,Z3566⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R Z5430 u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90)⟩,⟨(R u38 Z2032 38),(R Z7091 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u113 Z2956 113),Z3793⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R Z4821 u90 90),(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z1189,(R (R (R (R Z5714 u32 32) u96 96) u100 100) u120 120),Z1189,Z1189⟩,⟨Z2304,(R Z7488 u118 118),Z2304,Z2304⟩,Z3184⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5866 u120 120),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2475 u44 44),Z7614,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3328⟩,⟨⟨(R u70 Z706 70),(R (R (R Z5265 u32 32) u96 96) u120 120),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1814 u100 100),Z6767,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,(R (R Z7767 u34 34) u98 98),Z2700,Z2700⟩,Z3651⟩,⟨⟨Z970,(R Z5507 u120 120),Z970,Z970⟩,⟨Z2049,(R Z7126 u118 118),Z2049,Z2049⟩,Z3002,Z3858⟩⟩,⟨⟨⟨(R u70 Z281 70),(R (R Z4865 u100 100) u120 120),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5741 u32 32) u96 96),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2347,(R Z7513 u88 88),Z2347,Z2347⟩,Z3216⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R (R Z5077 u32 32) u96 96),(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z1496,(R (R Z6131 u34 34) u98 98),Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R (R Z7649 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩,⟨⟨(R u15 Z735 15),(R Z5333 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),(R Z6816 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,(R Z7852 u118 118),Z2806,Z2806⟩,Z3697⟩,⟨⟨(R u82 Z1011 82),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2113,(R Z7156 u118 118),Z2113,Z2113⟩,(R u127 Z3045 127),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4540 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1075 u81 81),(R (R Z5585 u90 90) u120 120),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2166 108),(R (R Z7343 u34 34) u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u108 Z3105 108)⟩,⟨⟨Z349,(R Z4916 u76 76),Z349,Z349⟩,⟨Z1355,(R Z5774 u100 100),Z1355,Z1355⟩,⟨(R u38 Z2368 38),(R Z7548 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z590 u44 44),(R Z5150 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6495 u34 34) u98 98),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2608 49),(R Z7716 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3528⟩,⟨⟨(R u15 Z765 15),Z5398,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2010,Z6882,Z2010,Z2010⟩,Z2885,Z3747⟩⟩,⟨⟨⟨Z159,(R Z4781 u120 120),Z159,Z159⟩,⟨Z1167,(R (R Z5659 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u108 Z2269 108),Z7423,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4976 u76 76) u90 90) u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1398,Z5834,Z1398,Z1398⟩,⟨(R Z2399 u102 102),(R (R Z7578 u34 34) u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨Z669,(R (R Z5211 u32 32) u96 96),Z669,Z669⟩,⟨Z1765,(R (R Z6567 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2666,(R (R Z7748 u34 34) u98 98),Z2666,Z2666⟩,Z3578⟩,⟨⟨Z941,(R (R Z5443 u32 32) u96 96),Z941,Z941⟩,⟨Z2036,Z7095,Z2036,Z2036⟩,Z2968,Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4846 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1198,(R (R Z5727 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2327,(R Z7492 u88 88),Z2327,Z2327⟩,Z3196⟩,⟨⟨Z459,(R (R (R Z5018 u76 76) u100 100) u120 120),Z459,Z459⟩,⟨Z1455,Z5943,Z1455,Z1455⟩,⟨(R Z2479 u44 44),(R Z7630 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3393⟩,⟨⟨(R u70 Z712 70),(R Z5276 u100 100),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1825,(R (R Z6783 u34 34) u98 98),Z1825,Z1825⟩,⟨(R u113 Z2739 113),(R Z7792 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩,⟨⟨Z978,(R (R Z5518 u90 90) u120 120),Z978,Z978⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z7130 u34 34) u98 98),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,Z3012,Z3862⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u66 66) 70) u102 102),Z4883,(R (R u70 (R Z296 u66 66) 70) u102 102),(R (R u70 (R Z296 u66 66) 70) u102 102)⟩,⟨(R Z1287 u81 81),(R (R Z5746 u32 32) u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2352,(R Z7519 u88 88),Z2352,Z2352⟩,(R Z3225 u118 118)⟩,⟨⟨(R u15 Z518 15),(R Z5102 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1505,Z6243,Z1505,Z1505⟩,⟨(R u113 Z2530 113),(R Z7671 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3458⟩,⟨⟨(R u79 Z743 79),(R (R Z5352 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1926 38),(R (R Z6829 u34 34) u98 98),(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u63 Z2826 63),Z3706⟩,⟨⟨Z1023,(R (R Z5546 u90 90) u100 100),Z1023,Z1023⟩,⟨Z2122,(R Z7168 u118 118),Z2122,Z2122⟩,(R u127 Z3056 127),(R (R Z4148 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27170 ok27170)
