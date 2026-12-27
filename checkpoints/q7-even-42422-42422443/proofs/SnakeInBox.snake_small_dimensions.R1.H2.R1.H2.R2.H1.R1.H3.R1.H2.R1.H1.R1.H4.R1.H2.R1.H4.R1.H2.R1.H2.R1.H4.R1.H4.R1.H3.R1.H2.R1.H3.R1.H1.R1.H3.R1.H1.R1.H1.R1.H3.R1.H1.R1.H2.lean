import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s21338 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123153356161040) (lf 90117) (lf 90117)) (node (lf 8929061901273753084066) (lf 118756382900232) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709890977949) (lf 9002956965054864048184) (lf 123709890977949) (lf 123709890977949)) (lf 3260715)) (node (node (lf 5033271307) (lf 10469965852) (lf 5033271307) (lf 5033271307)) (node (lf 94905178124558541550600218) (lf 9395896332) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 1098989367538090058) (lf 15503777959) (lf 15503777959)) (lf 3162467)) (node (node (lf 5838675991) (lf 117659958689846) (lf 5838675991) (lf 5838675991)) (node (lf 44535120453641) (lf 990910675210174484) (lf 44535120453641) (lf 44535120453641)) (lf 138554908754100) (lf 123158389325848)) (node (node (lf 1319055) (lf 981897976518230094) (lf 1319055) (lf 1319055)) (node (lf 46734814781461) (lf 14764703780) (lf 46734814781461) (lf 46734814781461)) (lf 974943) (lf 123158389325908))) (node (node (node (lf 1597579) (lf 98963563118616) (lf 1597579) (lf 1597579)) (node (lf 33538930286613) (lf 1098953083654209544) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827023) (lf 13556596796) (lf 1827023) (lf 1827023)) (lf 3506491)) (node (node (lf 10537246859) (lf 13422362670) (lf 10537246859) (lf 10537246859)) (node (lf 1423205656064065564) (lf 1062930883167944724) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 9224444023324234301610) (lf 1098999263142838352) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3252619)) (node (node (lf 1946378251) (lf 12483231802) (lf 1946378251) (lf 1946378251)) (node (lf 12175328513094792527882) (lf 990885382684229668) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13872528070710259515448) (lf 89620667564060)) (node (node (lf 303139) (lf 123153356292192) (lf 303139) (lf 303139)) (node (lf 119311441748119) (lf 11140726822) (lf 119311441748119) (lf 119311441748119)) (lf 17249050849) (lf 13087211632))) (node (node (node (lf 10000343173) (lf 15033171992) (lf 10000343173) (lf 10000343173)) (node (lf 134152768102548) (lf 115457848393736) (lf 134152768102548) (lf 134152768102548)) (node (lf 942183) (lf 8117477227315245695044) (lf 942183) (lf 942183)) (lf 3244363)) (node (node (lf 1204243) (lf 138546787516462) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 7231952420594004721684) (lf 1613893) (lf 1613893)) (node (lf 131407344877774) (lf 134155183489116) (lf 131407344877774) (lf 131407344877774)) (lf 3408255)) (node (node (lf 33537319477261) (lf 13825114190) (lf 33537319477261) (lf 33537319477261)) (node (lf 131405532684431) (lf 111055640952868) (lf 131405532684431) (lf 131405532684431)) (lf 16846250171) (lf 107214598209590)) (node (node (lf 1035927981061849222) (lf 13288333382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1794139) (lf 1098971775352045610) (lf 1794139) (lf 1794139)) (lf 3457297) (lf 376848))) (node (node (node (lf 13355901063) (lf 98966515908636) (lf 13355901063) (lf 13355901063)) (node (lf 3825655861) (lf 891789696731217932) (lf 3825655861) (lf 3825655861)) (node (lf 1876069) (lf 120959433146436) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 46731190542357) (lf 138550545711156) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821732469624815622) (lf 9002893894868871446548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577880243) (lf 119857706909712)) (node (node (lf 720662262378037388) (lf 14362280022) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 50033618231379) (lf 111056043720740) (lf 50033618231379) (lf 50033618231379)) (lf 141304224719085) (lf 109964249694280)) (node (node (lf 1941645) (lf 7231754255613330292744) (lf 1941645) (lf 1941645)) (node (lf 9224371956382669815962) (lf 972892980178993202) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490077) (lf 927851479636181008)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805692213133336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 972868788104249352) (lf 1482805) (lf 1482805)) (node (lf 123160135155868) (lf 8707854095871248138296) (lf 123160135155868) (lf 123160135155868)) (lf 3506479)) (node (node (lf 13624254603) (lf 1008892084881096732) (lf 13624254603) (lf 13624254603)) (node (lf 138001260044443) (lf 765693303332306964) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742795) (lf 14497169482) (lf 7315742795) (lf 7315742795)) (lf 3260781)) (node (node (lf 12282159239) (lf 138550679928886) (lf 12282159239) (lf 12282159239)) (node (lf 119310502125705) (lf 9003001981259928535060) (lf 119310502125705) (lf 119310502125705)) (lf 2023543) (lf 878300893853155356)) (node (node (lf 1237135) (lf 1135024762163740756) (lf 1237135) (lf 1237135)) (node (lf 64327672045589) (lf 1099008059235991588) (lf 64327672045589) (lf 64327672045589)) (lf 2105583) (lf 117658683834454))) (node (node (node (lf 1089541) (lf 981884780365135896) (lf 1089541) (lf 1089541)) (node (lf 64325255864341) (lf 107761266884616) (lf 64325255864341) (lf 64325255864341)) (node (lf 12987084341976450695200) (lf 990907372917112892) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326269)) (node (node (lf 3154255887) (lf 14362001454) (lf 3154255887) (lf 3154255887)) (node (lf 1515681) (lf 7231871355800711905300) (lf 1515681) (lf 1515681)) (node (lf 1639378441399517284) (lf 990910679370924114) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3449251)) (node (node (lf 10537361555) (lf 119860189937736) (lf 10537361555) (lf 10537361555)) (node (lf 1053962173398212802) (lf 97861903990820) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1693423836756607032) (lf 13086916654)) (node (node (lf 1368227) (lf 9127583752) (lf 1368227) (lf 1368227)) (node (lf 118211661586583) (lf 14496874534) (lf 118211661586583) (lf 118211661586583)) (lf 3187075) (lf 102258473893904))) (node (node (node (lf 13221666949) (lf 963883575726948376) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407757334) (lf 8707854069482969071624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 118760409792580) (lf 1925349) (lf 1925349)) (lf 3293521)) (node (node (lf 10134659219) (lf 109963242962996) (lf 10134659219) (lf 10134659219)) (node (lf 97926681115941660810297348) (lf 9002839851673342902292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1657395039200723052) (lf 3539327)) (node (node (lf 51131384569869) (lf 13825343566) (lf 51131384569869) (lf 51131384569869)) (node (lf 1071978770998018190) (lf 491556) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 68727732084797) (lf 1135014320695902262)) (node (node (lf 3825508361) (lf 134148203872319) (lf 3825508361) (lf 3825508361)) (node (lf 121510733439179) (lf 828760191998033970) (lf 121510733439179) (lf 121510733439179)) (lf 3227925) (lf 12080021520))) (node (node (node (lf 1677860873) (lf 100066027552796) (lf 1677860873) (lf 1677860873)) (node (lf 3825639449) (lf 91268860657676) (lf 3825639449) (lf 3825639449)) (node (lf 7852564549) (lf 9003074065242245660740) (lf 7852564549) (lf 7852564549)) (lf 3391835)) (node (node (lf 83417800140907063963435012) (lf 1135006070466052148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 113812943986823) (lf 7748542319452104507412) (lf 113812943986823) (lf 113812943986823)) (lf 9224480056519836713138) (lf 10939727888)) (node (node (lf 990878240020267148) (lf 14630715482) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 102158438020455122562727954) (lf 14496170020) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 9445872513900345131228) (lf 1597524)) (node (node (lf 11142328850567594819598) (lf 666607515668217864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555816989) (lf 990893079265771576) (lf 53332555816989) (lf 53332555816989)) (lf 3490079) (lf 688144)))) (node (node (node (node (lf 1335429) (lf 85769960259608) (lf 1335429) (lf 1335429)) (node (lf 64325255864371) (lf 972875385174114312) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826911) (lf 9003074058645175894072) (lf 1826911) (lf 1826911)) (lf 3277107)) (node (node (lf 13624369291) (lf 8043744272225569259548) (lf 13624369291) (lf 13624369291)) (node (lf 137451504222362) (lf 882786895388770324) (lf 137451504222362) (lf 137451504222362)) (node (lf 16846266603) (lf 118761349333072) (lf 16846266603) (lf 16846266603)) (lf 3457393)) (node (node (lf 31337759285257) (lf 1008906380142968886) (lf 31337759285257) (lf 31337759285257)) (node (lf 110514207752328) (lf 882796790993436708) (lf 110514207752328) (lf 110514207752328)) (lf 7986667575) (lf 10940022812)) (node (node (lf 2214830097) (lf 1135030259721961556) (lf 2214830097) (lf 2214830097)) (node (lf 12544308438262509764628) (lf 882796790993616934) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1958111) (lf 119857707090010))) (node (node (node (lf 4630585349) (lf 12482723864) (lf 4630585349) (lf 4630585349)) (node (lf 64324987297813) (lf 7748542312855034740744) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709890961569) (lf 134154915053628) (lf 123709890961569) (lf 123709890961569)) (lf 3227973)) (node (node (lf 13892706439) (lf 983086) (lf 13892706439) (lf 13892706439)) (node (lf 565315) (lf 765693304540315668) (lf 565315) (lf 565315)) (node (lf 138554371817700) (lf 9003002015344788996178) (lf 138554371817700) (lf 138554371817700)) (lf 3187075)) (node (node (lf 12550627475) (lf 138551887888456) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478159274122) (lf 1098976173398310948) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8255135803) (lf 963869287243235380)) (node (node (lf 6778429477) (lf 801731999512805414) (lf 6778429477) (lf 6778429477)) (node (lf 9076798002144061472918) (lf 882798990016872490) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3318163) (lf 810733698323546128))) (node (node (node (lf 4765048839) (lf 1008926169741606936) (lf 4765048839) (lf 4765048839)) (node (lf 101717107859607) (lf 666609713080860684) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 972892981386952772) (lf 1925351) (lf 1925351)) (lf 3293523)) (node (node (lf 12013723795) (lf 9298059832039456702516) (lf 12013723795) (lf 12013723795)) (node (lf 109964384813188) (lf 118757188403220) (lf 109964384813188) (lf 109964384813188)) (lf 7852679251) (lf 107212852920336)) (node (node (lf 85837127663781805736280076) (lf 14630469716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 53331750412305) (lf 107757508788260) (lf 53331750412305) (lf 53331750412305)) (lf 68727329235005) (lf 102265520816186)) (node (node (lf 10994736874783047434250) (lf 1827032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733373595) (lf 118759201669170) (lf 121510733373595) (lf 121510733373595)) (lf 3375385) (lf 98963563118608))) (node (node (node (lf 9195012228) (lf 7600959364060951412764) (lf 9195012228) (lf 9195012228)) (node (lf 12416639157) (lf 882782497342455820) (lf 12416639157) (lf 12416639157)) (node (lf 15906676933) (lf 115462009143366) (lf 15906676933) (lf 15906676933)) (lf 3318163)) (node (node (lf 810733704834072708) (lf 1008905280094470196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 118211393151111) (lf 990873288056635412) (lf 118211393151111) (lf 118211393151111)) (lf 66528305913909) (lf 98966985670680)) (node (node (lf 221207) (lf 138553498501216) (lf 221207) (lf 221207)) (node (lf 981902380672499858) (lf 134148203872292) (lf 981902380672499858) (lf 981902380672499858)) (lf 1139548161054703836) (lf 15033983072)) (node (node (lf 92487031301390908245950482) (lf 8117233999950018412552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057749) (lf 882806687403638840) (lf 68725987057749) (lf 68725987057749)) (lf 3260709) (lf 917520)))) (node (node (node (node (lf 1335431) (lf 819754091852234776) (lf 1335431) (lf 1335431)) (node (lf 29140480991253) (lf 101164197019656) (lf 29140480991253) (lf 29140480991253)) (node (lf 778319) (lf 118760409694268) (lf 778319) (lf 778319)) (lf 3473719)) (node (node (lf 1206973497100812292) (lf 98963563118638) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 68723570860061) (lf 945837291111481364) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 120960775323728) (lf 16040943787) (lf 16040943787)) (lf 3178869)) (node (node (lf 10330428896601853558792) (lf 12482936890) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663051) (lf 93462515236900) (lf 1663051) (lf 1663051)) (lf 16577781943) (lf 963877533110681628)) (node (node (lf 6509830161) (lf 9298140915524447191126) (lf 6509830161) (lf 6509830161)) (node (lf 12618104422856248672278) (lf 107763280150566) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658067553) (lf 123156242038880))) (node (node (node (lf 2483200005) (lf 13825064984) (lf 2483200005) (lf 2483200005)) (node (lf 134702591025301) (lf 9127460872) (lf 134702591025301) (lf 134702591025301)) (node (lf 1153045214564909216) (lf 16375513148) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3162439)) (node (node (lf 10035172900632860393480) (lf 138546787287086) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1614019) (lf 972875385979420692) (lf 1614019) (lf 1614019)) (node (lf 7449927727) (lf 1098999269853921372) (lf 7449927727) (lf 7449927727)) (lf 3416479)) (node (node (lf 14698373275) (lf 109959216529480) (lf 14698373275) (lf 14698373275)) (node (lf 61028197556295) (lf 12348489764) (lf 61028197556295) (lf 61028197556295)) (lf 16980598971) (lf 98963563241524)) (node (node (lf 100066766635142) (lf 107758515421244) (lf 100066766635142) (lf 100066766635142)) (node (lf 15034163414) (lf 107763548586026) (lf 15034163414) (lf 15034163414)) (lf 3293453) (lf 981870486713761808))) (node (node (node (lf 13355786375) (lf 138546787516440) (lf 13355786375) (lf 13355786375)) (node (lf 1107986675685277846) (lf 81373255860236) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1990851) (lf 9002956971651933814852) (lf 1990851) (lf 1990851)) (lf 3490133)) (node (node (lf 14161436819) (lf 119858847760436) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 7748515297854340235284) (lf 1630279) (lf 1630279)) (lf 16846332147) (lf 1335312)) (node (node (lf 88521223348365) (lf 16912449620) (lf 88521223348365) (lf 88521223348365)) (node (lf 62127843385361) (lf 13153894436) (lf 62127843385361) (lf 62127843385361)) (lf 114852675792889672121417788) (lf 102265521045562)) (node (node (lf 1053944578863022218) (lf 16375513183) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029675210) (lf 972885283597484082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490073) (lf 100061195714576))) (node (node (node (lf 13422895238) (lf 117658213859356) (lf 13422895238) (lf 13422895238)) (node (lf 67624059232307) (lf 972885281047347212) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040911047) (lf 945866977925791818) (lf 16040911047) (lf 16040911047)) (lf 3473761)) (node (node (lf 810733704834072708) (lf 109963377180726) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8486466157489704943750) (lf 972892978165727252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104664576181) (lf 1597464)) (node (node (lf 778263) (lf 963883575726997582) (lf 778263) (lf 778263)) (node (lf 51132995625029) (lf 1098993765584617508) (lf 51132995625029) (lf 51132995625029)) (lf 1056879) (lf 16912769148)) (node (node (lf 133603213615283) (lf 74770817515528) (lf 133603213615283) (lf 133603213615283)) (node (lf 12839492374438441861204) (lf 108863999754296) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3457321) (lf 123151745450000))))) (node (node (node (node (node (lf 90119) (lf 8053981200) (lf 90119) (lf 90119)) (node (lf 8929043885775664726162) (lf 9127100424) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 139103053766813) (lf 990910677626093624) (lf 139103053766813) (lf 139103053766813)) (lf 3309867)) (node (node (lf 5033517067) (lf 138548935098396) (lf 5033517067) (lf 5033517067)) (node (lf 102816351084699) (lf 14496661516) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108016365720617126) (lf 8117513259410799607882) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342691)) (node (node (lf 5838921751) (lf 123157516910646) (lf 5838921751) (lf 5838921751)) (node (lf 44535120437257) (lf 14496727060) (lf 44535120437257) (lf 44535120437257)) (lf 134706416615604) (lf 10939662360)) (node (node (lf 1269911) (lf 1008919574282502222) (lf 1269911) (lf 1269911)) (node (lf 64327135158293) (lf 1098999263142838308) (lf 64327135158293) (lf 64327135158293)) (lf 115457138689183988937637950) (lf 981902379597906006))) (node (node (node (lf 1335443) (lf 1135006070465789976) (lf 1335443) (lf 1335443)) (node (lf 64325524332597) (lf 882780299124572168) (lf 64325524332597) (lf 64325524332597)) (node (lf 1843297) (lf 120952453726268) (lf 1843297) (lf 1843297)) (lf 3244349)) (node (node (lf 10537246853) (lf 109956800512046) (lf 10537246853) (lf 10537246853)) (node (lf 516155) (lf 1098959680723779604) (lf 516155) (lf 516155)) (node (lf 1941613) (lf 15838576720) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 3959660571) (lf 138550948364346) (lf 3959660571) (lf 3959660571)) (node (lf 99740291233317385788735498) (lf 11408850980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13872528070710259515448) (lf 89620667629596)) (node (node (lf 319523) (lf 1135030259722092640) (lf 319523) (lf 319523)) (node (lf 135804250415303) (lf 1098969576328790054) (lf 135804250415303) (lf 135804250415303)) (lf 2105597) (lf 138549404860528))) (node (node (node (lf 13221568645) (lf 917528) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 9002956938666584981512) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 111063828348996) (lf 942187) (lf 942187)) (lf 3293515)) (node (node (lf 3422724115) (lf 7379535397975390371892) (lf 3422724115) (lf 3422724115)) (node (lf 11953940565910847266882) (lf 828743700665794580) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 62129856946257) (lf 134156257230956) (lf 62129856946257) (lf 62129856946257)) (lf 3441023)) (node (node (lf 33537050976269) (lf 117661569302606) (lf 33537050976269) (lf 33537050976269)) (node (lf 1071978770998051014) (lf 5369200676) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16846119099) (lf 1008906383028650038)) (node (node (lf 3825524773) (lf 13556768842) (lf 3825524773) (lf 3825524773)) (node (lf 51133398278219) (lf 115460130095146) (lf 51133398278219) (lf 51133398278219)) (lf 3490065) (lf 138546786975760))) (node (node (node (lf 13356032135) (lf 8264952078723155656732) (lf 13356032135) (lf 13356032135)) (node (lf 3825655833) (lf 909804095509135372) (lf 3825655833) (lf 3825655833)) (node (lf 7852630117) (lf 9003002007648207601732) (lf 7852630117) (lf 7852630117)) (lf 3490135)) (node (node (lf 46730922074117) (lf 981883680853753908) (lf 46730922074117) (lf 46730922074117)) (node (lf 98531217821735768159698950) (lf 7748524305053594992660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846315731) (lf 123156241842192)) (node (node (lf 8117288054694580748428) (lf 138552827412566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 50033618214931) (lf 118760812396580) (lf 50033618214931) (lf 50033618214931)) (lf 141304224719069) (lf 963880284506996808)) (node (node (lf 15839084684) (lf 8117197971152999383048) (lf 15839084684) (lf 15839084684)) (node (lf 1810525) (lf 1098997068280528946) (lf 1810525) (lf 1810525)) (lf 3522845) (lf 109956800512016)))) (node (node (node (node (lf 1106053) (lf 10469212184) (lf 1106053) (lf 1106053)) (node (lf 33538930286643) (lf 91268592222216) (lf 33538930286643) (lf 33538930286643)) (node (lf 1135030266232520860) (lf 9003002001051137835064) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3522863)) (node (node (lf 11476787339) (lf 85769423847452) (lf 11476787339) (lf 11476787339)) (node (lf 102816283967642) (lf 801722100888141844) (lf 102816283967642) (lf 102816283967642)) (node (lf 7315742763) (lf 1098997069891141706) (lf 7315742763) (lf 7315742763)) (lf 3285391)) (node (node (lf 14429642887) (lf 1008906378532257846) (lf 14429642887) (lf 14429642887)) (node (lf 119310502109321) (lf 129752305074196) (lf 119310502109321) (lf 119310502109321)) (lf 8121147479) (lf 819744752848519196)) (node (node (lf 999887088542466190) (lf 1008926169741606996) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 64327135043605) (lf 93469628776486) (lf 64327135043605) (lf 64327135043605)) (lf 2056439) (lf 1135024766928781398))) (node (node (node (lf 872488965) (lf 1008906378532012056) (lf 872488965) (lf 872488965)) (node (lf 33538661720085) (lf 9002893888271801679880) (lf 33538661720085) (lf 33538661720085)) (node (lf 106390194929471084095471648) (lf 14093533244) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3350935)) (node (node (lf 5301739535) (lf 14630469678) (lf 5301739535) (lf 5301739535)) (node (lf 2105529) (lf 7748380189865518874644) (lf 2105529) (lf 2105529)) (node (lf 1639378441600868452) (lf 14497235026) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3473785)) (node (node (lf 10537361547) (lf 123158724870216) (lf 10537361547) (lf 10537361547)) (node (lf 981897982089117834) (lf 118759201587236) (lf 981897982089117834) (lf 981897982089117834)) (lf 2056315) (lf 123158389325870)) (node (node (lf 1400995) (lf 9396019212) (lf 1400995) (lf 1400995)) (node (lf 9076798002144061571270) (lf 120957419880486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3219847) (lf 196624))) (node (node (node (lf 882786900221427845) (lf 981897974504865816) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 101717107957927) (lf 9003001974662858768392) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 990899676335702084) (lf 1990885) (lf 1990885)) (lf 3162451)) (node (node (lf 10403094675) (lf 900818887158333492) (lf 10403094675) (lf 10403094675)) (node (lf 11953940565910645915652) (lf 891794094777925652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13577380161132323242064) (lf 109964249595939)) (node (node (lf 85835946946058649289785356) (lf 13825409102) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8781650092016033906830) (lf 134148203708452) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727732019261) (lf 900827140340645946)) (node (node (lf 162731479318564) (lf 14093639762) (lf 162731479318564) (lf 162731479318564)) (node (lf 138003542139091) (lf 828760193340211250) (lf 138003542139091) (lf 138003542139091)) (lf 3277077) (lf 98961684070416))) (node (node (node (lf 40133852274697) (lf 8043600157037493141532) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639541) (lf 801717703512834060) (lf 8120639541) (lf 8120639541)) (node (lf 7852564517) (lf 9002920943954426413126) (lf 7852564517) (lf 7852564517)) (lf 3490139)) (node (node (lf 83418980840616371454885892) (lf 963869283820683316) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 127008023060679) (lf 9002920916466635718676) (lf 127008023060679) (lf 127008023060679)) (lf 2007157) (lf 138549404860432)) (node (node (lf 990879889489035404) (lf 138553095848026) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 102158438020456222074355730) (lf 120952453726244) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1153060609606975724) (lf 14362894422)) (node (node (lf 1466419) (lf 7231790284410349322248) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 12348522552) (lf 68725718605909) (lf 68725718605909)) (lf 3522847) (lf 14362001424)))) (node (node (node (node (lf 1597573) (lf 98959536537624) (lf 1597573) (lf 1597573)) (node (lf 33538661834789) (lf 97865662087176) (lf 33538661834789) (lf 33538661834789)) (node (lf 794719) (lf 891820483057057852) (lf 794719) (lf 794719)) (lf 3326259)) (node (node (lf 13624500363) (lf 12080021550) (lf 13624500363) (lf 13624500363)) (node (lf 1126002723126591642) (lf 891794094777729044) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906726091) (lf 990907372917112912) (lf 15906726091) (lf 15906726091)) (lf 3482023)) (node (node (lf 84626873552489231146975240) (lf 100063612108854) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 972888033719779464) (lf 91264834125860) (lf 972888033719779464) (lf 972888033719779464)) (lf 16577880279) (lf 13087506460)) (node (node (lf 6509830173) (lf 138546787516500) (lf 6509830173) (lf 6509830173)) (node (lf 1761367) (lf 11140562982) (lf 1761367) (lf 1761367)) (lf 1153058960071049438) (lf 1135026965952036954))) (node (node (node (lf 1409392645) (lf 13422362648) (lf 1409392645) (lf 1409392645)) (node (lf 101716973740181) (lf 972888579313844232) (lf 101716973740181) (lf 101716973740181)) (node (lf 1153045214564942040) (lf 14764703804) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260741)) (node (node (lf 113259295359110) (lf 16912449582) (lf 113259295359110) (lf 113259295359110)) (node (lf 581699) (lf 9002776801278559600660) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 129756465823826) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 14698111123) (lf 8043708267617806041160) (lf 14698111123) (lf 14698111123)) (node (lf 1695823) (lf 101159096746020) (lf 1695823) (lf 1695823)) (lf 16980599027) (lf 1008905283517022260)) (node (node (lf 10773348927598900822020) (lf 11140849702) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9076798001593970114710) (lf 11408998442) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765) (lf 819740897712504848))) (node (node (node (lf 9597689991) (lf 123152819290136) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669479) (lf 666609714691473420) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 8117513256112264724548) (lf 1990887) (lf 1990887)) (lf 3342675)) (node (node (lf 14161207443) (lf 113261777895476) (lf 14161207443) (lf 14161207443)) (node (lf 1026930679425286276) (lf 990873288056471572) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7852679219) (lf 98966985670672)) (node (node (lf 86322065875085) (lf 15033172052) (lf 86322065875085) (lf 86322065875085)) (node (lf 62127843434513) (lf 945863679390810148) (lf 62127843434513) (lf 62127843434513)) (lf 68726792364093) (lf 963872585778118714)) (node (node (lf 10994736881380117200906) (lf 14764728412) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003407855819) (lf 11945869362) (lf 138003407855819) (lf 138003407855819)) (lf 3408153) (lf 1135006070465789968))) (node (node (node (lf 109960357789828) (lf 900805693018800156) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416630964) (lf 76971183144972) (lf 12416630964) (lf 12416630964)) (node (lf 16443547845) (lf 9002956972751445442630) (lf 16443547845) (lf 16443547845)) (lf 3375457)) (node (node (lf 85771907383428) (lf 9298167918430513791028) (lf 85771907383428) (lf 85771907383428)) (node (lf 127008023044231) (lf 9932767252) (lf 127008023044231) (lf 127008023044231)) (lf 68727329169461) (lf 100066497314840)) (node (node (lf 516123) (lf 983152) (lf 516123) (lf 516123)) (node (lf 1089988771729391762) (lf 118761349333028) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1153060609204256988) (lf 1597552)) (node (node (lf 92487031319405306755432466) (lf 81372987424776) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555767837) (lf 7748515317645549535288) (lf 53332555767837) (lf 53332555767837)) (lf 3309861) (lf 983056)))) (node (node (node (node (lf 1597575) (lf 900818886352863256) (lf 1597575) (lf 1597575)) (node (lf 64324987412517) (lf 118756383096840) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843423) (lf 13153894460) (lf 1843423) (lf 1843423)) (lf 3506487)) (node (node (lf 1206980094371930122) (lf 12214255662) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 68723570810909) (lf 118757188206612) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846250187) (lf 1769552) (lf 16846250187) (lf 16846250187)) (lf 3277173)) (node (node (lf 10330428900450345598984) (lf 117660227125306) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 50033081278475) (lf 882798990016725028) (lf 50033081278475) (lf 50033081278475)) (lf 16577650871) (lf 981891931620196380)) (node (node (lf 1319069) (lf 1008926170815397978) (lf 1319069) (lf 1319069)) (node (lf 12618104422856248573974) (lf 9002893904764476096550) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8658034801) (lf 123158389522528))) (node (node (node (lf 4630683653) (lf 688152) (lf 4630683653) (lf 4630683653)) (node (lf 101167217918100) (lf 1098953083654373384) (lf 101167217918100) (lf 101167217918100)) (node (lf 876645) (lf 108864805060676) (lf 876645) (lf 876645)) (lf 3211591)) (node (node (lf 10035389081661512728588) (lf 1008926169741606958) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1630403) (lf 97866467393556) (lf 1630403) (lf 1630403)) (node (lf 7449731119) (lf 15839461484) (lf 7449731119) (lf 7449731119)) (lf 3539325)) (node (node (lf 8043618171440365453450) (lf 1135017065582329928) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 131405532717255) (lf 1098979471933243428) (lf 131405532717255) (lf 131405532717255)) (lf 16846315739) (lf 837769597188259894)) (node (node (lf 126456052375714) (lf 778300) (lf 126456052375714) (lf 126456052375714)) (node (lf 14564376776) (lf 7748542331546732412970) (lf 14564376776) (lf 14564376776)) (lf 3326221) (lf 1008892084880637968))) (node (node (node (lf 11208351879) (lf 810733698323693596) (lf 11208351879) (lf 11208351879)) (node (lf 1107986675685179542) (lf 747674506507878412) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1990819) (lf 990910678431400004) (lf 1990819) (lf 1990819)) (lf 3539285)) (node (node (lf 7748434236364146507923) (lf 123157382692916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217821735768226848834) (lf 972885281584218132) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16443662547) (lf 1597456)) (node (node (lf 121506840682645) (lf 119861129461846) (lf 121506840682645) (lf 121506840682645)) (node (lf 62128917192721) (lf 1062957271447273508) (lf 62128917192721) (lf 62128917192721)) (lf 139105067245805) (lf 102265521111098)) (node (node (lf 1400973) (lf 5460866824533992112136) (lf 1400973) (lf 1400973)) (node (lf 8191345281055680184474) (lf 107764085456946) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522841) (lf 1135007169977434128))) (node (node (node (lf 13422895236) (lf 119857237147676) (lf 13422895236) (lf 13422895236)) (node (lf 33539064422427) (lf 107761535320076) (lf 33539064422427) (lf 33539064422427)) (node (lf 16040911015) (lf 118760812445770) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 98966516703364) (lf 900819986669961270) (lf 98966516703364) (lf 98966516703364)) (node (lf 1646665) (lf 8117513229723985657876) (lf 1646665) (lf 1646665)) (lf 139104664461493) (lf 13086916632)) (node (node (lf 86441664369572614215221262) (lf 981897974504915022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327672045651) (lf 120960775323684) (lf 64327672045651) (lf 64327672045651)) (lf 1056863) (lf 16913031292)) (node (node (lf 102816619585683) (lf 882780298319003656) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839366271999406669852) (lf 118759604486200) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3522857) (lf 7516880912))))) (node (node (node (node (node (lf 155655) (lf 138546787516432) (lf 155655) (lf 155655)) (node (lf 8929061900174174208146) (lf 1098953083654012936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 139103322218653) (lf 14497022008) (lf 139103322218653) (lf 139103322218653)) (lf 3359023)) (node (node (lf 9597722763) (lf 7896134290838605381660) (lf 9597722763) (lf 9597722763)) (node (lf 138001260109995) (lf 134149814779916) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449976939) (lf 115462277578826) (lf 7449976939) (lf 7449976939)) (lf 3178861)) (node (node (lf 12282159251) (lf 12214730806) (lf 12282159251) (lf 12282159251)) (node (lf 119310502125765) (lf 1098997066267262996) (lf 119310502125765) (lf 119310502125765)) (lf 1135041812513980596) (lf 10939727896)) (node (node (lf 1269903) (lf 113257751642190) (lf 1269903) (lf 1269903)) (node (lf 64327672045637) (lf 15838576676) (lf 64327672045637) (lf 64327672045637)) (lf 2105595) (lf 1008923975214694486))) (node (node (node (lf 1597587) (lf 900819985864507416) (lf 1597587) (lf 1597587)) (node (lf 31339638464533) (lf 7748515291257270468616) (lf 31339638464533) (lf 31339638464533)) (node (lf 12987084341976450695248) (lf 655420) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3277117)) (node (node (lf 85771370446980) (lf 13825065006) (lf 85771370446980) (lf 85771370446980)) (node (lf 516151) (lf 6567788569145960087572) (lf 516151) (lf 516151)) (node (lf 1639371844329750628) (lf 16375513168) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408249)) (node (node (lf 6107144219) (lf 13422461000) (lf 6107144219) (lf 6107144219)) (node (lf 129207314800843) (lf 828760191729549348) (lf 129207314800843) (lf 129207314800843)) (lf 1693419988264583224) (lf 1335342)) (node (node (lf 352291) (lf 138546787582064) (lf 352291) (lf 352291)) (node (lf 119311441649815) (lf 115459861659686) (lf 119311441649815) (lf 119311441649815)) (lf 2105569) (lf 85763786211344))) (node (node (node (lf 10000375941) (lf 983064) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123407855654) (lf 14496628744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 106994141370981130044981282) (lf 9002920942854914785348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211601)) (node (node (lf 5570207763) (lf 102266661453876) (lf 5570207763) (lf 5570207763)) (node (lf 11953868501719538221060) (lf 7748461254658811691028) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 70926084186193) (lf 3473791)) (node (node (lf 51129237020685) (lf 119860592590926) (lf 51129237020685) (lf 51129237020685)) (node (lf 999912930287337614) (lf 14496006180) (lf 999912930287337614) (lf 999912930287337614)) (lf 9298289549712696230074) (lf 1008913531129298998)) (node (node (lf 2617548809) (lf 655423) (lf 2617548809) (lf 2617548809)) (node (lf 104576584825608357357961290) (lf 14496907306) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522833) (lf 837768490630152208))) (node (node (node (lf 7305658333200028598407) (lf 810733702350274588) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8120639543) (lf 118756651335692) (lf 8120639543) (lf 8120639543)) (node (lf 7315693637) (lf 129755526299716) (lf 7315693637) (lf 7315693637)) (lf 3539287)) (node (node (lf 46732801155093) (lf 1008905279020630068) (lf 46732801155093) (lf 46732801155093)) (node (lf 118211393167559) (lf 108861583835156) (lf 118211393167559) (lf 118211393167559)) (lf 16846315699) (lf 10939662352)) (node (node (lf 990879889489084564) (lf 123159932829786) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 102158438020456222141603906) (lf 13556596772) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 141304224653533) (lf 981894683016511560)) (node (node (lf 11142328850567594852390) (lf 76974940848136) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332555817045) (lf 134152364916786) (lf 53332555817045) (lf 53332555817045)) (lf 3359007) (lf 109959216431120)))) (node (node (node (node (lf 1138821) (lf 927827290380009496) (lf 1138821) (lf 1138821)) (node (lf 31339638579237) (lf 8707610875103090622472) (lf 31339638579237) (lf 31339638579237)) (node (lf 138553297944732) (lf 129754720993336) (lf 138553297944732) (lf 138553297944732)) (lf 3162419)) (node (node (lf 13624270987) (lf 85769960718364) (lf 13624270987) (lf 13624270987)) (node (lf 137451504287914) (lf 828743699055018004) (lf 137451504287914) (lf 137451504287914)) (node (lf 7181262891) (lf 9003002010946742485066) (lf 7181262891) (lf 7181262891)) (lf 3375473)) (node (node (lf 14429905047) (lf 100063075008566) (lf 14429905047) (lf 14429905047)) (node (lf 118760746303684) (lf 134150351650836) (lf 118760746303684) (lf 118760746303684)) (lf 8121147447) (lf 878301993364799516)) (node (node (lf 1318945) (lf 123152819290196) (lf 1318945) (lf 1318945)) (node (lf 12544308438262509879364) (lf 97867675353126) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056431) (lf 1008926174237950042))) (node (node (node (lf 1409359877) (lf 100063074762776) (lf 1409359877) (lf 1409359877)) (node (lf 64325524299813) (lf 972886380290555912) (lf 64325524299813) (lf 64325524299813)) (node (lf 12987084341976450596896) (lf 1098993765584617532) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3547567)) (node (node (lf 5301985295) (lf 15033172014) (lf 5301985295) (lf 5301985295)) (node (lf 17181376672) (lf 91269397528596) (lf 17181376672) (lf 17181376672)) (node (lf 16980484331) (lf 1098997070428012626) (lf 16980484331) (lf 16980484331)) (lf 3506553)) (node (node (lf 12550643867) (lf 13422690376) (lf 12550643867) (lf 12550643867)) (node (lf 1053955576127045770) (lf 990889780730806308) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8389615707) (lf 837768497676632116)) (node (node (lf 1466531) (lf 9932890132) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 129753513033766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3285391) (lf 5637341200))) (node (node (node (lf 1105927) (lf 138546787287064) (lf 1105927) (lf 1105927)) (node (lf 101717107957911) (lf 129751499767816) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876163) (lf 13153992772) (lf 1876163) (lf 1876163)) (lf 3227987)) (node (node (lf 12013707411) (lf 8265042163909842763828) (lf 12013707411) (lf 12013707411)) (node (lf 125907571875973) (lf 909808493555843092) (lf 125907571875973) (lf 125907571875973)) (lf 1657395039200723024) (lf 10938941456)) (node (node (lf 85837127537679366701088780) (lf 138552290541646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 44535523123217) (lf 891820483057057828) (lf 44535523123217) (lf 44535523123217)) (lf 68727329366109) (lf 12483584058)) (node (node (lf 162731479318536) (lf 1098993765584617535) (lf 162731479318536) (lf 162731479318536)) (node (lf 121510733439131) (lf 9002839868166017318962) (lf 121510733439131) (lf 121510733439131)) (lf 3293461) (lf 963869282075574288))) (node (node (node (lf 4899086345) (lf 102265050841116) (lf 4899086345) (lf 4899086345)) (node (lf 66524279119897) (lf 828739302619283468) (lf 66524279119897) (lf 66524279119897)) (node (lf 6778560549) (lf 13288210502) (lf 6778560549) (lf 6778560549)) (lf 3244381)) (node (node (lf 99516339626131) (lf 8265123228703135580212) (lf 99516339626131) (lf 99516339626131)) (node (lf 118210990497927) (lf 945837291111841812) (lf 118210990497927) (lf 118210990497927)) (lf 68727597867093) (lf 89620666875928)) (node (node (lf 270359) (lf 15033303136) (lf 270359) (lf 270359)) (node (lf 133605361377491) (lf 655396) (lf 133605361377491) (lf 133605361377491)) (lf 1153060609606975708) (lf 14631329882)) (node (node (lf 32439284441139) (lf 666607517010395144) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398294557) (lf 1062950674377441336) (lf 51133398294557) (lf 51133398294557)) (lf 3178789) (lf 14630469648)))) (node (node (node (node (lf 1138823) (lf 376856) (lf 1138823) (lf 1138823)) (node (lf 33538661834773) (lf 9002812823478508863496) (lf 33538661834773) (lf 33538661834773)) (node (lf 778331) (lf 909834881834975292) (lf 778331) (lf 778331)) (lf 3359031)) (node (node (lf 7453250302387237781643) (lf 98961684070446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064504349) (lf 909808493555646484) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906726059) (lf 14093533264) (lf 15906726059) (lf 15906726059)) (lf 3506545)) (node (node (lf 10330320810210796666888) (lf 1135007169977909302) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 118760746303624) (lf 11140382756) (lf 118760746303624) (lf 118760746303624)) (lf 16577880247) (lf 107212853379100)) (node (node (lf 2214797329) (lf 8265123247394833252438) (lf 2214797329) (lf 2214797329)) (node (lf 47834326425623) (lf 882796791798988838) (lf 47834326425623) (lf 47834326425623)) (lf 8658067577) (lf 123156241973344))) (node (node (node (lf 2483134469) (lf 109956800512024) (lf 2483134469) (lf 2483134469)) (node (lf 134702591025331) (lf 111059801817096) (lf 134702591025331) (lf 134702591025331)) (node (lf 1013431976714764448) (lf 1098999263142838332) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293509)) (node (node (lf 44531361882121) (lf 123151745450030) (lf 44531361882121) (lf 44531361882121)) (node (lf 614467) (lf 801722101559345172) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 134154512400466) (lf 7584211023) (lf 7584211023)) (lf 3375485)) (node (node (lf 12550627467) (lf 981894675970031688) (lf 12550627467) (lf 12550627467)) (node (lf 44535523139655) (lf 882806686598234148) (lf 44535523139655) (lf 44535523139655)) (lf 16980599019) (lf 98963563118627)) (node (node (lf 1368103) (lf 11409285162) (lf 1368103) (lf 1368103)) (node (lf 123709622509769) (lf 882798990822244394) (lf 123709622509769) (lf 123709622509769)) (lf 3195149) (lf 10469212176))) (node (node (node (lf 10134560903) (lf 123153356161048) (lf 10134560903) (lf 10134560903)) (node (lf 135801968418983) (lf 7231790286609372577804) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 115461874925636) (lf 1892547) (lf 1892547)) (lf 3375445)) (node (node (lf 12013756563) (lf 12080283700) (lf 12013756563) (lf 12013756563)) (node (lf 1026930679425286276) (lf 9932603412) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7718199347) (lf 100066497314832)) (node (node (lf 121506572230805) (lf 917588) (lf 121506572230805) (lf 121506572230805)) (node (lf 62128917192777) (lf 118760409694244) (lf 62128917192777) (lf 62128917192777)) (lf 114852675792889672658419804) (lf 1008908582051905594)) (node (node (lf 12550758539) (lf 15838576735) (lf 12550758539) (lf 12550758539)) (node (lf 138003407855771) (lf 1098976173398392882) (lf 138003407855771) (lf 138003407855771)) (lf 3424537) (lf 900819985864507408))) (node (node (node (lf 109960357789828) (lf 113260167282716) (lf 109960357789828) (lf 109960357789828)) (node (lf 1531963) (lf 9395732492) (lf 1531963) (lf 1531963)) (node (lf 7449927719) (lf 14497136710) (lf 7449927719) (lf 7449927719)) (lf 3408225)) (node (node (lf 98966516703378) (lf 1135006070466281524) (lf 98966516703378) (lf 98966516703378)) (node (lf 8486430125394151096454) (lf 1062930883168305172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 112434676557187077582389300) (lf 102265520603160)) (node (node (lf 778267) (lf 16912449648) (lf 778267) (lf 778267)) (node (lf 1089990970752647314) (lf 990907372917112868) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1056891) (lf 1335416)) (node (node (lf 102816619602099) (lf 9002677715489687502856) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725987057693) (lf 107764488110136) (lf 68725987057693) (lf 68725987057693)) (lf 3326245) (lf 16912449552)))) (node (node (node (node (lf 1204363) (lf 12080021528) (lf 1204363) (lf 1204363)) (node (lf 64324987412501) (lf 990866690986704904) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827035) (lf 1098986069003108412) (lf 1827035) (lf 1827035)) (lf 3522871)) (node (node (lf 1206980094170578948) (lf 1135007169977434158) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1423171021246464028) (lf 990873288056274964) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 16846250155) (lf 134154915053648) (lf 16846250155) (lf 16846250155)) (lf 3309941)) (node (node (lf 10330428900450345582600) (lf 119859250413626) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12175328519692063694914) (lf 93463857414180) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1112522164304265398) (lf 1008895937198424092)) (node (node (lf 15100813469) (lf 1008926171352268890) (lf 15100813469) (lf 15100813469)) (node (lf 119311441748167) (lf 7748542329347709157414) (lf 119311441748167) (lf 119311441748167)) (lf 8658034785) (lf 1135030262339436640))) (node (node (node (lf 4630814725) (lf 14362001432) (lf 4630814725) (lf 4630814725)) (node (lf 134152768102578) (lf 972892977360420872) (lf 134152768102578) (lf 134152768102578)) (node (lf 942181) (lf 909834882237677636) (lf 942181) (lf 942181)) (lf 3162443)) (node (node (lf 10035389081661512728584) (lf 123153356161070) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1663171) (lf 9002812830075578630164) (lf 1663171) (lf 1663171)) (node (lf 16040943823) (lf 16376332404) (lf 16040943823) (lf 16040943823)) (lf 3359103)) (node (node (lf 1286173) (lf 8265123239698251857992) (lf 1286173) (lf 1286173)) (node (lf 113813078204559) (lf 107756703416356) (lf 113813078204559) (lf 113813078204559)) (lf 16846315707) (lf 900827140072210486)) (node (node (lf 126455045701766) (lf 13154115652) (lf 126455045701766) (lf 126455045701766)) (node (lf 123159866687688) (lf 945849385739747370) (lf 123159866687688) (lf 123159866687688)) (lf 3375377) (lf 85769960259600))) (node (node (node (lf 13355835527) (lf 10469359644) (lf 13355835527) (lf 13355835527)) (node (lf 1107986125593821334) (lf 765688905285795852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1597603) (lf 14497120324) (lf 1597603) (lf 1597603)) (lf 3359063)) (node (node (lf 1220629) (lf 12080513076) (lf 1220629) (lf 1220629)) (node (lf 98530627489893313900199942) (lf 8117450179329202356244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16443662515) (lf 13086916624)) (node (node (lf 121506840682637) (lf 123159664394326) (lf 121506840682637) (lf 121506840682637)) (node (lf 12396644407632502259728) (lf 1098986069003108388) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 139105067245789) (lf 1135014320964337722)) (node (node (lf 1941675) (lf 630578717038575624) (lf 1941675) (lf 1941675)) (node (lf 9224371956933029675162) (lf 11946033202) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375389) (lf 12482723856))) (node (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (node (lf 67624059232299) (lf 108861046964236) (lf 67624059232299) (lf 67624059232299)) (node (lf 16577781959) (lf 990902974870585418) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 1237015) (lf 113261912113206) (lf 1237015) (lf 1237015)) (node (lf 44535120453701) (lf 115458653700116) (lf 44535120453701) (lf 44535120453701)) (lf 138554908754148) (lf 119857706909720)) (node (node (lf 1319067) (lf 8043744299713359953998) (lf 1319067) (lf 1319067)) (node (lf 51132995624981) (lf 1769508) (lf 51132995624981) (lf 51132995624981)) (lf 1007711) (lf 117660831105108)) (node (node (lf 133603213631667) (lf 909801896485879816) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839492374438441861148) (lf 12348686392) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3162411) (lf 138546787287056))))) (node (node (node (node (node (lf 155659) (lf 810733698323546136) (lf 155659) (lf 155659)) (node (lf 8929061901273685835922) (lf 6272640657369000624136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138553499295962) (lf 120958627840056) (lf 138553499295962) (lf 138553499295962)) (lf 3457327)) (node (node (lf 10403029131) (lf 927827293198991388) (lf 10403029131) (lf 10403029131)) (node (lf 138001260109979) (lf 747678904554389524) (lf 138001260109979) (lf 138001260109979)) (node (lf 8255283307) (lf 9002956974950468698186) (lf 8255283307) (lf 8255283307)) (lf 3244397)) (node (node (lf 14429642899) (lf 12214796342) (lf 14429642899) (lf 14429642899)) (node (lf 110514274869385) (lf 120956211920916) (lf 110514274869385) (lf 110514274869385)) (lf 138554908639412) (lf 107212853067804)) (node (node (lf 1826971) (lf 981902372551442516) (lf 1826971) (lf 1826971)) (node (lf 51132995510293) (lf 16375513124) (lf 51132995510293) (lf 51132995510293)) (lf 2105591) (lf 1008923977362178134))) (node (node (node (lf 7158066364012550996100) (lf 12214255640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325255864357) (lf 8117450172732132589576) (lf 64325255864357) (lf 64325255864357)) (node (lf 12986944728738600452128) (lf 134148203872316) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309885)) (node (node (lf 1171471) (lf 688174) (lf 1171471) (lf 1171471)) (node (lf 516143) (lf 747678906030800916) (lf 516143) (lf 516143)) (node (lf 1639378441600868458) (lf 1099008059235991632) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3424633)) (node (node (lf 6107389979) (lf 117661166649416) (lf 6107389979) (lf 6107389979)) (node (lf 120410416439435) (lf 97860561813540) (lf 120410416439435) (lf 120410416439435)) (lf 1693423836756623416) (lf 1597486)) (node (node (lf 417827) (lf 747672311309844488) (lf 417827) (lf 417827)) (node (lf 135804116164807) (lf 9002956955159259398182) (lf 135804116164807) (lf 135804116164807)) (lf 3162371) (lf 98959536357392))) (node (node (node (lf 13221601413) (lf 16912449560) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407855638) (lf 120955406614536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 945863679390908484) (lf 1892581) (lf 1892581)) (lf 3244369)) (node (node (lf 5570453523) (lf 837768494254080052) (lf 5570453523) (lf 5570453523)) (node (lf 11953940559313576148996) (lf 101165002326036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13577380161132323242064) (lf 3506559)) (node (node (lf 51131384569877) (lf 123159127523406) (lf 51131384569877) (lf 51131384569877)) (node (lf 1071978770998050958) (lf 120952453562404) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2072701) (lf 100066497790006)) (node (node (lf 3825524745) (lf 778320) (lf 3825524745) (lf 3825524745)) (node (lf 104576584825608357357961242) (lf 134151828045866) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178773) (lf 900818886352863248))) (node (node (node (lf 1122313) (lf 9297969746852769595420) (lf 1122313) (lf 1122313)) (node (lf 66524279136281) (lf 9395535884) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693605) (lf 134153572876356) (lf 7315693605) (lf 7315693605)) (lf 3359067)) (node (node (lf 46732801187861) (lf 98963563380788) (lf 46732801187861) (lf 46732801187861)) (node (lf 127007486189767) (lf 9002902902068126203924) (lf 127007486189767) (lf 127007486189767)) (lf 16309182643) (lf 7516741648)) (node (node (lf 990879889489084556) (lf 14630649946) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 102158438002440724053245970) (lf 115454224498724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 139104664527069) (lf 13826023502)) (node (node (lf 11142328850567594852366) (lf 666607514057605128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725987057755) (lf 101160438956088) (lf 68725987057755) (lf 68725987057755)) (lf 3440927) (lf 13825064976)))) (node (node (node (node (lf 1204357) (lf 85769423388696) (lf 1204357) (lf 1204357)) (node (lf 31339638579221) (lf 93467615510536) (lf 31339638579221) (lf 31339638579221)) (node (lf 138553499295900) (lf 134152767569976) (lf 138553499295900) (lf 138553499295900)) (lf 3227955)) (node (node (lf 11476885643) (lf 1134992876326518812) (lf 11476885643) (lf 11476885643)) (node (lf 137451504287898) (lf 81367887282196) (lf 137451504287898) (lf 137451504287898)) (node (lf 16040960235) (lf 134153975529546) (lf 16040960235) (lf 16040960235)) (lf 3441009)) (node (node (lf 963870385950048390) (lf 8265123229802647207990) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 972888033719779464) (lf 91263491948580) (lf 972888033719779464) (lf 972888033719779464)) (lf 7986798647) (lf 900827138327379996)) (node (node (lf 2214830105) (lf 123153356161108) (lf 2214830105) (lf 2214830105)) (node (lf 12544308438262509879316) (lf 101166210285606) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2023663) (lf 1008926176385433690))) (node (node (node (lf 2483101701) (lf 100063611633688) (lf 2483101701) (lf 2483101701)) (node (lf 64325524299797) (lf 108860778528776) (lf 64325524299797) (lf 64325524299797)) (node (lf 141302345474265) (lf 1769532) (lf 141302345474265) (lf 141302345474265)) (lf 3178821)) (node (node (lf 13892706443) (lf 917550) (lf 13892706443) (lf 13892706443)) (node (lf 1597507) (lf 9002758786880050085908) (lf 1597507) (lf 1597507)) (node (lf 16980484325) (lf 120960372670546) (lf 16980484325) (lf 16980484325)) (lf 3539321)) (node (node (lf 14698127515) (lf 13422755912) (lf 14698127515) (lf 14698127515)) (node (lf 1053962173196812426) (lf 11945787428) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8389615675) (lf 900827139937992756)) (node (node (lf 3557072901) (lf 778276) (lf 3557072901) (lf 3557072901)) (node (lf 9076798002144061571222) (lf 134151559610406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293443) (lf 7516389392))) (node (node (node (lf 4764803079) (lf 981902372551442456) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669491) (lf 134149546344456) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876131) (lf 1098986069003206724) (lf 1876131) (lf 1876131)) (lf 3277139)) (node (node (lf 14161191059) (lf 900818889037381684) (lf 14161191059) (lf 14161191059)) (node (lf 125357748953282) (lf 81369229656084) (lf 125357748953282) (lf 125357748953282)) (lf 1990771) (lf 89620666875920)) (node (node (lf 85837127663781805736280084) (lf 14362001492) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 62128917192783) (lf 909834881834975268) (lf 62128917192783) (lf 62128917192783)) (lf 68727329366077) (lf 13087752250)) (node (node (lf 1400875) (lf 1769567) (lf 1400875) (lf 1400875)) (node (lf 138003542139083) (lf 97861904072754) (lf 138003542139083) (lf 138003542139083)) (lf 3326229) (lf 1008905279020367888))) (node (node (node (lf 4899151881) (lf 109961632350236) (lf 4899151881) (lf 4899151881)) (node (lf 8120639513) (lf 101164465455116) (lf 8120639513) (lf 8120639513)) (node (lf 16443613413) (lf 1098987168514834502) (lf 16443613413) (lf 16443613413)) (lf 3277149)) (node (node (lf 99516339626117) (lf 9298140896832749518900) (lf 99516339626117) (lf 99516339626117)) (node (lf 127008023109831) (lf 118757188567060) (lf 127008023109831) (lf 127008023109831)) (lf 68727597867061) (lf 107212852920344)) (node (node (lf 778273) (lf 15033368672) (lf 778273) (lf 778273)) (node (lf 1089990970954113218) (lf 129749620490276) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1153060609606910172) (lf 15033720928)) (node (node (lf 63225878470707) (lf 7748299118475156291592) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725718605853) (lf 1098979471933276216) (lf 68725718605853) (lf 68725718605853)) (lf 3227941) (lf 15033171984)))) (node (node (node (node (lf 1204359) (lf 123151745138712) (lf 1204359) (lf 1204359)) (node (lf 64325524299827) (lf 972878683709046792) (lf 64325524299827) (lf 64325524299827)) (node (lf 778327) (lf 107757508788284) (lf 778327) (lf 778327)) (lf 3424567)) (node (node (lf 1155085) (lf 1008905279020367918) (lf 1155085) (lf 1155085)) (node (lf 68723570860085) (lf 81369229459476) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040943819) (lf 1098993765584617552) (lf 16040943819) (lf 16040943819)) (lf 3539313)) (node (node (lf 10330428900450345598996) (lf 109963645616186) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 118760746287240) (lf 1098969576328445988) (lf 118760746287240) (lf 118760746287240)) (lf 16577781975) (lf 963859940924637212)) (node (node (lf 6509830169) (lf 981902374564741206) (lf 6509830169) (lf 6509830169)) (node (lf 12617996332616565440534) (lf 7748515307749944885286) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 8658067569) (lf 123158389456992))) (node (node (node (lf 4630618117) (lf 109959216431128) (lf 4630618117) (lf 4630618117)) (node (lf 134702322573461) (lf 118756383260680) (lf 134702322573461) (lf 134702322573461)) (node (lf 1153045214564941984) (lf 15838576700) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3342661)) (node (node (lf 44532435656717) (lf 7516880942) (lf 44532435656717) (lf 44532435656717)) (node (lf 680003) (lf 801722102901522452) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 14765719644) (lf 7584210991) (lf 7584210991)) (lf 3391869)) (node (node (lf 14698111115) (lf 109958679658568) (lf 14698111115) (lf 14698111115)) (node (lf 61028331806795) (lf 101160438923300) (lf 61028331806795) (lf 61028331806795)) (lf 16980599003) (lf 98966986162228)) (node (node (lf 3691372583) (lf 11946156082) (lf 3691372583) (lf 3691372583)) (node (lf 123159866687688) (lf 972885283060613162) (lf 123159866687688) (lf 123159866687688)) (lf 3244301) (lf 85767544340496))) (node (node (node (lf 11208302727) (lf 8053981208) (lf 11208302727) (lf 11208302727)) (node (lf 1107986675685277862) (lf 666609716033650700) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1990891) (lf 8707809066472044118084) (lf 1990891) (lf 1990891)) (lf 3391829)) (node (node (lf 14161240211) (lf 117659824472116) (lf 14161240211) (lf 14161240211)) (node (lf 125357547602052) (lf 1098959680723976212) (lf 125357547602052) (lf 125357547602052)) (lf 16577896691) (lf 102265520603152)) (node (node (lf 121506572230797) (lf 983124) (lf 121506572230797) (lf 121506572230797)) (node (lf 53331750363153) (lf 990899676335603748) (lf 53331750363153) (lf 53331750363153)) (lf 114852675792889672658288700) (lf 1008913531397734458)) (node (node (lf 15772115115) (lf 16375513151) (lf 15772115115) (lf 15772115115)) (node (lf 138003407790235) (lf 882803388868755506) (lf 138003407790235) (lf 138003407790235)) (lf 3473689) (lf 12214255632))) (node (node (node (lf 109960357789828) (lf 10469670940) (lf 109960357789828) (lf 109960357789828)) (node (lf 33539064487979) (lf 1098955282677465100) (lf 33539064487979) (lf 33539064487979)) (node (lf 6912794663) (lf 134153707094086) (lf 6912794663) (lf 6912794663)) (lf 3440993)) (node (node (lf 98966046916740) (lf 102266795671606) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466154191170060422) (lf 1098959680724140052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 112434676543674628493180980) (lf 1335320)) (node (node (lf 188431) (lf 16912449656) (lf 188431) (lf 188431)) (node (lf 8929206034056095482002) (lf 14093533220) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1056887) (lf 1597560)) (node (node (lf 100617462112403) (lf 801715503818375176) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725718556701) (lf 9002893914660080746552) (lf 68725718556701) (lf 68725718556701)) (lf 3375401) (lf 113257751363600)))) (node (node (node (node (lf 1335435) (lf 1008905279020367896) (lf 1335435) (lf 1335435)) (node (lf 33538930286629) (lf 9127297032) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827031) (lf 13288128572) (lf 1827031) (lf 1827031)) (lf 3359035)) (node (node (lf 1206980094371930116) (lf 12482723886) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1423205656064114740) (lf 9932406804) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 15772246187) (lf 14764703824) (lf 15772246187) (lf 15772246187)) (lf 3342709)) (node (node (lf 1269787) (lf 12483166266) (lf 1269787) (lf 1269787)) (node (lf 12175256455500754599946) (lf 118758664650788) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1693423836756623476) (lf 1008913529384468508)) (node (node (lf 1843361) (lf 1135026961187209306) (lf 1843361) (lf 1843361)) (node (lf 135804250415315) (lf 111061815083046) (lf 135804250415315) (lf 135804250415315)) (lf 8657969249) (lf 10939727984))) (node (node (node (lf 9463472261) (lf 14630469656) (lf 9463472261) (lf 9463472261)) (node (lf 134152566751380) (lf 8117513223126915891208) (lf 134152566751380) (lf 134152566751380)) (node (lf 876647) (lf 972888583340376132) (lf 876647) (lf 876647)) (lf 3195211)) (node (node (lf 10035389081661512712200) (lf 8053981230) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1728707) (lf 828743699323617300) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 129757136912476) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 33537051025421) (lf 1135017065582624840) (lf 33537051025421) (lf 33537051025421)) (node (lf 131405532717199) (lf 108856349261860) (lf 131405532717199) (lf 131405532717199)) (lf 16846250203) (lf 13087719478)) (node (node (lf 1035927981061849222) (lf 945864779774967878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15034163400) (lf 11409162282) (lf 15034163400) (lf 15034163400)) (lf 3440913) (lf 98959536537616))) (node (node (node (lf 11208417415) (lf 7379508363183486566428) (lf 11208417415) (lf 11208417415)) (node (lf 1515577) (lf 828739301008506892) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 1098997069488488516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408215)) (node (node (lf 29139004497941) (lf 12080578612) (lf 29139004497941) (lf 29139004497941)) (node (lf 98531217785703672605851654) (lf 107762072190996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577880275) (lf 117658683621392)) (node (node (lf 121506572181645) (lf 14362214486) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728595) (lf 909835981346619428) (lf 1728595) (lf 1728595)) (lf 139105067180253) (lf 13423370312)) (node (node (lf 15906201741) (lf 630578718649188360) (lf 15906201741) (lf 15906201741)) (node (lf 9224371956933029609626) (lf 1098976173398556722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391773) (lf 13422362640))) (node (node (node (lf 2885787659) (lf 10469900316) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550665754) (lf 990868890010124300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781927) (lf 13556645962) (lf 16577781927) (lf 16577781927)) (lf 3539297)) (node (node (lf 3691192343) (lf 12214501430) (lf 3691192343) (lf 3691192343)) (node (lf 40136939708425) (lf 9002956945263654748180) (lf 40136939708425) (lf 40136939708425)) (lf 1135041812513980596) (lf 123156241842200)) (node (node (lf 1319063) (lf 963883578008715342) (lf 1319063) (lf 1319063)) (node (lf 64327135158341) (lf 134154915053604) (lf 64327135158341) (lf 64327135158341)) (lf 974959) (lf 119859854393428)) (node (node (lf 6863008549520194945170) (lf 74772159692808) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 139103322218715) (lf 1098979471933440056) (lf 139103322218715) (lf 139103322218715)) (lf 3244331) (lf 1008926169741606928))))))
set_option maxRecDepth 524288 in
private def p21338 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1e20a83c68733105c1cc4397882e0e5a1cdc41707350c7e15a831e863b0ad418e4369856e0da26b6c413085110962098424884f104c21342d785720b5a16ac2b905a903d620e80f4998f0ae46634d4d835635ba69bc2bf1ad934b60cc8d369a5712346a64d1f857a34aa68bc2bd1a5933e615e8d1699ef0ac467c41b388ce06ca675c2bd1a3d0b8615982e099af011c67b42d385720b4a666c2b919d510862018cd6869710841a543d9883a0f62167c2b9059d0cc615e833086570af41954329857a0ca21a2c42106890d0e2108342869310841a4436f857e0dba0ddc1a9037507060d481c08a0f06ac28341ff835a07fa101c1ad04050dde15f837686e30afc1b841b9835206e217bc2bb05ed0ece20f83b28763107c1d843af883e0eba103c1ad040d08060d68200840b06b410241d98356076217cc2bb05f10bd615d82f4865b0af4196432f857a0cba1bac2bf06e90eae20f83aa875b107c1d643e1883a0f821eec41d07b90f6e20e83da87bf10741ef445d857a333221ac41b086910ce20d8432886f106c21b41bf88ba06fa678c41f19e13606024863e9aff01046b380f09afb19dc2eac6a90ba92cd659a838b167506f624081bc9af70f340c54d7988a613fa331c67d0cc5185e3548616973704b40b04aa995522e6a6bbc161025e101a34ec5cd0d390b5e23882d69aeb015c0318312972f06b429c8533040d0b2615882c895572aac1c1837f15b52aae57c838b18a10dce15f837295532aa4555838b172d2aa61c1837f1551314e1c18c529ae70e2c1c18c549ae3167420b8cb106c2199c33486bf0d7219cc32f842902da0e622f1c62d0bc532c6093853106c20f1a50ec539051910b6209842c85ab010c16a49e98cee1a9e35486a693c7104c0c983f30851277e50f89e5028627ca4edc9df13c6051c0a489da93c727c40a189e293bf27a44ef81451439318e02b8c2d808201c260ec60d0c5d2e9e5848c63070232c21b9c4e706e52e6e5578ba707022e6a41bcad7185a0e0460e437381b20dca3f2c83700d21f926b7c2bd093e117a0dfc455003606fa6b6c0cf06e935ae009801b00e135a602080f31acf005c0384d65883e106c1dc4d6388fe11ec2c941f1834e07c26b0c2bf019e0dca6afc539051d35762d182ac9ab70afc1b9468d808201da302c68d0c09356605481e89aaf14e41484d55825a059a2d9c5b31aa50b1615882c49aa7069403f81d29aa3317417f8c748b6717f42d94d4f8b2e155a2d8c2b5091a16c46a6c1a50106074a6a5c465059518d633886348b9b19c42e64d498c6e173e31585ce9497292c1c4837d1485292e51f83831495351e22884530a893516224844b0a8933562408cd49a87039c0a74d418b4a34fe0cf82ac9a7b169421b4d3b8b4615ba69cc4b7054e02a40f34d378826167c1ad842a8ae702842b9805b004d34d61588465058d34ce231802f1a0931a6231854f095110e62d284388c1b1ac430644398836067c21c4b5b96b611ac2338c6896b72d6c2318b5c9a63118c2328c4e848f0a941234d2f80620b1a0dec1a900c606f2696c089065534ae097812b06551f9e1ad834f0fcd34a635f86048bbf1ae42ef4d278a1a344a692c5350a66117a691c497098134860d481bc9a3f02241964cd58352335268ec537080615ba68dc4b70999346625b81b703d1345e044832e9a2b100c2b8467b8cfa19ea689c2a5036e12dc0f481770491344620e85430b250b4e02482d282d7135c281416982d205f40b542e188ee01441704d0f827a0f04686c5470819342e34385ee9a1300ac05a80989a0f15341c484f68367068401a81b29a0b0684681c22d036510ee2a7843a9a030b1c25486310d0f1a843434cff845a153c27b45ad8b5a1a6c27b4cfd8a36043412c4cfb834206ca31ec63d0d6218ba03ac015001a01d267cc46900760e2c1654cf788b2112c16b4cf5870603140754cf388d608c40d94cf18a3604341d74cef832605ec21485e50d7e19ca676c5f10b971a2c2e54ceb808e0b4a674c1010a16339e08d8ce58a4e33862ec867d0d5903ee15280ff0a1a092429386150d7e1a8a07ac53707b901ee07d800f01e901e603d800b00f112ae20d8438894f0af4670443b895610ec2534ce3891212a2670c49f01260cb22a0c5410519332606580c903150b4615c82d08ae7054c0ac80a10316032466445718ae216142b94cc983520294013815302b23322669c1ad046e334a1a3c421068d337e2c184cd0d7a1a3635f868c99bb1ac431e463985720b5a2d4c5a90c71193e06680f68c7f0ae466e45fd8d6217f22d5c5ab0c7d18ee2d6864e8c2316b430845ab8b5618ea301c2b905a916c619085b10c05337623982d68c87033407c45b18b62190a307c60f0bff1a842ff4cdb819e03e205fc0bf19b319e42e0c6930b81041e083810b004d04160848105004d335e29b812f07b9335603181be8a0f022c0ec45018a0e112c2804cd3819a13741014cd182fe060c0b34ccd825604bc1974bcd830206140b34211979a33341088b4b041a2f525e6cbcd0446082c10f8b30999f1db41b0876a842308441138b26999b33345e6cbcd042e08b45924bcd9676084c5e64ccd96662f2410d8bee999724ac1ad87de9993017c0c54cc7808e0b5a662c04501f127764ee8cc5005600bc5284cc593ba279c01a89da93bb00b4019803913b9) (ReplayFast.packedGroup 6 0x33ea72fc60d0bd938c671886829cbb001c0f94e1188da00f47084613891612a22f4c1f30c2617a272dc44908ae13f272cc5cb0c660b2a716c03f1c59395e007801d0149129668584a48ccb179c3328e008b5716ac1904e5589b6356a729c45703b1179630b85e49ca311442584e4f818e169a726c46f09fa115c2584e4b819a081a724c1011bee391e67081169c17382c30286709c8b11bc2b384fc9c87115c27f4e418016005c07b4e3f802e070271ec07f013138ee24f809303b138e624683209c6f003c31c4e35838238ce00586389c631064056817a8ca319442f94e2f802a0702671c46719f6342c6714e2d80e638ae00a80a49c230b2c70886369c5317b42f985ef19ba16e4343832101320d4c2524e2780b20bda712c0810139388e2398cc689eb17c434584f49c43136c27e4e1f81b2139c1034e1d892612c270dc5f30b72026270cc3c90819385e2868dfd0b3637726a9c48b1aa538562db85ee9c27033c07b42d586160b52708c5f519f5383e26d8d369c1b015c0dc4e0b896e132a704c2a30a5e17aa461c85f11a20a6446144e189ca13822acc52f0ab1381e5618bff04622cda702c4b706b21332701c1390a860f7213fc1230a5e09fa335c19f0cd50b6e2cc83e705b53806080850b073137fe0f584eb047d131e33b86790d4e1a44293857f098d37f613380ff0a1a09226fdc10d076537e60cb811a9bef142c2914df582520582069c0d701a6062a6d8c59d1b23065c6c849a1825a062a4c2c12d0521260e0358db08fef1fdc4d0880306a226123fbc7f706b60d4c4c147f790020d3c3fb4df3809203da6f7cdef0fe537c60968d5e9bdf25bc1ad89729bdb13742814deb824a0fb46a14da58b2e0d6c1f88da49bd30d6c2cf83f31b49379e081851102f6186c123461f8332187c05e4cef88260404677842c9bcb062412e4de380d6046a310c621029d37862c585150a3635841ee4ddf821a0ec26eec61d0d81376e15f82bd07b5375e09681649a97375c08d414b9a96052a6ecc185068d18862f086209baf17542f245e38bc6155a6eac18507bd374e04c8dd18b7618da6e7c04101ed373602382d69b97010465880269b9301046e3ccb100e134066808d6c9b8b010c1684dc385d20d126d5c19301c236ac4f14dc1999203da6dfc12f0802059a6dec44908ae140a0fdc1d503f536ee1da836e9b73065403480bc9b6f1adc1644d2f8b4234ba6dac65d0ce610b20fdc1fb004d36ce094812b004d36c607f811a9b5f04bc0b34dad825a355a6d5cd7d023936a623985029b4f161c2c5856e9b4b365c6964da38a26164a270c4e10b2536860cd8d549b3f01640394d9d893a07626cdc5ed19f502ee05484b70175054614c81509b330fd42cc82da9b2f19e43488d1a9b2b16341484d939a7a132a6c8c42d1b1f35f408d4cd9808e0b4235bc5f50c6d187e66c842c8a1f34a42de44b9820a096a140c54307c1074620783de82a314bc09182a307ea16640c984130ce619d430f85df0d360a0413f814f02a215642ab86b700fe122c26980c3094a1a142fe860d088a07440f8850f097217aa35dc0450149177633385dc8bc7178c35d4d8d80ae34826c5c471059d36266a581149b0f119c0d98d0b0951361617283449b0703840a74d71880210da697c4051a5d182633d86088b83170405e4d598a6e0f7a6a5c5df0ba534f6363842c9a5f067421b46c78cf61a5225dc6c7017907a625d81e89a4f02f436384cc9a0f18ec3194d058a5a0f1a680c69b0ce933fe6968cd9017933ce080811699df16bc3394cb180a601540c540bf86b602fc69646c982f61a0a05dc0bb09961b1e2e286968d8b0b941d846c387ea35b235fc0d909ce081235cc00b002e03e235bc55708c615622b9c0450ae51ace2098cee85630ac468046b18a1635c2354c2651a4d10a62ce84288d43118c683469388d633fa07dc26701f519f620a8cb08b63020c2d84671854e3562335c41b1a7918b61588d4a88570ac46974323807233ca0f3c46b1a09074e15381e6834b06940e941d1834a074215ac2b506450b6e209842a85670acc16d4249854a09220f4c2a703d10c8615a8320848b0a9412241e5854e07920f9c1a703e50b1e15882c685870ac416142cb85620b2a1b3c2b706cd0b7615982dc85bf0acc16f42e385660b8a1b2c2b706c90dae15b836a878b10541e245e78c5a179a30ec62d0c39182e316860a8bf718b42fd45db8c5a176a2e2c62d0b8905ee33e817a8cb319f432c45e18cfa1782315c67d0cd5170e33e85c28bb319f42ec46298c5618a22fac62b0be916ee31585ba8c2718ac30940098ce20022324c6710c9116e633885b88ca319c432846918d261a42303c6930c0d17e634985f88cc31aa4330469b8d721ada334c6b90cd1195e35c86568bd71afc2f545af8d7e16ba333c6bf0ccd197635f865c8c3f1afc30f46158d7e1852345c68b0d3519be345866e8c4b1a2c312466d8d4219b2323c6a10c8d190635086408c471a8431145b78d4216da322c6b30c89111635884448b4f1ac42d3464b8d62192a2c1c6c50b051b0636485828d7b1b042c146838d8e160a340c6c30b0517ae35e8582888b1a0422245e98d0611120bdc5e902f5179e2f5817a8bcb179c0bd45af8bca05ea004c5af0011169e2d380089a0706842318d029adf012431c427f854609fa140c2a30501)) (q (ReplayFast.packedGroup 6 0xa546a14f299afa35b2793c18305250f060cb83c09e4b04b40fa828e8ceb06a40d682568bbf27a42924171831e35b433b86750baa177c0b88116871f0e3c32b865e8d7b382429782990d6a155a310c6690d7909fe13f829902461882757c4bf1d5d3c8e2ca84ed0a453c861ff85009e3f0afc15d83aa9e3b06b415f84e708bd3c6e1178b7e9e2f039478b4f1981ca166c78bc4f1023914a608383b08a4b14a42bb85249e2b04bc1ba4f13836e2aa2468c93f127613c44684d0192ee13c447044f389e6237a2accd010ab137762a48ddc9e230d8464b4f0f9c8e148a786c59d08593c2e086825c8207040c1cc4f099e163c244324f0b81be03844734f0981ca222a783c0590689204606f88109e0b16641f88d6c9e070d841cc4eed81fe099c776809a9e0303fc12346a58a160e6a34dc69b0d493bfe2cf842c9dfb03fc08b4efb8b3e10920a5c18f0296045a77cc3ff07bd35466a88a449def33240874ef58b22163c12e828303153bce28682670a4d364e2cf8d929de30b942604eef8a1a03fc6734eed99c2046a605c5530a9e302a775c13902620dd2774c11b19c2148a773c10d04b53b962cd80fa9dc713b42944bbd86fe2ef2770c17f076105b60bf84aa823b14a435685d9023304740b6811882e305c40a74edf8d7e0972739c0550765027e2ce809e99cb017c73949838a1a33944c14edd8a1a0f0276dc25d04e53b6656f8eb916193b5e28680ff0d913b5602b805504b93b4e2ce8197085939ce12881c093f700b44fd409f9ce610b204dc50d0a4d000604f800101353b46096828e9acb35942934ecf8d4e1a3a0f8c0c303e13b362f586a30a453b2e22584470496296400b82068ae706a42b945e9856e17a234ec3830d39180626a8600887b085421e4de7882e379a677c19719dd0ac623282b09d6f01fc74843c18b2a0f02733c02b1ccd382e25b8e0a930706544c14eb39d6e3aca214c413085134661538d189d93167407d4dbf88da3b22308c03d0c2109fe14c827e9ae306746b84d99833a36fa210c1931b31107620e84209d9300f41634b17962e2a1c1c58b109d430e0c7504ec787920cba346c05906121a326efc51b1bbd3b1626e82350a05091e28682469d8704bc1ee4435833a10d2760cc710602290275fc05d03153af675e835706aa1fc275ec7ef06b225b275dcebb1572084c54d4ebb845608545954eb9870a0e2c5834eb59d6a3acc5144eb59d6e3ad46264eb786060bfc6364eb5860230ea759ca3905fa28ba446c4e1040919b6336864c90232044072888c9437280450882131435200645e80a910013ac624f809308060cba757c4bd08bd3ab60cf84349d57137427e4ea981220f441974ea783360ab2752c59d1bed3a8e1b8844b1c6d3a8601c82310d3907c626981f09b6b16740cb8db51c013a7e6fb865d0d453a7601f8e9b80ae01c274cc0c303e13a5e119864e87870de41e14e9598c60c42749c24b040102fe0cc80be8bd3031c26a85e89d23052404e4e8f849606e2746c20900f53a2e19a8e789cc70a547314dd19ba20272744c0411ace03da743c50d0bd53a161a880ab0c3d3a0e06682049d03167c21386c78d8e132a73fc4dd019a08dc1024e7d8496334a73dc51f1acb1a9c34049d19aca274273cc05108ee0b7a34ec4d10d3a33d273bc1970b3a39d66b68e7393d2149a738c26f19d116b62d686329cdf236c43083e911b139a62388d6e8663024c24f83309cbf13741024e29869e210a34ec69d09ed27f6286890093f3167c1ad8d2d0d431b1c2664653819e0dc22e7c493065117262a1813905210f0620983f109da10a44f4852286d302042448e2886470c8c021804913e50c8e0218029001a1a8472f832306d227f404083c113f239a42e485b701390f060218323028627e21b4c38309a20314249832f07820da432985cf13f239a6117814319e9343e29b83d887870f0c4a84323805206841188e690646011c021804913b50c8e0d08029064611ac118838309a203146874e6d8a2e117a686c49306591a8602180291cbe280c1c184d1018a08c42358a4d036617b42f985f10c961734345836919ea1a8427b83c1027a34345234d0f8bda17cc2f8864b0b9a1a2c1b48cf51a1e13da735c1a1064539a667a85cb0be20c8a732c49f065d397e0218a4e800f011c0218049001611cc23882cd000e397c1c18e649ccf02d404f4e65888e2e1c527800b038a34845d74e5f888e2a7c4f981c51a422ab2684c407025e103a572c12f07c129f604084890641296612581c08ca314e42b543678496080a003c4470016001c1b38cc3170e2a14328822b187119460628029036617cc2e680eb028630e21b3c0c508c200a4268836719762df40d082310ca20c8c1b485f30be20f042e6868b19ea13dc350813d0a8e103465b436780161344062844714b2299c4f2865106ce0e4c17b8a7d124a0c0454046518342194252cca5914062db405a87e894b3134406281a1064617b4325836707260eea003cb0b161a2a7c4f98a591a12001c1c982f715ca2bcc18089249a1308b456a400789a206cc2f685f30c9616e41b380071a122bca328c651064537ee28d8dfa93c3005419646238c4617ba308c035005e2782300c0c7042607cc72f8cfa887b00e413b80c3034a18042fe86110bda07cc21e8cfa9bdb08dc6f64e63853213da730c46d007a) (q (ReplayFast.packedGroup 6 0x275423089d900fa04f426c83fd13a5136620a841309b226ec2a7896b080225c21fec415082615341fe866f0d12076c254848b136901f6026804708e227544ec8419082a029403e80891386122415a8cdd0d0a31a44dd4e27846601ea6dfc00d00e1013602689bc9317104c4c58925076a254a4c5c417129d25ee02289359cae03ca336c3b50871136620a8413080634bc4b243fb883210547df404d93b201343368461135224d44e983850856136431980b50cde26ac1fd81e113a924d6230866d0062341c4e5844b063e34dc4d6838b12690c7e20c84150792270c215862f19ba0c7418f89d50102020c0efc9ab03be26d2026c9d90cda013249ac419082a105c209893512f6261c4c582e5076a0c321fdc41508263f02026c9af1b7e18bc2d486370bea106420b8e6b135a0fec026805905ba27021fdc461007a341c4e580411b7e18cc337862f19ba10542098e2713a60e141fd813d1e91389e227844d0896106420a8041019e34dc01383c900fa0c7c4e14d0786fe0b246838365882a105c268836489b31064209835d09b20b0a336c461088e105420b82fb137a0c0c17e89a9139e270402c8e27073a272c1bf84d106ca18ec319807300520b2a1fcc415082e13441bd83f90cda0d921fcc415082615341bd83f89f8702240134fc18a9a0fe218ec419082a122418e4fbf81020c7a2fdce3b068d072e1ff866a813706dc04d81cb0bf61aba738c19500d239c2732c0931cc93ef640d80690f8d2346037806d0f4d13be46884f3119613bc49c44f389da13ca7ddc4e309be164a7dcc5130b26138c1d94b5386f62d4a5bac37f16e93ede4ac88d509de255a323c18f03221eaa318c83300d21f7a26cc6470c61135e26c84d70b25155629683eb0aa907a614780db0a8614f41b740ad815a07a27dac1b70ce13d762568f5c9f670b94362818906911a9608086a49a7b34f468d4de3832a378a7d7c59f1f5d18162cd80a91a36181468c4fb18b360d6c7d786770cf21a9c348851f099b15fc2664faf83320d6c2164fad88fa164a65ac379070a32d2676c59b099903a667680e89f5701241684fa989360ca257dc59b06aa2bea7d3c47109613e8615d8fa09f0f0e2c6004ea188d63a82358c3e50d61126624c8f8697ef11b45fb4f7b89463dea77cc5371df13c061338f009da314f47684ee78a363b9a7bbcfa5180939ce02c8e729dff3ddc77f4fa596fa3e8e0e18ba89f4311e422f4077801e005c03b4f9f9e3e078a78ecf1d19e13e761728dde9dcb06dc77242d780860b5a7cdc05714853e662c6858f0766060c1ee4f9394f6050c56f4d739ae63e4c65a838116193e4e1bf838b15f935ce56f8d7318cd3b067608f9315453b061bf838b153119167608c948b6b19142da4f979f1a277c5348143153e071455646c78b3e1b1c77d4bab948e2e040e28baa9f2b11ec0dd4f8b9bf60ee27c3c47b09812eb65d68b85038a293271cc0831c7136de0088f868c0309dc3004a6994ce07145344a9d96ea2a741c18b8295532aa40e28f8a98033984236803d1b6d2b162348b8695832b04564837f15891ade73086b71b7d2e3e1208f7104792c56120824b047d071e0e38a031432070c50541c7971e071c0e48b14971f2ce40e28b8e97ef11945c24bf388ce11b46324a4388f63482515ca2b07160e046004a2b97ee0e0c5f949f5945627ac4f7837f13e928ae515838b0702290a515ca2b070628927c9c38116f13e4626984f69f1f134427b4f8d943e2d240e28b929f172e1c6b98a9e9f132d4c548838316b93e1e01181ad1f0b03cc11f4f819f0228e27c1cadf060627ca591cb23038a2e2a7c0cb6d038a2e827b7ca0f1ede2efa7bfca1f18360c0c6124d238676348a7adc4e71eb53df601c89ea9ef711945ad4f798b1a16242b74f778b3e1a827bac3e912a135ee070818f04ce095a2c8c591021a35ec6fd4f738b220dc6069837095f71a8477f4add95f60dfc56e4f71819a03ca7b7c30317713b3e76784c8861f0aec15c830e9edb081c11f41d182660742778c4791de13dae2c8849903b23d3c045818a9b070fdc6c146c38b2a1b0a7b4c2e507653d9e27c823e8c33181c30c4f65807e02927b1c3b307753d861158af69ebf123c2584bc9957e2f2410c8b329ebb12bc22f4f5b81b20dd22b4c3ff0ad13cee0fa8f3b051d3b8677084aa9eb300fc0394f5782fa10da7aac58d0b1215aa7a9c011003e0292715c00b1c552fee0bf825a822328dc0888bfa9ea303b40b0455987ea15627a7c08f1e3d3d365ef821316e13d2e5a18bcf0436309a7a4c0cf01e53d1e1ce83109e8b11e417c4f4385ca0ee27a0c4dd04053cfe64d8a45060231d278fc49903b104460888aee98f7111c79f45299e3e14a21e1cc7b189232441e18c989e7f11242604087810e02140c54f3d8016003405946bd8a161af279dc18304b13c760868f1d04b93ce600e80f29e67099c7994f318b1a163c1b68f308b5f16bc2e84f3787d204943594edd83323b72723ce470a4d3cd602a810e9e6716540c780e109da095a768c1f91da13cc60fc84e8848f091c30d86150cf617643518429022e0e242914f2f836e282a796c5c9081116be09285ae9e57114c22b84c084af03fc2868f0e8213096412b81091a4105c62cc80df07ea05c2793c6771ad938c62c6858f03fa3c9c12e4d4381fe143471841238246) (ReplayFast.packedGroup 6 0x28c0b0463b939e077c1df4369889e116c27e436584ce3ba20efc9cf000618ec0ef83b5009a35c427585810afa05d40b7857b06ca0d141ce836905020f8c2c886490bc7211c418880b10860a646a7869b0a3d0d964e781df009a0ed46b8841106ca0d241d1866b079e164a169c4eb01c20b4c7874591926221bc419891707ee0a642f18d8286cb000c4c184eb0b0205bc0bc857b06760d94437883301c23c3c133866b033e164447c463b839601320efc9cf076a24bc0a7c97306b21fca08ac845125e22044bb814f1241013632089cf0006105402681df068e0d1425e82bb073a0b9418e811512d10c7623986030022117a08ac64d000613ac2c0841502de05e42bd89bd0a3e272c18186ad0702176408a883e83bf01344e7800309d6160420a816f02f215ec20982bd063a0ed417281df0f1a267442883491eb63abc239831100ce18ec774431d939e000c4c1831d073a19bc326431d8006260c18e864d882a24a2320c4bf05de0d2218ec31d06cb0cec337431d937a273c1a4831d08220c0c4e589a907020de44d689d3008210c41b28cc907f70554079431d877e273a026c9cf000613ac2c084150af6104c26d804d03be0c741b5c41512d10c762bd817902de10542c0800309ba13ac18e836b1e1e20fa1b5c26f06d50c7620a80031252137422b83bf063a20fa1b5c25f19fa0994414431d81ba1054070831d04be099c67e8ea710d50c7600184eb0b0210540bc857b0a461ab42ec8de30f72067467c845d02c1077e1da82e510a226746fd88bb1336243c13385230d4634a430a8d12809b000c26d84dd099e105420b89c3136e272c063836b0c9a190418e804d07f6077c4ea498388e60b3a448c5890b0e3eca099c133004d192e20c8413128d13663b7845e8953061419e83e087570eb41d581890b1e0d221fec2671305000e00189ce84ff24a43f6835912cd000e209800304fe0db620a8964863f0d0c1a2858f05bb06241d9400385ba2764254864b000613641a183450b1a06141f0400389520b7418f834309520afc13f80030826190c1b6876f1d5d0c7e32582fb07fa27641828309137a26a42348385063e274a427c53707c1192e13f8413125609fc75e43d986860d142c68dd486d30f641ed858d1bb1053e070814e859b0da40d9428182720a020a7c17502de05e414c814f059a3622254c419082609fc4a343fd84fe192a166c303137109fe13f89d9082a105c166899707fa213c27689991a5e168444880e1130e0b4e12f8d3e859b09fc16e89d9082e12a42d083ff1eae3be213fc3b5135e000c167827f13b2105416989bd07fe0dfc49489cb05fa0b3213fc003076a26bc4ec827f085e0b4a13fc9b5135e0b7400189d9083210540b789bb1ae226fc4a588450eea1ddc440897701c213cc1fb89c10b1e16347578f3106da13a449081eb04fd27061a18347073a0bbc0c2853b07c126fe2768649108d26ee4b484ed12d526d61da89af13b224bc2768930935f0ed449289570c9220ea29fc7e906b2255229dc53b0a7e117a16ec2dd0cd60b744ec841313a626bc4de838512a526be16e89d30006276420989530c720e2402489ac935711ac1bd8551045a3e3a4c3c58102de05e42bd8e468cdf270417e89bc8c9301bc32442d393a60e141c489bd05a626b2324c26f0cdd136617d8305061226a44de89cb006211a468342dd85ba105420b864309b2256a321c4170826257226cc2dd13b20ffc20b84a9929e258c276896085bb000c26c82dd09520cbc00686430c0626f2321c4150826190a254c2dd09b219242548091065d19be2c0816f02f215ec673464985ba1054209843112c912a625483a109b210440c5808d1d8d18ee12f826719fa243a254c2dd09b2276420a832909520dfc4a844a9882a10442098365137e259417e83b512510d961d2833d03150b7626c89d907920f4432482dd064e12a4218842f0802272c1bf83650c7618cc33789cb057a000c208894d130e041c0c5833d067e0ecc7dc8e6c930f276423480290082341c18189a88cdf33dc4d644a993b219241e484a90c950b7616e89d88c930f2400189d90c9219bc4de494d8022008c0794689801a3ce2337cd6f13960e0c4d646498c92192e20989528c93000c1da82cf137913664ec84d9064a0b7620c8413128e0ffc16e894089b3125c24d8003082a104c26c82cf0c870ed44b244d993b210542088441085e26f42c9839f12a212a61bf89ca88831054209896487fb105420b898687f3010c31c42dd929a13b44a542b5806a079a026c419082a020c24682b48007013400189cf05f6112c16e89cb000e0b4216ec2fb05a2371400789a91ab60c04166c39d13810ace00b80f280fb0c2c03c400580861362001c04d13b201f44d5800513a611c44d7800313aa0acc02482cd135a0e2449242b387f2272c20c841305a20acc2f9864906ba02d44d4830b139d0ace0d98e6b0412336c4d6400588e226bc00189d5000a06cc7358209043626b44db80490c8500164d7803508e227542308419082617b42f985ef06d216a432586490d0e270c1ae80b51352010c168847113aa118420c8415082e0c1c4e082b305ba10fc220800509520dac2a38e191395000e01a89d50832105c09e83fd0bda17cc2d485b9013a399c00189a905ba010c4e084d9860e0b421fec0351a0626ea03ec04d08e2)))) (q (q (ReplayFast.packedGroup 6 0xc6c012801301ed0abe22c80250026080c15780f706370afc5f08ab907021d82157c72f04260864568872f0426086c618873d0e5e07b43a58459004a080c22c8025089a004c2828df101f10146187872f08b2009402882031435014650089d9142e11b44ea830f0e5e286c18782bb057e37ec3b182bd146628f451686cb08b20094157824b040a282413a80510eca0d8c1b082c90c5e16a42d3831b1cf1276615f8a3d061e1cbc22c8025057608345088203040a37ec13a87630eca0d843b049d5806200f450049d3896e1c9a4e7c2b9057e272e5558c5f160a0e0465649c38b1615aa4e0c7491bf61e2a427c2bd057e213a3b7c3ff13391be63b786f8937f166c0558353096a349a4dec25303811d9615e82bf0e960a043b247878e8a37ec3c345e78ed6179c3d0cdfb0e7d1e6e0be82ac8f2f1e5c3cd859f0f411e5e2cd859d0f2d26ee5d689b99756154c7c649b78336357238cc70d1bf61c624dac59b1ce1267615e82bf1a1d1c3e38a899d0e1d26662008998935f060c0bf8164935b32a462d837f1971267637782fb00360ae400986d100e601ac4ce89a9144e0e044f849a986fa0de44f5499d85720afc4f78a3f070e28924ccc12f1bb51df605487288e830aec15f80ff02021d046fd877c932f08b45954995825203b40b2498b87ee21f24c3c987045a1be24c3c9871546085c5454987842a08bc59849818aca157c2c943cb87961512247c48f0922164a4bfc2eb0a363c72407cf09101e039c41046498c922a6a21ac15f086925f6076823e92f32d545b983811535256e26d8374927b2fcc5fb8b589267146c13946518b461942487c037058d22ee13b8b8c910f2a7c10a8b2e910b3aac11d487180760b1a435c0a10d11069613b8e5d034921462b38256800f0b4400382ce9097167c1aa8d3c9093066478648298a363c2a406c3c91eb50f3e24d83cf065d1ffe7dd83748f730f3c7d4478d87920dd23b7c21b045a08c455a46f98df208641158bd48df32b5c1098abc8bcb03fc2f28f008def112472146a19c46058234dc0811d21107e20f8da28cdf13841034655889612c2326cdf1051e14f428244cd899a149a2f3c2a501fe179a325c8411c5220e2324cb7b07122dfa122c5391a75079625b81b7048a079230cc4471af1143e09784031a3a07840b342458c32091205ec1b7015212dc338850f0179190e1388ee68c8312dc2cf8faf06b61a82166c467059918ee5158ac08bc709a413788de8bbb3edc2798d008b5f3d6c6fd45918df21bdc013458198f63d7a2bec58f1f36096a2bdc493065d15de77b818a8aeb11b42358c6689b300dc69a44a99cca078a166c035059911066d98160806700cc0a1809c882321dc4ac83f512a50fe600a8dbe8763374c21543a788e238721ccc04701490db60cd816486d704bc0ce840102c90c761f5867c85a7199c32a417987da37ac2ee867c82df15dc2ba836107320f1c08ac6690cbd01362d7811680071064001804d082a0b4c08a841712fa0ed449989810c92212a001c0030cd60452001c003022a105c2bd817902de10642c084eb009a0b4c200831d06d621c44068649110d0dae08a80030af605e40b784190b0213ac026883912820e9c4a5431d876a22144bc8849074e25fa169c439022904de1ff80f4826704dc09941df807e3f0a08ac64b009b273c001804d05a60db40268589082e104c1d8895d063a0e7408a8343064a000c4b7877105a616040b781790af6111c239866f03bd0c761d8804d0b0e162416ec3bf07720b9416e411586d60b4c02680030b0210540b781790af6105c20983b1132a0c7449e82e5022a0db62d184fc863b0ec420a841313360d643ff42d38762104c1b683b1009a16142c4800309b60c741ee8183030a0d242c384170826257416983ae87a70c144c1431d863a190c1d8c5a500990c76026800309b616242c382dd139e10bc16942dd85ba0d22169c2e5077d095e23784b0809b095c1698359009a2552169c9cf009a262a12bc7e9009b0b4c0268415082e095c6b8895a84af013418e82d304ae013400184eb0b0205bc0bc857b082e20f41d3c0e11e1e0d9612f8d40864f09c46a0431d882e21e2169c04d0c8509fe09c8543051d095e026841712c105d618683f90629045627584730622019c3268850809b0454220804d030212ac1da8115082a09fa08ac04d0302000c27585810afa05d40b781790af6095c18e84ab1ae20ed421b83ff13060f8c19383430746344408a85910bc60b4c3da835910fd0c9e0018983067a0f243378dfb126223e4419886f1e6624ba18ec257009a0c741938343064a0af428b851b0822000c26b8413074e136400184eb0b0205bc0bc857b082611cc1888def00ce240c1b28840874f000c20989830cde24aa193c58b074e12a218ec1890822164c18e82e508263af4495431d87660f4c1a142578b1e01340c483410766000c26d82bf076212f425f818109d616040b781790af6095c6b883b5063a19bc419892f10de0384787825f0559095e25e84bf000616040b781790af6104c75e8def03bf24ac275876f0d362102026c00309d616040b781790af6104c320804d03be18ec172834506920af419283270ede21044b7825709b61a6e22f84730622019c326c26f1dd1095e3b7858f057a37ec7cc83b312060f440bf810704ce095c06e80e110fa) (ReplayFast.packedGroup 6 0x148c06e8dfe857b057c04486ba857723941ad87ca857308c4735803901d10a4e01882b0828b29cc6118145159d06fe0d681ab0a860a4a0d1c3e107b614dc207416d88d20b22081c1c11f0101ce1ad80ba80a32aa44fa40258a22040a010c17f0559006e2c6856c802705b415f82bd037e0a0402883ad00e6065c3bb859d0036004c38a8719004239d2009c769037e068c6f881eb075a01cc3bb82470572006c22c8025089a004c15d82bf0a0603dc1018f8b139d0ae60df81a30a723c9439f4247832e167428680ff048d06fe0df874e80a306fc3a782bf057a0a043bb80730b3a0eb40b68051084a1dfc3a087291e6e02a436e40518eee01cc2ce83ad00360ae415d8dab00ce014418883be82db0eb4137877680e7006c3b8404d882a0132010c02107ca0fcc38d40218e3e0fb43c7401b804a006c01080130b220aec15f83370346168403983b502d901ce15d82bf066e37ec0d1877700e610143b486830e7e1b6c3688713082a0a9407f82670c7a0136070804c80e71d7c00d801300e60c7c0d181bf004a113415c874f0ed21b6c19c806b01e60f044d480e113e10f06012801301e61c3a19cc5390b4210146f8819d025a15b46f68164863f0cdc0d182bb057a0afc697831f07810cde0d18d2f066e0ce41e0c7670e261da4012801b0042004c2c880f301c21d8219cc1a30d0634bc3898125066e1dac3b7873d0eee009400d802100260aec15e83450e4e1b6c05382a7032216440808664866f179c3b441a38ef61a0c0d187690eee13b42ca867f08320cdc22c844d09fa0aec15f852d0aaa0f041fb89c90d6a0ce435885ea87ef0aec63741a38ed21ddc276859507ee19fc20c833708b2113427e82bb057a155c0d1872b0e961d1438082671e461a8c6408c6f06721b2a0d1c7690eee13b42ab801b08aa07046a08459089a13f419b83c109121da40df80250572004c15d82bf189e31bc64b8d3117460e040d1847715ee03dc11982090bd22f7a2abc2bb057e37ec31d43f787ee108c33943f78eee0cdc3b4855707e20fdc33b86a70e7e14341328f228aaf155c3bb83370ed20afc15e81bf0eba0a043c983e507ee19dc353872f08b2113427e82bb04ca1d246fd8f110f15155e3bb85570ed11a0e0df82bd057e1d3c140876c8cff0aec15e82bf0c760c7c3b3463b8ed21ddc2ab8769066e116422684fd057e325c2f3c5e7199d10961538728866f1da42f384250006116422684fd0eee0aec15e82bf0ef61db42ca84ed0a5a18ec1b0876b1bf60c7c39f8767075a0a942868267066e3b3231dc0030eee0aec15e82bf18e6273419a8767063e1dcc3b583ad0d06198c70045e7837e0af415f85e6884b116422684fd0eee0ae415e84250aae3112212c1bf057a0afc21285e785021d3a212c459089a13f415f82bd0bce321c15d8c6b05fa322c212876d0ebe0d841da876a884b116422684fd057a179c15f8c8706f2101c21245e78eee155e276877a884b0ae415e82bf1882320c1bf8c8c87ef167421243c1857a320218ec58b0ad906fe3bb85570a5e0a8c15d82bf037e0f044cc87690eda10541fb8dfb0ed60c7431586830ee50fde3b48557037e0f043bb89990eda1cfc28684150b2a14bc15183ad04ce3c8c35185eb13a61dca1e0c025002603cc1fb87070e2a116422685e709fa006c15c8455057e0f0438681c11e250f061fb86ef08b211342f384fd0e2a0f043bb82b9057e09c4137863a8783155c3bb83f70e2a13b422c844d0bce13f401282b900260afc07c8709052e20da0dfc5570eee0aec15f87690ee206fc6fd8763004a006c010801305760afc6fd873f0b22099c1e0467385760afc6fd81bf877206fa2abc5e70ef50fde2f383f70a5e1dea1fbc5e70aae1dec1fb87688aaf179c3bb82bb057e1dec3b48595053213b42ab86b51a521c9c36d87730c7a274c68c87a10bce1ddc3bd87690ed6165427684170d79179e33982bf083a1c4c01086730026213c0c2811f0ede0a8c3bb802500361acc3b886db0b3a064c4f1863d0cfe1bec2c8841305760afc67785e68df70aec15e8351068a1d9a359c673133a0f8c427811f0ede0a8c3bb87810dba1df42ce86b30e821bea310c50b0c4219f2339c6730cd61dcc3b486731a5e1c4c3b687770b360f8c0938531082a0a8c012801b0042004c15d82bd057e274c39386830c5619f43b58dfb063e164439f8767031e350a341c59b05760afc4e986830d63142c28687a10ed5040e1b081028ce71e5c151877705760afc3b487710ee6274c3b686db0d62104c1f285311a5a19cc3b547638a1a1cfa339cdfb0ce63a1c39f476185760af415f8ae915da0cd457147579afa10a2368c18f032a1b42365c2bd057e17ac704852d0d951d2e15d82bf0a1614343c3473d882e10543c1472f8b3a0aec15f85231d4a14344e0471985760afc285850d0e31183e26a860e8e570a9c39546cb8f1e0a043ab463d81521c9a05ec06901790eb6012801b0042004c2c8416d82da0eb20c3c1870b25183e063827703e6183c69545a785fa0cd4487863d14f914162d682c286c704b4145431b98a20df456d430f845a08ac58241bf9ad6014615c82bb1aa201440df82af948a2ea40e28b7c80a329140288271180a07245be405180a20ae462e405196fa0c3c39780510636084c6174051861e014415781c9038a30141258ba88637)) (q (ReplayFast.packedGroup 6 0x142c2cd8cde8aab1fd41f387ec8a9314ec4b2897107d6254a29dc53b07e20f944b543ef87d225c44b283ef10f90fa61f4888307ce21ea29dc95907ce25421f4c3e907ea25aa291c52307e63dd2291c87b07ca21da20dc37509b614cc2b642c98836168429c8418804309c41648f3b04b216140104511807e371a287c1bd1bbd13fe23483850a9a16b431644cb8b92081a25dc2f71d6912e60308ebe82c70b6c0b1447796960874593445f8162009a22dc0a30142041a220c35b033233fa212c5370ad510860ca806b097633b220cc4791f59104e20c80248027004c7ae41df8026077a1e0c0130a7504ce0098132875b004c2204399802636ca1b4c013097107ee00981fa8673004c75742db8026372a13ec0130ae509ee0098d24820b004c08241078026041a013c013004d09e6009845e84db2c8c5074171832605c20f6c4650b4d07960cb884a835711b4562419181120e62001c003138d05ee1528ed682e316642ac413f84da3c5a093c29b02e103e61378f1881e3165477140bb854a379a039c1291ea1007e00f8338804701a405c401f85b602ec03989b704be168c0cd850f0032004400f833700e2008c07883c10da903c639284b7054e06dc07886e10d9a1ba420a85311c2d03c639281b7096e19c430387750e4a12dc153859b0a1a05ec07c82790b05008e00c801100e21c9415386e50f221c0c3a3879f0152105409381950bca09dc209401f817601cc4db825f0b46066c2878725054e06b40d480f1003e1b943c880a9082a049c011874710521e243818101032a01a46a540238e4a06b40d4813e803f02ec03985a30336143c0788725035a06a400f86e10a62008c36a813f83da09ea011c0730176168c0cd850f0dc2105439284b7136e097c15381ad035220a436f86e90a16166c6b2401f8032004403883ad0046006400f80110b2103e6286813f01f205ee39280030c0904fe392827d03c903e6286859b0e4a12dc15386c10c3a182c35440f181f21b4a039c71100e606b40d580bb143a1c940d480f10dae109423b82950da60c9c36a81b711762e2a078c339027e03c414a80f98032004403883ad0de103c605d81ad0356287409f80731a82097c0c8802303520044396875901f21cec414875301e21bd43ad850b0202261c06f859b09d63c3a07cc0bb035a06ac50e872d0e4a008c0d48011036e1d4407c80e7150e084c552413f80e6350412f81910e4a02a40d681ab01762874153801903520044193807106d21cec3ad86f50a1a06dc03480ff0492269c30d85c302f604fc05c4369803200440398071064e0da41e0c6f3075b01a41e04369875a09dc1b444138e4a06a40d581b700d2281a1b4c019002201c439281a903560da40db8a06875b1c940d681a904f706dc5c64073835a06ac05d8a1d0e4a0a9c0d4842106720eb403987550e3a1b8c13d8277032206dc05489b10f32179437f4073882601cc1ad86d88827116c20983ad067210840d681ab0176287439282a70eb21b9413d827701521e7c2f2870280e701cc0d5855480e7167c39284b708b60ce42518e810db21c440a48072875b132c19c81ad035602ec50e87550e3a1d0c14a83ad0e65132e19c81ad035602ec50e84cb09fe1d643a382950e6e0eb613883ac89ff167c2658339035a06ac05d8a1d0e4a13fc36a835b037d13fe00c81a9002201c427f86d7052a071c13886d289ff0d6c0d48f80899706b40d4870b0e4220a42cf86ed0e461b3c738871688b706640c986ce875b02ec0d683ad0475113629b8d3a884306ac00c801100e2283c1b4c1a903562c8a16dc1ad035602ec50e874c857f388c11f40bb8e4a0da428880bb0dd619043d141bf9b2e3eba05dc42506d214440d480bb0dca066416d8791037e1d6423b82bf0aa60a641f18bad0e4207841f042db83320f9c15fc599035a06a40d58477038e0afc39b829705361d641b18720857f097c138879f0e061d1c15f8f26817710941b485110e4a06a405d8477038e148c13886d50dd21b340db8ec881771c942cc81a903320d6c6cb8d2d08420b6c1f1844d012e26e405d444d8e4a02a425b81ab03c6128c26586950b8636e437e86ed07c3066c6d743698ef20ce41f0844d064e0da439282a70352116c37286cd0dd21b5425b8597036e14346fe8baf1366377222dc725054e06a405480690e061c1437984b70b2e06dc2868d19175e26cc30385490b0511361f0845b089e13fc29180690de206b401180110899148e0d681ab0da60a5c14d86d706c61b3a1f0c019002201c439281ad0352148c1f08a031416284c0db82130daa0c9c36945238e4a06b40d48a031416284c0db82130de60c9c37843e1803200440388d4108b606b4011844f03520f8413984ff1052113439b88df0b2e39c439843e1864e0f8429145559ea6078a291c3691b6d0f861f08523078306b40d583c08a471c940d48f2f0e75144637186ff00d21e743cc86e3003200443ca859700e21bfc0ca81a9038e097c39281ad19d2282c3c281b710521d0a23bc1a91f1911665948b37041e2a5a22aca6913c9113607b8986884b006400880708833045433e43f780d204621f0c1ad03560d8a1e0ca0f04ee284a1d6c9b712990ce600c81a9002201c47c641bf827206fa19bc2711d4d0c7e0c986c28593162c2c3879b051d0afe28680ff0baa185c35381171e02) (q (ReplayFast.packedGroup 6 0x37ea361c7110d860e2438949998b42140240cc26f10311e3676384570f190f561ea867290a33d04068c0d501a2062a417c707065d0986130882e8def21442b386f68f2b3b644cc8794938320d446580df10e5015e02b86ff1b1a3e6c4d087638b461d8a444cf2b09ad1c1e24b8706906f222c3db835b11110d461a888368fcf037c08c404d820201321a8c7e70fe20d444a4434f91a623741a788da937b085c1168b28937304640cb8f2893671bdc12b49b1868a0d0c0c081891ed51bc64d386f09033099440c49a98f56210c1ad8840934f23743e4835b11b526862238e50933b3a84577484b807a212a4ccced91d720e1c6604981984629fc0a18af092ff06f41864965880605a24a6c2831177394c103489f8772203667e880d1bf522361fc852890f73174581838b1979213e708873f806e1cfa425c0350072295241bc7ef128e0d4c4b64817825a1dd23d3c7a71c751ffe732827f1c751eb62c7858d09d20ce23d3c27f06611e8e4a987e906b625523d0c6b7070a2dfa3cfcc190d6e2d123cecc5b0d6e2dea3cdcc490d6e2da23ccc33906911e5e43f8875069e21f23cacc67071231823c9c6b71d81195622b86548efb003c6b346498c921adc3be47918f2208ac1098aba8f232f4c10c8ad48de31bc446b810110391e3e6008c5c8f1705fc0b043b186060ec2123c267048d0eb600f83ac85fb0bf42d5453d88ce184a0fcc53d03f11c8e2cd87228d83168c360474b89ca1d2a3c4c3c908920cbc00e844b06e9193623f8592809b063c026409b84ca026a263c59b098d07a6096864c826304c40f4478792fe377a0bcc29502f107ee0d681fa8f0b22cc42e8299113d1e0e115822d15911e06059818a8eff254c4a083510fd11df662d8c5f07122b6a3bdcb4f16222d345a885ab16351b7636e8e06824f254c41d8877024e2562389c37d0e26316233ac4e71dd61afa1b4c67506d107e60fc828c8ef33aec5688b4504322f423bbc571084a10223bac08f03b11c465d3871118a61b0a3b9c4230ee519ce06986728ee710441f883f31105107e20f859282e30a640b8477196522d9c5b08b1d0c1e2d0a195c09106551dbe02f8d208edb136c11f4545825e15123b5c59d09e2177c4f14769837a0aba3b3c1bd06211d960de81c68ec714dc2c944df9eb6137c1ba476181da03bc0134545830e04b42a2475f97d62d240e48a1e8ebb2d245f581c317251d6e2f481ba8eb320a43aac1bd1bf5143e28788288ea707145cf475182660f6a04ac183012a04123a7c23f0e9b0dcc4e5474b850e03541034749852204c4368828c8e0b1c140c54747840e08ea3a2c23f1736081a3a1c817036e20aa376c6070dd9148e291896512a60fb443e474189ae13f2399c73311411cfe01d8a508e7b145c241473b83862eba282c1ab0a091cde223845309f916ae2468083066a16ac7454733836e23e2398c01f004d1cbe2698b708e5b1024212840e8e5701941cc472989ae138411f46f191be20746d888da8dbb1bc436e822715ed1c9e28a825c8e4b166c29347238b3a16544d1472188d211b47bd8b888e3f2f1c71c8c8e8a8b123c2a24705802a1c1230ec61d1ab50cf619e818a8e071c0c46f471d80be06e238dce3f04051c6628a85928e2f17a40e0471587162a7a389c3870d851c46361838b174d1c3e06d8026883f107c28b827887eb0fd4430470d8c3a1c2e0698d5a8e13106417a45158a32145413c43df82660f7a383c49b0b251c1600e810e8177049405d4703904223ac6da88f08e03022c05941f194a629c453b8a6b03e20e2c60e816c8dff11fc4de46fd8742068c20446fb830a06040b246f996da2d641818a028deb05740ab818a8de70ccc25342bb8576239a378c6dd152d1bbe3f987e909da1fd2376c10f03151bae5f78231157d1b5636a8c268dd32d0419a8b3e8dcb092c66a422984522d2a371c0cd004d1b860298f068dbf1b7c37087a701ce1e92370c0e101ca1ec236fc7ad0f96037c3db45b38b6638f21eec13307b91b76112822916e11b6e2a98551194d1b667018e3a8daf0a0c0f146d584622b3a369c23118611b46270820287ab0f540c343c187820f7a144c28903b11b3e29b813a8b3302042cc420d8d9e08941068ab68d9f2b0c10c8bca826b04d409880268d9b17247ad4477944202d461341f58df211dc547402183ea008202fc05f00b6062a25ec1851a3e117425e8348876300c41d8421d843a07c2365c01d01ed1b0e36186cb15fe0e1456c46cb86f20dec57046c395ba2c22360c5390ad91af6047818a8d6b09bc29246b383362e6a358c2311f0d1a0e196832b09360f7225cc9d1097119fe4e88dc68a232744288441993a210620b1c9d102c5123e4e8848e8ce727443ff466f93a226022bbc9d10aed19964e88dc08c7b2744337437193a20dc231dc9d11f7118b64e8888c810f2744043461d93a23eea26bc9d109ad13864e884e08c3727444d040d393a2034a16dc9d105b5182e4e88dc88c0f274465845e993a2358a13ec9d104f9164e4e88592831727440c545e7807e01c22f2c9d109720bd226fc45309be363412e4321887e0c822d3c443056116660d980351c3516466c7842889ab02ac22041f389aa07ca18fc4530a0505460a8831e8b07092c1394573818a00ec0758d4905890ec605a83b08ab311ac10d8f9089ef13dc2218c688aaf) (ReplayFast.packedGroup 6 0x35441d789ac8c7720ec4728895057618ec4734649855e092c21e41e580f6192446889db100e216c43181e510c919ce2e486be8c77365c76941af835e18ea320c1bd049637ec0fa863d819e01ec07b8167025e2f340058a430ce506be5d58f8d035e15445c3463b93221ff445c8641132518ce0dd871d0e9617a2307c38506f22de202bca05042e27da019c03300ae0aa415584371c8a159c32a460591c2218414c88c48b572a7c1178b868aab2dcc58f8b630c1e2caa019c0570872015c03c83b500660c9c033825f0aaa237c2b9c81d0f92235c46e81950b3633a22aac05700f20ed401983271d1207d41b98d7309cf20ec0d5c95712aa1fa44da894e8067015c21c82ab00f2015c184866b04e62804104866b1c1a0fe43be82fb03ba078411f839f0aaa151c0e5857b00661e4c0d584e68aab18f435985c908190b0e795872883632d0471c8b18835f08b466081af0362319c16186370b762a1475b8bc68a2708b41158ab315ce2bac2d58aae858b305c5da8bd7058a30f215ac6b718c2319c60d8a7b056a15440a485f105fb189415042c58c1e311a0d5c77b0356213c16286370c6618a434582a105fa2dc47c78b6689cf27645a140338d6e319c60d846b0065137e4de8f4c887b10f426f8217132d137e5f1821316fd10f66188bd104362d121e2c58b0b1e107a18dc0d10405015e02b811985f601e202bc079023209c408c81dd0efa015c4bf81dd02321df402b8e8900ce097c18d846f1d8a20a43bc86f08637077408c877d00ae0c6c4d3879a863707743be80571d121b543d183511f3a0c6a02bc3b909be1c44086851b00ae172476f4119823201e21d7c7a118be0dec628439f8d9a387a18dc74d03e90c6645387e911fe255c302895482330c6408c827304121e6a18cc119063230b402c830c863304643be82730552007c0ee81e1061a0c6418d813d02d205840c1839f05d60ebc512851300250e7e10483c50e9e0e7c4bc43c598ba1adc54d857316e50c6600f81dd0632172470f823f08de136c7108e5505d6004a18dc30d03ba078418d838185ca0d4218dc2090f3e0e043a7897906360e7e11a846f0ace1adc70e843d176e123461f4381906e317435b8a1714c904661398209023228821afc6b7070a2dc218ccf5b0eda0dd212bc6b707022d9a08cc3f904e60ee41848e0d05560464273823504ae11bc00f839f09b63884247855b083e0ce41a84257803e0c6423782571c8a13f40098f990e790c662378e4d003e3d9c1a8857b144d0466139820907f21df41dc830905560aa400f825f05b635a41198c2d030606140968155025e010406e83f9003e077425181191a6e041c2c7834906a104663be806708a6115c289863b076612cc260835f08361b8418c87f9078a155408c882d10ae216476e87ae823304640cb85d50cee3c144d2899f0ccf0f94214455586b6167c2aa8c6113721adc3d48b2d164209dc5a343c5878a046442988550e8620ac28689ea878b174433387fb1336268c1f5852d07891fee2eb86910ba234a43fd872309911fee48888bd100234623fcc83b023217446948615116a1fe43fd88b71f6a24323fcc9cd06b61fe44dc48b59216263c45a86a91319139e139823f0efa077427384cb06ea2842273c23f09ce28466b987a28dab1b545088b71045e2a5a539c10d0a3629cc6fd46cf837617a429c81bb03721c742f48015002e1b3a4c5c1c917011dce3b9898b12e12b065da8bbd17811af604586bc957f03343164abd981630442a88c08957709fc2034ab982be1aea55ac50d1ced2ac628a8bfa812b062404a47f98aaa1fe2555c5e3103a09ac4224aa98b3a3a12553c22f0d392a960cc81930f49147e351851e84c3098440c49fd8a1627f21e7c015079d2a2672b8cc486d3028c0508368950f021c05244a588ce129467d4a7f847a392c1204a7d81da09f234ec54f0d3929e642187ab06a620e2132c265104d0bb62f4876e80cb0bb40324a7796721adc5fa4a7387aa062a181cc9b148a0c0c62e4a53980a294c5be426384c6241a538cd5d02fa355a535c59308321472531c0150276017a159c00b056529760bf8d5c94b711946064a5581a2081a4dfc069032a26fa529c1c9148928fe25b8d928dd71bac5994a3d81a20812130c5e304d60982519c343068a163c6f24a2d944a103a515cf931835289e19c83428c7b18f4103844b1ebd28966bb81689443313450ec6b716d90bf650d8a1d02862b7c54a8a9305fa2a2250eca6314f6297417e8a609437296c0a18a868f3b1c441dc44df821a137c388443d98322f645db8a7915b601fc21e431b8f3a25e435b831a942f050c54d4599984229d42cc8b4884332f3c10c8ace93972d9c1c08a9680671adc4e58e1514f62b7c01980811885095e22b84f904ad28461168f608dab1b545a14a0986a2326a3c9c7931f11281e62586b716d528066b489f58082056c0aa867e93d707342fc86ab0e491cbe3978b2893c71adc5b3837f16e127664ec86b7182630545c885ab1761276659f8b19167a2c3c17e8b4093ab2ac45538acb0b562b324c3c0e701ca202a0fac98703e9274e5ec8c51187e183c5db49d18a8a05824e7c791169127362cf85971321272e4258cfa939315842ad87188f17060c3c548199032237a4e3c5af07711c4e1028f2b0c59041e08383af06120eca388ccf10612))))) (q (q (q (ReplayFast.packedGroup 6 0x24b4497892b1f621f7a1eac02507aa3932213c143153d0f56012856707aa104e33583be87ab00942b0855b0ace00cc00f83110832004c44482e5079719ac1dc42ef85de1cf21c0c5e900250d7623788291bf6136c7108013095a11ec4e440bd832a02f2145cf8d0dc22e1a0d7c7c706b623320d5c07b0095014626f8f4a804b0144012827280a30144019830300a210e40128051035632f427781af0356009402882ab07c600cc00f84af095a157c38c84b30c92233c3e389f9119907c60ad8155031501460d583bb0356090c01281af006607740f0810d0a360d74218842f0796014420089a10caa0a2c19e8d3702aa15ec1d9818b0bca06f4199834110522afc13a81f11ede17742d88c8e83e319544d084ef03e10a2e32a851b091e07840b08b9b1bea27440c2845d040a16041a281bd105107c620084231a6e05541d985e5037a0ccc1c08f8080a301ec0f88eb5037a0e747bf84551f020144378883b028601bc4f941f189de07c41d981bd1f1a0144465893b053621ca0f8c9dd051619cc0fa87c7118607c21e5c51b035e0d74217848f086204340d580250066007c0ee84af0abe10141ff866f00f60f2c1d981bd1f4238c41ea8f7f1f02014437888d5052a24621eac05112490f2e145867310520bb452180d714c50d761df81ab83561d0a0f8c47703e10cf600686ca83570d7441d8033067a3e043d183b503550d7601981dd035e009419e831105520bec0f0825f08aa3e041ae83b50796014433981f511be15cc05a87c88797108c7c0807b02aa34bc25c89a105f20ccc2ee83818056293a1aec33d00663e04188838107710d361dc88290ce637ea19ec0330ecd0b2e2f484c0856b094c0de81b507c6077425183b9055637ec247828b0596164c2f484b3056a237c19e882111e222643e88197084e1824338433d8d8e166c44b8e0b0f9d0b2e2af84e3079500960d7803305520aac1388025055e02660dd8f9507aa11fc3374025804a09c4104803303c2128c12f8099107615dc37c806f0c2215d467d85f30c6a0b2c5144099855600941dd84e90746123c1d2839d055209c40f281af077e082401981dd03c235cc20986f91ede18442ba8cfb0bda17cc66e85b9067a115403f86f90c223e0404c806d069a38e451a433d9d520cf41ae4577914624dc49c88fb096e14343b844e9804a00cc154827105560eec0f28eb508250d762e7835d1a19104e3998631141500960198025062d0d766cc868883f32d445ca81c5144500ae5348b23005602d41ae85b51c79009630083b5004a139c32a8033062206f413882a9035e0774251825f082616342c0834105d21c2c7c68d73046615dc146815503f1104e15589a104e2195428e848f09620aa40d781dd03c2164c209840113a235141198362882706bc0de827100660774251825f081a17247c681f98f0a104c0fc884310fe2414799897483f312dc0fc44139242220414c897683f327f43b840258c020ed427382ab00660c440d7855f0c0234bc3a7801f0832004c1ff83b5055200942c783411ee613a41198d72804b077400f803306220aac0d7855f0832004c0fc860107fe0ed413883e30946097c33785090ef600944af8905123e104c4b340258b36149c3b886ad096e198c454889b004a22aa3bdc92112c225a420989068ee3166c76787248edb1f5c3ee87ed08261faa3a7c419095a13043a7460180660c4417d82ab035e0ee41d1839d05ca0bac24784c10cde164c13882a9041206bc01981dd03c228b43dc823306320d44300474f895a12bc00f8419083e004c17c82b305851d3675e81bd1f0102ee43b88a70fd2254447f894f0c8e02a405d474b946207145ce44f588d613d467d474380660c5a300cac113c61dc45eb8c17188e18442ba86008e73326464e838518911cd600f84af04f615b2143c18b050e28f2082c10504b91bc644583590f6d18f64a2896706a61fb2307c60f0c791b86109822d17c9183e30786e0835f19ac0d746c3996a1b0a370cb5316b91b0e62a837b18cd190641280690fa918f65c18b7516ad0dfe6608c6106fe32ba1f3c8e907ce238a31dc3e507e223ba316c8d907ca236a2a2c83500d21f8a145c5c91eb60a2a1d7c8db07e62182145c28d0516138c77542b58496348472081f4835f00cc0ee81e105520aac0d7820904e20ad418c862d047e1514256856d0a6614dc69b89ad075e148c75e816708ba0f0a2a2c2af07ab06ec38e81b91f2a11fc31984530a8a002c00b8f84856b06bc138820905560aa401981e107720efc17d81e5056a0f52316c233073e1b0a15acbab056a2e1c1c28b5887ab06bc13883198f460c620f2c1bd03761c747ca847f030606141ea83b2835f06bc46f82ab055200cc0f0862d03ca2394473859f0c7518b613981af05560aa4019801f03ba07841dc83bf021a146c31684af0ada09ec29b82eb138e0ecc414863d0f2a2352316c27307720efc46f82a90caa1c8c31d862d0ece20a2316c6730d9a01ec36141af85560aa401981dd03c209cc0d7864904e60ee41df851b0c8220a424786730d8637ec03d80cd1de2355431646738ce63d6a366c1691aaa3a0a0d7c2730066192413982ab055200cc00f81dd03c20ee41df810d0a36190417d825d035e12bc2b6827b0a6e0bac4e3415191e2219439c88f5118e1cd40a841e583ca0abc0b481bd0c7a) (ReplayFast.packedGroup 6 0x3a9c2c38585103219cc0844171800a00cc32a80bb04223a0c0ee89850b0a3a9a05dcd41017505460a8814102e208a454741718446088455141518dd61e0c59d822f151902ee002803303c2066c5124033800a12bc019802506ae18e400585a303c205a42af802505ae10140cd8df50f1607746d684af095a007c13985150e32290c12e8713005300a41574033936e0012015c587078900a625784ad02d225943c5856507723d6c1e28f68803700dc6e84005805607740f081d1017637bc4d3801b0caa00140128357055611c40fa84b11ebe150439e400593420d440148471074e19bc2778005038d00a613582271b1a29bc3ae82970b92102c60383e9029221f200dc1d1005602ec4d3835103ba168c25684af0052357400d821102fa05fc2af8d570066071c0de84ef0eb6227c18a4033803e1df401981fe817707440ee802b017611c40c6865509623d7c0f583570556150439e81f50946236c12f88df02e20544216884883d702ec0e8802b094639a45fe86dd0bc6236c55281ea831b02ec23881d10056128c0148d5d031a35bc0f5cbfd0dba178c18781ea817702ec15a89a1004a074435c8d7f064502ee15a802503a2077401582fb094602ec2e4840b0dba0b9a05dc6d511b602ec0cc8170864734840e342b5804a074401584a31aba063415a86d5017507ae2f181eb10a902ee17d88db061e178c05d430f904228fc40942b580f6074601582b5004a00a413882ab08e2268432a84b1091e14740e8835105ca19ba0e8c02b056a00a413889a1004a06ec0e8830b1f01074601582b500521954138802508e20d5c11f81dd03a21cca165c76506250ad61208e691ad2089e3b381c683d709bc420419386a23e020a0c225043e089c56b404d9aea0702015c4a3005616946a0825f004a0d5c23884b1091e013413986f10a3607d40a0404d8b4a350401284710962123c32a89a104e219b428e402b805610e2019c57d0e3100ae25784ad08460bec251801f076a00cc6a0832704be00941ab81dd03c20c2c31c8305001a19ac0e582cb0af6050436a802b0fd2064c3f9402b809a0d4c273898713aa144c01589e6832713c44c38aa30a262b5a026c87f115e25544b3895f10860a9c054804c8283237c304881d00d215ca05dcac317fe2cdc3588bf0806700cc6a0402980520d5c01284710176269c0fa8141060a18e4005800f06ce07741a6414186ae00a405d80b7134d02ee0148357004a128c12f803301760c2c36a88df11b63e042ce819310920ebc46a84c7056a203c57840bb806600a42568357004a11c4251825f017602dc46f88db0b3a064c4248677098e198438188eb10421a941ca80691b2102ee3c38ddf0dca143a05bc6c3061e3c6c54d403384e600a62d184ad06ae0094238825f04e200cc0cf81e103ba1b3c31c823f001a003c014804303d60e7c5cb856d07c60ffc19780b708720ed422a8141048e2c8c05a848d0b6609d43b680ba848f010c1918a408283010c5b2874b0ea60c8a05bc471033e18e42d180430d9e3e02019c357016e168c39a84530d8209c401284710df208fa00dc0330b46006c1a840b78b46157c1f18271095a0d5c00f802508e2128c12f874905ae0ee411f8dcd0c72107c0f5800b09661c5c7c08def08aa3e3412384c9016e05042da42479bde091c18c44c98b361dc4264850d0d2a19ec6b68902848f25b4482824710851d2601284710c72157c13885a3004a002c0218717055d085e10b8f8c8e8b362c01244cb86860d142c4861083a30e9c7d3840b0caa12440e884ca8e872b4c5a3823118691cf637882008e671be42e4852319311be671b82068a8312442a087490de3093c24746d3930a3cb2365cb69193a267464846c395a21b4c5a243579cd200920d7c357035e233a2e7c6c307120dec57644ef837a13ba1cdc50b02023a7c1cd41458b9e0512363c6c319260e0c57846c395ee325c1be8ca08ca72c0465c838319510f06329812f078119ce4c28e828cdf007c32a8e1d144e0d421b3c36708a62962331c0af0691049e09388d486af198c3e8835711e1198e1ac83550f9d077e05781df068912ae0c084aa8c93007c72b81de8b6316c40b44611830210da304c8df0fa21f343df84b70a161dc20b8c7cf0fa61ec40b887c48b6b16d43d2434d869a09ca300ce3b1361179602e80b28b9f051c0a48a56843308641158213156d16d63de87bb156a1eca216c4c711bd064e3e884c70f62064c3e743af875e235214dc19b0759064e0c9842c852f0a6c14b437f8d860dfa165c1bd1a5e1684218855f0d9e0bb428a81851d520d1416545b181ee032c0b34581806200ec4f3457783e20aca1c0c55b0ac213e41c045758ac21556444850289df0d141a180b114850f066b0865308a60f02274c05f04a21e0226fc1850302058223fc24d049e0a1c0c3818a88f708b4145ca4f038a2eba10bc28b0dc2085c597445f842a2a5a1a5c1b91f2a016c1a5429791060a5c436443386760c4214dc29b052a248a039c0730e890b2e1658592815f02bc22f43d59d7a332c496431d8daa3a0c02842e79cde281a00dc01b0e6a1d8c1738343069202bc2bd401b8b12006a019c58706390096012803303ba0f54219846f0a0208247108ec50606387423bc79f0aaa1adc4e9443380660f5418b80250ace158421984770e9a354223bc43309d6)) (q (ReplayFast.packedGroup 6 0x82430c4505805e00e44f644e183b62f121d7c3af16b110463b9841085bf020c16f43219eb238b402980550de90b7e66e85a9009e0cd419082de834f069c72744d782be15c20eecd6903ba01e400281e3099305640a9851083bb07740ed83f913ea26dc0f18da11cb607621c3cabd17de2fa42a68bec8187030c0a383870076396407544c786820c3225fc01f01a2081418d81351b2912c643f888110ba21a42cd809a83db2a545498aa103da2942257ca1b161d0c6e270831a895b397c0a844ab84be1d721e9c2a307a5094e2c585870bd2094a248c587049e1b421f6c2a307da0f4a20ac57f0e490f4e29884150c410ae61ac8a38853328bc0e48bf8813b01fc2ff85b70d0e354c04e82990c25096e2458489177505561b48cd104b5040e00f845b0f1500960268025136d013602680fb800a362a026c0fb009a11cc246404d82aa03ec239801f02d2137c31c81e30016003400780431d620ae402683d302050d1e10983b882071e2c4b28d2f0772256c1d98dfb0a2e0d44081404d81f605540b4856303c611cc31c800d068e007c26f89831d620ae44b2800f12b6010c005855d1a5e0c5420c82f904f233c40eb804d092a3e021a3c4dd09ae37c478f42b988e60d1c19c8f1f09ba37c20aacd8101f70ae46b7844901f6078c2488f550ae203ec0f18eb1068e0ae46b78447009205540ad8d2f0ede19fc0c942b981f6078c2498f550b46066c0478160843b01f464d40fb8ae2124c68a8f551a5e057c2468cd919ae11842248cf909560c1403e834307720d4436a82fb003e04f41c9845b07663d6c1ba823f0182237c46e8b6d147200bc6cd860d0b52166c6528af318da2f7415c821d05c203ea255c4931a2a12342248cf90ae2335c66c815f02ae028c7aa801f1a5e151c09e84ab08b61b1450444ab816e007c1b786cb06a2269c1a1834701b6090418386e5055d12561a882e51361124e2c389c289231944283448d814618e223fc4e90e3911e61dc8c0488e30a8401c862319f511be41d89551282255c4df87e88737166c1cd43a18742062a05dc01f017511762c48ea6863711fc18d445988b21172234c67902ee170222fc1770c3d089e05484b7044d11761da82e5112212ac1a441738a1614b41b08e010cbe1984334868102e6341222cc2e50b12163c1da8ee0885b065c3ab81168847212c39f442189da177c782441f80a602ca129c2530375105e1df8a44813f15fc04f42c985920bd617a83b505f10ad639782b4881711e4691430198ee0c0452744058b9e1b1a1fdc3b91e8e0efa1d0c3a10e150a5e14b860487ef37c455d43f5830a3d3c2fd43f18a720f5e2d0856a8513106417b4187839228a2048c09107ae061a047c08f030e127414443e98ade127429c877487cf16bc67e41a9863e3482031c72116b5009e0d48063004d04260848c0687af0f5c197431f888e0c7a1e2c4731d89084e01583b280e71374039405780ae084c1168a14878323841fa88da841b083422c43af83862e621d3c791110e273a195c3d106550e7e23485ac873311ec2d5439584322ca422f8b4281b7062406d80ae86bb3444127827e817305dc05c40958c8e025443e43238d060f6a026ce3500990bae182834485af14bc296891c82d70e6438740f583763e546a3864c811707643ba808b0e0900ce46d88d507e22382009c86b1571001601982d7055600940028d8108e2078400f86391c9a002c02185670ab605a475680f509f20bac00940f59c9a159c762850302d6114c26d8d211756148c07a81831db50b5e0198025060a0c2c00282a9055639342b38437004a11c4762801f07720d74139818d09f2004c16b81928037006c4874261910a0902019c00508de00cc0ee801f04c239a431c823b001e137475584ad064629c46ae8ab1040d0986002803303ba393425683231a8211bc72684f9003e09e42b0855b04c20ee4175c41902e9098600f827905d63b9c1888a71136e1df46b4874682fb2ff451c81c916d904264c58a4680670e54019846f0dee26cc6ae89b71a8205f4281816b08a6136c26e810901ea09842918c02872b00cc6a089b31aba05fc237850302d615d41dc84db1ed10e06046879886ef23743e4835311a50b5e16b87990c220ee21b3c2991235088e111863b11e60fac476435780922e3a1a6ce2b0c910c8e0d483808197032c1fd430f811e2532177c0b11b850b9e02d81b885af12fc17741ad835a1b8a15ac4eb0a0909ae0c186fc848f105c2ab4229871232da113c3590841088e1f388e483ff0f042258d6083d70ba433141e58b3a26e20e8c26f07ed063615581e4828b05144c0417182ca04a40978376813333f41dc4095832e2a92039c203040203546ab40298c5a2352002c1e1012a0d5c002803302d2066c0128271003e08fc0398655080a168c16b82c3013200a204acd41012902ee5e68cd10e56059a04ac005136e02ec01980051cd203bc00f86551d4e161c2c281dd03c2261453f8171012a096c0de8e9482e3066c249845d02ce19fc18b83b9113e06f432140bb848200ce00280330176009423884b1092a12444c2819b06ae097c32a84a302e21694247873d03c209cc31c82530a3607d46fa80431ab618247c08455016a091a0b8c005006602ec0cd835703c2289205dc171031a02ec17d8e6914ed063605d8033000a05c40ee86551342) (q (ReplayFast.packedGroup 6 0x164c21380b281ef26dc20f8cd30a7236b415284fb1a5e1374154824d049e186c0ed86cd0ac6100c2c98cd3019a373c73e80f71e7a109e1a089c7055d107e6d681db0d650a9626e8503046a26da001c003054910560018d6482e7000c0b943f580061b221e6c0031cf505ee001817a878f000c2f5433989f213ec19c43af86163eaa1bec50106e734bc1df431b863607d21b7c0cf04fa1aea195c459129d09961e683a083af00140eb81e284c7098c137826484c7098c42242ef8c3628f2170cea306dd0b0e75a80070c890a3e0ed881702c103a601c80e919f50a063b183e684af105467641ed9b4e120c24741df94962c3429889f0825b0df43298b0d06f62be206ac0d517f9049e1d78bf481ab2db40e18ba0814f060c33f407585520354288818503b6029c13880790616001449e82fb041201d409386b718362b7c01c8cfb0be218945dc812d053a04f42e0412d841224f401c8cfb0bde1a1c2f8868b0be6173413a827717b608d470f8a5518ce35cc26784631cc633d462b412785520354288803f00e2076c053827100f20c241fc877d00ea0aac09382751eca055c25e866b05de0b0c1a88207184a2c7413b8b28824f03541548511014e09c412f8067024e24843ee8831123e23dc2cd81951ddd049e09685c081ab01e41858005014e078c1388e0d127a0c2417d83f90efa082403a82ab055203540938b59078e0b1c31786370b5216ec0ef8e7905c20ccc1c9841f05863cd437681ed020e12c20f6cb9b102e3dac228849d03cb14742c941df983e298454981431c4a12c45af8b9b1c75049e49e884b19f61adc63285ed189a29ec61d82cd0b52310c3798e7881ab082409384f71736035440b83f5047e396c6978351189a1adc589412797321adc25784b0820f299c2138b48814f01d4155825f00f20fe417d83090616001408380a70cd6077c0b481e50a02049c33581ed006616ba0f6c9870bba2c320efc079020e0c243be82a9003e14440ef82ef097a17020f2cda71ef20d0c3b1882e83a712f427b40a7855201e4184810703da0c2c002807504be019c12b816103c6073c139828f03ca0ee41958343068a13bc51989b10966029c1b982811ae613ac22085250d5a1a8c2ec8d2903a6217440a87e71125110642288df102225a44b0835f86c22bf2195c5651cca3c846b941e587c601e40338459021a062c053832b108625cc4b68f0903c90cae19584410b3e1b7c4dc87aa8657210446d80f912dd0a3e1548079020e095c13983e300ce139c22c810d0316029c4a987e90882255212bc2a900f20c2408381ed000a06141a28349092e095c40b81e284af041c03c8309030a0d141a4858f07f20f447cd8183055207b4002877d027609cc36b825c83db00fc1474107855207b401f85110306061412b81ed020e19ac1548511030a01e418482ab04e629cc1dc4107855207b4288803f00e201e41fc801f0b1e0cac33581071daa09ca083c58f007e19d408383b8865707b415ac03f05520a3e28881850306095e37a8a8683db095c2c682a903da181c1fc8079000a02cc0c58273049a0a3c7cf4257855207b41fc847f00f200140f182a903da19fc155807507f201e418582b50efa3cf418d82ab04e620a4237861d1ae6095c6de828f03b1095e2378d730aba14020f6c2a9055601d403c830b05f606141af83b506560c6c38681ed08de3134579839504ad0cae1548183030a01e413984131f3616ca0f6c0790616001403a835f05520aac15a832b076a061418482fb06361c342378d730a0234bc0f683a710c107b6515857d03da1e4435b4413800a078a1afc2a9055601e415a827306be0ee420483cd0e210d7e0c2812f06120ee44e38a731f3620a215ac0670cd605a41a881450f6a220443a8aa910f901d674480410552007c15a807700ea0b6c0658412856b08cc11c820900821a3417d830b0ad200140c280cb0cd60ee46b484bd1b0a0d446268c9f06be30946268c9f1c221b6c15a8b708bff054c3b08159097117f618a8ccc8bf71af40ec45df9c82173e05986648b830fe47b245b7800a1d122dac50d0b6a338439245b5831e3bf22d9cef51ed516be4d38a0686ab065c0c7887c813f2bec1aa809e8b5b15f403d8ad48b5713e427d82788b4f04f403d857d0bba1404586457d827a15f441d8987103915f606f80e111a912ee1c589f284170bec25d40b9843e082c1108a8a80d701ac2ec85c30172378a2bdcda9062115d62ae85630bd115ce1ce8e548adb02bc1a24569855219fa037c63100db01b403787aa854b0a942868d64873f00ec1c585a7073d15961e48e6489ef066c0b043899dfe15fc73b437d8ca60e241be8cac88c7153c23184f6873f0e7c0b645619f062bca0d2c5fd0c1a134c0d2455f84a21c72282c505152e00b44ff455b9a521854354448f84f209ec247856e8aaf1e2431c800d001e1e321b5c46719f5023604680af065907ae1b58dba834f0adc0d34019803207aa234c5a108d112462c7849089cb016c690442384be26da1e3c2c108450c3e02d870081ab035418741df807e077a18ec209063909ae1da826a83d7002c0f5428789ca0a1a08ac3c7022a3802234c5370ad10e062348db086530cbc1c083288a83166c2cb893e86030c04652453186f627ba28bca9d0a2e2a8c1be8b788a2f0dec1c48a988a2b1e5c070864a8a27) (ReplayFast.packedGroup 6 0x48e421857f0a1a33b44138695064e1784091881c83231eac42288431a5e108c42089a91f5e19dc33c86a70d22095a0a2c5ad013d038e0b480e2826f089410f8ad482673b0c15983dc821f007c2b640eb803e1e62072c00d002a0cf41d640e3828a027a06dc10106c20e3c1cb40d9835e326a06bc3430ada03343d640d384c21402068c079061630ba062cad5179208941078b268183076420940b19a820efa046c0e51381021601e8580807700ec01c89fa805b03341198df2801f01f423682fb13060b4416182cf1b160c04007844b06ea3af4234802d0a7e13b4377835912e500b6377835912e900a606b8f148013011c31f802d010a01f40468009005226bc7348d6f09ae111c67280b0805300a4004808d008e18fc6e68571016319ac5d589bb0a7625c2014c085005a011c31f8cc70052111c272819b0316186c0a98ecb047d0216023863f010a01f40144085810a09041d7817c810b007c0238cc7089201f40468cf908da18fc014802d048203b42b681590012112c0ed8351086e161c2c28368805b011c0c880a503c2021466c807d0c7e0bac04680090ae219ac1f78351193d00a6004808d008e11b46638447089233e4060802d02b200a4327866509ca085a014c1590162327c0148e4109960cf42e740b18cd6269a016c0c1011a331c22580090df600b41ba819b01a500b600480d9011a331c2248cf919b2002406086fb05d6112c068834f08da33640048dcd198e1184225808d089233e406086fb05d603442b882fb076a031446a8a4b005a02c2068c6fb135e07d4177819d06a1030603d80091b9a15c404680d1008e331c2248cf90896118466c846d01b2036c28b81df005e038c07583b5018a043c27980c0821f219c070882281d737342b883ef198232fc0758ad5070630a2075c54f11c1038e2b880e307de12ba071c3b5018a08ac1188c3881b7036406d815103ea076c15482ab1c56029404284be81b719ac15d40d98daa101446a40d1998e112c72b83748013023466c804708da18fc6638dcd19ae11242278cf9001210244bd840d076a10c406c80a51cae2a1c1f880850ada1b5406888df013e235c46a88d311ba236446284b50b360fb206cc08d001210242178431081a011c4bd8cc719ae373431f846d089233e40238f5507ae0d0c29c80a5150e021406883770107082418d815080130234041800902be0234663844908c2335c6e680470c7e336417d846d076a07ac69780c5016200e40168a02818b2c3456a8b0b0a9e2bf44ac896b06c2258a058ccf90162030661c8c8f170e31dc115833519f617b466e81db0e3d02c609e8cf90162076c06080c504121772062caa719ea171c2e58cdd0be233ec37481b0818330dc5c2822f19ea172c2f881e68163076c659825b01621a146348c2a816332146388a4105be2f0a004c15f027a0234663844919f2118466b8dcd008e18fc66c846d0a0a1b540ed804d080e07ac05881a119f617cc2f885cd0d1603040048af307063252060c6d50a0a03045868ad515da2bd42688692818303ac0628c9481631b545b88a9716de2d0c34e8b6680132c3451d8c6f192e013c0044083809a101a004c2b7018a0e0c0048c8101062f02046c31d021e10040af8cc7089e111c023863f08da04cc04680b106a20d0c2b6858d15ca03640fa823f134d02c62728f80811b011c18e8133010a043c0ed85c90806055c200815f027a331c227844908c2111c66b8dcd0c7e11b4196808d0aae0cfc05880db01823e2c10040c18182082412083b104be070416e85091f0237bc39187a3175a3e34136848b01c603a609b87f481c713b4791854b161a2e1c07486a301c6129426189d7078d04de4ba835b12e103a658680e9170d04ce18e810f02be1bd4200813281a3090411f80d1049a081a099c1030771043e18e8cc7089e335c6e680470c7e33640ed897b1c5602940c88e57026602142e48323150e0e8413581a3026e043c6a08251049a08fc14b8f8c864710c42078f5509261d8a18ec047063a24d418e8d6f089e112c66c8047025e0564050832306de358406783a1076a02bc0c94323825e3b0c191858b0b0a16346b882dc863b076c2e4801f19b2011c23684cf07b2139c71580a51cae04cc3a883df010a3564271863f1ab60e841da835105520c745c783c1193d139e097836c899f11b40c884bd06d912c60de8baa895f1d0c24ec22b045a2c32236c30505a2002c167844705ee0e7403e800716ee29040e281bd17490ec672b81f712f903d638e812f01e901fe03f846d076109260cd8dd681cf06dc338857f0491039607280e710110da64c28a7f06d2028c53e863f0481125e0808f02891f00946d343558aba158c2c9409f910221fc04f88790f6a26d4405409f8f6a2204247835510de2204405887f06b2027c35685d90b8605de6f181771b710d56405887f0cda21f43da841f1101027e04f859b1de61494434887709e20c9c430409f90fa0d5404f448f84de202a073c0e101ce206a072c0e101ca217a241c00500f216dc002847f9a820f540be44639a3e1a0a1ccc3991f19117e54d838b16fd11060178f7c884f033413e8f70883f0d6c2ce806904de117c6d842a5874629aa07bc5e91a4102ce15284fb01ee137410082050252005c00e800f0d7e107473f8d2f0336168c1568165147a3a4c12785690aba)))) (q (q (ReplayFast.packedGroup 6 0x3262c1820f074d00067bf8c1b184a287c5a48f8d009e119c21586370bea39842dd875f03b629d405a8001052e04f403d83a6805f318c3ae402d8ebe00b450f802f186e30947bf8c1b1a6a18dc2dd804f00f604f40438e6714e9013e10486b6805b3e340de80491f1a1d7c01682d10c720c5422380cb19ca13942bb818b03e207042188158805b0b0402f8c2f01a230cc50f8c1f009e00bc3af85b7186e097c7c6804901ba06c4016857118722f4c2a6821b02760acc7a480f30dfe30ac064837b0766223c2ac884d13121a6434f8101034e17d409081b3029504ee01785b7186e04f40438a7502760daa09ac01f007e076c09a4225895a02e20e7c03f039d031611280c4839f0bec6cf81e6811f073c047818a85230cf42ef42159d66017a062c3090b260e8c11140b9818a02e4563822b042a2c92099c46b02650a2e0048c2e824f0a2c148812710f6071403a8a2885230a2c0e281b50522049e0da8126852321ec03a84bb01ad0a2e1488b59051601d40da871501ad0a4659a8ac68517117c5aa426b88e601ec6de833d03d20762132c4651945091e1268850843b0fcc0ff41f3881e07ca06fc0f101be027a0f9c411175507861328374834b02cc1354123971e01ea063c0c703e5017e02f8c4d00a3048c1458c25024600b40918d81147232940288f810b6e2db44e28ca317ba00bc699854f09a617b42f784f50b521a1c0d28bbf037a31b40ed804f1502361c21d843f090a121c244824718fe0b8c19987a6834b122c0d2412383c205f202fcc4d043a0a447c0817d04a606f409182a905560a5c0e786bd062a0a9c02f876f03160bb45218451061e141c2a18e6506850a9e0c2808f1e3e126413f8e6505d5048e7c082a7088e11cc0dd86d5162a048a153c17d1f02180c0058e8f072a260c11f8123824628e2148c21d02fa0a44626429784960aa415586328523326c2db800903c5087610e8c4c851701d464d428980863a6a135c2370a0101c602c807081db03b45374261838633ea096c3710259097607080f084b729b40a18be6807700ec54842578c9609bc3fb42499332155208ac3610229064613881908463342c67d422f848a16dc6ae40238152008a112c58d067627843844135826a0a42111c0590511083e043807a840f0b94100c1eb062907fe07887e9114e07fc4928955044e255a0ffc0f103fe254c3f4820112a907fe0ff87e88403107c4ab41ff92aa03c44ab846f136a0caa0fec03f111907e60cd8249010e35520f3c2fb00f23ad20f0cc6301a9057e22b81fd03b105667a48f8a82a70784292413b9c2a399a099c4671985041609d84b881db299c0e489e481b303346f940d785162e1a067c4f1125d022636c8e64810f01140f38435003e057c0a9815901ae033c709823901b2022404381ff075215b41a88511062a0b4479f8a370e72151206cc04501ae384c06781e7003e054c0ac876105b607e206bc045003e057c0a980d701da03641ed81330112126c2c685ff0cc633aa06cc0d702b2054c28881e7086a007c0af804501b204143b081f980be0aba082c08907aa0b441e140d981ae05640a9851103ce007c0fc831481af03640f3843504e605640228665067a3a5c00f815f02a60804247810509ca06f4274844708a2114c18f832901ad03660f3843504e605640a98511008a0cf474b801f02be10746f08501020a10f40de831501b10806280843d0446269c64c41f990d617fa0f3c15f03ce0f2a0f5c0090621079e0f383bf02be19aa0f3c045076a002417d815902a6007c22d818b0142057c0f381b10c16033c709836f015e08241a8846f03f21adc5b8838516d5079e0ed80451d2e0ed417d815902a6007c22d818b001202840af81b10eb209cc18c820901da183c05786b706a21a0c16241e193d210a20efcadf0456306a0bfc5a31a39029e0bf80a68217166c68d4065821601920e7c1830abd02463838090838700f42204019802e00620d8c23900f614040128d2f077224cc0598273021a09742d18d1d1c1e1d520c6c49507a905ce1f58172829b0aa40c64127829a06bc1c58126829b053460741af958e2a7c0e18aac8347001403c419194aa08fa0a6c73b170d048e4688fbc81e3048c42380f110821eac42188151b4a20ea078c3651076053404f81230b4e2114078883d0a16211c27688430b2e37dc35186151a520c9c4138d13102903c607881a2829b205442184b7054e03c441985a51076048c42385970cda35c4422883d107e13b4285852d079903c641d88430246211c2cb8d4104be1eac1ac88151a361a3c35380f11089048e4228123032220f4285814c832320540c8825f035e1a3c353881d107613c429241af8f56210c2cd8d1b1c0a26a40d1c66d106505364218123102a12dc15387ab090620742cd85a303461ab435186ab0bc234a41e386911a7214ac68d8e05039e15bc4d4883308260f8c1ff8d2f012e20fc04f857d024a191c0a641a39086166c0c8825f0a4213c441d412390861eac0c88271104e068c091883300f201bc15c41a3908614342cd819104be13ac29086a30ab620520c8cd41108226dc04f884310761eac6f488148247097c42284830ae20f8c2d1856b0a56109441f86511062064404f883b0eee068c323850b024620f422c8a7883470a8c421859b082a1c9425a86ad107218ac22c867d1079) (q (ReplayFast.packedGroup 6 0xa411d41559b7a39942b38cf903c500ae6a083ff02aa00ac6de8cf882ab0ffc0a9c5670951053e3ff82550e3505262a78000820b04143984123975a153c06b405780ae000208ec75b079e06e2089c7290321026611b8098821b06c40ee407d97ea286403e8c0481f30f5407bc3bd1935009e1388cfd03ee190c086851b033603bc272818b025604bc01389c70245033e2fd8412812b033c0788069012a09c43218209012203dc1ea835105ca13bc6f7880d04de301c6068553000103de02f8a3900f20bec50e40cf812a1fbc07881970fe609bc21081fe812b09c407b87f10fde1fd44db80f1013e025410e87f304de033c1c440f781ee25c44ba8977083e03c207bc271136e03c404f806901f203dc081c079082d03de2d18271136e0b94057816501ed03e6078806901f225b44b98aa9129103e603480f912de252c10e84d481f3107c4df8946819f0d441ea81ff01221fbc0cb84210fea033c4d384f10ed6054c04f83e501a61fb2067c2e50c8609c427783e7101a113205fc59b04de01a420f89bf03a203e408e85d70bb217e434886ad039a149c0da857f19da0d6405f80cf12ba190c46d40cf819e0c9c46b40cf8c8619b406740bf9202240c47e845911f102d613180bf1a5e07fc05a8905120e26d44df890111fa116447c80e786b2040a05ac09f01c2065403480ff02261744694861501ce22c445780e1016902fe0ca8069017e240c4b6896f026b166c77640bf84c60654034814901fe02fc04f80d303fe37e42ea86771f5e25cc3338966817f065410e8135028602fc2c889728293241420f8906826b0654089842d0baa25cc33b8d2c819f033c09a84f1029d04d63e4835911b9033e06788c8823f165428584970cba147a088c5bf0b7a185c69480e68207166c08186970d5e1332081c5c50bb605da080c57d013d03ee088820d103503ce2418d3a804b009468e40d3804a05fa065c2a50b2502d613385b480d7065403540af81221dda051c0910e59028625c82f4812300141ea85b700f205f2006c0fb001211cc16a800d0c7e002c076845503c6023c0d4400d88e60b540048d81058213ac0ff8001001a027c08381430292277c1c880b50392196406587f2801b013400640298052007c01583b8810b09c40dc402b803e00a469785c10056168427c827105520eec1008a6b0aba10da015cd2f1c5605947a28201077500a621c84f909f6007c0148271005615742b1832102ea016420c8a6b02ca0be2015c03f1c4608d427c82390412007c2db8f791b4e076c2e085690556073c0cd8171012211da014ce23062e0f5464d401f805604d411a84f909f608e42db8103014602840ed8029083a007c00b808500ba0bc417986f51a2e047c0808f790941021620e8155076614d42c7848f09421bd40578d16805300ac09a84f9047200a41b6813509f200ac2ae80290ac605741768d2f010a059c7c04085805604d411a84f9047200fc1fc8103010a00a42b44085807e007c73980530dea123a015c5c1005610e409a82391c5616dc0ed802b0b4205ec07980851c4600ec49e82090a8e0ed4136806f01a6280a042c5b7175900ee04281c30075064e1d1830282f719ac015416787aa081c1a8402b826a16dc0ed8e2b09f213ec13885a30b8206e4015817b1ef211340b38523096105ee1aa8165032500ae2db8e2b04e206e42e0858b0b1e369c015840909420c940c9413582f614e42db8d3b02f6069c0598e2b0a7204d472b84dd0406076c54485c9021a12444ad8cf107661b4c1648459013e01bc2be89f2834f14e40ed828c831f0e54464417b82f6395c72f8e2b126609cc414875914861d8c4ad417b84e616dc05988290eb205fc18f895b002e34820b5c03901a5007e00f816a82e7007c0fe416f803e16aa0b3c01f03d9059600f833882c7007c3b04159803e1c9a0aac01f0425052e00f8662815f007c057402b803e00aa09dc01f02c5048e00f8528823f007c13d4101803e09e2069c2310a7902ae0228122802306f41f3400d81e211cc27e814b0a02034c7688e5b1c4207fc1f1863f00220034004846d1b020b0427584df0f16084c09d8d99033a10bc19786a10e820d1408f84b302aa0654080896112c6250c2ca82d7015605ec19b8900820306540808159123a2484491816f02e505661518159128a25a4055850b12d60b5c2ca83f482b30d8433e82d3071905563fa87f30fd61f743f6859507a5034e2398eab03fe0f8c4c18d81058213ac04f840f081a0ed407880e1031e0e4432d85db01a6097c679827f15aa0d9c4b140d388e63604069414b8296027c0ff8d8104ba2c1c3358410829736040048168827711cc7108e5b068d00be154802e824316dc08cc1e3011f094c13882a905560b9c7ca808e81ef146c140407f80d201fa038c03f00e20c32079c0f70372157458a40cb8d5a1492064c16702ca265413e815480ff0e04769404f9b7a14046af81d8805f09c438e401d83b200743448f6c805b0d5c1204001969200040688c1b009e1adc016802f17d500b60168000809f0464000402f805e04da016c075185d00060008c370b6e1d7a000cf8d0946287c612875f005a000453a80b503c60a5c1d387ff0b3100061458000805b128c01640019692119c50f8c2518363dfc21586370ebe3e342fa8e61009e00045d9807f019229d2016c02d1691) (ReplayFast.packedGroup 6 0x1e40528001014210c451c80f10a4a1ab417d807913e601ac50c8a0313e600e410485b7149a119c67d85f10c4a17b430681a104e20a74150852f04ee1654507808f1416000c1fe83591d32110c2524003814e000c0f78485098611d43738444814f0a3c3d9406b8bb20bec03c8a190c8e03840a1811b00d603fc13887d8814b0bec03c80a1000e007403680a5000208b450140a58a02293a050c2fb00da040a049c18717e9023631c83fa810708f4108801c80ff08ec05c801c80eb020c089801c80e70544034c24100390086010801c8067001c280401d8066007446e403380d200cc00385dc80d300cc00384390a021f240788d4100ea01a451d403380661f2c01988a700e601fc2cf801d037d00ce01987bf102601cc03f841f11bd00ce039808d07c60f9401980f30a6e2362019c033011b01fc00e88df00e63bec33c8691021501fe4d3807311be1f4441081990bc601fa03ec01900f101ce47887cf003a207c44b80a91b72170c34a810b11bd01860128a18808328640128078803b237c3e489a7003a001c47088d70cd603c40ff85dd0b4e047c04f840111b100761a988d306b21164464400b83fe1bbc0ca80690002002c276854f0aa2241c4b988b1149206dc05e8353141a252c66a811d0695002e4bb8975026a2422003c4391a5e002c00e81ff0012027c0208483033e19ac0e58d4107c6097c07886470afa001c13983b504860184275831105b2003c67980db0bb225a435686b4801f25844af80bf0fd5002e0cf800b0b4210dc1ff83e3090600746978101000e0ed40308007076a34bc04f8647003a168421b810101e2060c07e83ff07c607fc02084eb028a350412f81170ba2174c32e865707220b0418882d900e60a5403b8d5f001e1a9448d40778312091a005c01d000e01dc03e85a1086e350400e8dbd063e34bc03d8041090609cc0f181d50016093c1e286d706aa0c440c583410981002e2d08437003a007c1da8131011a112c239857b0096002c1748730811b36f40ac84ef049101f66de80ce80ef001c1da801d1a5e168421b810107fe0f8c24180619a5e01ec58680f103fe027c2d086510ad60514295800f09e2236446b81250229003e46f82951241001e00e8d2f00f6027c32385a1086e040407883ff03fe0104003839300c21584236800f0429018604f892d119224bc3ef859b09e235ec05f400783fe027c0038561119224a4493806102f20dc47ad8917030a357a003c00708da0b84322806183fe0234494835f124d010603c801908710076241801d03fe34bc04f80f101c213ac21c83271a82098c0d88ad50082018405a87f080c303c407086470b3635ec72480bf0fad010605a87f2803b19ac69785a107e215ac29a85330082004c193801d03c5010669785a10ad614cc29a83f1047e0c9c00e8b971cae078a01bc01916fa00940a08019000a010465d8b0305f6018464d813303fe00dc65e82cd09da2a0c0b584e080c3050443d878e808300940a0824111bd00de65e8c8904520e0c2ab8caa80570b041864025980a006603a8d4101e2009400c826f1bdd00660128075034600640868a010ae20e1c0744019804a0d44184801900ea00ac10482fb00ce01f435b81a314b62b1c43886370c52104c52f8b330c02050c13a829c80570d4407889a704d200dc0208ac70056037c26f8344806f1df40a5810f0b1200ac7538d7e80572b1c0e980de804b01d40d18019004a00ac07181dd0ae100ae4db8a01006e00aa02ec5a3136e350405740379a820ee41318095155500ae563825b013d00961858c4d0346099400c8a81006e0c2417d82c70c6e16ec6a080251402103c68484f6804b07fc3be83f91502009409e819b027638941f084bd0a9231f2012c0f11ad2104404f80e115e1006603a8025003200fc053802b0cd5006603a83510bce38ac22e8018805700fc1fc85e7014a014c37a40259d3a035200ac0250efd002e2ae856308320be400b8e5500c2017400a800b060a0b642b383e309d60ee42bb83ff1a5e10c405281050142027c0ff80f101c200ac039809301b6250c3f5895f06a601da049c63d00ef1b5c6268219139501ce46b80db11b100ae00a800b077234bc05281d702dd009612b8515158d007e015856302a600940aa80771c460af472b834d003e079c18883d503b6172472f818e803f158c0a9802500ee388c0aa834d1c560af418f802b08160d5404980c5062e0f5417b851b003e076c03980fa818b0e8c1dc40938326082a03bc5670056054c1e48155012636f419680cb07aa01dc07b83bf075501de03b802b01960f540a9815507a205746af84dd0ace078c18f840b06aa053c7c040778056032c1ea815302aa0f440ae8d5f0ac615741e48dbd02ca03141118cf100ed059603b8dfb01ed01de03b8f408197054c0aa83d102ba357c26e850308e6159c2b1855d00560f24012809303c636f419680cb02ca0c343ce877d1e81059626e8dbd065a102c172830914d60d745558c0481971374281847308660c5c2bd8019019606ac0fd415d8ace055404981e31b7a0762049c09303c505560ae856302a600940aa8029069a05f20aec56302a600940aa834d1c4600ac1ea835102ca0c941aa816f08fa0c420aac4f909f615742b1856703c6129c6a6816508320d240c087ff046a0ab20a9c1530056055420480b3057a))) (q (ReplayFast.packedGroup 6 0x10672b8572807b004c5c28149170d00d60098107013d009e0638b76802b2df4009c483004e004c10480428027007402380270026071c026800b008a004c0138109038e06f414c80351b02010473085f30b7200f43af801501da078c34d87ff0d6e0bfc51a404d8026294a023c027002a01fa01ac027002a020a015c00d00bd009e01580270006014c01a8009008d00d600181e3003a00540098bad08aa011c01a81b308da17c43458057047e006c02a800b0092013405d8051033a03a202bc013001a3e0202ac013175a000400e8015047e006c06b800b00923d245d5808919c626ac3a54053804e007404781e3002a0164013801d011e01540f1402b8056009c001804700a6076c013801d002a015c02cc08706c608fc014c02905520aac13880f480af014c013801d00ab38ac04240538056009c00e81e3011e000c023c6b700c500ae0138053003a00ac00a8087057d00ae023801d002a38ac711802b047d014e0f18013003a023c157403380de0732013c20900a600040138d81001e0054139850f0066004c07c87690625014e00a8790808b011453e8934804f1b8400ac05309ba00540134053802a014c06c8015003a127400040279b52014a00ac053002600540048027046a11cc0e381bd0bf9009e0298055046600546e681330412004c0ed8297004e2eb400d816b04d9015600a801300a6071c023842700e500561048013090600541198235024227740998cfb0002009c00d84550be2050c17e401580a6015426e8473002a013427e4015846e004c0e381bd00a611cc26e8d4100263aac6ae817d030203ac00a405580a6004c0768035038e000424181e3041201cc09980cd19f617c4312802d027a0a7413a805714fe22ec2298e2e804f004c013405380aa014c02e8297003a016403081a51c4d018e03181c51731018e0098a2880c3004c23d405d80a60a5c02a801d00260164115802680b3004c7c6405580a616dc10482350466000c13882970026018c13085f10c4a1a2c7c6801b01ae0a7c13a8e1f1ae630047c78c5480a70154021c01300a6010a02acd410142015202bca5300233a9c2c3819b1a82002c1dc80c9025e004202ac2090d6e0102029c00f14a5010e009801d026e2b1c115875e8083004c049402b926a21ac0b14013802601e403e800500820a2406882c100be010c183802b04120bec1fc80530ad22ea45418cbb18ea00d41668467036632242f685ef0b52027473c8bc50666127c19881390181014e03e804105123dda020c07d18ba00ac104807905f61ada015c01d00fa1df40158df301a208ac581402b9d1200ac0ef801c8057007403c877d0026019c160802b043e010415582a91d1212743c8849100ee397c209803f80fa01e414282830b26062c2638f3d0cfd00ae03e8c2e8027015c033807900c2004c2db85c109920ad409e802b007e388c49e8c6115be31940ef855308e100fe0688c1a805701e400c85e700b200aa009c05700ce01e4030801905f600fc15585e70ad20aa402a805300b2170426482b50c3604bc03a858f02e604b4009820903223004225848d18b9015e03c80191d3a3e8a008c2710022190a013ca9f155a07144f94023804622b445787c101e2107c4584023916203c445780071166165c3e08e71137e09bc45488a508b2039c4504013816e0072005c0130016097c6a083b904c63504500800f0132017420780ef004e015c223808c8017008c0028a01001e01b411c807b000e10bc09082710016035a03dc00f00da08cc11c8023000a28041dc82ab01460fdc09081e30ffe06347c0400b801603c2036ca01001e01b411b81c71a82003c02e840f1a12056c23c80950e3901b60118a01038e020c0de8d81062101ae06088bb08a2348477340398b6e078c1da80391e3e3674228845703c9015e7738dfb0902009a01cc3b503c60c9c0454023877e35041dd8003000e24c4500800f0b6e08e4193814d0037048c7c6400f804635040118007003a000c007892d0a8224bc0ff80f100de04fa007c039004609cc121801b00f6100412f800707c60b6406e83b50bba07fc078800f01b625a41cd89668047006c01c807b004607c41d283b880470efc19e80391e86179200dc07b0072006c33583b7073a015c0ff83730a020dfa00dc2fb00ae19ac048813d00720cf401181ff07960b941ce835108c6313454082650036020463e837918f1008e04389b70a02008a02bc46d007301ec02b8087007200140f1819b00da01ac02480d9052216c41fb860080db015c043819b1b3200e4002805703c6399413980190622012406c829109de28ca02bc05700d700e400c831080af00e4002800901b2078c1358082807301ec1be80b100720334248805705560efc6b88f5b1ec5015e12682728073007403c806f00ad008e022864f0105000e03680030fe60bec03c80a50142000c15c880310ae06546a08327117e097c48980ff036e04445058023012e0482001c2fb00f200e450c85b7149a000c52780a50142001c13880010a9e03c403580a7032a201477287c2814f01ac07f8eed023615e42cd85d1118220146948fb480d724543ed8227113900e61b280a0800702841b284eb014a082417d80790142001c50c85b7047208d45268a03000227cc5098467007233ec2f886251cb629140018a470aa6051c150400385f6) (q (ReplayFast.packedGroup 5 0x4e00082090016003c00982ab0552002414b81f5063e14042728ce5000e034c0c586f50252106c1dc875904e5004e00082090016003c00486b309ee04ac00b80130731005e104800f09ee04ac359829703ea004e6de80c080170004004800b00260c5c04384731d8a0e9a009c0090016021c000800d83ea0a5c1cc400b862e00240008209055203940058dbd08e63b140f480c08017082415480e500160e647208049035a085a005c1bd0629002617d80010412002c00b800f001a002401d801f0a02151c0098bad16b20ac42458046803f08240078398801b005c0008209001e002c17d89dd001a008c2808dbd000e0ee40098547055200041048273105209345d68b59056212242458b6504da007c69d822f0a0e0a1a011c0010412005c007800b0731003600b80010412003c005800d078a0e62006c209001e07d40068394802f0abc005c0010412008c005800f052e07d414b82a90a020c7c00384e504e60ee46908759002e136c0f0402380020824005800f052e07d415582a900460c7c7158d20804708241398251001e07d40f186bd0a020fa4027400b80023a34000820904e6092c3bc40018026007400a807d04e2000c000800b125a008c0188121005e055c013400b8026005403e8001027a0074001825f0066002c0148bad1f1a00ac0048b59007600d411a8b2f1a6a18dc314829d04ee011a01ac01300762d647c6801b01ae0a84313863502da049c58b402b8052005403e80010066002c00e827105560aa45cd84df02c204ac01c80350772019414d804b058200aa01ac01d002a0aa4000803300162e6c0b0812b09be064422b80c08067004c00a807d000204f400e8003055200a45d68f8d13760a84313863500660024043893d16b200ec1634033802605a422a80ef09b202ec1828b588053005403e801d04e233540f58118804f021c01381f90051009e14b823e8003004c00e801500fa000c1388001125a008c0138031975a3e0450184c50fca026c3204027800624b401184b704e2097c0da8cd5010a3e54019805b0bee0d2469480ad0ce21f82000c013003a005403e800304e200c40058001006a002401d831119aa2eb45ac8d350c5e183401e8235165e004c02081db04da09dc013403d807a2eb201ac0150062002c01a4031802a0074018823504720114004893d0085011e0ed826c808b005403e801d006208e40908f97013d00c60098015003a01f400182710ae201141888cd5175a2eac06b8b590062280a022c015003a01f4004866b024207ca018c03109fe153422182928087004c0218b58807b004c54f8b87007a0e7a021c013153e000459780c31701) (ReplayFast.packedGroup 4 0x300f211fc2db8000800700340018019001200946318fa480070034001800f0015000e001819b001a0014004800b0022071c003871d0376078c2288816801700245294003801a35a40068e8d001a00240058003038e0acc69081b90a321cdc52e8258801700240e380091a8200340028083019a0acc0558689001606e40f182cb004201ac1dc400d8012005401b8025002600143be800d035e0884255400d9b1a144c2ba82450019005600481c7037a0c4400b8009002611cc03f84dd0029005e00480728027002400980191eee005c0108e0c802700240e381bd062200246a0801b0026294a00dc01b08e638cc0dc401b801201a2009c0130771005e1fc8d8d1d3a11440604009800a002200ac2090a050046008801c8027025400e400f8412003a006c2090449002e016801c800f29f400e4003846e0072000c00900f2000c0048001000e0efc00a4001801224c400082090016003c280800c80170004104850100360a5c21e400980120064005801300e1002e15582a9000208240048e890026078c00b800b04123a2400c8778802f1df41fc82ab055208240fa849104e6093401f815f0409004e000820900123a2400c80b708e63b143bc400b8efa01dc7a0824f007e397a004c00b0002082400780090026007c28080b3074d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21338 : (runProg 6 (evenMask 217) (s21338,get4 s21338 0) p21338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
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
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h52 h76 h82 h84 h86 h88 h94 h96 h102 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s21338 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4899 u72 72) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1283,(R (R Z6759 u44 44) u82 82),Z1283,Z1283⟩,⟨Z2378,Z7677,Z2378,Z2378⟩,Z3522⟩,⟨⟨(R u1 Z201 1),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1471,(R (R (R Z7019 u52 52) u104 104) u116 116),Z1471,Z1471⟩,⟨(R u113 Z2636 113),(R Z7802 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3765⟩,⟨⟨(R u15 Z519 15),(R (R Z5619 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1825,(R Z7163 u44 44),Z1825,Z1825⟩,(R (R Z3014 u106 106) u124 124),(R Z4108 u76 76)⟩,⟨⟨(R u79 Z744 79),(R Z5830 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2145,(R (R (R Z7287 u52 52) u82 82) u116 116),Z2145,Z2145⟩,(R u63 Z3242 63),(R Z4660 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4976 u76 76) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1300,(R Z6838 u94 94),Z1300,Z1300⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7709 u52 52) u94 94) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3595⟩,⟨⟨(R u86 Z281 86),(R (R (R Z5464 u38 38) u87 87) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z7051 u82 82),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2750,(R Z7829 u104 104),Z2750,Z2750⟩,Z3854⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1894 u38 38),(R Z7198 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z3093 u52 52),(R Z4178 u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5869 u120 120) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2219,(R (R (R Z7380 u52 52) u104 104) u116 116),Z2219,Z2219⟩,(R u127 Z3293 127),(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z6871 u52 52) u116 116),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2515 49),Z7744,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3665⟩,⟨⟨Z406,(R (R Z5507 u87 87) u120 120),Z406,Z406⟩,⟨Z1712,Z7108,Z1712,Z1712⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7850 u52 52) u116 116),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3882⟩,⟨⟨Z685,(R (R (R Z5789 u38 38) u102 102) u106 106),Z685,Z685⟩,⟨Z2022,(R (R Z7240 u82 82) u94 94),Z2022,Z2022⟩,(R u127 Z3165 127),(R Z4444 u106 106)⟩,⟨⟨(R Z969 u87 87),(R (R Z6591 u52 52) u116 116),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2295,(R Z7473 u104 104),Z2295,Z2295⟩,Z3395,(R (R (R (R Z4804 u38 38) u72 72) u87 87) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5106 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1396 20),(R Z6908 u82 82),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2541,(R (R Z7763 u52 52) u116 116),Z2541,Z2541⟩,Z3719⟩,⟨⟨Z472,(R (R Z5558 u38 38) u102 102),Z472,Z472⟩,⟨Z1789,Z7136,Z1789,Z1789⟩,(R u113 Z2953 113),(R Z4030 u72 72)⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5805 u38 38) u102 102) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2084,(R (R Z7265 u82 82) u104 104),Z2084,Z2084⟩,Z3214,(R Z4564 u106 106)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z6721,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2347,(R Z7618 u44 44),Z2347,Z2347⟩,Z3456,(R Z4860 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4911 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1288,(R Z6774 u44 44),Z1288,Z1288⟩,⟨(R (R Z2396 u102 102) u106 106),Z7683,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3542⟩,⟨⟨(R u65 Z227 65),(R Z5174 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1493,(R Z7038 u82 82),Z1493,Z1493⟩,⟨(R u49 Z2706 49),(R (R (R Z7809 u44 44) u52 52) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3814⟩,⟨⟨(R u79 Z555 79),(R (R Z5624 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1853,Z7169,Z1853,Z1853⟩,Z3018,Z4136⟩,⟨⟨(R u79 Z751 79),(R Z5842 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2155,(R Z7292 u82 82),Z2155,Z2155⟩,(R u127 Z3250 127),(R Z4682 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z4986 u76 76),Z35,Z35⟩,⟨Z1304,(R (R Z6845 u52 52) u116 116),Z1304,Z1304⟩,⟨(R Z2477 u44 44),(R Z7719 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3604⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5475 u38 38) u87 87) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z7058,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7833 u44 44),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3861⟩,⟨⟨(R u79 Z645 79),(R (R Z5756 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1918 u102 102),(R (R Z7220 u82 82) u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z3097 u44 44) u52 52),(R (R Z4344 u87 87) u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6019 u52 52) u116 116),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2230,(R (R (R Z7389 u44 44) u52 52) u116 116),Z2230,Z2230⟩,Z3318,(R (R Z4739 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5030 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1366,Z6879,Z1366,Z1366⟩,⟨(R u113 Z2526 113),(R (R Z7749 u44 44) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3694⟩,⟨⟨(R u65 Z434 65),(R (R Z5542 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1736,Z7117,Z1736,Z1736⟩,(R (R Z2881 u24 24) u52 52),Z3886⟩,⟨⟨Z691,(R (R (R Z5793 u38 38) u102 102) u120 120),Z691,Z691⟩,⟨(R Z2028 u104 104),(R (R (R (R Z7245 u52 52) u82 82) u94 94) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3184,Z4468⟩,⟨⟨(R u20 Z984 20),(R Z6649 u104 104),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2326,(R Z7567 u94 94),Z2326,Z2326⟩,Z3415,(R (R (R Z4817 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5118 u38 38) u102 102),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1408 20),(R (R Z6929 u52 52) u116 116),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2549 49),Z7768,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3735⟩,⟨⟨Z480,(R Z5571 u106 106),Z480,Z480⟩,⟨Z1798,Z7146,Z1798,Z1798⟩,Z2961,(R (R Z4042 u72 72) u124 124)⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5809 u38 38) u102 102) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2108,(R (R (R Z7273 u44 44) u82 82) u104 104),Z2108,Z2108⟩,Z3224,(R (R (R Z4596 u38 38) u102 102) u106 106)⟩,⟨⟨(R Z1154 u24 24),(R Z6737 u94 94),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2352,(R Z7639 u94 94),Z2352,Z2352⟩,Z3465,(R (R (R (R Z4869 u38 38) u72 72) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4919 u76 76) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1292,(R Z6813 u44 44),Z1292,Z1292⟩,⟨Z2401,Z7687,Z2401,Z2401⟩,Z3559⟩,⟨⟨(R u65 Z238 65),Z5178,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z7043 u82 82),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2731 113),(R (R Z7818 u44 44) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3829⟩,⟨⟨Z579,(R Z5648 u124 124),Z579,Z579⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7178 u82 82),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u63 Z3037 63),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u15 Z760 15),(R Z5849 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2162 u44 44),(R Z7343 u94 94),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u127 Z3260 127),(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1308,Z6857,Z1308,Z1308⟩,⟨Z2493,(R (R Z7726 u44 44) u94 94),Z2493,Z2493⟩,Z3635⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z5479 u38 38) u87 87) u102 102) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7071 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7839,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3866⟩,⟨⟨(R u79 Z656 79),(R (R Z5760 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1923,(R Z7226 u82 82),Z1923,Z1923⟩,(R u63 Z3140 63),Z4398⟩,⟨⟨(R u20 Z879 20),Z6243,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2240,(R Z7434 u94 94),Z2240,Z2240⟩,Z3326,(R Z4754 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5047 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1375,(R Z6884 u82 82),Z1375,Z1375⟩,⟨(R u113 Z2530 113),(R Z7754 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3704⟩,⟨⟨(R u65 Z446 65),Z5550,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z7123 u44 44) u94 94),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u49 Z2920 49),(R Z3980 u72 72)⟩,⟨⟨Z695,(R (R (R Z5797 u38 38) u102 102) u106 106),Z695,Z695⟩,⟨Z2039,(R (R Z7250 u82 82) u104 104),Z2039,Z2039⟩,Z3196,(R Z4486 u106 106)⟩,⟨⟨(R Z1046 u22 22),(R (R (R Z6680 u44 44) u52 52) u116 116),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2330,(R (R Z7583 u44 44) u94 94),Z2330,Z2330⟩,Z3432,(R (R Z4823 u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5149,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u96 Z1421 96),(R Z6982 u94 94),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2573 113),(R (R Z7784 u52 52) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3756⟩,⟨⟨(R Z506 u76 76),(R Z5581 u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1809,(R Z7154 u104 104),Z1809,Z1809⟩,Z2981,(R Z4066 u76 76)⟩,⟨⟨(R u15 Z731 15),(R (R Z5813 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2131 u106 106),(R (R Z7277 u82 82) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3228 u94 94),(R (R Z4608 u38 38) u102 102)⟩,⟨⟨Z1259,Z6744,Z1259,Z1259⟩,⟨Z2360,(R Z7645 u104 104),Z2360,Z2360⟩,Z3493,(R (R (R (R Z4873 u38 38) u72 72) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4966 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1296,(R (R Z6826 u52 52) u116 116),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7692 u44 44) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3577⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5428 u87 87) u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1510,(R Z7047 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2739 113),(R (R Z7823 u44 44) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3842⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1871,(R (R Z7191 u82 82) u94 94),Z1871,Z1871⟩,(R u127 Z3062 127),Z4168⟩,⟨⟨(R u15 Z767 15),Z5856,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2212 u44 44),(R (R Z7359 u52 52) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3267 63),(R Z4714 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1330,(R (R (R Z6866 u52 52) u104 104) u116 116),Z1330,Z1330⟩,⟨(R Z2505 u104 104),(R (R (R Z7731 u52 52) u94 94) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3642⟩,⟨⟨(R Z374 u24 24),(R (R Z5493 u87 87) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7102 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2824 63),(R Z7845 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3875⟩,⟨⟨(R u79 Z660 79),(R (R Z5772 u106 106) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1989,(R (R (R Z7235 u52 52) u82 82) u116 116),Z1989,Z1989⟩,(R u127 Z3154 127),(R Z4411 u120 120)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z6495 u94 94),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z7450 u52 52) u116 116),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3378,(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5055 u76 76) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1390 u95 95),(R (R Z6898 u52 52) u116 116),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2537 113),Z7758,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3713⟩,⟨⟨(R u65 Z452 65),(R (R Z5554 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,Z7131,Z1765,Z1765⟩,(R u113 Z2943 113),(R (R (R Z4014 u38 38) u72 72) u102 102)⟩,⟨⟨Z708,(R (R (R Z5801 u38 38) u102 102) u106 106),Z708,Z708⟩,⟨Z2049,(R (R (R Z7254 u52 52) u82 82) u116 116),Z2049,Z2049⟩,Z3201,(R Z4502 u120 120)⟩,⟨⟨(R Z1075 u87 87),(R (R Z6707 u52 52) u116 116),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2342,(R Z7592 u44 44),Z2342,Z2342⟩,Z3437,(R (R Z4831 u72 72) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5159 u38 38) u102 102),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1454,(R Z6996 u44 44),Z1454,Z1454⟩,⟨(R u113 Z2632 113),(R Z7797 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3761⟩,⟨⟨(R Z510 u106 106),(R (R Z5608 u38 38) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1817,(R Z7158 u44 44),Z1817,Z1817⟩,Z2998,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z737 15),(R Z5817 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2141,(R Z7282 u82 82),Z2141,Z2141⟩,(R u63 Z3234 63),(R (R Z4618 u38 38) u102 102)⟩,⟨⟨Z1268,(R (R Z6753 u82 82) u94 94),Z1268,Z1268⟩,⟨(R Z2369 u38 38),(R (R Z7657 u52 52) u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3512,(R (R Z4885 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4901 u72 72) u120 120) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1285,(R (R (R Z6761 u52 52) u82 82) u116 116),Z1285,Z1285⟩,⟨Z2384,(R Z7678 u44 44),Z2384,Z2384⟩,Z3524⟩,⟨⟨(R u1 Z213 1),(R (R Z5164 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1490,(R (R (R Z7028 u44 44) u52 52) u116 116),Z1490,Z1490⟩,⟨(R Z2645 u116 116),Z7804,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3774⟩,⟨⟨(R u15 Z531 15),(R (R Z5621 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1831,(R (R (R Z7164 u44 44) u52 52) u116 116),Z1831,Z1831⟩,(R (R Z3015 u106 106) u124 124),(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R u79 Z747 79),(R Z5833 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2146,(R Z7289 u82 82),Z2146,Z2146⟩,(R u63 Z3247 63),Z4676⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4978 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1301,(R Z6841 u104 104),Z1301,Z1301⟩,⟨Z2454,(R (R Z7714 u94 94) u104 104),Z2454,Z2454⟩,Z3601⟩,⟨⟨(R u86 Z290 86),(R (R Z5466 u87 87) u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7052 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2753,(R (R (R Z7830 u52 52) u104 104) u116 116),Z2753,Z2753⟩,Z3858⟩,⟨⟨(R u15 Z621 15),(R (R Z5679 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1897,(R (R (R Z7199 u52 52) u82 82) u116 116),Z1897,Z1897⟩,(R Z3094 u44 44),(R Z4182 u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5870 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2223,(R Z7382 u104 104),Z2223,Z2223⟩,(R u127 (R u96 Z3294 96) 127),(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,Z6873,Z1341,Z1341⟩,⟨(R u49 Z2518 49),(R (R Z7745 u52 52) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3668⟩,⟨⟨(R u1 Z414 1),Z5522,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1733 u38 38),(R Z7111 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2862,(R (R Z7852 u52 52) u116 116),Z2862,Z2862⟩,Z3883⟩,⟨⟨Z688,(R (R Z5790 u38 38) u102 102),Z688,Z688⟩,⟨(R Z2024 u104 104),(R (R (R Z7241 u82 82) u94 94) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3166 127),Z4454⟩,⟨⟨(R u20 Z972 20),(R (R Z6619 u52 52) u116 116),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2300,(R (R Z7476 u52 52) u116 116),Z2300,Z2300⟩,Z3397,(R (R Z4812 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5111,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1402 20),(R Z6909 u82 82),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2546 49),Z7765,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3722⟩,⟨⟨Z474,(R Z5567 u106 106),Z474,Z474⟩,⟨Z1791,Z7139,Z1791,Z1791⟩,(R u113 Z2955 113),(R Z4034 u72 72)⟩,⟨⟨Z719,(R (R Z5806 u38 38) u102 102),Z719,Z719⟩,⟨Z2096,(R (R Z7267 u44 44) u82 82),Z2096,Z2096⟩,Z3215,Z4568⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z6727,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2348,(R Z7626 u44 44),Z2348,Z2348⟩,Z3458,(R (R Z4861 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1289,(R (R Z6776 u52 52) u116 116),Z1289,Z1289⟩,⟨(R Z2398 u102 102),Z7684,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3543⟩,⟨⟨(R u65 Z232 65),(R (R Z5175 u106 106) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z7040 u82 82),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2707 49),(R Z7811 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3823⟩,⟨⟨(R u79 Z556 79),(R Z5634 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1859,(R (R Z7170 u52 52) u116 116),Z1859,Z1859⟩,(R u63 Z3024 63),Z4138⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5843 u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2156,(R (R Z7304 u52 52) u116 116),Z2156,Z2156⟩,(R u127 Z3253 127),Z4692⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4987 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1305,Z6847,Z1305,Z1305⟩,⟨Z2478,(R (R (R Z7720 u52 52) u94 94) u116 116),Z2478,Z2478⟩,Z3613⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5476 u38 38) u87 87) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z7062,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z7834 u44 44) u52 52) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3862⟩,⟨⟨(R u79 Z646 79),(R (R Z5757 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1919 u102 102),(R (R Z7222 u44 44) u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3124,(R Z4356 u87 87)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6091 u52 52) u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2236,(R (R Z7392 u52 52) u116 116),Z2236,Z2236⟩,Z3320,(R (R (R (R Z4742 u38 38) u72 72) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5031 u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1369,Z6880,Z1369,Z1369⟩,⟨(R u113 Z2527 113),(R Z7750 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3697⟩,⟨⟨(R u65 Z437 65),(R Z5544 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1737 u38 38),(R Z7119 u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2883 u24 24),Z3934⟩,⟨⟨Z692,(R (R (R Z5794 u38 38) u102 102) u124 124),Z692,Z692⟩,⟨Z2029,(R (R Z7247 u82 82) u94 94),Z2029,Z2029⟩,Z3186,Z4476⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u52 52),(R (R Z6663 u52 52) u116 116),(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨Z2327,(R Z7571 u104 104),Z2327,Z2327⟩,Z3417,(R (R Z4819 u72 72) u106 106)⟩⟩,⟨⟨⟨Z159,Z5122,Z159,Z159⟩,⟨(R u20 Z1409 20),(R Z6960 u94 94),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2550 49),Z7775,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3739⟩,⟨⟨Z484,(R Z5574 u120 120),Z484,Z484⟩,⟨Z1799,Z7151,Z1799,Z1799⟩,Z2965,(R Z4046 u72 72)⟩,⟨⟨(R Z723 u94 94),(R (R Z5810 u38 38) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2109,(R (R Z7274 u82 82) u104 104),Z2109,Z2109⟩,(R Z3225 u94 94),(R (R Z4600 u38 38) u102 102)⟩,⟨⟨Z1235,Z6738,Z1235,Z1235⟩,⟨Z2354,(R (R (R Z7640 u52 52) u94 94) u116 116),Z2354,Z2354⟩,Z3467,(R (R (R Z4870 u38 38) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4952 u76 76) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1293,(R (R Z6815 u52 52) u116 116),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7688 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3561⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5422 u38 38) u87 87) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1499 u95 95),(R Z7044 u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2732 113),(R Z7819 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3830⟩,⟨⟨Z586,(R (R Z5650 u120 120) u124 124),Z586,Z586⟩,⟨(R Z1868 u116 116),(R (R Z7181 u82 82) u104 104),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u127 Z3056 127),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u15 Z762 15),(R (R Z5851 u106 106) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2189,(R (R (R Z7350 u52 52) u94 94) u116 116),Z2189,Z2189⟩,(R u127 (R Z3263 u95 95) 127),Z4708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5012 u38 38) u76 76) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1317,(R Z6858 u44 44),Z1317,Z1317⟩,⟨(R Z2501 u104 104),(R (R (R Z7727 u52 52) u94 94) u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3637⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z5480 u38 38) u87 87) u102 102),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7081,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,(R (R Z7840 u52 52) u116 116),Z2806,Z2806⟩,Z3868⟩,⟨⟨(R u79 Z657 79),Z5763,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1977,(R (R Z7227 u82 82) u94 94),Z1977,Z1977⟩,(R u127 Z3151 127),Z4406⟩,⟨⟨(R Z889 u22 22),(R (R Z6283 u52 52) u116 116),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2241,(R (R (R Z7441 u52 52) u94 94) u116 116),Z2241,Z2241⟩,Z3372,(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5051 u76 76) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1376,(R Z6890 u94 94),Z1376,Z1376⟩,⟨(R u113 Z2531 113),Z7755,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3706⟩,⟨⟨(R u65 Z447 65),(R (R Z5551 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1761 u102 102),(R Z7124 u94 94),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u49 Z2921 49),(R Z3994 u72 72)⟩,⟨⟨Z702,(R (R (R Z5798 u38 38) u102 102) u106 106),Z702,Z702⟩,⟨Z2040,(R Z7251 u82 82),Z2040,Z2040⟩,Z3197,Z4490⟩,⟨⟨(R Z1048 u22 22),(R (R Z6691 u52 52) u116 116),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2338,(R (R (R Z7585 u52 52) u94 94) u116 116),Z2338,Z2338⟩,Z3433,(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5150 u106 106),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z6985 u94 94) u104 104),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2575 113),Z7786,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3758⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5583,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1811,(R (R (R Z7155 u52 52) u104 104) u116 116),Z1811,Z1811⟩,Z2984,(R Z4070 u76 76)⟩,⟨⟨(R u15 Z733 15),(R (R (R (R Z5814 u38 38) u102 102) u120 120) u124 124),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z2133 u106 106),(R (R Z7278 u44 44) u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3229 u94 94),(R (R (R Z4612 u38 38) u102 102) u120 120)⟩,⟨⟨Z1260,(R (R Z6745 u52 52) u116 116),Z1260,Z1260⟩,⟨Z2361,Z7646,Z2361,Z2361⟩,Z3495,(R (R (R (R Z4874 u38 38) u72 72) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4969 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1297,(R (R Z6834 u44 44) u94 94),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7694 u52 52) u94 94) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3578⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z5434 u38 38) u87 87) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1519,(R (R Z7048 u44 44) u82 82),Z1519,Z1519⟩,⟨(R u113 Z2743 113),(R (R (R (R Z7824 u44 44) u52 52) u104 104) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3847⟩,⟨⟨(R Z590 u44 44),(R (R Z5674 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1886,(R Z7192 u82 82),Z1886,Z1886⟩,(R u127 Z3063 127),Z4172⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5863 u120 120),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2214 u44 44),Z7361,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3269 63),(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z6868 u104 104),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2510 49),(R (R Z7738 u52 52) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3644⟩,⟨⟨(R Z377 u24 24),(R Z5499 u87 87),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7104 u52 52) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2826 63),(R (R (R Z7846 u44 44) u52 52) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3879⟩,⟨⟨Z669,(R Z5773 u106 106),Z669,Z669⟩,⟨Z2015,(R Z7237 u82 82),Z2015,Z2015⟩,(R u127 Z3162 127),Z4422⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R (R (R Z6523 u52 52) u94 94) u116 116),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7462,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3380,(R Z4764 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5088 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1392 u95 95),(R Z6901 u82 82),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2538 113),(R Z7759 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3715⟩,⟨⟨Z455,(R (R Z5555 u38 38) u102 102),Z455,Z455⟩,⟨Z1786,(R Z7132 u44 44),Z1786,Z1786⟩,(R u113 Z2946 113),(R (R (R Z4016 u38 38) u72 72) u102 102)⟩,⟨⟨Z710,(R (R Z5802 u38 38) u102 102),Z710,Z710⟩,⟨Z2050,(R Z7255 u82 82),Z2050,Z2050⟩,Z3208,(R Z4506 u124 124)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z6713,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2343,(R (R Z7594 u52 52) u116 116),Z2343,Z2343⟩,Z3439,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5160 u38 38) u102 102),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1455,(R (R Z6998 u52 52) u116 116),Z1455,Z1455⟩,⟨(R u113 Z2633 113),(R (R Z7798 u44 44) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3762⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5610 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1818,Z7159,Z1818,Z1818⟩,Z3009,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u15 Z741 15),(R Z5818 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2142,(R (R Z7283 u44 44) u82 82),Z2142,Z2142⟩,(R u63 Z3235 63),(R (R Z4620 u38 38) u102 102)⟩,⟨⟨Z1273,(R Z6754 u82 82),Z1273,Z1273⟩,⟨(R Z2370 u38 38),(R (R Z7668 u44 44) u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3515,(R (R (R Z4886 u72 72) u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4902 u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1286,(R Z6763 u82 82),Z1286,Z1286⟩,⟨Z2390,(R (R (R Z7679 u44 44) u52 52) u116 116),Z2390,Z2390⟩,Z3536⟩,⟨⟨(R u65 Z221 65),Z5166,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1491,(R (R Z7035 u52 52) u116 116),Z1491,Z1491⟩,⟨(R u49 Z2701 49),(R (R Z7805 u52 52) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3810⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5622 u38 38) u102 102) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1846,(R Z7166 u44 44),Z1846,Z1846⟩,(R Z3016 u106 106),(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u79 Z748 79),(R (R Z5835 u120 120) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2153,(R (R (R Z7290 u52 52) u82 82) u116 116),Z2153,Z2153⟩,(R u127 Z3248 127),Z4678⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4981 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1302,Z6842,Z1302,Z1302⟩,⟨(R Z2475 u44 44),(R (R (R (R Z7715 u52 52) u94 94) u104 104) u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3602⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z5473 u38 38) u87 87) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7055,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z7831 u52 52) u104 104) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3859⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5754 u38 38) u102 102) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1911,(R Z7215 u82 82),Z1911,Z1911⟩,(R (R Z3095 u44 44) u52 52),(R (R (R Z4334 u38 38) u87 87) u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5872 u120 120) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2224,(R (R Z7385 u52 52) u116 116),Z2224,Z2224⟩,(R u127 (R u96 Z3300 96) 127),(R (R Z4733 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1363,(R (R (R Z6875 u44 44) u52 52) u116 116),Z1363,Z1363⟩,⟨(R u49 Z2524 49),Z7747,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3690⟩,⟨⟨(R u1 Z415 1),(R (R Z5523 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1734 u38 38),Z7112,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2873,Z3884⟩,⟨⟨Z689,(R (R Z5791 u38 38) u102 102),Z689,Z689⟩,⟨(R Z2025 u104 104),(R (R (R Z7243 u44 44) u82 82) u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3175,Z4456⟩,⟨⟨(R u20 Z973 20),(R (R (R Z6641 u52 52) u104 104) u116 116),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2316,(R (R (R Z7480 u44 44) u52 52) u116 116),Z2316,Z2316⟩,Z3399,(R Z4814 u72 72)⟩⟩,⟨⟨⟨Z139,(R Z5112 u120 120),Z139,Z139⟩,⟨(R u20 Z1403 20),(R (R Z6912 u44 44) u82 82),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2547 49),(R (R Z7766 u52 52) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3724⟩,⟨⟨Z475,(R Z5568 u106 106),Z475,Z475⟩,⟨Z1796,(R (R Z7142 u52 52) u116 116),Z1796,Z1796⟩,(R u113 Z2956 113),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R Z720 u94 94),(R (R Z5807 u38 38) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2104,(R (R (R Z7269 u52 52) u82 82) u116 116),Z2104,Z2104⟩,Z3217,Z4572⟩,⟨⟨(R Z1151 u24 24),(R (R Z6728 u52 52) u116 116),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2349,(R (R Z7631 u52 52) u116 116),Z2349,Z2349⟩,Z3460,(R (R Z4866 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4913 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1290,Z6777,Z1290,Z1290⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z7685 u52 52) u116 116),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3553⟩,⟨⟨(R u65 Z233 65),(R (R Z5176 u106 106) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z7041 u82 82),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2719 49),Z7814,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3826⟩,⟨⟨(R u79 Z557 79),(R (R Z5635 u106 106) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z7171 u52 52) u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u63 Z3025 63),Z4140⟩,⟨⟨Z758,(R (R Z5847 u106 106) u120 120),Z758,Z758⟩,⟨(R Z2157 u44 44),(R (R Z7329 u52 52) u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u127 Z3254 127),Z4694⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4988 u76 76) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1306,(R Z6851 u44 44),Z1306,Z1306⟩,⟨(R Z2479 u44 44),(R Z7722 u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3620⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5477 u38 38) u87 87) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z7065 u52 52) u116 116),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u86 Z2788 86),(R Z7836 u44 44),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3863⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5758 u38 38) u102 102) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1920 u102 102),(R Z7223 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u63 Z3127 63),Z4374⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6159 u52 52) u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2237,(R (R Z7395 u52 52) u116 116),Z2237,Z2237⟩,Z3324,(R (R (R Z4744 u72 72) u76 76) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5041 u76 76) u106 106),Z88,Z88⟩,⟨Z1370,(R (R Z6881 u52 52) u116 116),Z1370,Z1370⟩,⟨(R u113 Z2528 113),(R (R (R Z7751 u52 52) u104 104) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3701⟩,⟨⟨(R u65 Z440 65),Z5547,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1754,(R Z7120 u94 94),Z1754,Z1754⟩,(R (R Z2884 u24 24) u52 52),(R (R Z3974 u72 72) u76 76)⟩,⟨⟨Z693,(R (R Z5795 u38 38) u102 102),Z693,Z693⟩,⟨Z2037,(R Z7248 u82 82),Z2037,Z2037⟩,Z3194,(R (R Z4478 u38 38) u102 102)⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z6669,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨Z2328,Z7577,Z2328,Z2328⟩,Z3418,(R Z4820 u72 72)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5129 u38 38) u102 102),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1410,(R Z6975 u104 104),Z1410,Z1410⟩,⟨(R u49 Z2551 49),(R (R (R Z7779 u52 52) u104 104) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3745⟩,⟨⟨Z491,Z5577,Z491,Z491⟩,⟨Z1800,(R Z7152 u104 104),Z1800,Z1800⟩,Z2977,(R Z4050 u76 76)⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5811 u38 38) u102 102) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2121,(R (R (R (R Z7275 u52 52) u82 82) u104 104) u116 116),Z2121,Z2121⟩,(R Z3226 u94 94),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨Z1236,(R Z6741 u104 104),Z1236,Z1236⟩,⟨Z2355,(R Z7641 u94 94),Z2355,Z2355⟩,Z3488,(R (R (R Z4871 u38 38) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4957 u38 38) u76 76) u87 87) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1294,Z6817,Z1294,Z1294⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7689 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3572⟩,⟨⟨Z244,(R (R Z5424 u87 87) u106 106),Z244,Z244⟩,⟨Z1506,(R Z7045 u82 82),Z1506,Z1506⟩,⟨(R u113 Z2733 113),(R (R (R Z7820 u52 52) u104 104) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3831⟩,⟨⟨(R Z587 u44 44),(R Z5651 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R (R Z7185 u52 52) u82 82) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u127 Z3057 127),(R Z4164 u106 106)⟩,⟨⟨(R u15 Z763 15),Z5853,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2204,(R Z7355 u104 104),Z2204,Z2204⟩,(R u63 Z3265 63),(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5014 u76 76) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1318,(R (R Z6860 u52 52) u116 116),Z1318,Z1318⟩,⟨(R Z2502 u104 104),(R Z7729 u94 94),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3639⟩,⟨⟨Z366,(R (R Z5490 u87 87) u106 106),Z366,Z366⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7096 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),(R (R Z7841 u52 52) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3873⟩,⟨⟨(R u79 Z658 79),(R Z5769 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1978,(R Z7228 u82 82),Z1978,Z1978⟩,(R u127 Z3152 127),(R Z4409 u120 120)⟩,⟨⟨Z917,(R (R Z6339 u52 52) u116 116),Z917,Z917⟩,⟨Z2273,(R Z7446 u104 104),Z2273,Z2273⟩,Z3373,(R (R (R Z4759 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5052 u76 76) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1382,Z6891,Z1382,Z1382⟩,⟨(R u113 Z2532 113),(R (R Z7756 u52 52) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3707⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5552 u38 38) u102 102) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1762 u106 106),(R (R (R Z7125 u52 52) u94 94) u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u49 Z2932 49),(R Z3998 u72 72)⟩,⟨⟨Z704,(R (R (R (R Z5799 u38 38) u102 102) u106 106) u120 120),Z704,Z704⟩,⟨Z2047,(R (R Z7252 u44 44) u82 82),Z2047,Z2047⟩,Z3198,Z4498⟩,⟨⟨(R u86 Z1057 86),(R (R Z6703 u52 52) u116 116),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2340,(R Z7587 u94 94),Z2340,Z2340⟩,Z3434,(R Z4828 u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5157 u38 38) u102 102),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1447,(R (R (R Z6989 u52 52) u94 94) u116 116),Z1447,Z1447⟩,⟨(R u49 Z2607 49),(R (R (R Z7788 u44 44) u52 52) u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3759⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5585 u120 120),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1814,(R Z7156 u104 104),Z1814,Z1814⟩,Z2987,(R Z4074 u76 76)⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5815 u38 38) u102 102) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2134 u106 106),(R Z7279 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3232 63),(R (R (R Z4614 u38 38) u102 102) u124 124)⟩,⟨⟨Z1262,Z6747,Z1262,Z1262⟩,⟨Z2364,(R (R Z7649 u52 52) u116 116),Z2364,Z2364⟩,Z3496,(R (R (R Z4875 u38 38) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1298,(R Z6835 u94 94),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7696 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3579⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5442 u87 87),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z7049 u82 82),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u113 Z2744 113),(R (R Z7826 u44 44) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3848⟩,⟨⟨(R Z591 u44 44),(R (R Z5675 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1892 u38 38),(R (R Z7195 u82 82) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z3068 u124 124),Z4174⟩,⟨⟨(R u79 Z788 79),(R Z5864 u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2217,Z7371,Z2217,Z2217⟩,(R u63 Z3270 63),Z4718⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z6869 u44 44),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2511 49),(R Z7741 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3661⟩,⟨⟨(R Z378 u24 24),(R (R Z5504 u87 87) u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7106,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2846 127),(R (R (R Z7847 u44 44) u52 52) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3880⟩,⟨⟨Z671,Z5779,Z671,Z671⟩,⟨Z2016,(R (R Z7238 u82 82) u94 94),Z2016,Z2016⟩,(R u127 Z3163 127),Z4432⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z6559 u52 52) u116 116),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7468 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3392,(R (R Z4766 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5093 u38 38) u87 87) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1393 u95 95),(R Z6902 u82 82),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2539 113),(R (R (R Z7760 u44 44) u52 52) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3716⟩,⟨⟨Z459,(R (R (R Z5556 u38 38) u102 102) u120 120),Z459,Z459⟩,⟨Z1787,Z7133,Z1787,Z1787⟩,(R u113 Z2947 113),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z712,(R (R Z5803 u38 38) u102 102),Z712,Z712⟩,⟨(R Z2052 u38 38),(R Z7256 u82 82),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3209,Z4512⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z6714 u82 82),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2344,(R (R (R Z7615 u52 52) u104 104) u116 116),Z2344,Z2344⟩,Z3451,(R (R (R Z4840 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z5161 u38 38) u102 102),Z194,Z194⟩,⟨Z1456,(R (R Z7006 u52 52) u116 116),Z1456,Z1456⟩,⟨(R u113 Z2634 113),(R Z7799 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3763⟩,⟨⟨Z512,(R (R Z5617 u38 38) u102 102),Z512,Z512⟩,⟨Z1819,(R (R Z7160 u52 52) u116 116),Z1819,Z1819⟩,(R (R Z3012 u106 106) u124 124),(R Z4102 u76 76)⟩,⟨⟨(R u79 Z742 79),Z5823,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2143,(R (R (R (R Z7284 u44 44) u52 52) u82 82) u116 116),Z2143,Z2143⟩,(R u63 Z3239 63),(R Z4652 u106 106)⟩,⟨⟨Z1274,(R Z6756 u82 82),Z1274,Z1274⟩,⟨(R Z2372 u38 38),(R (R (R Z7670 u52 52) u104 104) u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3517,(R (R Z4888 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4907 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1287,Z6764,Z1287,Z1287⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z7682 u52 52) u116 116),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3540⟩,⟨⟨(R u65 Z225 65),(R Z5170 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1492,(R Z7037 u82 82),Z1492,Z1492⟩,⟨(R u49 Z2705 49),Z7807,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3813⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1848,(R (R Z7167 u52 52) u116 116),Z1848,Z1848⟩,(R (R Z3017 u106 106) u124 124),(R Z4132 u87 87)⟩,⟨⟨(R u79 Z750 79),(R Z5838 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2154,(R (R (R Z7291 u52 52) u82 82) u116 116),Z2154,Z2154⟩,(R u127 Z3249 127),Z4680⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1303,Z6844,Z1303,Z1303⟩,⟨(R Z2476 u44 44),(R (R Z7717 u94 94) u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3603⟩,⟨⟨Z300,(R (R (R (R Z5474 u38 38) u87 87) u102 102) u106 106),Z300,Z300⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7057 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7832 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3860⟩,⟨⟨(R u15 Z634 15),(R (R Z5755 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1912,(R (R Z7216 u82 82) u94 94),Z1912,Z1912⟩,(R (R Z3096 u44 44) u52 52),(R (R (R Z4336 u38 38) u87 87) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5967,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2229,Z7387,Z2229,Z2229⟩,Z3317,(R (R Z4737 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1364,(R (R Z6878 u52 52) u116 116),Z1364,Z1364⟩,⟨(R u113 Z2525 113),(R Z7748 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3691⟩,⟨⟨(R u1 Z426 1),(R Z5529 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1735 u38 38),(R (R Z7115 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2880 u52 52),Z3885⟩,⟨⟨Z690,(R (R Z5792 u38 38) u102 102),Z690,Z690⟩,⟨(R Z2027 u104 104),(R (R Z7244 u82 82) u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3177,(R Z4458 u120 120)⟩,⟨⟨(R u20 Z978 20),(R (R (R Z6643 u52 52) u104 104) u116 116),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2318,(R (R Z7487 u52 52) u116 116),Z2318,Z2318⟩,Z3412,(R Z4816 u72 72)⟩⟩,⟨⟨⟨Z141,Z5114,Z141,Z141⟩,⟨Z1404,(R (R (R Z6914 u52 52) u82 82) u116 116),Z1404,Z1404⟩,⟨(R u49 Z2548 49),(R (R Z7767 u52 52) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3733⟩,⟨⟨Z478,(R (R Z5569 u106 106) u120 120),Z478,Z478⟩,⟨Z1797,Z7144,Z1797,Z1797⟩,(R u113 Z2958 113),(R (R Z4039 u72 72) u120 120)⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5808 u38 38) u102 102) u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2107,(R (R Z7272 u82 82) u104 104),Z2107,Z2107⟩,Z3220,(R (R Z4592 u38 38) u102 102)⟩,⟨⟨(R Z1153 u24 24),(R Z6731 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2351,(R (R Z7636 u94 94) u104 104),Z2351,Z2351⟩,Z3463,(R (R (R Z4868 u38 38) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4918 u76 76) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1291,(R (R Z6790 u52 52) u116 116),Z1291,Z1291⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z7686 u52 52) u116 116),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3557⟩,⟨⟨(R u65 Z237 65),(R Z5177 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z7042 u82 82) u94 94),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2727 113),(R (R Z7816 u52 52) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3828⟩,⟨⟨(R Z562 u76 76),Z5643,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1866 u104 104),(R (R Z7177 u82 82) u94 94),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u63 Z3036 63),Z4152⟩,⟨⟨(R u15 Z759 15),(R (R Z5848 u106 106) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2159 u44 44),(R (R Z7340 u52 52) u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3257 127),Z4696⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4989 u76 76) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R (R Z6853 u52 52) u116 116),Z1307,Z1307⟩,⟨Z2492,(R (R (R (R Z7724 u44 44) u52 52) u94 94) u116 116),Z2492,Z2492⟩,Z3632⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z5478 u38 38) u87 87) u102 102) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1659,Z7067,Z1659,Z1659⟩,⟨(R u86 Z2797 86),(R (R Z7837 u52 52) u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3864⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5759 u38 38) u102 102) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z7224 u52 52) u82 82) u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z3128 63),Z4384⟩,⟨⟨(R u20 Z878 20),(R (R (R Z6223 u52 52) u82 82) u116 116),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z2238,(R (R Z7396 u52 52) u116 116),Z2238,Z2238⟩,Z3325,(R (R (R Z4748 u72 72) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5042 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1371,(R (R Z6882 u52 52) u116 116),Z1371,Z1371⟩,⟨(R u113 Z2529 113),(R Z7753 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3703⟩,⟨⟨(R u65 Z441 65),(R Z5548 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z7121 u94 94) u104 104),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,Z2912,(R Z3978 u72 72)⟩,⟨⟨Z694,(R (R (R Z5796 u38 38) u102 102) u106 106),Z694,Z694⟩,⟨Z2038,(R Z7249 u82 82),Z2038,Z2038⟩,Z3195,(R (R Z4480 u38 38) u102 102)⟩,⟨⟨Z1023,(R (R (R Z6679 u44 44) u52 52) u116 116),Z1023,Z1023⟩,⟨Z2329,(R (R Z7581 u94 94) u104 104),Z2329,Z2329⟩,Z3420,(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5148 u38 38) u102 102),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1414 20),(R (R Z6979 u52 52) u116 116),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2572 113),(R Z7781 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3746⟩,⟨⟨Z502,Z5580,Z502,Z502⟩,⟨Z1808,(R (R Z7153 u44 44) u104 104),Z1808,Z1808⟩,Z2978,(R Z4052 u76 76)⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5812 u38 38) u102 102) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2130 u106 106),(R (R Z7276 u82 82) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R Z3227 u94 94),(R (R Z4606 u38 38) u102 102)⟩,⟨⟨Z1248,Z6742,Z1248,Z1248⟩,⟨Z2358,(R Z7642 u94 94),Z2358,Z2358⟩,Z3491,(R (R (R Z4872 u38 38) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4962 u76 76) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1295,(R Z6824 u44 44),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7690 u94 94) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3575⟩,⟨⟨Z247,(R Z5427 u87 87),Z247,Z247⟩,⟨Z1507,(R (R Z7046 u82 82) u104 104),Z1507,Z1507⟩,⟨(R u113 Z2738 113),(R Z7822 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3832⟩,⟨⟨(R Z588 u44 44),(R (R Z5663 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z7187 u82 82),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u127 Z3061 127),Z4166⟩,⟨⟨(R u15 Z765 15),(R Z5855 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2211 u44 44),Z7356,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u63 Z3266 63),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5019 u76 76) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1324,(R (R Z6864 u44 44) u104 104),Z1324,Z1324⟩,⟨(R Z2504 u104 104),(R (R (R Z7730 u52 52) u94 94) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3641⟩,⟨⟨Z368,(R (R (R Z5491 u87 87) u106 106) u120 120),Z368,Z368⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7100 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),(R (R (R Z7843 u44 44) u52 52) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3874⟩,⟨⟨(R u79 Z659 79),(R (R Z5771 u106 106) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1980,(R (R Z7231 u82 82) u104 104),Z1980,Z1980⟩,(R u127 Z3153 127),(R Z4410 u120 120)⟩,⟨⟨(R u20 Z922 20),(R (R Z6439 u52 52) u116 116),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7448 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3375,(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5054 u76 76) u120 120) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1389 u95 95),(R Z6894 u104 104),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2534 113),Z7757,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3708⟩,⟨⟨(R u65 Z450 65),(R (R Z5553 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7127 u94 94),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u113 Z2940 113),(R Z4002 u72 72)⟩,⟨⟨Z706,(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),Z706,Z706⟩,⟨Z2048,(R Z7253 u82 82),Z2048,Z2048⟩,Z3200,Z4500⟩,⟨⟨(R u86 Z1058 86),(R (R Z6705 u52 52) u116 116),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2341,(R Z7590 u104 104),Z2341,Z2341⟩,Z3436,(R (R (R Z4829 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5158 u38 38) u102 102) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1452,(R Z6991 u94 94),Z1452,Z1452⟩,⟨(R u49 Z2610 49),(R (R Z7795 u52 52) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3760⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5589 u38 38) u102 102),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1815,(R Z7157 u104 104),Z1815,Z1815⟩,Z2990,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2135,(R (R (R Z7280 u52 52) u82 82) u116 116),Z2135,Z2135⟩,(R u63 Z3233 63),(R (R (R Z4616 u38 38) u102 102) u124 124)⟩,⟨⟨Z1264,(R Z6751 u82 82),Z1264,Z1264⟩,⟨Z2367,Z7651,Z2367,Z2367⟩,Z3508,(R (R Z4881 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4975 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1299,(R (R (R Z6836 u52 52) u94 94) u116 116),Z1299,Z1299⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7702 u52 52) u94 94) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3589⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z5445 u38 38) u87 87) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R (R Z7050 u52 52) u82 82) u116 116),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u113 Z2745 113),(R (R (R Z7827 u52 52) u104 104) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3849⟩,⟨⟨Z618,(R (R (R Z5677 u38 38) u102 102) u120 120),Z618,Z618⟩,⟨(R Z1893 u38 38),(R (R Z7197 u44 44) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z3092 u44 44) u52 52),Z4176⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5867 u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2218,(R (R Z7374 u52 52) u116 116),Z2218,Z2218⟩,(R u63 Z3272 63),(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6870,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2514 49),(R Z7743 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3663⟩,⟨⟨(R Z379 u24 24),(R (R (R Z5506 u87 87) u120 120) u124 124),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7107 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),(R (R Z7849 u52 52) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩,⟨⟨Z679,(R Z5788 u124 124),Z679,Z679⟩,⟨Z2019,(R (R Z7239 u82 82) u94 94),Z2019,Z2019⟩,(R u127 Z3164 127),(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R Z967 u84 84),Z6579,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z7471 u52 52) u104 104) u116 116),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3394,(R (R Z4799 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5105,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,(R Z6905 u82 82),Z1394,Z1394⟩,⟨(R u113 Z2540 113),(R Z7762 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3718⟩,⟨⟨Z471,(R (R (R Z5557 u38 38) u102 102) u124 124),Z471,Z471⟩,⟨Z1788,(R (R Z7134 u52 52) u116 116),Z1788,Z1788⟩,(R u113 Z2952 113),(R Z4026 u72 72)⟩,⟨⟨Z715,(R (R (R Z5804 u38 38) u102 102) u120 120),Z715,Z715⟩,⟨Z2083,(R Z7257 u82 82),Z2083,Z2083⟩,Z3211,(R (R Z4556 u38 38) u102 102)⟩,⟨⟨(R u86 Z1112 86),(R Z6720 u94 94),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2345,(R Z7617 u104 104),Z2345,Z2345⟩,Z3452,(R (R (R Z4859 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5162 u38 38) u102 102) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1470,(R Z7018 u104 104),Z1470,Z1470⟩,⟨(R u113 Z2635 113),(R (R (R Z7800 u52 52) u104 104) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3764⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1822,Z7162,Z1822,Z1822⟩,(R Z3013 u124 124),(R Z4106 u76 76)⟩,⟨⟨(R u79 Z743 79),(R Z5826 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2144,(R (R Z7286 u44 44) u82 82),Z2144,Z2144⟩,(R u63 Z3241 63),(R Z4656 u106 106)⟩,⟨⟨Z1282,(R (R Z6757 u82 82) u104 104),Z1282,Z1282⟩,⟨Z2377,(R Z7672 u104 104),Z2377,Z2377⟩,Z3521,(R Z4894 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21338 ok21338)
