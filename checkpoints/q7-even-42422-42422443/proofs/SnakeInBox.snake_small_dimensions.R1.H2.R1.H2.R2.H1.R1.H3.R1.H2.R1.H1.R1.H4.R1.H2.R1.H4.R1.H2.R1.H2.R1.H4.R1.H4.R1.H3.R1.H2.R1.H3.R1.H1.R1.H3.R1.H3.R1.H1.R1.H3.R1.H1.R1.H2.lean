import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s31282 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 7748515297854340235284) (lf 90117)) (node (lf 32438747488267) (lf 1008905279020367896) (lf 32438747488267) (lf 32438747488267)) (node (lf 6510207049) (lf 963869284357554228) (lf 6510207049) (lf 6510207049)) (node (lf 16175194349) (lf 882810542271004722) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476787339) (lf 95668451049518) (lf 990907372917112868) (lf 11476787339)) (node (lf 33538930286629) (lf 1008892084880736284) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 1135020364117164096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 1044909887320064008) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 837748699420622864) (lf 1062947375842558002) (lf 3691192343)) (node (lf 1515700) (lf 8855446047466539712540) (lf 1515700) (lf 1515700)) (node (lf 6510321693) (lf 1008919574282502222) (lf 6510321693) (lf 6510321693)) (node (lf 8657838145) (lf 8560262102494514708488) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 900799098364952592) (lf 1098999263142838332) (lf 1319067)) (node (lf 126457663258758) (lf 117655797940264) (lf 126457663258758) (lf 126457663258758)) (node (lf 1958119) (lf 12818087948) (lf 1958119) (lf 1958119)) (node (lf 3359035) (lf 1062957271447273484) (lf 3359035) (lf 3359035)))) (node (node (node (lf 729663413244969092) (lf 3383707) (lf 8560280123490093989908) (lf 729663413244969092)) (node (lf 61026049810471) (lf 117653516058648) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 8265069186607118663734) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 129749620613180) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 102265520652346) (lf 7231925408891845099558) (lf 13892722831)) (node (lf 134152768102578) (lf 810733702887145500) (lf 134152768102578) (lf 134152768102578)) (node (lf 48933972287513) (lf 1135030259721961536) (lf 48933972287513) (lf 48933972287513)) (node (lf 114852675792889672121417788) (lf 74770817515528) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210760) (lf 7600761199080276983824) (lf 990893079265771576) (lf 84628054252200188107210760)) (node (lf 9224227823600260169882) (lf 1008905279020367912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 131949449314388) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 1044916484389896204) (lf 3244301) (lf 3244301))) (node (node (lf 6509830173) (lf 8855401004873196158992) (lf 9002983993249698086980) (lf 6509830173)) (node (lf 13490495625) (lf 8855337970971087274030) (lf 13490495625) (lf 13490495625)) (node (lf 131957033582792) (lf 122610042732556) (lf 131957033582792) (lf 131957033582792)) (node (lf 3342661) (lf 1044956066809085964) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 95668450738200) (lf 93462515236900) (lf 2617319431)) (node (lf 1974417) (lf 1008919572671741976) (lf 1974417) (lf 1974417)) (node (lf 64327403610195) (lf 900822185693216826) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187076642734132) (lf 972888576562495562) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422773267) (lf 10939727936) (lf 1098969576328626214) (lf 3422773267)) (node (lf 100617327796375) (lf 1008892084880932892) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694811) (lf 1135017065582329928) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056891) (lf 8560054936911655288840) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 79172890591248) (lf 8117513249515194957880) (lf 14698373275)) (node (lf 532543) (lf 102262634922024) (lf 532543) (lf 532543)) (node (lf 9445746397716005191840) (lf 1080983765390327898) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440925) (lf 909818389160312844) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 85766202163224) (lf 9003056058540317540434) (lf 1400995)) (node (lf 128657491869899) (lf 837768491032854580) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846250187) (lf 972882532805312532) (lf 16846250187) (lf 16846250187)) (node (lf 3178841) (lf 1098959680723779604) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760605864921497911300) (lf 1008895937198424092) (lf 107756703416356) (lf 79791760605864921497911300)) (node (lf 6863008549520194945170) (lf 1080983764853276696) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045589) (lf 1080966173204283450) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 1062972122102333528) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46730922074117) (lf 981902377450422358) (lf 8707908129171172032550) (lf 46730922074117)) (node (lf 66524279136297) (lf 927827293198991388) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 963883575726997582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 1044909887320457224) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084564) (lf 837748703581650960) (lf 1044942872669356092) (lf 990879889489084564)) (node (lf 1613893) (lf 1135017065582231592) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 127556167467103) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 1044936275599491084) (lf 3162411) (lf 3162411))) (node (node (lf 819750800901554310) (lf 5637472280) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 565261) (lf 8855337974269622157364) (lf 565261) (lf 565261)) (node (lf 16175194347) (lf 860285396503117862) (lf 16175194347) (lf 16175194347)) (node (lf 3342691) (lf 7231952420594004721684) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 8707745989688981749780) (lf 155659)) (node (lf 10994736874783047434250) (lf 100059853537304) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583948817) (lf 1008905280631341108) (lf 7583948817) (lf 7583948817)) (node (lf 17248952557) (lf 1062947375842844722) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624500363) (lf 95668451344430) (lf 1062968266563715108) (lf 13624500363)) (node (lf 64325255864357) (lf 6641611578635998052380) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426882133) (lf 131948912214080) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250203) (lf 6567707497755597504520) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 79170474541072) (lf 9002920932959310135346) (lf 14429642899)) (node (lf 67623924949035) (lf 9298239962830412316700) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 1135020364117508174) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304157569248) (lf 9003001974662858768392) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1269911) (lf 8043708236831480463376) (lf 7969903274725300846660) (lf 1269911)) (node (lf 5973286981) (lf 119854821228584) (lf 5973286981) (lf 5973286981)) (node (lf 1892519) (lf 105015306240012) (lf 1892519) (lf 1892519)) (node (lf 3350935) (lf 990902974870536204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 89619861667856) (lf 9003074038853966594068) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 8053587992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438002440724053245970) (lf 8855419040162426601526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 945863680263340100) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 963872585778118714) (lf 7231952430489609371686) (lf 13892706439)) (node (lf 31339772796967) (lf 837755296893321244) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769369) (lf 927851480038883400) (lf 66526963769369) (lf 66526963769369)) (node (lf 139105067245789) (lf 1044909887320260616) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 702640714760290320) (lf 7453367412465659838520) (lf 3959660571)) (node (lf 33539064504349) (lf 837769590141796392) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843423) (lf 8855419057754612645974) (lf 1843423) (lf 1843423)) (node (lf 3522833) (lf 101158828146700) (lf 3522833) (lf 3522833))) (node (node (lf 4362346513) (lf 8855419019271705673744) (lf 8707908145663846449220) (lf 4362346513)) (node (lf 128107668906181) (lf 1008901980485746734) (lf 128107668906181) (lf 128107668906181)) (node (lf 16108036296) (lf 127550328922124) (lf 16108036296) (lf 16108036296)) (node (lf 3162451) (lf 1099008059235991564) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122439) (lf 131952334995480) (lf 882803388063301668) (lf 1122439)) (node (lf 63225878470707) (lf 117653516222488) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995624981) (lf 8265069188806141919290) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443654324) (lf 972892981051457618) (lf 16443654324) (lf 16443654324))) (node (node (lf 10403094675) (lf 1008916278633300040) (lf 8117450189224807006246) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 7600959364060951412764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825607806998102042) (lf 963880279473832008) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007727) (lf 828737102253850632) (lf 1007727) (lf 1007727))) (node (node (lf 33537319477261) (lf 7379508356586416799760) (lf 8707836081472738623544) (lf 33537319477261)) (node (lf 1564859) (lf 5637668904) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 1135039055815180400) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 1098969576328445964) (lf 3440927) (lf 3440927))) (node (node (lf 10773348921001831055364) (lf 963856087935844376) (lf 8707908156658962727000) (lf 10773348921001831055364)) (node (lf 614469) (lf 837768494790950964) (lf 614469) (lf 614469)) (node (lf 1941613) (lf 1062930883168428052) (lf 1941613) (lf 1941613)) (node (lf 3342681) (lf 7748380189865518874644) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79174032212100) (lf 95668450738216) (lf 127550328635428) (lf 79174032212100)) (node (lf 8929061901273685835922) (lf 1135030259721961496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 109956800512064) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 1062970465587028060) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 83418980840614172431630340) (lf 119854821228579) (lf 828755793951522858) (lf 83418980840614172431630340)) (node (lf 66524816023605) (lf 1008892084881096732) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057755) (lf 113257751412814) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 7748515291257270468616) (lf 1958111) (lf 1958111))) (node (node (lf 120957017759892) (lf 79170474868752) (lf 990902974870536252) (lf 120957017759892)) (node (lf 13423386756) (lf 1008919572671741992) (lf 13423386756) (lf 13423386756)) (node (lf 7852630117) (lf 666607518017028104) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 111055640952844) (lf 3457327) (lf 3457327))) (node (node (lf 31338833174565) (lf 131948911853592) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241689613) (lf 8265069185507607035956) (lf 6241689613) (lf 6241689613)) (node (lf 16040943823) (lf 882810541465698342) (lf 16040943823) (lf 16040943823)) (node (lf 3342697) (lf 8117396136133673811988) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 8117513229723985657876) (lf 1204357)) (node (lf 15772016811) (lf 1080963973643681816) (lf 15772016811) (lf 15772016811)) (node (lf 925793) (lf 900819985864589366) (lf 925793) (lf 925793)) (node (lf 7852679251) (lf 882806688410271800) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887580933094851559428) (lf 1008905283517022260) (lf 1062977062656868388) (lf 9887580933094851559428)) (node (lf 64325524299797) (lf 6862999529118679597084) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332287348761) (lf 1008923970718318656) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072701) (lf 7748299118475156291592) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 1080943082922508304) (lf 9002983983354093436978) (lf 963870385950048390)) (node (lf 102816351084699) (lf 95665565057064) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 117655797940308) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 81366276538380) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 9298086833846011674640) (lf 7969939303522319876164) (lf 1237135)) (node (lf 48933166948361) (lf 1135030259721961512) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 107764957872140) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 972892974139195404) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 927831143100301328) (lf 882796790993436708) (lf 4630618117)) (node (lf 11745419407) (lf 963880277192015896) (lf 11745419407) (lf 11745419407)) (node (lf 120410953375891) (lf 900822184887844922) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 990899676537126980) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140957193) (lf 1135009371618508858) (lf 8707691956389057855526) (lf 1140957193)) (node (lf 65424633258023) (lf 8264979100320919928860) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509769) (lf 8855365006862502707272) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224653533) (lf 747672308961034248) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361555) (lf 79169132494864) (lf 8560172056890246201400) (lf 10537361555)) (node (lf 68723839311925) (lf 1008906378532012072) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 1008923972329013334) (lf 1843297) (lf 1843297)) (node (lf 3326229) (lf 118753161674764) (lf 3326229) (lf 3326229))) (node (node (lf 15100813457) (lf 1008885489422041104) (lf 8560262138778398425162) (lf 15100813457)) (node (lf 1044953874296242312) (lf 981880384332185646) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8255266859) (lf 134148203995148) (lf 8255266859) (lf 8255266859)) (node (lf 3342675) (lf 81367887282196) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1237127) (lf 819744752848519196) (lf 101159096746020) (lf 1237127)) (node (lf 92487031319405306755432466) (lf 8053751832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076869) (lf 1080966172667183162) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 1062964968028889170) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 1080977171206242382) (lf 7748542329347709157414) (lf 14161207443)) (node (lf 35737953558581) (lf 8855337961075482624028) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 981894677983346760) (lf 138003542139083) (lf 138003542139083)) (node (lf 909407) (lf 8117396129536604045320) (lf 909407) (lf 909407))) (node (node (lf 85837127537679366701088780) (lf 8043591143241168617488) (lf 9003002001051137835064) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 8053588008) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 105014769737770) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 1044932977064558604) (lf 3227941) (lf 3227941))) (node (node (lf 30239724216359) (lf 1134992876326060056) (lf 9003074078436385194076) (lf 30239724216359)) (node (lf 6241738821) (lf 98961684168756) (lf 6241738821) (lf 6241738821)) (node (lf 16175177963) (lf 107764957872164) (lf 16175177963) (lf 16175177963)) (node (lf 3539291) (lf 8707610881700160389140) (lf 3539291) (lf 3539291)))) (node (node (node (lf 109960827576452) (lf 119857706909736) (lf 945863679390810148) (lf 109960827576452)) (node (lf 31339638579221) (lf 810733698323644444) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415315) (lf 109959216431168) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 666607512983797768) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85771907383428) (lf 123156242038880) (lf 8560172049193664806954) (lf 85771907383428)) (node (lf 35737953443865) (lf 8043744272225569259548) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398294557) (lf 8855401038958056620110) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 8707745983091911983112) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 1080943082922835984) (lf 990907372917112892) (lf 221207)) (node (lf 15503843529) (lf 117653516222504) (lf 15503843529) (lf 15503843529)) (node (lf 7852564517) (lf 882780300131205128) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 127550328635404) (lf 3277107) (lf 3277107))) (node (node (lf 57728185999399) (lf 95663149137944) (lf 57728185999399) (lf 57728185999399)) (node (lf 16040714443) (lf 963869282075836468) (lf 16040714443) (lf 16040714443)) (node (lf 16040714415) (lf 1044940128051331110) (lf 16040714415) (lf 16040714415)) (node (lf 3457393) (lf 882786895388966932) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 8117540251321749930004) (lf 1335431)) (node (lf 1941675) (lf 1135009369000722456) (lf 1941675) (lf 1941675)) (node (lf 6510157841) (lf 1135007169977516086) (lf 6510157841) (lf 6510157841)) (node (lf 7718199347) (lf 118760074313788) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 981884785264377910) (lf 7231889380094826070054) (lf 5301985295)) (node (lf 134702591025331) (lf 810733700471226396) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287332425) (lf 1080983764853276736) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329366077) (lf 9002677715489687502856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48932092846089) (lf 6641530507245635469328) (lf 882806686598266936) (lf 48932092846089)) (node (lf 855786745484361882) (lf 900818886352863272) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1135030266232520860) (lf 119854821228628) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211529) (lf 882786895388639244) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 1080943082922999824) (lf 9002956971651933814852) (lf 1318945)) (node (lf 7047028745) (lf 95663149285422) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 115461539381260) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178821) (lf 990910671452045324) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 1080953530431176720) (lf 990883183660941348) (lf 10000343173)) (node (lf 131403384971431) (lf 109959216431128) (lf 131403384971431) (lf 131403384971431)) (node (lf 133055538421906) (lf 1008908577555349562) (lf 133055538421906) (lf 133055538421906)) (node (lf 112434676557187077582389300) (lf 1062957271447494724) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 87970662170760) (lf 117658683621440) (lf 972868784883204134) (lf 87970662170760)) (node (lf 101717107957911) (lf 900805692213428252) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564376776) (lf 981894675970031688) (lf 14564376776) (lf 14564376776)) (node (lf 1153060609606975708) (lf 8560036922513145774088) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627475) (lf 963849490866176016) (lf 8117477220718175928376) (lf 12550627475)) (node (lf 11658900736126696767540) (lf 900822184887795752) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 123709890961569) (lf 1135024762164019286) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490073) (lf 801731996492808204) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 1134986279257047056) (lf 8707836095766389784658) (lf 319523)) (node (lf 129207314800843) (lf 7379517383576880857140) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 882810540257738772) (lf 15906726091) (lf 15906726091)) (node (lf 3359063) (lf 972858889278357524) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133852274697) (lf 927831143905607708) (lf 990893079265738788) (lf 40133852274697)) (node (lf 102816485367955) (lf 1080981565829988376) (lf 102816485367955) (lf 102816485367955)) (node (lf 48933972254741) (lf 8265105217603160948794) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 990910671653404760) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 119857706909780) (lf 8560262118987189125158) (lf 1220629)) (node (lf 35737953558569) (lf 7896134290838605381660) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 9298167929425630068808) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 882780298319200264) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 9297969740255699828752) (lf 909834881834975292) (lf 85837127663781805736230924)) (node (lf 11806492703664705568800) (lf 963880277192015912) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 107764958093380) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 909828284765110284) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120682653817520134) (lf 102258474024984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738765) (lf 1135006070465888308) (lf 6241738765) (lf 6241738765)) (node (lf 7584211023) (lf 127556167467044) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 7231925398996240449556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033271307) (lf 138549404860456) (lf 1062957271447273508) (lf 5033271307)) (node (lf 64325524299827) (lf 927827290380107804) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804250415255) (lf 981897974504865856) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615675) (lf 74770817318920) (lf 8389615675) (lf 8389615675))) (node (node (lf 98966516703364) (lf 702640708586242064) (lf 9002839868166017318962) (lf 98966516703364)) (node (lf 94300641436780481776877608) (lf 9298122869240100470812) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6510321749) (lf 8855419053356566134862) (lf 6510321749) (lf 6510321749)) (node (lf 8658034801) (lf 8707773004689676255240) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 900799095949033488) (lf 1044953867785797692) (lf 188431)) (node (lf 15503909071) (lf 8053751848) (lf 15503909071) (lf 15503909071)) (node (lf 16040927463) (lf 1062924286098661384) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 945863679390810124) (lf 3359031) (lf 3359031))) (node (node (lf 57727112224777) (lf 98960341893144) (lf 57727112224777) (lf 57727112224777)) (node (lf 647241) (lf 1135006070466052148) (lf 647241) (lf 647241)) (node (lf 7584194665) (lf 882810541734133802) (lf 7584194665) (lf 7584194665)) (node (lf 3195253) (lf 1044916484390223892) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 7969876226739257507860) (lf 155653)) (node (lf 58827831894059) (lf 1080962874132037656) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583948873) (lf 9298122882434240004148) (lf 7583948873) (lf 7583948873)) (node (lf 16175194345) (lf 882803389875388466) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624270987) (lf 981880387217866798) (lf 1098993765584617508) (lf 13624270987)) (node (lf 33538930286613) (lf 1080949679992406044) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 117653516222528) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 1062924286097981448) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 79169132363792) (lf 1098976173398392882) (lf 5838675991)) (node (lf 1531963) (lf 1008892086491807772) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 9298167932724164952142) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050865) (lf 8707836055084459556872) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 9298059812248247402512) (lf 1062977062656868412) (lf 1319063)) (node (lf 126458200129670) (lf 1135024762163740712) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040911015) (lf 6375637004) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 1098986069003108364) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3441023) (lf 9003001981259928535060) (lf 1089541)) (node (lf 61026049810447) (lf 119852807749656) (lf 61026049810447) (lf 61026049810447)) (node (lf 50033618231379) (lf 9298086854736732602422) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 909834889686761540) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 900822190994817082) (lf 7453286337776762372134) (lf 11745222795)) (node (lf 134152566751380) (lf 9297969746852769595420) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426865689) (lf 131949449314368) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852565098911132447113276) (lf 882780298319003656) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 84628054252200188107194376) (lf 702640712344371216) (lf 1044936275599523896) (lf 84628054252200188107194376)) (node (lf 35738222026805) (lf 1080962874132037672) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 1135039055815114836) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 1062930883167813644) (lf 3293453) (lf 3293453))) (node (node (lf 2214797329) (lf 963849493148254224) (lf 8560280149878373056580) (lf 2214797329)) (node (lf 15638143177) (lf 927837186387722286) (lf 15638143177) (lf 15638143177)) (node (lf 16108036326) (lf 120959097602060) (lf 16108036326) (lf 16108036326)) (node (lf 3162443) (lf 1062970465587003404) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 102265520603160) (lf 1044928579017981988) (lf 9597689991)) (node (lf 16107552912) (lf 1080977167783411736) (lf 16107552912) (lf 16107552912)) (node (lf 48933972369429) (lf 8855337977568157040698) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576181) (lf 1004421477716131914) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570256915) (lf 138549404860480) (lf 7453367402570055188518) (lf 5570256915)) (node (lf 135801968418983) (lf 1080949679992602652) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961290) (lf 8043744296414825070664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056887) (lf 7231925392399170682888) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 1134986279256391696) (lf 9002956965054864048184) (lf 8043618171440365453450)) (node (lf 516155) (lf 1135009369000722472) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 9298239996915272777818) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473693) (lf 972868784883023884) (lf 3473693) (lf 3473693))) (node (node (lf 1466531) (lf 900805692213133336) (lf 8560280160873489334360) (lf 1466531)) (node (lf 119860593516682) (lf 7379535397975390371892) (lf 119860593516682) (lf 119860593516682)) (node (lf 16846250155) (lf 972858889748545556) (lf 16846250155) (lf 16846250155)) (node (lf 3211609) (lf 6789149498030877360148) (lf 3211609) (lf 3211609)))) (node (node (node (lf 79791760605869319544422404) (lf 1080953531236483100) (lf 111055640952868) (lf 79791760605869319544422404)) (node (lf 8929061901273753084066) (lf 119854821228568) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135043605) (lf 9298239979323086733370) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 1098997069152944216) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801155093) (lf 1008923975214694486) (lf 9003056034351061729318) (lf 46732801155093)) (node (lf 66524279136281) (lf 9298086840443081441308) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 981897974504915022) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 1062924286098374664) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084564) (lf 9297996761853464100880) (lf 1062957271447273532) (lf 990879889489084564)) (node (lf 5704851525) (lf 113255335444520) (lf 5704851525) (lf 5704851525)) (node (lf 7852597349) (lf 129755190755423) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 1062950674377408524) (lf 3244331) (lf 3244331))) (node (node (lf 1035927981531652258) (lf 117653515862040) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 893021) (lf 900818889574252596) (lf 893021) (lf 893021)) (node (lf 16175194343) (lf 860288695038050342) (lf 16175194343) (lf 16175194343)) (node (lf 3211625) (lf 7453313349478921994260) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 9002893894868871446548) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 900819985864507416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 794697) (lf 9298167918430513791028) (lf 794697) (lf 794697)) (node (lf 17248952553) (lf 1098983324385181746) (lf 17248952553) (lf 17248952553))) (node (node (lf 909820593553129611) (lf 1135002774548742190) (lf 1098997064119549988) (lf 909820593553129611)) (node (lf 64325255864341) (lf 6862972507520915324956) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603545) (lf 8053751872) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250171) (lf 6789068426640514777096) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 963849490866044944) (lf 8117513246216660074546) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 1134992876326813724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369885) (lf 981902372551442516) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 8707908112678497615880) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 8265069165716397735952) (lf 8117477227315245695044) (lf 1269903)) (node (lf 7047028805) (lf 1135026961187029032) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 97862910623756) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 1044946171204288524) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 783715955024183312) (lf 765703198936973348) (lf 4630585349)) (node (lf 11745452199) (lf 138546787123224) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020455122562727954) (lf 981884782378696758) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 972885284470063172) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 981886984287633466) (lf 7748461264554416341030) (lf 13892968591)) (node (lf 31339772698647) (lf 7379535384781250838556) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426767385) (lf 7896134315027861192776) (lf 66526426767385) (lf 66526426767385)) (node (lf 139105067180253) (lf 1062924286098178056) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107144219) (lf 9297861653864642740240) (lf 7748515317645549535288) (lf 6107144219)) (node (lf 68723570860085) (lf 100059853537320) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 981902374564741206) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 4026826764) (lf 3178773) (lf 3178773))) (node (node (lf 6510092321) (lf 981863891657768976) (lf 9003056050843736145988) (lf 6510092321)) (node (lf 119310502109321) (lf 1080959575597416494) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925227) (lf 129755190755340) (lf 1925227) (lf 1925227)) (node (lf 3195219) (lf 747678904554389524) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208351879) (lf 89620666974236) (lf 972875381952888868) (lf 11208351879)) (node (lf 92484965266054652776169490) (lf 119852807913496) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135158341) (lf 927843785873408058) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908754100) (lf 972892974609006674) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 12013707411) (lf 1135017068199903304) (lf 8560172046994641551398) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 900805693018800156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 9298122893429356281928) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 7231952413996934955016) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 7600869285471334072336) (lf 9002983986652628320312) (lf 33537050976269)) (node (lf 1564855) (lf 117653516058664) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 105012488036360) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 93462515236876) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414891845003001860) (lf 1008892084880637976) (lf 9003056061838852423768) (lf 88255274414891845003001860)) (node (lf 761931) (lf 9297996781644673400884) (lf 761931) (lf 761931)) (node (lf 8389533805) (lf 1098959680724262932) (lf 8389533805) (lf 8389533805)) (node (lf 3391835) (lf 7969741118750436147220) (lf 3391835) (lf 3391835)))) (node (node (node (lf 900799099506311300) (lf 102265520603176) (lf 129749620326436) (lf 900799099506311300)) (node (lf 1482805) (lf 131949449314328) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 981894675969933376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943288) (lf 1098999263142862940) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980840616371454885892) (lf 119854821228611) (lf 882798990016872490) (lf 83418980840616371454885892)) (node (lf 31339638497305) (lf 1080949679992766492) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555816989) (lf 1135020364117213262) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 7969876220142187741192) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 963849490866372624) (lf 1044946171204288572) (lf 270363)) (node (lf 13423386756) (lf 1080977167783411752) (lf 13423386756) (lf 13423386756)) (node (lf 7315693637) (lf 74773166325768) (lf 7315693637) (lf 7315693637)) (node (lf 3522863) (lf 115454224334860) (lf 3522863) (lf 3522863))) (node (node (lf 22542605918217) (lf 8053391384) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315431437) (lf 8855364995867386429492) (lf 7315431437) (lf 7315431437)) (node (lf 16040943791) (lf 882796792805621798) (lf 16040943791) (lf 16040943791)) (node (lf 3244397) (lf 8560117993903508357140) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 8560235087493820203028) (lf 1335429)) (node (lf 12550758539) (lf 100063611633688) (lf 12550758539) (lf 12550758539)) (node (lf 794641) (lf 981884780365217846) (lf 794641) (lf 794641)) (node (lf 7852679219) (lf 1044940129259290680) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 1080962877555081268) (lf 1099005860212703268) (lf 1171471)) (node (lf 64324987297813) (lf 810733699129049116) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882121) (lf 1080981565829988416) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727732019261) (lf 8117233999950018412552) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759285257) (lf 79172890460176) (lf 9003001997752602951730) (lf 31337759285257)) (node (lf 138001260109995) (lf 819754091852234792) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 1135024762163740756) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293443) (lf 747678904554258444) (lf 3293443) (lf 3293443))) (node (node (lf 1564823) (lf 963849490866536464) (lf 8117513256112264724548) (lf 1564823)) (node (lf 57729259970569) (lf 131949449314344) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 107758515421196) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506497) (lf 1044950569250865164) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 89619862028304) (lf 909818389160312868) (lf 2483200005)) (node (lf 16040452263) (lf 981894675969933336) (lf 16040452263) (lf 16040452263)) (node (lf 133055538446547) (lf 927843783054721082) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727597867061) (lf 1044942878508122180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035172900632860393480) (lf 109962102112320) (lf 9002839861568947552294) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 8855274910680699322396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 927851482454802504) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664527069) (lf 7231871349203642138632) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361547) (lf 900799095143464976) (lf 8707746009480191049784) (lf 10537361547)) (node (lf 68723839311901) (lf 1080963973643681832) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321753) (lf 9298167937122211463254) (lf 6510321753) (lf 6510321753)) (node (lf 3375385) (lf 127550328438796) (lf 3375385) (lf 3375385))) (node (node (lf 123156108116112) (lf 9298167898639304491024) (lf 8707836091368343273546) (lf 123156108116112)) (node (lf 1663051) (lf 1135002771931463726) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 81370236092436) (lf 7181262891) (lf 7181262891)) (node (lf 3391829) (lf 882786895388770324) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 837759151358033948) (lf 882806686598234148) (lf 1368199)) (node (lf 102816619602099) (lf 138546787287064) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672078421) (lf 102262635135034) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147479) (lf 1098993770618060882) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 113260637388878) (lf 8707773021182350671910) (lf 12013756563)) (node (lf 31339772813353) (lf 900805695434719260) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733373595) (lf 9298140907827865796680) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 8560117987306438590472) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 8264952072126085890064) (lf 8707908139066776682552) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 138546787123240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 105015306608690) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 1098976173398310924) (lf 3260709) (lf 3260709))) (node (node (lf 25841275035655) (lf 95660598951960) (lf 9003074085033454960744) (lf 25841275035655)) (node (lf 7315480645) (lf 1008905279020466228) (lf 7315480645) (lf 7315480645)) (node (lf 16980484331) (lf 107758515421220) (lf 16980484331) (lf 16980484331)) (node (lf 3318163) (lf 9002758786880050085908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 123156241842216) (lf 972885277557686308) (lf 1138699)) (node (lf 64325255864371) (lf 837755296490520604) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748119) (lf 1135017065582231616) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955257345633878072) (lf 74769206706184) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 98966516703378) (lf 1135030262339436640) (lf 8117540263416377835562) (lf 98966516703378)) (node (lf 66524816023593) (lf 8265105201110486532124) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369947) (lf 963883578008715342) (lf 8389369947) (lf 8389369947)) (node (lf 8658067569) (lf 9002893888271801679880) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 79172890787856) (lf 1044950569250865212) (lf 221199)) (node (lf 13893181575) (lf 119852807913512) (lf 13893181575) (lf 13893181575)) (node (lf 6778560549) (lf 945830694914506760) (lf 6778560549) (lf 6778560549)) (node (lf 3309875) (lf 129749620326412) (lf 3309875) (lf 3309875))) (node (node (lf 57727112241161) (lf 95665565057048) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197967) (lf 1008905279020630068) (lf 13893197967) (lf 13893197967)) (node (lf 8855513644349823500462) (lf 1062954526560845862) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3482023) (lf 909808493555843092) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 8560262109091584475156) (lf 1204363)) (node (lf 1933482) (lf 109955995140120) (lf 1933482) (lf 1933482)) (node (lf 7583899665) (lf 8043681236124437119030) (lf 7583899665) (lf 7583899665)) (node (lf 16577896691) (lf 118753631862844) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 1008906383028650038) (lf 7453250308979743342630) (lf 9731956875)) (node (lf 134702322573461) (lf 7896017197248293535772) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526963769429) (lf 119854821228608) (lf 66526963769429) (lf 66526963769429)) (node (lf 114852675792889672658419804) (lf 747672307484622856) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84626873552489231146975240) (lf 6862891436130552741904) (lf 909828284765143096) (lf 84626873552489231146975240)) (node (lf 1126004372998078634) (lf 927840484519739432) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138553297944732) (lf 1080987063388209236) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293449) (lf 909808493555515404) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 79172890951696) (lf 8117540277710028996676) (lf 2214830105)) (node (lf 57730333745161) (lf 95665565204526) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751456828358694338600) (lf 115455096930316) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 1044953867785797644) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 1134996725959720976) (lf 1044926379994693668) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 113255335444504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970954113170) (lf 1080966172667019322) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 112434676557187077582258228) (lf 1098986074036666436) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1204243) (lf 119857706909760) (lf 990883183661121574) (lf 1204243)) (node (lf 135802102669491) (lf 927827290380304412) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866687688) (lf 1008916274136907848) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153060609606910172) (lf 8707610875103090622472) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111123) (lf 981863889644093456) (lf 8560199078488010473528) (lf 14698111123)) (node (lf 11658900734477227950108) (lf 102260219002920) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 141302345474209) (lf 8855446081551400173658) (lf 141302345474209) (lf 141302345474209)) (node (lf 3522841) (lf 828753594659684364) (lf 3522841) (lf 3522841))) (node (node (lf 352291) (lf 85764591550488) (lf 9002984000946279481426) (lf 352291)) (node (lf 120410416439435) (lf 8855256909476329340980) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 882786897200971796) (lf 15906726059) (lf 15906726059)) (node (lf 3408215) (lf 990873288056274964) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40134926016521) (lf 89620667334684) (lf 1044936275599491108) (lf 40134926016521)) (node (lf 133603213615283) (lf 117655797940248) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327403610133) (lf 9298122885732774887482) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 1044953867785855064) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496389) (lf 123156241842260) (lf 8707836071577133973542) (lf 15944596496389)) (node (lf 35737953558553) (lf 8043708243428550230044) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 1080973869785677896) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 909801896486076424) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230805) (lf 819734301314039824) (lf 945863679390810172) (lf 121506572230805)) (node (lf 565315) (lf 1008916274136809512) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 115461539487826) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 945857082320945164) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120685952352403462) (lf 4295295000) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7315480589) (lf 900818887158333492) (lf 7315480589) (lf 7315480589)) (node (lf 7584210991) (lf 127550328922148) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 8560090972305744085012) (lf 3539297) (lf 3539297)))) (node (node (node (lf 5033287691) (lf 810743601377476654) (lf 1098986069003108388) (lf 5033287691)) (node (lf 29140480991253) (lf 85767544438812) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650899) (lf 1008919572671742016) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 882780298318807048) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 79167521751056) (lf 882803388063383602) (lf 1237015)) (node (lf 12416630964) (lf 8265123215508996046876) (lf 12416630964) (lf 12416630964)) (node (lf 68725987057749) (lf 981897976518230094) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 8117513223126915891208) (lf 8658034785) (lf 8658034785))) (node (node (lf 778263) (lf 8043681215233716191248) (lf 1062968266563715132) (lf 778263)) (node (lf 14430101639) (lf 138546787287080) (lf 14430101639) (lf 14430101639)) (node (lf 16577798375) (lf 1098953083654496264) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 972885277557686284) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999369) (lf 900818886352863256) (lf 57728185999369) (lf 57728185999369)) (node (lf 794703) (lf 8043744285419708792884) (lf 794703) (lf 794703)) (node (lf 8657969257) (lf 882798991828877354) (lf 8657969257) (lf 8657969257)) (node (lf 3277173) (lf 1062930883168141332) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 8117450179329202356244) (lf 286725)) (node (lf 10994520702000933650442) (lf 98964099989528) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7584096335) (lf 981883682867068980) (lf 7584096335) (lf 7584096335)) (node (lf 141303419347177) (lf 972882534818578482) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476885643) (lf 1008901984982138926) (lf 990910671452045348) (lf 11476885643)) (node (lf 64325524332597) (lf 85769960357916) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332287348821) (lf 119852807913536) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315739) (lf 666607514057605128) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691175955) (lf 900799095143333904) (lf 8117450195821876772914) (lf 3691175955)) (node (lf 33539064487979) (lf 9298167905236374257692) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369941) (lf 1080977168320561230) (lf 8389369941) (lf 8389369941)) (node (lf 17249050849) (lf 9002983960264349253640) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 927820693713305616) (lf 1099005860212703292) (lf 1319055)) (node (lf 126458200178822) (lf 1008926169741606952) (lf 126458200178822) (lf 126458200178822)) (node (lf 2023655) (lf 105014500835340) (lf 2023655) (lf 2023655)) (node (lf 3506491) (lf 945866977925742604) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3506559) (lf 8707908119275567382548) (lf 872488965)) (node (lf 11142112669538808283150) (lf 123151745286168) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222141603906) (lf 1080963973643927606) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 909834883244310596) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 927843788759089210) (lf 9002812839971183280166) (lf 13892706443)) (node (lf 134152768102548) (lf 6863008536317934354460) (lf 134152768102548) (lf 134152768102548)) (node (lf 66526963769417) (lf 1135039055815114816) (lf 66526963769417) (lf 66526963769417)) (node (lf 114852675792886373586534460) (lf 972852292208590856) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269787) (lf 7895909104260166680592) (lf 1062950674377441336) (lf 1269787)) (node (lf 35738222026781) (lf 98964099989544) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 138546787582036) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 1098959680723648524) (lf 3457297) (lf 3457297))) (node (node (lf 4362346521) (lf 9298122862643030704144) (lf 8707854102468317904964) (lf 4362346521)) (node (lf 14564270217) (lf 9298086850338686091310) (lf 14564270217) (lf 14564270217)) (node (lf 131957033582792) (lf 120952655151116) (lf 131957033582792) (lf 131957033582792)) (node (lf 3211601) (lf 1062977062656868364) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 10939269144) (lf 828760191729549348) (lf 10134560903)) (node (lf 1466419) (lf 113257751363608) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 900822188109135930) (lf 51132995625029) (lf 51132995625029)) (node (lf 16913441010) (lf 1044946171204460618) (lf 16913441010) (lf 16913441010))) (node (node (lf 5570453523) (lf 109962102210632) (lf 7748515307749944885286) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 85769960554524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 8265105225299742343240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 8560090965708674318344) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 783705505637187600) (lf 8117540271112959230008) (lf 1286173)) (node (lf 516151) (lf 109955995140136) (lf 516151) (lf 516151)) (node (lf 1153045214564909216) (lf 1080987063925211232) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490077) (lf 990883183660941324) (lf 3490077) (lf 3490077))) (node (node (lf 10773132748219717271556) (lf 927827290380009496) (lf 8707854113463434182744) (lf 10773132748219717271556)) (node (lf 128656686538890) (lf 8264979113515059462196) (lf 128656686538890) (lf 128656686538890)) (node (lf 15772246187) (lf 990873288258060308) (lf 15772246187) (lf 15772246187)) (node (lf 3277145) (lf 747678906030800916) (lf 3277145) (lf 3277145)))) (node (node (node (lf 110510650499207) (lf 89620667629596) (lf 118753161871396) (lf 110510650499207)) (node (lf 8929043885775664726162) (lf 1080987063388209176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 1135009369001230394) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528305946681) (lf 1098997064119607384) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 46732801187861) (lf 1008926174237950042) (lf 801734196187250730) (lf 46732801187861)) (node (lf 35737953542185) (lf 963856087936303132) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555817045) (lf 1008919572671791182) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023663) (lf 1098953083654209544) (lf 2023663) (lf 2023663))) (node (node (lf 120957017759898) (lf 900799095143661584) (lf 1098986069003108412) (lf 120957017759898)) (node (lf 97926681115941660810297348) (lf 963883575726948392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 105012487356424) (lf 7047258181) (lf 7047258181)) (node (lf 3260715) (lf 1098979471933243404) (lf 3260715) (lf 3260715))) (node (node (lf 1035923583015338118) (lf 119852807553048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 761869) (lf 9298059832039456702516) (lf 761869) (lf 761869)) (node (lf 16175194319) (lf 105014501015590) (lf 16175194319) (lf 16175194319)) (node (lf 3260777) (lf 7748461254658811691028) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 8707773011286746021908) (lf 1106053)) (node (lf 12550791339) (lf 927841584031383576) (lf 12550791339) (lf 12550791339)) (node (lf 925769) (lf 1080962874669400116) (lf 925769) (lf 925769)) (node (lf 1153054011731837160) (lf 105015708975160) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1946263563) (lf 837768497676632116) (lf 1044956066809085988) (lf 1946263563)) (node (lf 33538661720085) (lf 7600842270470639566876) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348809) (lf 138546787287104) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846119099) (lf 666607515668217864) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 981863889643962384) (lf 9002956961756329164850) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 95661806960680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 1008923970718318676) (lf 139103322218715) (lf 139103322218715)) (node (lf 3219847) (lf 9003056017858387312648) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 8855364976076177129488) (lf 8560199085085080240196) (lf 1564827)) (node (lf 4899512329) (lf 1080987063388209192) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642341) (lf 105015708942348) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408193) (lf 1062960569982205964) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 837759150552727568) (lf 828753594659684388) (lf 1409392645)) (node (lf 11745452175) (lf 927851479636181016) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020456222074355730) (lf 1080963974181027894) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 972885278027612228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 1008908582051905594) (lf 7969822193439333613606) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 837755298235498524) (lf 65424767508519) (lf 65424767508519)) (node (lf 103972048137830297584173128) (lf 8043708267617806041160) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 141304224719085) (lf 1098953083654012936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107389979) (lf 810727101253877776) (lf 7969876246530466807864) (lf 6107389979)) (node (lf 68723570860061) (lf 900819985864507432) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 9298140915524447191126) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 107756703219724) (lf 3277077) (lf 3277077))) (node (node (lf 10805813393) (lf 9298140877041540218896) (lf 9003074065242245660740) (lf 10805813393)) (node (lf 128106595131529) (lf 95665565368366) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 129749620613132) (lf 7315742763) (lf 7315742763)) (node (lf 3277139) (lf 801722100888141844) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1171591) (lf 783715955829489692) (lf 990889780730806308) (lf 1171591)) (node (lf 92487031319406406334308386) (lf 123151745450008) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 46734814781461) (lf 9298086856935755857978) (lf 46734814781461) (lf 46734814781461)) (node (lf 16913440948) (lf 990907373118521426) (lf 16913440948) (lf 16913440948))) (node (node (lf 14161191059) (lf 981897979403911246) (lf 8707745999584586399782) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8043681221830785957916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 8265123239698251857992) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 7748461248061741924360) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 810727103401459728) (lf 8560280143281303289912) (lf 51131384569877)) (node (lf 1564847) (lf 123151745286184) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 12818571276) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 1044928579017981964) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927598900822020) (lf 1080949679992307736) (lf 9003074076237361938520) (lf 10773348927598900822020)) (node (lf 893003) (lf 900818886352961588) (lf 893003) (lf 893003)) (node (lf 13429788193594314408036) (lf 105014500835364) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473755) (lf 8117315071340380995604) (lf 3473755) (lf 3473755)))) (node (node (node (lf 109960357789828) (lf 10939269160) (lf 134148203708452) (lf 109960357789828)) (node (lf 33538930286643) (lf 1135039055815114776) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856315822102) (lf 1008916274136809536) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 113643749955258445950812216) (lf 1062977062656868447) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339626131) (lf 1135026963804553306) (lf 972870983906459690) (lf 99516339626131)) (node (lf 66524279119913) (lf 85769960718364) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241869909) (lf 8043744299713359953998) (lf 6241869909) (lf 6241869909)) (node (lf 9445859000902036996286) (lf 8117450172732132589576) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 981863889644290064) (lf 1062960569982206012) (lf 270359)) (node (lf 1613956) (lf 113257751363624) (lf 1613956) (lf 1613956)) (node (lf 7315693605) (lf 860278797419986952) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 118753161871372) (lf 3162419) (lf 3162419))) (node (node (lf 57727112241189) (lf 138546786926616) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315628045) (lf 927840487338524724) (lf 7315628045) (lf 7315628045)) (node (lf 16040911055) (lf 945860936248999974) (lf 16040911055) (lf 16040911055)) (node (lf 3285391) (lf 8707691946493453205524) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 8707809040083765051412) (lf 1138823)) (node (lf 15772115115) (lf 102258876825624) (lf 15772115115) (lf 15772115115)) (node (lf 925713) (lf 1080963973643763766) (lf 925713) (lf 925713)) (node (lf 7986896947) (lf 107764957872188) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 1135006073083625524) (lf 1099008059235991588) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 7379508363183486566428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106505241) (lf 117655797940288) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926889558077) (lf 8559955857719852957704) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 48929945329673) (lf 1134986279256260624) (lf 9003056040948131495986) (lf 48929945329673)) (node (lf 138001260109979) (lf 837768490630152232) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553499295962) (lf 1008926169741606996) (lf 138553499295962) (lf 138553499295962)) (node (lf 3318163) (lf 828743699054886924) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 981863889644453904) (lf 8560235113882099269700) (lf 1564815)) (node (lf 7047159881) (lf 1135039055815114792) (lf 7047159881) (lf 7047159881)) (node (lf 66527500509225) (lf 111063492804620) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522881) (lf 1062964968028782604) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 981874338628845584) (lf 945847186716147748) (lf 4630683653)) (node (lf 16040452239) (lf 1008916274136809496) (lf 16040452239) (lf 16040452239)) (node (lf 119861130453138) (lf 102260219052090) (lf 119861130453138) (lf 119861130453138)) (node (lf 66528305913909) (lf 1044942872669577284) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956873) (lf 113260637044800) (lf 882796790993616934) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 837755300651417628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687688) (lf 9298086864632337252424) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345131228) (lf 7969741112153366380552) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550643867) (lf 927820693310341136) (lf 9002893914660080746552) (lf 12550643867)) (node (lf 68723570810909) (lf 100063611633704) (lf 68723570810909) (lf 68723570810909)) (node (lf 106390194929471084095537184) (lf 1080981566367072342) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3408153) (lf 129749620129804) (lf 3408153) (lf 3408153))) (node (node (lf 1335331) (lf 1080943083460100112) (lf 8707854105766852788298) (lf 1335331)) (node (lf 6107553867) (lf 6863008549512073887796) (lf 6107553867) (lf 6107553867)) (node (lf 16040960235) (lf 860278798225293332) (lf 16040960235) (lf 16040960235)) (node (lf 3424597) (lf 909808493555646484) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 89620667170844) (lf 945857082320945188) (lf 1122313)) (node (lf 100617462112403) (lf 981902372551442456) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076821) (lf 1135009369000935482) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147447) (lf 1098993765584724050) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1135020366734786638) (lf 9002956955159259398182) (lf 14161240211)) (node (lf 31339772813337) (lf 9298059818845317169180) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855819) (lf 8855446071655795523656) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 8707691939896383438856) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 8855247882485865283600) (lf 9003056044246666379320) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 927851479636181032) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 105015709261880) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 101159096745996) (lf 3309861) (lf 3309861))) (node (node (lf 30239724199943) (lf 98959536488472) (lf 30239724199943) (lf 30239724199943)) (node (lf 5033730061) (lf 1080962874132135988) (lf 5033730061) (lf 5033730061)) (node (lf 16980517101) (lf 115455096930340) (lf 16980517101) (lf 16980517101)) (node (lf 3440993) (lf 9002776801278559600660) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1812045835) (lf 131952334995496) (lf 990899676335603748) (lf 1812045835)) (node (lf 33538661834789) (lf 85766202261532) (lf 33538661834789) (lf 33538661834789)) (node (lf 16577667287) (lf 113255335444544) (lf 16577667287) (lf 16577667287)) (node (lf 2056315) (lf 747672307484426248) (lf 2056315) (lf 2056315))) (node (node (lf 98966046916740) (lf 1135039058432458864) (lf 828760191998033970) (lf 98966046916740)) (node (lf 66524816023577) (lf 8855401011470265925660) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241869853) (lf 9298122896727891165262) (lf 6241869853) (lf 6241869853)) (node (lf 8658067553) (lf 7748542312855034740744) (lf 8658067553) (lf 8658067553))) (node (node (lf 516123) (lf 1134986279256588304) (lf 1098993765584617532) (lf 516123)) (node (lf 15503909065) (lf 123151745450024) (lf 15503909065) (lf 15503909065)) (node (lf 1892455) (lf 972852292678778888) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 134148203708428) (lf 3326259) (lf 3326259))) (node (node (lf 31338833158153) (lf 819754091852234776) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040714383) (lf 1080962874132299828) (lf 16040714383) (lf 16040714383)) (node (lf 1974385) (lf 1098983323579875366) (lf 1974385) (lf 1974385)) (node (lf 3539313) (lf 972858889278554132) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 8707836061681529323540) (lf 1335435)) (node (lf 1433647) (lf 113254932676632) (lf 1433647) (lf 1433647)) (node (lf 7584096273) (lf 8855337975369133785142) (lf 7584096273) (lf 7584096273)) (node (lf 16846332147) (lf 120952655151164) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 1080963977066709046) (lf 8560054953404329705510) (lf 9731956871)) (node (lf 134702591025301) (lf 8264952078723155656732) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332377) (lf 1080987063388209216) (lf 53332287332377) (lf 53332287332377)) (node (lf 114852675792889672658419772) (lf 801715503818375176) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107210772) (lf 702640711002193936) (lf 945857082320977976) (lf 84628054252200188107210772)) (node (lf 1126004372998078618) (lf 98961684070440) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553499295900) (lf 123153356161108) (lf 138553499295900) (lf 138553499295900)) (node (lf 3326217) (lf 945837291111350284) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 8043744265628499492880) (lf 8560262135479863541828) (lf 2214830097)) (node (lf 14564270277) (lf 1135002771931004974) (lf 14564270277) (lf 14564270277)) (node (lf 108807751488355205353373736) (lf 118760074313740) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260741) (lf 1062968266563715084) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 89620666875928) (lf 1062940778772611108) (lf 13221666949)) (node (lf 1433745) (lf 963883575726948376) (lf 1433745) (lf 1433745)) (node (lf 51133264076883) (lf 102262634971194) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434528969722038816768052) (lf 1098986069003329604) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422724115) (lf 123156241842240) (lf 1044926379994873894) (lf 3422724115)) (node (lf 101717107859607) (lf 85767544635420) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034163400) (lf 1080973869248577608) (lf 15034163400) (lf 15034163400)) (node (lf 1139548161054703836) (lf 9002758780282980319240) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550627467) (lf 1008885487810969616) (lf 8707773031077955321912) (lf 12550627467)) (node (lf 11658900736126696718364) (lf 1008908577555300392) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1153045214564942040) (lf 1008926171352268890) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277083) (lf 91263491948556) (lf 3277083) (lf 3277083))) (node (node (lf 417827) (lf 810733698323546136) (lf 8560280157574954451026) (lf 417827)) (node (lf 129206509461643) (lf 819754096281436212) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 909808494965243924) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 1044916484390027284) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40134926082057) (lf 963859940924637212) (lf 1062950674377408548) (lf 40134926082057)) (node (lf 133602810945683) (lf 1135024762163740696) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327672045637) (lf 981886981401952314) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 1062968272133914712) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 131948912214083) (lf 9002983976757023670310) (lf 29139004497941)) (node (lf 66524816023607) (lf 8265069172313467502620) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 9298239987019668127816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 972852292208787464) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682645) (lf 819734305072136208) (lf 972885277557686332) (lf 121506840682645)) (node (lf 614467) (lf 1080973869248479272) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 118760074371160) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 972878680487821324) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360903) (lf 109955994943512) (lf 100617059360903) (lf 100617059360903)) (node (lf 761925) (lf 8043681235024925491252) (lf 761925) (lf 761925)) (node (lf 7449960495) (lf 129749620613156) (lf 7449960495) (lf 7449960495)) (node (lf 3162467) (lf 9002812830075578630164) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2885902347) (lf 837765199141748782) (lf 1062960569982205988) (lf 2885902347)) (node (lf 64324987412517) (lf 963856087935942684) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134423) (lf 1080977167783411776) (lf 14430134423) (lf 14430134423)) (node (lf 16980599027) (lf 909801896485683208) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677910035) (lf 810727101253746704) (lf 990889780730888242) (lf 1677910035)) (node (lf 12416630964) (lf 8855419025868775440412) (lf 12416630964) (lf 12416630964)) (node (lf 53332555767837) (lf 9298140911126400680014) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034753) (lf 9002956938666584981512) (lf 8658034753) (lf 8658034753))) (node (node (lf 778255) (lf 8265042144118633463824) (lf 1098997064119550012) (lf 778255)) (node (lf 126458200178888) (lf 1008923970718318632) (lf 126458200178888) (lf 126458200178888)) (node (lf 1908967) (lf 105013292728332) (lf 1908967) (lf 1908967)) (node (lf 3473719) (lf 990899676335603724) (lf 3473719) (lf 3473719))) (node (node (lf 10920940896786378440712) (lf 98961684070424) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 925775) (lf 8265105214304626065460) (lf 925775) (lf 925775)) (node (lf 13577380161132323242088) (lf 972882534281707562) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309941) (lf 1098959680723976212) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 8560172037099036901396) (lf 155655)) (node (lf 10994736881380318601250) (lf 1135006070465789976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6510206993) (lf 8855446060660679245876) (lf 6510206993) (lf 6510206993)) (node (lf 16175177961) (lf 972875382422962226) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624369291) (lf 1080959579020197934) (lf 1044953867785797668) (lf 13624369291)) (node (lf 31339638464533) (lf 1134992876326158364) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603593) (lf 123151745450048) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846315707) (lf 6124985639985762959368) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 927820693310210064) (lf 9002893911361545863218) (lf 12282159251)) (node (lf 32439015923739) (lf 1080949680529866780) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 9298239990318203011150) (lf 6241820701) (lf 6241820701)) (node (lf 17248952545) (lf 8560280116893024223240) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564833) (lf 7896134284241535614992) (lf 1099008059235991612) (lf 1564833)) (node (lf 1646665) (lf 1080983764853276712) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 105014769303564) (lf 16577781927) (lf 16577781927)) (node (lf 3277117) (lf 972888576092618764) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409359877) (lf 734172510832263184) (lf 9003056024455457079316) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 131948912050200) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102157552558725185994768402) (lf 1135007169977679926) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 945863686705791044) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 102265520816186) (lf 828753594928267302) (lf 11745222791)) (node (lf 1499191) (lf 7896026204447548293148) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 138546787582016) (lf 53332287234073) (lf 53332287234073)) (node (lf 139105067245805) (lf 990866690986508296) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946378251) (lf 8043483056850111528976) (lf 1098979471933276216) (lf 1946378251)) (node (lf 68723839311931) (lf 1135006070465789992) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 8265123247394833252438) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 91262015537164) (lf 3490065) (lf 3490065))) (node (node (lf 6509830169) (lf 8265123208911926280208) (lf 9003002007648207601732) (lf 6509830169)) (node (lf 15638012041) (lf 963865983540953134) (lf 15638012041) (lf 15638012041)) (node (lf 15638249672) (lf 127556167467020) (lf 15638249672) (lf 15638249672)) (node (lf 3293521) (lf 1099005860212703244) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11208302727) (lf 123156241842200) (lf 97860561813540) (lf 11208302727)) (node (lf 32439284441139) (lf 1135020364117164056) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 9298059835337991585850) (lf 64327672045651) (lf 64327672045651)) (node (lf 138554908754100) (lf 1098989367538212938) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10134659219) (lf 981894680869027912) (lf 7969876236634862157862) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1134992876326354972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 8855401035659521736776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 9002812823478508863496) (lf 1007735) (lf 1007735))) (node (node (lf 33537319477269) (lf 810727102059282448) (lf 8560262128882793775160) (lf 33537319477269)) (node (lf 516143) (lf 113254932676648) (lf 516143) (lf 516143)) (node (lf 876645) (lf 9298240000213807661152) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 1044926379994693644) (lf 3522845) (lf 3522845))) (node (node (lf 10773348927599102173218) (lf 85767544340504) (lf 9003002018643323879512) (lf 10773348927599102173218)) (node (lf 128657491845258) (lf 8855274923874838855732) (lf 128657491845258) (lf 128657491845258)) (node (lf 9224444023324234301610) (lf 1044916484390510612) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293529) (lf 7231871355800711905300) (lf 3293529) (lf 3293529)))) (node (node (node (lf 110510650499205) (lf 1134996726765027356) (lf 120952453562404) (lf 110510650499205)) (node (lf 8929061900174174208146) (lf 123153356161048) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632852) (lf 927851479636181056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66527500640313) (lf 1044956066809110620) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83417800140907063963435012) (lf 1080983768276009050) (lf 9002812842170206535722) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 981870486714220572) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321755) (lf 1080977167783460942) (lf 6510321755) (lf 6510321755)) (node (lf 2023615) (lf 7453367386077380771848) (lf 2023615) (lf 2023615))) (node (node (lf 120956816408724) (lf 927820693310537744) (lf 972888576092618812) (lf 120956816408724)) (node (lf 1638597) (lf 981897974504865832) (lf 1638597) (lf 1638597)) (node (lf 7047258149) (lf 74773166129160) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 107756703416332) (lf 3359023) (lf 3359023))) (node (node (lf 1035927981061849222) (lf 123151745089560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 892941) (lf 927840484922605620) (lf 892941) (lf 892941)) (node (lf 16175194287) (lf 122606687060006) (lf 16175194287) (lf 16175194287)) (node (lf 3309929) (lf 7969822183543728963604) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 7969939277134040809492) (lf 1138821)) (node (lf 11745452171) (lf 981884780365135896) (lf 11745452171) (lf 11745452171)) (node (lf 598033) (lf 1135006070466347060) (lf 598033) (lf 598033)) (node (lf 1990771) (lf 882810542673657912) (lf 1990771) (lf 1990771))) (node (node (lf 1946296333) (lf 98966985769012) (lf 1098999263142838308) (lf 1946296333)) (node (lf 64325524299813) (lf 6715425576528734748700) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526963769431) (lf 981902372551442496) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298289549712696230074) (lf 7231790284410349322248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 1008885487810838544) (lf 8117540267814424346674) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 95663149137960) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977949) (lf 1080981565829988436) (lf 123709890977949) (lf 123709890977949)) (node (lf 3260675) (lf 9003074032256896827400) (lf 3260675) (lf 3260675))) (node (node (lf 1826971) (lf 927820696129224720) (lf 8707773037675025088580) (lf 1826971)) (node (lf 57730333745221) (lf 123153356161064) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 12818284556) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440961) (lf 1098989367538040844) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 89619861864464) (lf 91263491948580) (lf 2483134469)) (node (lf 16040452267) (lf 109956800512024) (lf 16040452267) (lf 16040452267)) (node (lf 133605361377491) (lf 1135007169977974838) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 990899682979577924) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 1080966176089964602) (lf 8560118003799113007142) (lf 1187857)) (node (lf 30239992635415) (lf 7896044218846057807900) (lf 30239992635415) (lf 30239992635415)) (node (lf 103971162662587912732344344) (lf 8265069196502723313736) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304224719069) (lf 6789149491433807593480) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85232590957988797898440714) (lf 837748699420753936) (lf 8117450199120411656248) (lf 85232590957988797898440714)) (node (lf 35738221977629) (lf 981884780365135912) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 8855446079352376918102) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 111055640756236) (lf 3293461) (lf 3293461))) (node (node (lf 15100813469) (lf 8855446040869469945872) (lf 8117540281008563880010) (lf 15100813469)) (node (lf 128107668906121) (lf 1135002771931168814) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 134153237331980) (lf 7449960491) (lf 7449960491)) (node (lf 3293523) (lf 828743699055018004) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208417415) (lf 810737553593761820) (lf 1098976173398310948) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 131948912214040) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 1008908577555513402) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 1044950569250971730) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1008919577168183374) (lf 9002893904764476096550) (lf 12013723795)) (node (lf 1515577) (lf 8265042150715703230492) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 8855419050058031251528) (lf 121510733439131) (lf 121510733439131)) (node (lf 974943) (lf 7969822176946659196936) (lf 974943) (lf 974943))) (node (node (lf 51131384569869) (lf 7896017190651223769104) (lf 8707854095871248138296) (lf 51131384569869)) (node (lf 70922862567481) (lf 131948912050216) (lf 70922862567481) (lf 70922862567481)) (node (lf 942187) (lf 105013293342740) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 828760191729549324) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 85769960259608) (lf 9003056064037875679324) (lf 1368103)) (node (lf 614413) (lf 927840484519837748) (lf 614413) (lf 614413)) (node (lf 139104396091627) (lf 105015708942372) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490139) (lf 8560036929110215540756) (lf 3490139) (lf 3490139)))) (node (node (node (lf 109960827576454) (lf 10939433000) (lf 909834881834975268) (lf 109960827576454)) (node (lf 31339638579237) (lf 138546787581976) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384979) (lf 1080973869248479296) (lf 14564384979) (lf 14564384979)) (node (lf 113643491687329514818043960) (lf 1099008059235991647) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 99516339626117) (lf 1080987066810892384) (lf 1044928579018129450) (lf 99516339626117)) (node (lf 66524279119897) (lf 1134992876326518812) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605909) (lf 8265105228598277226574) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 8560172030501967134728) (lf 2105473) (lf 2105473))) (node (node (lf 778273) (lf 1008885487811166224) (lf 972892974139195452) (lf 778273)) (node (lf 14430101705) (lf 1135020364117164072) (lf 14430101705) (lf 14430101705)) (node (lf 7852564549) (lf 882810539452432392) (lf 7852564549) (lf 7852564549)) (node (lf 3227955) (lf 120952453562380) (lf 3227955) (lf 3227955))) (node (node (lf 31338833174537) (lf 95661806960664) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 9298086853637220974644) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 972882534013272102) (lf 16040911023) (lf 16040911023)) (node (lf 3375473) (lf 9002839851673342902292) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 9002956945263654748180) (lf 1204359)) (node (lf 8633913991695749628042) (lf 102262634922008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096329) (lf 100063611715638) (lf 7584096329) (lf 7584096329)) (node (lf 8255332403) (lf 107758515421244) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 100066497396790) (lf 765703200144965670) (lf 5301739535)) (node (lf 101716973740181) (lf 7600869292068403839004) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882073) (lf 1135024762163740736) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889492541) (lf 8707529810309797806088) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 48932092846101) (lf 702640709391581200) (lf 9003074055346641010738) (lf 48932092846101)) (node (lf 138001260044443) (lf 98960341893160) (lf 138001260044443) (lf 138001260044443)) (node (lf 123160135155868) (lf 1080983764853276756) (lf 123160135155868) (lf 123160135155868)) (node (lf 3350935) (lf 81367887151116) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 1008885487811330064) (lf 8707809066472044118084) (lf 8191210140627507527822)) (node (lf 5973286921) (lf 138546787581992) (lf 5973286921) (lf 5973286921)) (node (lf 108807751488355205487820872) (lf 111057050353676) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3547567) (lf 1098993765584617484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 1008895936393117712) (lf 972868784883023908) (lf 4630814725)) (node (lf 96218744414351) (lf 1080973869248479256) (lf 96218744414351) (lf 96218744414351)) (node (lf 133055269986450) (lf 963872580610555962) (lf 133055269986450) (lf 133055269986450)) (node (lf 68727329169461) (lf 1062957277017636932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10805715081) (lf 10939433024) (lf 909818389160493094) (lf 10805715081)) (node (lf 101717107957927) (lf 9297996768450533867548) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034163414) (lf 963880277192114248) (lf 15034163414) (lf 15034163414)) (node (lf 1153060609606975724) (lf 8117315064743311228936) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698127515) (lf 79170474672144) (lf 7969903268128231079992) (lf 14698127515)) (node (lf 11658630518499585720348) (lf 102258876825640) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 141302345474265) (lf 9298239994716249522262) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424537) (lf 765703198936973324) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 9298239956233342550032) (lf 8117540285406610391122) (lf 303139)) (node (lf 99740291233317385788735498) (lf 819754092523339828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 81370236289044) (lf 16846266603) (lf 16846266603)) (node (lf 3539285) (lf 945837291111481364) (lf 3539285) (lf 3539285)))) (node (node (node (lf 22541666230281) (lf 900809546141335580) (lf 972878680487821348) (lf 22541666230281)) (node (lf 133602945179827) (lf 1008923970718318616) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610181) (lf 8043744288718243676218) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 990910678095855704) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 117658683621460) (lf 8117540261217354580006) (lf 14161436819)) (node (lf 66524279136309) (lf 927827290783072284) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410684874907) (lf 1008916275747618888) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 9002839845076273135624) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 810727105817378832) (lf 9003074058645175894072) (lf 85837127663780156267462668)) (node (lf 11806492703664705601568) (lf 109956800512040) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 12818571324) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 882806686598234124) (lf 3326245) (lf 3326245))) (node (node (lf 56628540203047) (lf 100059182333976) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315628107) (lf 98964100087860) (lf 7315628107) (lf 7315628107)) (node (lf 138554573168874) (lf 118760074313764) (lf 138554573168874) (lf 138554573168874)) (node (lf 3490145) (lf 801722101559345172) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2885787659) (lf 10939727912) (lf 1044942872669356068) (lf 2885787659)) (node (lf 33538661834773) (lf 900805692213231644) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564384919) (lf 963883575726948416) (lf 14564384919) (lf 14564384919)) (node (lf 8389615707) (lf 828737101985054728) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733704834072708) (lf 138549404860536) (lf 7231952437086679138354) (lf 810733704834072708)) (node (lf 66524279021593) (lf 963856090218020892) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605853) (lf 8265123242996786741326) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 8560199052099731406856) (lf 8658067521) (lf 8658067521))) (node (node (lf 778267) (lf 7600959357463881646096) (lf 990910671452045372) (lf 778267)) (node (lf 14430052487) (lf 131948912214056) (lf 14430052487) (lf 14430052487)) (node (lf 7047274535) (lf 1044909887320743944) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 909834881834975244) (lf 3424565) (lf 3424565))) (node (node (lf 57728185999397) (lf 837768490630152216) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998050958) (lf 98964100251700) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 93464864194602) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178869) (lf 990873288056471572) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 9002983966861419020308) (lf 1335443)) (node (lf 25841409253391) (lf 5637668888) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473472877395984) (lf 8043708257722201391158) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16443662547) (lf 127550328922172) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 1135007172595253302) (lf 801731997163995174) (lf 11745239183)) (node (lf 101167217918100) (lf 8855247889082935050268) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526426865737) (lf 123153356161088) (lf 66526426865737) (lf 66526426865737)) (node (lf 114852675792889672658288700) (lf 828737101985251336) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252196339615170568) (lf 7379400270195359711248) (lf 972878680487854136) (lf 84628054252196339615170568)) (node (lf 1126004372998013082) (lf 963869282075574312) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 1135030259721961556) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 972858889278226444) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 8265105194513416765456) (lf 8707836088069808390212) (lf 4362346525)) (node (lf 15638012101) (lf 900815588623450158) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 118753631862796) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293509) (lf 1098997064119549964) (lf 3293509) (lf 3293509)))) (node (node (node (lf 107762072748165) (lf 10939072536) (lf 1098969576328445988) (lf 107762072748165)) (node (lf 1974447) (lf 981897974504865816) (lf 1974447) (lf 1974447)) (node (lf 48933972369477) (lf 1135009369000771642) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676543674628493180980) (lf 972888583004946506) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570207763) (lf 131952334995520) (lf 1062940778772791334) (lf 5570207763)) (node (lf 135802102669479) (lf 963856087936139292) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 109959216529480) (lf 1794139) (lf 1794139)) (node (lf 1153060609204256988) (lf 7231889363602151653384) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698111115) (lf 1080943082922639376) (lf 7969939296925250109496) (lf 14698111115)) (node (lf 1564735) (lf 1080966172666970152) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 9298167939321234718810) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391773) (lf 882796790993436684) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 837755296490422296) (lf 9003002015344788996178) (lf 1368227)) (node (lf 129207314768011) (lf 9297978767246163886132) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943787) (lf 945837291984273428) (lf 16040943787) (lf 16040943787)) (node (lf 3539287) (lf 1062930883167944724) (lf 3539287) (lf 3539287)))) (node (node (node (lf 79790579942186610048679940) (lf 981874339434151964) (lf 1098979471933243428) (lf 79790579942186610048679940)) (node (lf 102816619585683) (lf 1008926169741606936) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 9298167921729048674362) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 1062968266563772504) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 10939727956) (lf 8560280133385698639910) (lf 46731190542357)) (node (lf 31339772715033) (lf 8855364982673246896156) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 1135017065582624840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 990866690986704904) (lf 2056439) (lf 2056439))) (node (node (lf 87971467575444) (lf 837748699823554576) (lf 990899676335603772) (lf 87971467575444)) (node (lf 680003) (lf 109959216431144) (lf 680003) (lf 680003)) (node (lf 133056612319394) (lf 120959097626716) (lf 133056612319394) (lf 133056612319394)) (node (lf 3424553) (lf 990893079265738764) (lf 3424553) (lf 3424553))) (node (node (lf 127005875364007) (lf 113254932480024) (lf 127005875364007) (lf 127005875364007)) (node (lf 892997) (lf 8265042163909842763828) (lf 892997) (lf 892997)) (node (lf 7449731119) (lf 860280998456541222) (lf 7449731119) (lf 7449731119)) (node (lf 3260771) (lf 828743699323617300) (lf 3260771) (lf 3260771)))) (node (node (node (lf 5033517067) (lf 95668450885678) (lf 972892974139195428) (lf 5033517067)) (node (lf 64324987412501) (lf 981870486713860124) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650839) (lf 113257751363648) (lf 16577650839) (lf 16577650839)) (node (lf 16980599019) (lf 972852292208394248) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910023) (lf 819734300642705424) (lf 1044932977064640562) (lf 1677910023)) (node (lf 1515702) (lf 9298140883638609985564) (lf 1515702) (lf 1515702)) (node (lf 8389402717) (lf 8855446074954330406990) (lf 8389402717) (lf 8389402717)) (node (lf 8657969217) (lf 8117540244724680163336) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 8855337954478412857360) (lf 1044956066809086012) (lf 86441664369572614215221262)) (node (lf 117661570236550) (lf 1080981565829988392) (lf 117661570236550) (lf 117661570236550)) (node (lf 15638257831) (lf 81370235961356) (lf 15638257831) (lf 15638257831)) (node (lf 3277113) (lf 1044942872669356044) (lf 3277113) (lf 3277113))) (node (node (lf 1400875) (lf 963869282075574296) (lf 1400875) (lf 1400875)) (node (lf 647185) (lf 8855401024664405458996) (lf 647185) (lf 647185)) (node (lf 132507192107241) (lf 860288695843356722) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342709) (lf 7453367392674450538516) (lf 3342709) (lf 3342709)))))))
set_option maxRecDepth 524288 in
private def p31282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb261a582c884d3070c13442638386098a133c1c304cd085e0e082168a8314a42a044e18a56138226ec52b09b9136e29584da89bf14ac26f453f8a5214fa29ec5290a79150e2948542a40f14b49035235838648d2908c34b24214b3e01e836c8fab04743ea873790121cda86ed05308c6417a0f2c58903c93f2e7e58fd321ba1164867473181d61cc41b2475f90121d7a3bdc8090ef54b361068318a1ab04d40af4fc99f924352965c04b014e491a964c13f01e54b1e0298589070919f60e186830cfa09a2053c0a7014600821b2c35b06c94b1629087010a69403e807844108b6115c80052c3864a4b0a807d00f089e112c801500fa01e118c8c84fcba58a431c2318fcaa58b116c22b8fc69f934b147e4846321894b16227844b1f8d4b0e27e929ca583067c192812902a54afe2279192a57b118c2279194a57704fc04d81968e8f1e5c3a3529d83564a7295cc12d0cf6108c26252b78d060c6a945d28b20e23ecc2249074a56b00ec1b552b38946126c2448a56a563467480d845f23852cae2f185e10abd28263ea88079012201a4ebca091656276c16e89d696570bd41718b2a94130bdc17082f314114abe2bf85a2a55b00e403452aba01646842219198a54b408c8d3844d237d2cd631592a494272cd450952a98266057a953c7030baa1ada86acfd321aa113486752a581ae10da951ca3900ae2602950c50709f22c0a94fcf6b1e2e11347b3529d8a421c0429a924106ad305e2e2855e863b0d2418e4b35982e0bc416d8b34982f2d4416f8c169427284c4f582d914514a6e0668438a53300e40789297802e01a294ac52d0a5212da949c5870b061bb2127c1bd049d4a465768c53064a322a947c0cd086d4a36341831ca5174a2c7db84451f754a2e22f844d210148e638192388fcf1f9c38dc7d30e354a2601c806ca50f06fc2bf81e2a50b0254114431f86920c7a941c3490d060c7a940c13502c949fe37886330d3d49f62b2859aa4f717bc2f5855ea4f306ec03b820a8a8b1c1c2a252778956331293ac4970922125466b5273a4e6046408a8f14a4e73d740898f1ea3170e4c2b28364977b0f941f083cf231527d68f489f524e62edc17a8bbca4e70b6c1718bd693eb47a450289f505ba27e2938c3490c3a1884190526f86921874310831aa4db06ec03f820a8f3f1f4c3cf526b817e00cc149844f2412480c074472f8fa61cba784c60b0c061bb2398c7a10f121cc277dcefb1e12112c77652698aa6155434751ed8b1247b2933c6e30dc21b7c0ef82cd032208ea932c49b0a690fde29480a107ed498e37b8354a4c31d843a6525f8476020c05583c4a4bb01fc104476d901e1db292dc0a10171496692c81f503de40c292cd0a903d6414a1a2c3450ae215b48d64345a0f215a483d42b3868a0aca91fc341247d495e02680ab070907960df80530466079292ac2b723d9494e242849114a5494629691f3004204c40cb524f8f161d9e4108766a49b061c0ca80b88e7f205c39f42b58caa0ad2925c67f0cfa157a924c5bd0be5491e0df81e4a3db06fc8f652458d02144435d46bf8a5e02ac35f52438a221af2920c7930faf1f643eb523f83560d6215ac34503a2176c1148179056948f633d812d061948ee1a4868b2473178437652378a560d2434686ec86d300f41b452358c56035c13241698c3619220b3c167030205a2919c567039548c609c8020a45f07ac916c1c92457018438cc74f10221c62914c3df2291489e89683d51eb9489634186eca44745241f38f5c8e671ee44108732a44307e40e4521f87ce452290ec3e11eb9486e1f0912c838f06dc0e341cd836e00bc0e65219836e485e14781cc8fd720043f55215851e484e34c863ea423197c08782c8a41f0e2c8a3520d836e07322ffc6050bfe1bb2905c44f017e03aa904c57105260732903c65f021e1202902c0eb24071d4c396c7ed0e594806081865323ff048433891fd8e721f6440551fb875e01ba07cc3450202195415a86710ef2208440140f38d021372038c0f9002203ca037c071001a01ba8fcc5290a891c562e2808907891c362b187190e361c3438a87f90fce18f42a6859aa3ef0ea41b551f58d160c6a8f2c55f0be6187437640c98192031c0cb46bf8be20fda35ec6bd0daa1afa3d6c1c3053647923aec52f07ed1c5e38b875c8f47203c3d14771819603d2002c005000609e43b84761901e1d82388c7110f591f8e38687e28ee30c1430982508edf1c443b8475b90221d6a3acc80f0eb11d8e3b788010ec51c963f98724a3e704240868020a3e3042c0838020a3df1a0409b84dca3db014c0f3435786820d5a8f5c081045a085a8f4d1e923d60bbc16b8a08a3d747a460b82d5145147a617482d105ce284a8f3c49d0936121452d51e58196188413251e3830606240b25139a3c644bc1ea9138a3c70f641f49128a3bf04cc09b83c6a1f343e489e83eb225143e61ed83d522651b6e36e86db02b605740cb5045830a062c0b241c9836e0722136c26d21f2477c836826f220509b6822828504da0a0482751e18dba1b5409a831ca3bf09cc1449046a1f3477c822d0f904f20a3c82250f9a0be09d487c51dfa0a243d413e9126a3bb3354209897ea3b7102c20783f913154766206841107fa32ba8ebd1d723b200940148f10a3b3475c742802f1ce1475e013802d006639ca8eac1ab06a9) (ReplayFast.packedGroup 6 0xb125f6c0cb04c12f8e36a86d909be2f5e0c5875c97931d1c0aa47858e8a1e12502c7470d3d1c9e5028726964b059c8228165179202e24abc1af26091c9e6068b250e4e10544ab81ad07fa2fb42088c090a7e2f5c1d2925a97af10345f14bc9807201949954b25964a28165029264964b1c9c5028957181a104420683fd18122f8c5f68529250a303c59280a1035a496c5eb8067064e2f241a492f0964b1c9c606841118124a14607850f180a19dc2e586f309c61a8440e879517ae4ca41a94a058e4e1054209840f181a30245f181af0a8a12c45028c010206068c2418727250a303c5928bd725aa0bc437b92f706b14bc609a934102bd4b7e3458215063d4aee1a4931897ef00e49198020954345f47fa846322b91f6e91980688e4f1c9c5fb87db181206c42a1870525be303a3edcaa125762f5c38087da97ef4d249a6872717ae1bfc208840d07fa30245f18bed03621c148fc8bf7140a12c4600810324b62a845eb819f26964ca491fc7370f1e0d623edcbf715422f5c0cf92f10a6a1f6c3ca923f26534ca4592534da69a4d229a7c6071ee14d365508bd7033e303c90a878f0e6e1bdc19984e30e4e10441fe85cb18122fb498085290362028433c8677179230141a48141032e2fdc07d925b2697067c02a8b25140a0bc406f811aa69330341208726a68f1754306472792ae1c9c20a8c0d07fe2fb42f28413181214a43838bd715424d1c1928bc90baa0d2434186ed02d21ada9a3c95717ee2a840478a0500e2037c78b472792ae2f5c5508c0f066610543938c0ca68b3b8c85f81eb20d54d0e01c9341819203d299fc1370a1e059299ec14106394cee2ac8648a673037c0a853378f12131a99ac35726670554998c7450f254cbe97c8364a50b1c14942532d841a4a0a07ec0ff01fa093c3b7870ea60f04a4983532b826204cc0105307865a4c1a994c2f114094c9e0808120a64b187c9475323832e0b0411d5321826a4a0a98fc6d70dbe1aea98ec21704354c6e32b86eca6331a1c18e93178c4a1bb298ac5df044d4c4e2cd93118fc61d3a987c04900d54c36345831ea6171a0428686baa42b0ccc90a530983ba0b2c372823aa60f19e418753058e0e150a981c6f726030d5c97fc6a125fb1f843c652fb848a0c3297cc7570f414bde9358120a5eb47c416552f38e821cdc08e47478e8e2072096c12d098d4bc624e8a04a5df0dc42af52ed808e491a975c57f248d4ba60818120a42b1bdc1ab472797ae303c37b8aa1033e0d5c3c987450e4e142c5928a050482255c0478057242a02ca973c13709bd4b962c48382a5c7062c05c52e18cee131a96fcaa117ae2c94502830100e22fdc17880df0a123fa296ec789103505e60bc811aa5b7037c0a952d9833e4b5e37f8356a5ab015c50252d38a1e150a966c7270f254a162899284a5971c041ab52bb89fa2fda95cc68109bd1fd63ca87f4a55706c42a15285835e150a935c7390f2549961208956a4c7177c114525d8e221e72262c677098948e60d791f8a467010c0228196a45f15f42d1521982fe1b4a90ac17302a948262f2860ca403035c3158266a3ab003400b80f6a3171f8435242b585c20ad2509c029245d275e24b9200904b06fc9654823a01e4aaa410c6fb24c903e617180f8903f15c490a481786924b3240ac52b2575204629192b8901f00ac8c548098cfe48e2400c34725091fee4eb8a128fe70d0493147f1836e49aa3ecc5b324b91f4e01992088f9f15c490c43b7836e48ca125c1bd049507160db81c486b30d041ac4227868e089a103c1bb040d082e0dd820a841306ec104435d86ba0eda0ecc1b903b1076e0dc81da84530d1c1144225868e0892185c3430615072e0db81ca840b06ec1024251837a0942126c1bd04991e5e1a091d486ab0d041aa435386820d4a1a8c34106a110a61af8428884b0d7c212442d86be10b2213c35f084d131e29184c68987148c26147958f2e1e523b5c7970ed51cee3cb873a8e531e5c394417f8fb205fa3a2c7d90e891e263ec87ce8e4f1f6439347398fb21ce23abc7890ead1c763c4871c8eeb1e243ba400b8fa6002a3e3c7d30f8d1e9e3e987a68e471f4c39147af8fa61eba3f6c7f30fe11da63f987688f6b20243da477790121dda3dec8090f791f8640b88148f97205c3e547b3902e1eca3c1c8170f051d2e410874a8f7320843dc478190421e023bcc8210ef104be3f6812e8fbf1fb43fd47c58fda1f123c3c7ed0f0d1dfe3f6877e8e43200439047c390221f0a3d2c8110f491d2640787488e17203c38547a9901e1ea2369c8250da51f7641186d28e97207c36945518fbe15423a4c7dd0aa11cf63f0855082ff1d2c0bf47138e9205fa097c73d025d002e389800a8e1f1c3c005470b8e16002a90bc1b70ad2485a186c34306190c3e1a1830e8993148c26444c58a461312235c52508d511b6292846c88570d7c21545358a4214d2964c52b25914b160d592c4a56f0d2495b40f38a5603ca2a2c5290a89305e0e08c16a51b0d2494652558b124952968c701247d49b62d9926ca47b0d0c91e51f5869247d28f7c51123dd08ee1a6823a89b314ac26c42c786960b1a165c34b05950b361a582cc86430d24190431b86920c6a18cc3490631079e0df81e683c706fc0f151eb838247aa130c1c304c109960e1826483c306fc0f044818a5a1202162c34b0589)) (q (ReplayFast.packedGroup 6 0xabc0e88221043e01f436987ad02fe066c0974147817a1fc419f83050b5a081c105825106720cec12585cd0442087c03e86150c2e1bfc0a382af243104be1828787066e069437b83590f261e2c0bf874b018201f433b812e8f5b09ac1a487ad01cd4f4e3ca880c954b2a940e88a72a7271bf49c3c66d101a1e541ac4e2f8dfa0d6261ac5590c892a3e1a4834b176a2edc1928a8e8e2f1c5c3d0479b865a30d203dcd81273209143f8807b0a924f4c2b985710ada389c9c98e3b1c6e09ac14c829b0c42383c6dc81e900661e6c9c3874d0eaa1ea439793e108924f0471753e1885203a42348117022638ac6b783af09714f762aa85a68f5b0ccc59b407ba65201ea3cdc0bb0f3501ee6c887ad27ba35f43f88037273206e46a68d991b1a4f7c6d7829300f61f4a9efc3490696188414c826280f7184422780bf06be1fc40dc833f0e9a1d543a987a90e5e1f7c214842b241603a431e863f092e194c081867709ee04ac0cd86f10ce2275c40580410f1205fc385807b098d484e227861124251eb69ee87ad1b212fb619386388f5b00dc1a5834917da0a5c13593c90aaa1eb49cc87f11b4e36646d78d8d089607a40e587550f3e0d941c385a6a7bb4e643f88349069607b46c8803727ba1eb49e48bed0c1e09ac14b83b70ea61f7c6cc8daf1b1a112c331863ca7bb35f46c893dd006e1fc40f683b70eaa1e7c9cc8d99089a0e2c1b253dd86920d2c135829304c618846d753db869a090a3f3c0610fce16629ecc11701d14f5e18280009b2b361c9d78d94a7ab0d34926860d048549f692682429ca7187c21b479b817e0d241a5939904d21884729407980ee01e46fc93af1c451c760fd802b0f421e6c38e87e300c60b8c93e53d3a7a6159c2b28dd0a7a738cc2b98dd8a7a3154c2eb4de1854a4f2415047f19bc21fc29e7c645279b15642eb53cb8c3e4f029e4c34906964f1e0658268a78b040c9af93c3a3fa04729e0c6b30c894efe1a587fb05fe373a9dec4cb08654eee019811303ea4dea9dcc34b13ea0bf470753b78bae4ed62ac86468e3f1c2c38f8090a767003400b80f4a7634cbc0e5539386920d2c71d93931c014ebe1a4834d275317140448216a6234c442cc532986961fea6f6c56304fe37b2989c56726260eda8edc4970952267a6f8c9a3122612444d847198e3207226f7c527013205fa47fc8ff05ba240a6f6c613275137a63d787549bcb002c3aa4de3a652476c65783ff12f937861a5834d1b6b16240f14d85809201b23f8c7f11bd20f846c247f18fe24b3c6da4dcd88de35b602483828fe337843f8826b1ada37340198df10eaa1cbc6f280e69adb4e849d780d90fe2378c08981171ada37bc5dc8de9089a37b49cc829ea75f37846f887f104d6373401987550e5e37940754c55864a0ccc62a4df19b9a00cc3f8826b241a15cc2b38de91be24e746b68dcd0fe209ac1a5938703ea0bfc6f153ad875216a29d5c03b06d94ea6330845b0c794e9e0c3818d02bd4e9630f86449bcb36140a58de49bc302fc05e8ded273237829d1c3a906cd4e861a582fea7330d241a5939781ae18ac13453958b72175a8fbc03d23ed1d8e3f585cc80030004001820b0ec6094260acca305c630529c9c62104c52f2e1928bca8e431c843a84aa38d661932548ca9315220c9c5514df5806603a490181ca9be711bc9474ddf88de0e8c2be838297730eac95a4b13977227ec16d8bcc8fe30d241a593991b9a377c6f08263246a2fb49c986211bda36d45db8b131bea1fc417893949bbf37341a59397273237941a58bb706922ed40c3818d060a0c946ef8a8f0432057c6f98d85259e0fac6f4539d875a4ad29ccc34b05f64e623ffc63d0ffe1d5c9065399a7324e746f1539f8c3e4a6a9ced39d05b20b7c4fc539d93aa0b6c58b539b86960bea9ccd3931bc20d2c6e6939784de4e5617d8de2a7270d241a5826317da18846da8df5052637329b7c49726dd4e4619887f2a71f0d0c33c874aa71b4e345e6832717854e36195833118614be697c81c8a62f18a498b538b928e104c5e953898cf21a829c3c03303894e16047819d02a94e0e38392aaa70306c42a2537f80ae2cda9bec18909c14bbe1dc92eea6f7018c38c81caa6f3050434684dca59b026c04e8020824f4b341ac408d811a049c0aa537782520c3633c830ca6eb19741665373835e15029b8c1b123f14dbe081865308d54db6122862f05454dae2818b7aa6d315cc1b2425984b20c729acd35922a619948e953598cc2199c8ab5277892e128c6865275a4ea299c51a849314ad49d693a92771a6112669ac8a51093228e29b0c48d26c14d9e25384a5139d4d962c78b96891b129c2465363834e04829b0d361199212a45185361891e124451c448d894a123452d535f8ca619b29aec0d501a2065a9adc4a7093a32fa9acc4a5093628ba9abc4ff0a0213e45775355834a0cc437b82e706a94d4e9a989b107f6263a9a9c41307fe34029a8c6f70cee13cc980534d869204d40cb534b826a0c7a9a4c4fb093a4a729a0d3411a8a26d42038d04a6834d0420e84091a014d064d88405131d4cb601e80f48f071e0c3c652cb83564b2a994c3fb0826102c4bb5319826a4a3297bc6210c914bce09a932ca5e3083418f52d58e261cdc08d526580820762607c0590241303606e819b02a5302633b86a0980b4bcc0ac4c01820e) (ReplayFast.packedGroup 6 0x52563f08804a927143426f549186de17caa47c0d3032d462e8c5878ca91b47f409050f9a1f23d8c7ab83d31eb104e60a081390871522e21c8480a91304848fe866ca90f043c1654763802e01aa3a8c7630ea103e625580f882db067c0acc3330fe5055e8e48f9b07d64672091c15702d6056208fc12302da047aa42c17102a52eee6a28a6b092234d216bc2d70e4e2eec1718a0285af521417782d71421521661682d514d5520e49f89352903101449e547f944e0bbc651547d85ee289aa3dc04f03cd51e64f48b4f05b62ccaa3bc493093e2922a2ed45d20f20f8479a546ba8d629ac690849d1a8951d664e83fb18f951ce0a08320a8e3014c923440188022d724d7c98d07f626baa37d3d30ce151b631a80e30946407aa35d46b14ca126c527546b8952128c68d540d8c665032410c655104151a602884770705519e25384a919b5126699f8498a5d3003c00a806ca58b011c02282cca483125c9744027804e3a8a3cbd2c524821e5aa32c663239930160cd8c04a7cf0e9c02493e6a8c704d418e54618c660ba4893545fa0de0f6c796545d87be516e1f38f2ca8371de4a0d5459835a057aa17c0490701508e05e9422a837200c336405f8052017a99bc6f7266d15d630c857484df09dc13753c5892e4f120a3c07b028d484e148921290431bc44104d878ad2361a9ddc2872775497e1a6925ea82b115ca2c52b3a56650ba9cdc56728294dde019941aa44b0d24912535b805a4e6a6f7c3471bdd4cfe254935a9afb07cc6be4617806e185a969c32d26ed48560d792d2901f067c90a47d9835e4cfa1adc35b101d06ee0dd87d88f2f1c043cb51ef8a5647ba458d45b28ba22c41928866a8bb0c9c1998852a8b72284461832d10a951662b7839106c9515e26583c6964b06b4592545580920e9494454538af215ec37654518c420a64324482189362082159c6550565513e1069300a89b143c4ab544b826e1372a24c1af0a7d511e028837ea88b16d42af54438b020e02a20c04d032d384e205840f081a26ba38cc7f103da07a4709405f83d61c6402f4147828e3642a1fd31704cd50f629780a1032d50ee0d2811ca87306fc2c4924aa86f067c0d481a511f134c629085251a6150d624e84fd203150cea19943517a2037450f543581ca037c4fc543393822a4c0718abca8630c8c1928a9ca85f479c53391e7091634c2a16c5c5011214441e3542b8bd2157aa14c5430302061426f86e10eb9509e3108644a84b021c26983c6a66f13cc33b8c0926a2206c0b59336a847184c12754218532099260cc6211831507e5b18b75080a2dda9f4d3e915d14be697c8364a83b1ee4401541b850e072a930cce71a36101c4cc47d3836e1f4c93087d8a8330ff45b4522180524882a0bc5950c794f6605f844327b110065c6840116d550560fc81ca81d300cc07454138e32018a9d8c03727614dee020937aa8231104688540f823a49ac1aa540d8c6a348a509c0411425502e14781cca8131db4126540780724a5c07a52218ace4882a02c5670391500e30c82a9049d1c761c9871ca80306ac380835924824b129ffc0cb04cd07362b381cca7fb1884065829b04cd49de33488070fb91c3e388870e8fab12a493b46f58206069c24886f50faa14d24ebc2f713ad4fee2088a42a7f34bf434e464b8c42192a98ac09926294fde37f8352a7eb4bf434f53f3819a10d29f8c29303954fbe2dc83c0a7db01241bf53eb8e0a144c9b953e995de13a457353018d1a050418f52e586660cb450a52e38dee19dc9804a0980a64b92410c52109f618c44108a090cd948963819224a3b706049714df1a3b637c23fec7fd0c7d4f9e2be83808e571ea439553e58dca18329f1c6090bad4f8633084aca7370a440a5920aa66b16e41e24dab836e1f4a385c5c5078d030e34086ec80eb0d7c06180750e15368e28a81370a39366609b84e09b2b1a440a2851a9b0f0a44909814b0ffa1cbc9054d7d8aee499260cc2b704c91fae2e58cbc8eb706dc6f487d28dc70df41c280490761185e01780291cf516ee109813d063115d6062827504a2185c9064001800215240e3874d0ec21db43f54001849a00043b78753038909be0198305017a082c3b287610ede1d3412885492419076614d92f6828f36240ec826b04de051a0ecc1d91b1d09263ad874e83b32e7401b8573241a1d343b0876d1832361c9d78d950eb21fc4371818d1b1a0aa40f481d9049e183c30c8d992536092426f41d983821fc400380c503b236642ba861f0abe0f4c2dd8daa98331fc418287eb055236345cec29d27352c0e265929a8fd70934125854f0012082a3d6c4ab16051cf62b9803724191a5e1aa8693a7a619b230bc76d0e9917361d2806a855f067c99a412f818a1864215407d9b1e360403d8187031a36446c48d7d02be00dc2b98275017a48343a687550ea61d443ab876d0e5e1e1c3f582af053e0a8c09782510c1e01f46d593c10c8a368c348814d067501f63b687611a9a01f41e98d94825f02f41828d95025e03ac226845f1b32368c30f8249a7820f4c6d5412f860a36546c380bd06b60d2c1a6814d065a0c946d183d31b561acc60c8b9d04921fc40dc8349069a04ba157c7f1151e0aa40a3d39b1b1904be0eb81d50e7a1c2c2d58073042d01f63c382cf017a1fc419f83050b5a051c128824b040e082c34b86930c2a))) (q (q (ReplayFast.packedGroup 6 0x410c0f981f92055410e82181eb213943c68788ebf07163b02878c39921e15686ad08ee107163b62ad0c399071a458246fd2b311bd48ae020922aab2315842b5919caabb564468e522b805248ac0e5524987e2492246fc8df11b6123c46b555b83865572315c62b2ab5567e0198e8eaaeb15b40e554a58ad60d12518ccdb294a28da243c4871461069eaba81a6ab3b1b8436c86b70c8650aa56fc40d07f22b7aacdc129055d537e07694dea27b3d8c1e7913caa530b8ca7941a7834e54a2ab8c6fd2ae20d62accc6eb0dd251de9ae8434946328c4a3b8cbf09163322acbd1d919a956560d28846a02340442259004a9ff1b8437294fea67f126499f8a35149a127c53355938dfe0d62ac8c7d51499563e06580f0ab1b160c2af50f1871a43c2ac5d33f09322892a1ac0df2869562614e8166ab0f157421988f111c6236c43088e5091213c421191b6ab0b1fb42fe55838dfe17f2ac0cd110922294296bc6ff0bfa1fd496b557f8026007c0e19562aafb0ec4a4884b6aa3b5474526557b8286065aabcc183032202e2abbcacf0952270aabac1a7034a067c4e55499a9320c9c1998ab0a933317c1928b048e8f1d1c350425d8dc21b9401094450c86097415180cd0c593196321927a96171044a4c4ab596160c9c1998ab496172c2c1928c64a9231604a48557392be25d2ab8d3d30cdd52364ba8335128d4d7e081948d26bd4b6e28492daa81f125ca07495f92362474196895eaadf172c9c4556d8c860a8a563c32906562b1aaa8d119224a0f4c88d477d8dfa55423b4c7690ef9246e1938333123555ae1ff8cfeaad34f4c9af5567834a066c48e55658b6a175a87acfdf21ea09ec828556381e20a7aab0c7e10d35557e2088970aabb523c010555b81ae10e2a8bc50d0d6925764ae951712e60bbc481551785ce0ba4489495d8e4e251c17a88fc92b71b8437282532a2e0c7247fc95d11fe0bd4171895a92bb25cc48982db12b95566aac833106662462aacc92b065e2562aabc1810a8547962df91e4aaab1b8436c86b6a67f126499f84ab094632eaaa9c0ed02bd55463788ca0aa9f0ca461845bb84a616eaaa6c64304ae0a82a47c6eb0dd2033ca47554b8426022aaa4c0370066400aaa3c5570ab617caaa2c6fd06a9550e5608c39065a3282aa0c0cd01e154fe7b6916707aa4572a9ec32715552eee5dd953f2a7a2992a9fc4a9092e34baa9ec48f14b154ee2c08384aa730f5480455378eb235f261dc62104c92f1e5e38bd518760ca4561522d8df61bf464e4c2d805248b2508ca1105ba289a60acc2d182954d628084e715f9069e0d581a1034e2702a99d533071e0e6c76c5533a2c20e447705531a2f245741c98edca8ef128c24b8cb6946328bc51884891471121e2438495095612846884487a8ee29442438a5aaa5f16fc10b547fa8fe2f52a96c58106f954ae6528ac3065a30ea9b0d1271fbe09fc87a5275a6c249d255bc323065e0cc455b5529944a066c560540f8206503aa93d52321f1549637e86ff19b551d6a3a841107fa31eaa30c33128c12f1ea928a9f064a2f1aa92c32f06462acaa91c5bd0789548620983fb1269547e0268380aa3b123c524551b8aba10e2a8cc9cb01ca2802a8bc18905914cfe99f8d1d0942335aa8ac10f299a0b32a89c3931cfd544600d80f0aa1f5334151550d98ea0fe4634479785ea12a4280879688db0bd4236550b85ea128ca7a54e38846538a602c0df0a0e3012a67c1030ca6128c17794cea7874f0c33855098926278aa82c6f12a09541e25194ceaa0b066c25180df0c6253caa81ca712a03037c58e54638c9a473212dc25b28c553fe321862ca9fb1b94087927b037e070c16654fb885e18b2a7cd3010a2d4e460cf83330fe64f4ca6b527f8aaa15642f94693834a1bf425193910a0a0cc4349878d0d8e1f8493f54f781ba0cbca42446d8206194c25581a506661fcc3c787bd08d952160cd948506a953d606f81a5066614243f994858f1e1e4c39b8745290953ce0808655296d53c61738726a9df04a46f754ed885e47ba99ec25b267953ae16482c70216491a349c2f526aa18cc34954bf8a1252faa74c0df296d539e09a8253063953960df81c3058d5216a42811ca9c7128c9b784670f661eeaa70c5790b45537e37586e902b603bc9668196a9bb15e42d054db805248ac910542b8bda50aaa6cc25b0639535e37886310cd9535680a843f2011534e37586e9019203c2a68c2e7281d47f68fe943aa81f0694a0754cf81c618d4a5b540f81ba0cbca075333a6660d52086c481021a0e02a66c1c30c56157aa65c25705911b0e148908a8ce7187c324466f8ce61b0c33754c9864e19e4a63c6310d3d531631a863316f5530e66f8cc10c6a2f92a60c0e314f552fe34f87478e8e054aa5ec6370e4d52ee1fc8ce8a97318cc3188b1ca3171bc49aa83310c66462a091c0df02454b9e28892e6a92b525433654b7a78619b2a5ac4b10a8952ce1299210a963043c16654afa96252bc54f54b181ba037c5fa53c581be18c49e254af81c62baaa56c253054552ae2a1818109b952a6211846aa94f529466d84a11a41529625584a31979519ea338cd509563512616c2f505b630b2a51c1ad28791cce39981208a07140c1998796a943094c946949f83120b32a4ec1010565526e26f84d9027610daa4ccd0507f63512a4bc65308d9) (ReplayFast.packedGroup 6 0x1b942da82ff2af646c6a8a92069183035c460809a8623021418880d3028523c6009801900d9230602494428b7f101467484a91475035ea7080d684bb0694adf40d78dd2035c36c93710b6a16fc1b78bbb25661044aae40d78dd20bfc96182cf09c61b649b885b50b7e02841b783f101ae06b4288959904ba50ac12b94fe84bb2304478825d0b2246c41e78f9a91e322fca0088ee81af026c2da85bf07e2160403380650db24dc406b48c191e25004460425dac0621ca06bc6b30b6a1b8406b950f0a2e04fc12e52c38136019c37486d926e21b8435c864306da0bfca7092c30b6a1604b0b944506de237a961c6e10db21ae414e816729c2026c17f86430dd24dc437296190be217b4ae894452b6e52841b783f12586062426f96132b0e1044a9a561980ce0db42da96178b021b8ca7e85f2ac2b208c8078459087e405ab09d1c321ae07b484246e98db2551c37486b32b734aac25e46e9aa8e584c37086d90d72143428981b1047a1ba2a93d5271f9155ee2f68d6c8dd3026cae892e90dd61ba437284b905fe043ca5095b904aa02d4abd5613aa8e12f2b08c40d1a35534e01c94d2ac1f103420583f919fd574602395d0ac1313d42808d14abc3021c26bc4d702852b7e56f95e09ed73dac2258f74ab8f4b240a58fc69ef3113c7bc5547874a026aa93d5c72a4e57f40f695469e5f0f2479755fda382113481350eba1d645643e98ff0abf304f418f55278896118ca9381ed2025571e7e495c31f8e07b495e91aaab47549caa3d5c71f81549e22584631f6d522e85a906103da4582a0cc1ed204d3f1e7d98fc703da401a964cf3f1e5a07b47bf527fabfa1044a0c4a6787120e5c76544a7894e568a04dc2410135027e1798a668137027c04d95f8a3cb526c99a801b086e4b2204dd609013e08f4ae5960f0dca49fcaa391e50972521c3fd809f0362572c1b396090172522c04d9526a3cb160ca2291e4ac1f027c0d895cb096202e404e953aabf31b649b855e195920ff456855cb8362496aabeca8307fa29e275bceb72bc207e40f590dea3cb1b8436c86b70c8608f4ae895cb009e479204fd57d0dc21b6435b94e1013e1b94abc823d0b0251c4adb8e9aab97160c0f151e58dd61ba436c86e529ca0b2ca15858323ca086aadfd5f92b2542e685c8edd03d64192ac6d0a71d9207ac828557da9c2027c11e95bf1d3606fc2c194452a9a078aa45c5b50b7f08f4ae54401968a2d7c17a89dc813f16fcabe85b50802190c11e85810be65114abc91db013e004ca454401ac1255f4a6e85b5054212f40e186e52af210043fd82cb29965632200c6e5080217b4a66848124ea537cad2557dac121b84abc91db047a027c10c831f29c216d437586e10dd21b64372960f0c864b0cabe944506da4b3c9498011053e0b2c134560f8b6a0a94967957c8b7f086c2df81c10db21b8435b86432c09583612992b6ac1710345c64401ab52103420056098dc21b64adf96078d6e086c32181c10b7e58162c0855eac0750042088b4eac034acc4f08b7909522dd2adfc23d0b6a0794ae595790dca17b417f82cd04ae070c2af55b7853256da75dd5bf169d3aae75d905d2c023aaa75dd6032c0207a475d56039daa07ac858560183ea07bc81e55ff9e023ad40f68ea4a1133c0c86d81eb211157f65b583fb171957ee1e683e707be3ddaaeec3e7079a3e1a602c3e7180954cea9990e1212207ac7855533aa663aac0f68ebaaa6707e4aee54df9d9e0e648a3409f835a55e48ed80b924b651640b2809f2a8e537aa98d5332a6157e63fa9582abef2e4c5a782f513d157d602e8120abe716542c98d20abe316542c98a6aabdf116c74755ed8026543aaf5d2c926693bf622e84451df93ade75b8ea703da3c1aaf4cf3303d63d1aaf3c1f503d642caaf2c1ef207d39d673a81ed1d01578e79981f31e4d578684681f320714cbe39e8573006e4cba81dd03b05fd577e2b79092abbb40f40f99090abaf3f847f7844b1fc9517eaeb945f20f1576e152958f0541474e152903b856e0a8a74fc56723a53a6e81d8eaf1d523a6c0f88e9e9d5f3abc0fb81e91d713abe7578ed2a077576c0fd81ef03ea40eaaedd0af205a07cc82d50af83f207ac85755d987920f7c77c456b8ad6159484855d787920f7c83e55d58ace15b42b991a8aba70f2486955d18b06491aae7c5830466491a757c1ed1d5d57362bb81ed2625572e2c085f2ab935724231844d2285572689a844f22553a46ae48e8f1d22112c74c55c9ab92118c2268efcab933bcc2278ee8ab8f1134841522b83d648aa31fc6110c7d5716ae28ee11d4207b475855c5ab8a41a40f9902eab8b07ac0fc90bcab8741c47d9844f20f557062c89570ab7f2cfc1928a82ab7b122466255bb8ace284aadcc2a12b6f0b3417f550f803e070c07882a2a91717b42da86e10db21b941f880d70d72137c3219445097a006400f948b0705035e359851701ae1384078950e81af1acc28b84e1019a035c15155b596ba0ff45aa55b39d9e415c0f590acab370c94acd55b1969a2a041928b3ca58721bc439887709364b0aad7c40b081a23ba961c86f10e621b442592c310d556b620683f916d556ae856914703e63b3aad4cb5d16aa10145ad55a787f632c2253d5a7094a129c4f555a793ce12ac5c755a596ba10445ad55a396be2d5c24d8b5aa13b401c1c68e94a087)) (q (ReplayFast.packedGroup 6 0x374c70b8dfb0396502c6dd874d0eaa1e8c3e3835d27c2389422984410b7238c471480cd099610d43d5c36f07810d76293852300fe16cc1ae47a58a4e148c29285211a4e0dbc67b454b8e0a4dc2068c5e507ed018671c8e3d1ba603446b892211ba607e401484270ac61d543a7871b0fc6152c716859b1c5211bc5048deb0aee01042cc841500c1166e3aa871b0e9a1ea429185250c2210b400380610162364a2a5c74d0e9e1f8c3b08dd303f2109c2b186610b36152c2bb8deb043215e46c98dfb043a01dc10440d1884e38f46e980d11c5a072c6dd80391b09072e2b1845b00660a4c9f087c90f861d5c3fc9377039637b470881ed1af503463d280d11c511e962138e550c22158c2938521089e00cc14984250f621eac3d487570f4a1fdc0e5863d0b2201bc057841e9c7b109c1c3838b07320e541b38d711c5a374c0688e291c7a113c72a40d1809235646e6846f0aaa4fb4219843702760044068806b096a06c4a1e4e3d884a1ea43fb87b10eae18442b18e3d1ca958ee382853c9ae70df4a178d7508de35ca71ec0331c7955d600b80f0a7c3149429093e08b3b0e846b3802903f255d43a787e30b3a19841ce8d9ea61f00ec1d0930eac7312c4a245637852e01c23ffc6650ffd58d60078068ac5f0f8c71c562d87be39a2aa0c61304fa0932a0bc4cb0792391292ec5270a46149465c8ce306de342a737c44b084939ae225836524ba109629185250c221092732c3e11b513956a2a8dba9c7b0a4ca0b83b69b9738e46d8c3e71b2535ee70192551bd512be0cb815d2a81109e21383872c5a0d9c71e4427884e58b471e442786ce4eac6bd962f1b9636c472a8427073a3992213c5250a42045422184af084e391e3d487c09b6336c41f383cf07ca39bc7238e6b0b72515c007836ca6ef07dc9bb44278a46149405f8426ac671c1c29e56318e0e4822b17d62d259e38f2b16c3e11b61017e0f5802903921d5438d804100c6106c02f424f8c32093ab15c75724411c762bb80410f321c743ac9264a81307a415481c500021d342a79408ac5317442af49d78346015c4eb470b81121c2a9c2c053270924b6496805913a9530e4fd805712914e162c48380a60f017402d88fc8f0b04a49838785270918cea6194bd17b618cc65f47ff8ae21ffab13ca7700ae270aa5ec6312979188e31386230dd942062259080ac4b187430d86ecaad306a437e956906b1588e33b84ef0d35588607680ef014d498e699832718b1026604c9262a4d70bc4935561f8ba6157ab0ed13f2296112c89653638ca6125c338526b80ae4d8c93592d0ac37040c32986fd06b21e3c39b87bd100e50ec9b7844f0cd9525e0818497292d303e0d18c0e9bdf49acac944c18bbe0d1c291878f0f261e2c3de8def0e9613042355619803a0f1ab0bcd8d07c2383ab09c34b05fe1fec38c8dceac0f007c21b5587ab0e2d5aafec37d2a5a57ee2c286ecabf3514c2d054c5a98a57e2901d38d24054706222845d238157e63938b790c6e2e5aae8c58f1645573e0df823aab7b117c80f437f809a0dfaadbc1a906ad480e6398323188d039e01981cb2406039aad4d1a308924652accd5fd2355561e5bc858f16ed560617995c0a8df51bc1ac557b830a062ca2c955301de4b3207cc59501f1559e37086d50c19556e2cf924aaa870c0416454cb8afa0e9c2d24de58aa6168a0dbc1b703d601046f281c4a94b0c9c5394da39b46516428e549d967229dc1928b4484b302249d48259004130ce55d8c33065a3202a4cca7516a60cb459b4b09864e2c22a49d4992a8508e611c95d0a427118c99745698ad2484a6c3c02d1b0d521e10995f88ad715cc2b5477d8b92529237dc6fb0ef951c60d19566a45b1be491654438d02524aa0ac65929954e6e171949ca67b1a3499e532380565052973c0292735096e343825aa44f1a04973495b8cbe521a2bcc58928e103f61a6932281af040407e409b81ae489c2bc809b256a4ba411e821b2a5e256c90ec7fb288915e604d80d7244e15e4a2185d50db24dc497480b5016e08f4ae8921d054a0a8401c80492ab5487695a88f10c8650ac99f960f243a551cad445798af2169aa21c09b244e23c4974944317725674a9186e8a887489c06b809b0db255ec25e52c3a586510c66b84851991487690e912caaf74aac94286b32aba0a8401c958eaabb1acc1525547aa8e07dc0f89036aa8f421c0f490d8aa6b0bc41798a50aa3b0f9c1e68f58a44f1b8436c92272c0d5116a2283df2a2b0f9c7ab5445a2660f847b145358df614d2913c09b01ae019c36c86e50b6a1754a7095150c860db4aa39371047a52442c086e3288a0fc4a7288df0ff6489a8d7d19b1f320f548d755158baa026c06b85b500ce019437086d90d7202d405b823d04320a84152955b0b0217cc1f8808b02b6534a913d227226d4ace22b932ea16742cc0f6905e81af090406b4f8d8022005c03647d5a5661f54ac08d1c8fab1f54a8e40d78dc21b6406b86b705323e3404d86e525d20bfc96295cf294208f4a87d52f0435510e961849b2b794b0e65d8cbf091e32da7c6c0d71f1a56748c7c1c104353e3604d806501ae1b8436c86e52b9e1adcadb82ff021e54ea3afc41107fa233a0fec1fd0ebe1e3a374d5fb0dd123062de83c08dd31ba41e783e1231d1ba67c083c91f19035e06b88c10be2026cae886e90bda) (q (ReplayFast.packedGroup 6 0xf246cb53e188f2364a9e1c75d08de0de40c5868509c1364e71283cf1b2532ce659863119691a264ca841b1a2d1a1634286890abd12b6030851f0dc21bac2f295652bf212b473653838bca1d729bbce6505ee0bd45a2525d8b9639a223cd25d00c236a423c806124ba0f94733525da4ba0f741f293a31b2549769d184791c620f846d24e558a4a148464886cf02de1b1472a51ff8d021ae28ecc5250a42149c677840d081e33c49c189869cdf0bdc5b44e6b8afa169a732c6cf02de05ec36293c29cab0bd4a374ddb80ba376a259c5250a46323c2418061084e34ac68585230a42149469386cf02f61b143188d2d250a295457880df05ea47f4338447980c2109c2598479099617326edc2f71bb538466708cf30c6233d22e6c387073a0e941d18d771c6a393c015856f1cd511e625984790a4e148c292852119da349c2e68d29082a26741d295ca8b9b11e42928523084e12cc2e68d2b0c6234b4470852719da0dc46cdd24b254d352e4d2863113451f1665b840f132512ce23c87c51a9612ca6b4c40d1a5d352e26984d1099611e403084270a3e14e429b83671b360fcc1f88e1128d235b40cb8d591ad200ac6a54e118a3e15f42c28d610dd9366e28f837d2bfa15f46b047c588f2148c2928cc3081a103c6948241133911e603085230a3e14843e284791b3638441e083c7001e00741b7836b1c6a35646c98d6b0fee14e4666840d081e0f9c69d89a71c7206b42ff86ab0a31391e6668e41881a34ea708c4790f8a387a6cdc4790f8a38446cd8e1f810e0f1a708c4790a721e9425e4ddb8d9e05bc0bd86c523fd36b665c8cd30c6233426cdc4790f8a147c1e083e11a9a1fde23b83f3032d11e63e280610996134426987f71c22366c25885390a6e143c23c8e648f330e346bb4479884e147c23c8dbd1ad61e6401180391ad257e42f286ec9ad315bc6ad8d4b071a39aa3cccdbd1ad603c4065857d1ad111e6213856f06c2147c1f087991b5a118c01a8365081e01f4afc85e50dda11e46b5943d10651e663cc87a91baa39bc6df4dd58f421d5c3cc87a908c610946d58dd49b5b0f846bf4d9b884e1fdc2658dad08960f846cd4dad884e01843fb84cb07c235346d68e4f084a1ec43ab8ddb1c3e0a3c39e4e1b9aa2354c62783051aad36b63e287f707c20f7c2688e1b1b5938f61c384bc9c37148446d8d6b0a3e17fc2eb86b128a6168a708c42700c21f143fb84d10996149c28f8521078a00741ef83e11b5a36a46a68d9b1ad6112c2ff85d70a1a33926b4c62d0abd1fde26884cb0f8a0184213851f0fee36cc71a8d591c52113c6dd8d69096214dc28795f91b160f142f286ed1ad636f6009801f01e1362e00795109ad335a46c58d69084e018426587f71b6613443e2836f1b7937b6ad788c89b7b35640308e350a3e364c1f38e390bae1ac4afc4db3a59e4e8c727844f1b8d362e3e280610a4e14841e28cff001e47641b68d83874638d26b4c4d10f8a12f41b78061078a003c1b68e351ab2149c28f8521119e364c6b58d828fef1fdc6b44d8387ce17fc71c4d6b8af6195c2af4d698a4e148467287f986de12f23fbc4d100c2147c258853706ce38d46ac94530b4d1f963038e348f8b16e43e280611cda4e8c3e4ce3907c236b23e2c0610f824e8c1f38da88f8733ec3188cfc8f830f7c6d8470d9c9e0d9c2258e34895b0f7c71a406180c20f7c2568db08c7b103c4d3459d88de132ca2b85590865165e11585788ad308f42bc44ad895e12b22a6c3e307ce3692256c42700c20f7c2ce854d0a4a14847168e29072a198422087c9095915362ce854d07320e54386454d80c2109c2a68e4b259e370c22784250f521fdc2b48e1a8a9b109c2a6845b08824b3c6df454d884e198403085f90ac64f843e087c50f861ea43f287f9084a165c2a692cf0c7a36fc1498dd48b3b01841ef83e71b2601841f383e30bf235a41ca83cd084e158c6d28d9709960d9c3158d831b1609f42ce4d6980c20f9c6cf470da75635d22e6c5230a4a342a2cdc0af0b99018621385631c7a0184257859b06da4b3c011803b1b06367c6bf8d67052607e4330845b022a1c3403180071be9166e03093ab00c24b3c2cd4ce98b6e16e426c47c99c8e10922cdce3d00c2166c25783e5084e0db41b3800f079e36cc67480b11aea35a46b593e11b561d5c3e44ce98a4a1484674836f1a1a572c4c94ce98a4e4cd4720866119d136ce1e7800f1bda02c46d993351c82116c6de4db39bda3734292852106de38444cf925b14ae06b457980df1b6607e45be4e118a461494ae5896b133a1494287850d124a2694365817702de1b1429283331216037c3a34ded9aea116c6b44ddd86664c0a6e6cdc508b639626bdc45308c2370a3e3c5b90abd1e8e1f28dac8b37018471e84270a4a14849678dc9095e397c330845b095a1f243ab836d06ce0e840118ddd1af207e414983b6895f0e741b3406180c20f8471e80611b5a109c1f083dd0792166c2dc85631b4a12bc6cd8e6b006e360a257c4cb28ae003c00d8083010e12bc6cf845724b912be6a6851f24ba10d42318473095e35fa2cdc3e11b2d072e1d28dcc80c338f471c81cb00c10d7601787ce8397364c213858b03960ec46c98d71004a02c429385230a4a14846e9922103f2166c1e783e51c523894718846f099633b469395cb1339072e1d28e2d0432) (ReplayFast.packedGroup 6 0x432344c0d100c215f472d89ab072e1d02250c5210a4e042465780d1084e0e0400684a11a0214842938caf19ca0dac24f8e4b089638b2250c381001a50bc068842106d612846b9838d1c59042623c84270a420424386842f0d12232465d942b08f60de42af83b90eba0654050897d0f4a105466a47a58a3e14844048cd90c62335a344c36713561a24386479d8bca53723a0d2b51aed1c3629285210e190426292852102121c36662840d081e34bc120899e8c0b1284716838d1ae912861cb83891ae1042623c80d1021211fe37286e107e210969be8480821303441bc84790a42042434280131192211c1b588db09420d8c716410988f21d040c8875d077604241bd8061084e11fc727870d084a1c443ce836700c2109c29089ab1c6a23242b783650046008223fc74108fe147c0c986ed06f2109c29086050b421c0c66b8cd90c6232ea302c51f03261bb430292b52af2182c709460581a216843028d831b951d06068837908f2148424086df0cae12cc3ae83b90abe004c1b588c913561a261bc85a68967062c1f984e088f3149c29185210d1233dc3d28ccd08f218f425944798a421a24291847889671484344852301a212cc2928d270a4e33dc3d28ccd06f21d0447280610eba267424086d70cae157c2dc840d1a7626b62d3860c933b148c29088e50a4a349c2938cf706f2492c3d28ccd0a3e064c23f8a5f0dda34f425587030b42396a3a0c5210a461a2421387411a7d1f0e0d6925a8e83148c2908d150c6234f2344c5230a4a1a243e187411a591f0e34484b301a20184213899d0f860dbc1bc870d0b42151438381af1ad1267634480d10966109c4ce8481030647e438389ac983f4bfc1aa49ad8a4626b468b836f081a36b24cec0d10dae14f491c86890a3526269988354919b58642af48c1881e2432344c0d109660184942870526e247e40c18689240e120432d88c106de0d9c6ae85a713552306293852318f2338c56d8a3f183e33ec06f82db09463992344c5230a4a23844ce840f082a330c6948e411b3512ce06885230a4a12cc34488c11a5a4a143828d0b086a2bc49b880cd133a295406f808f1afd230629285230d121d062138d2b0c62342a39fc5250a46323c91c8af106661d0439f878d101d1d06291852514aa05dc0b792db1a151a26344842706de26b429185270d12034425991d906de338c4668c7908f6108428f817702de05f436292850e0a492c56d853d26e247e42718989030e1bb451f808f1182037c99c8d970e821d0c39f87b50e4a1e3423280b302320d628ecc55506ea10ca720c5270a4614941ba837119d926ae0688061135536ce199808f055d35a628d853c8d13148c21380d1096639046d98689247201846ae8523084e03442598e411b6626a434491f9030e47646b4840f132947662938523081e26226b4c51f0bca188c6b44d5d8a4632e46688acd1466128c06f9376935326a46ae8cce9353103c20689a89b67147c9b881b10db21b74382853f26ba26b428d843508720fdc2ac847d23be065a4d5ce5b071238d2344c7070e0a36b44d58689083636ca344c6891971390606884270a4606148fc87070e0a36b44d680a11356106c68b8db39a8218c46a149ad8a4e148c3e18ce2935726544d586311359357620a897a896712cc29185210f4a33340688427081a34ec6ae8d691a29360e1c483df1cbd35a61b1929b06ce38b422d8dba9abb148c2908ccd1a7a148c2908d150a3e18c424f8d3f1aba1c0c31145cd88ae38d2259c5230a4211e63d28ccd0a4e33dc06880610bca297c68a84a129ba396a068c47901a2149c2918521096633dc3d28ccd0b9a1d7431ec0a10c79173629084b301a2148c2938cf70f4a33342f28e408967018421384b30b9a12cc6c18061084e0e8c1ce8e3508ba505c73344b388f212cc0688db323b21794292852108de35a466251d98a4a14843ae80a108de267c2078cc49b6736cc25980d108f214848ec93e10eba4f0c0c588f30d0213829f0c4b308f201842f2836729ba2f8a8ecc5250a4234cc662868109c2062c206875d0bca34ba6d9c0d1096a11e406884b30a4236cc3ae93c301423846464840f106d36ce06884b308f238446d986e11b321a4428e4db381a236ca708cbd71b6711bc25a4bd789b2136c3708bd68967360c06884270a4e14842598d030c623402259cd8308f2018421384b31b663912259c5270a42034423c8d830d0214946778471085e12cc7084e459b2e364a708c5270a42233c28f8caf06ce583c1b18703165635643764da98a46148468a4d8381a2148c2908d1501a2149c2908ce508f203446c185211b52236c9e14da98bca03446c18da90a42584465d4da98a4e14841b78ce49b070344665c5250a423432664c5270a4a3842655c70528792f8e72283c91c6903460688479096701846cb84b3274636a41e78e44896701846c144ad9326105468740d1a7c211e42938525096614dc068850d06ce2f8c67087c5095a0fda5f1ccab084e18c45f14cab8a4e14946798cc9095a103c1fb89a297c7109c2938525199633d420784ad07ee352a068c5230a4a330c29285230a4e33b4206840f1a5203444ce44b3a7c212cc23c8cab17c650a2655d3e10a4e14948ec8caa8f87149c29187c2a7c312c41b393e0a87b1434aab9442a7c311e46cb93e0a8170f3471c4d9787c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ebc6ad8d531aa215445d88c2b18ba0754062842d01c2080438746d18a461794344c40d1a8112b6030851f095a15441f8962485c30b8417b82e3165d154630f86210c1e148c292834b0fe2356c6a98d4f018a10b45ce87b11aaa1dd48f49402895b1484362817b02de148c3678061094218842ac8483097a12b41e388c1001e005403695ca85c30b3c9088a0f05c22792256c0d90a46037c25682cf05ea0b8c9088c12895b018431786cf0a4605bc0bd86c50cda202c39c8121181e015425695cb124d12863108559090618bc6668a3319a21284a5b80d901be2b34256c1af23be057a1b1c0610c3e188406884830c5e1b3c365852302de05ec362875d0bca0dbca6e847906c6333c2fc8a3319a212843369507100a2f743f094ff19a6141434d44a1859e0b8c9088c1a86c753741b1847986ce2f8a1b1c38b06ce364a068c0610a46148406883630dca179423c861f09020dbc0c191f91c8d11e62f4836f06f611e41b580132c0911e6250942a86c70344030851f0eba11fc1b7837906c504260848e2d072a38d21b1c36708f21724291836326e226b44d443638a46148466683631b61128629185210026231c472860526e201aa23cc4790b72233223cce391cbe116421f8dc925363942068c0610a3e1484068875d07720dbc1bc836708f20ddc23f855f094238b42568ded11920e543f244ada78214f2250c6cb02de14841b183dd119214f491c850d1166215c6ee88ca88ff589430f847e88f3034403083df08f111fe30d8193090111e63ae836f06ce0de428f8d592c4a195c60b81bf036a070c6fd8deb1ba6380c2d6856d08f238a423d84d50dd911e6291852506be1864062842d0e2215442bb84278b4e38d21bbce391cbe10fc2288e51099639a20bec3df0bf238d2068c06108fe187c2f485ed01a2157a084c38b0712396a068c5e500260db4068853d0a1a55941f886e881a31794290836f1bd90186213806101a211e408484ad02fa47e40c283770da21d04344875d09420dbc3ce46d186ee0424068817d23f2061c0c2818308f24dc4256851f0da21c3641983790cae1b94a15842f0901195e34286ed0eba195c1dc855e8da30ddc08480d102fa11e429e850d09c648e4256840f0da21c341df836f19811c361b78c688da30dbc56543bf82ee1b146d94377821211e4068817d0a7a1434271923926e2149c0bb86c506ee31d46758ad71b6626121bbc3bf084e034423c810902fa14f41bb91f9030e06042869371095a149c28f89ab081e32cc1ba870d0d0a1384217847b0da11c36469863111a91b4659586ec877f0424068817d08f214f42869371084e149c1df45cd873e0d9a1dfc9ab082a32da1bbc4cb0e1a17320bec4ad021211e40688061084e149c36a87070fd626740be94490a7e06040d884df09ba0dd41bb86d10b9a0efc1cf8dbd0f491b4667382b3882a26120bec47902121fac382870700c21b44293816f0a1e05f463a8ceb19ce2b5c2e58a5e82fb11e4084850f09c61fac38287070daa109c368852702ee05ec0be86c5196e32bc2e583e71902342457182af0c6a0c945f78c4d02820c741299301289e091461181ff174a0b741598769044d32be293842702121c143f58707196e01846578c811a122dbc368816f05e656fa657c527084e042438287eb08f21c1c65b850f00c232ba65bcd070c623412657c6d10a4e05bc31885cb18fe2b8452fc33325ad26ae4c88631131d267606881090fd61c143838061084e149c1b3899d196612849f38604933b32a42068ce68fd712b41b78367095a0dbc256837902121c1c2d081090e0e1c1452f9395084e018406884ad133a26ac73687eb1981297e03084ad02121c1c1b7837906ce16845f1499d86de0de41b385a1094112b6084847901a2109c2938525095a267436c87070e0a33cc69c8d35082a172c4d181b107ee14fc26593951ca2504472f499d81a2042423c84270a7a1434664810908f2034429e850d09c648e49b881770d8a14944ce899315ca344c6d98c82933b042406891f9030a11e429e850d00c2109c34485cd108f1d742f485e50bae1d1e6cb940b1c491a269678367073e1e92256c10908f2034421385270a4a12b43a386310d1214f48fc850d030a33d43a0875c8d13109c3a38631095a042423c80d10a4e1494383870519ea1a241fb87418e8217323a3c5270a4a338423c8109095a034403084270d9605dc0b786c50a4a320c42387070e0a343c689840d082a172c65b899303620fdc29f84cb272a138c2878e6d1cbe2b941cf83a7066638e46bc87471baa4c8a423c525190605dc0b786c50a7a4dc491c84e30a1a264c5728d13011e292419982f5266512b6084847901a2109c29286d90a7a4dc42868cc90bca12b4344c6311a96105469b41098d121494290810906de295c698868902120dbc423806109463952423c68902121494290836f1a191e9672d845b1b8d1c36967870c8e830db401e8d7b1b9a132c386c70d08b6113c725470d9b8611046df46898d1204241cf85270a420184068868919ca109c72d845b259e371a09dc13b00410efe218842f0996157c1df8021007a35ec6e646898a42149c23c80d1084e339472285cd8b9a115c22984411c62132c71445cd9c5a112c22e8e4b09963962250c5cd1cb50436217810c821314842938109195e1a24250410d8cae) (ReplayFast.packedGroup 6 0x150c03592ab030e0614030851f0a4a105446b8d0f0f8a1794b1292ef0eb901ae291852500d61c44070842d250a1b44578850d25562afc49289c9082a0bd457a85e50e7d1b46035871101c210b436880610c5e1dd437087c90a86060440584dd0c3e10dc00f942a90171b3c291816f02f61b1429287b129d229523e4c77501c210b4942806b00c2148c292850d0d662384ace880b17f51dd621680e10e2201ac29185250e7e1f2428687748f931cfc035871101c210b4030851f0a7a150c0c08185030e1d74b1284b906e21ec434083b909ba581c2af47b18a4614943bacc8f05ea295239fc42d01c201ac03085230a3e149439f8c8f117232ac31e83b90c3616142af473f8d9e1c4436280610c5e01ac070842d0da219b4406879502de0d62368c5230a4a120c251853d0a1a2952216c525085a01ac07085231a5a485457c871100c218bc367816f02f61b1452e84a301be52dc17a8c96885b018438886450c36187c30e860f284e193413580e100d618bc36786cb0a461b1429286d1242a1cfc28287c90bca559457a85cb082a1a6c7288e09124a20640629371100e10b424189c90cda1ec41718775049d1f2690a86cf0a3e1b1429286ed246e0d2c0c38aaf157e2a9c8fc94c905ba120c40c880729ad1cfe03086450c36187c30e860f284e193413585230a3e149439f86ed1ab6354c062842d0f621dd4128832d1aad1cfe07086d100c2191430f861d0e7e47e40c083f109c11e7616e93908e7f1b442f2956500c21c44322861f0c9a01ac31786cb02ee05bc36285250e7e542c068832d267a30da39fc0610c5e12bc25046d181c201ac3688367073a1cfa368c06b00c2191430d861d0a3e1b442f286ed1ab20f846a646d18a4614940308d29279e172c3e444a18d9605dc0b786c50a4a288452c83330b961e74a5f40e180d6018429185250a42349c07084a10da22bcc32287eb8c3a187ca2546d18a4a1484699851f0a12357c3f585e50da11fae29285211a6634bc9e7925c894301ac070806109424f0428e864d0a42149428f825b279e1794b128d5724c63242250c06101c2191427185210a4a01ac28e84a106da00ec3e1899f082a34bc2f285cd0c19128629185210a4a01ac69380610c3e18746cc861b01c234cc17084a10bca34bc2e584b706ed038629185210a4a01ac69380610a3e1a043f586b301c220cc3ae81950966589421b801106da1ba2419c5250a42148c693851115e6018435988e32b3a2ff407287f7259e1ba2405c0e500e21fda070c5230a4214940358d2700c21fac269851115e61acc340880b0fee4b3c0ec831d18b203845fe83291c2e0f7c71040e18a4614842928d270772238c03086432b3a03842af480b8a461484292806b1a4e01843f5851110162bca070c5230a421494693858501c11fde6e483e71afd1fae29185210a4a349c34088e30a3e1fac1dc87f715e6141c70e883326f231641928c909067148429293251b8a202e06f8a568fef1a0409b91ef0c3e4c942af942b02c6061cafd47a38f4639a23f5d49b0c3e2f5a3f2c1410d1a0c723ccc7990f4b20743ca83568f3b39442268e388e2301ac3888d308f33141434f471180d61c4403047399a56296c64a8af70a1a11d469c47118a4614946958a5b242a2bdc28380df0e2214342a18dc503024c9407947118a4a2bdc52d862f0d9605dc0b786c51a7203441998c948c7b1a0428686ed030e150a23ac33301a101ae29085230e2211d4035836f199901ae388806b08ea148c290863c88eb01ac0c291f90a860654030851f07ea11d4b1286ed0d521912387c70f0f3238d2388c06b032a0614030851f0e22589439c85430a1a19123b4c3590cd74f4c33547419cb20f946cf47398e2201ac39c847b8dbe11ec25947398142065428f86ed06f20dbc2908e110d091c461fa806a8e1f0e2c1cc8d7080d70dbc03546898306057a256c7c10f910c56344831486c724f420a8b8c80d701ac1b140e18d1212b2068c509140a4b6a035c06b01a203842868543030211bc07946d1ac4a1912344c3dd2c5d0386068806b01c2018425883670a3e0fc423786452c4a356c6ac844d0aa112b617084a18a3e1bb42688315ac5a38c2170cd5907be358a070c06109620d9c3ae8cab0bca4f3c3a3406b86f2034429180e100d61d742f485e506de0c5417084278d123342170c4830a460b8420688e70abd0b8629182e114650c562f285230a42391a035c36f01a211bc03542e1884e0c52035c06101c20d9c06884830c5e1b3c291816f02f61b141b1806b19a228cc170842785ea31aa18ac52319a2018431786cf02de05ec36282e1a96e037c56692850c8901ae1f8837901a20d8c28f82e1069601ac2d38e351c9e0e34256406b81a211d428f834b0dda17041bd836307160e647148d7100d6387c3fb42e186f603441b1842707160e647148d7105c201ae29c81b11c6201ac22480391b750b8606884750a3e0e2c6ac86ed0b82162c23b80e100c2148c2a187f727821aa43068e390d1e17e49a6831514c2350457e8c291a860b84a824427884e03441b1851f071a12842d38e4f095b35dc22684451b8e399c01c85390fee03240ad80f08943169c6b04363897a0342070c0d106c60dbc29086c502f605bc29186cf00c2128430f86210c1e147c29284ad11d223ac53186d12c4a0d341a583490fe2)) (q (ReplayFast.packedGroup 6 0x143ca24454d99ea3384317854c821b018430d861f0186195c0358481021a060ca5a93cf095905f6061817d0caf1c14286853c8c0b338463b8cf50a9b11d451e44b389ba1b5429e44798a1a03ca16fd1f908f214fa061c5210a4e01ac0618add00c212cc52085270a423394680852519de18bc367816f02f61b1406f84df09460b3c16f8dc318420764908413b827e04ea26fc0df094652da259c5210a4e18bc367816f02f61b142418ce51a02290406f8e6f296d0b7e16f8b688187030c2aa854c8187181426f84b30a4e1484035852319ee030c2888d0309c604dc467852519de018431786cb0d8a1a142af861f1b32481c38a8c2114821f04938869b189220743ca8c7b02de1b1416d832706a91816290806b0a4e148c67b80c30a2230d4030454d8a4e148403580610a4633dc06185110c890426035860527ce042226fc4830966149c290806b0a4633dc06185111a06138c2928cef00c218bc36786cb0d8a3404a138a410f821a6c40c88070cda0b3c1719211184112ce03585270a46148467b80c30a2201841b6800f0c8a156430e861f078a3662070c7f701c20f9c6b381151b3d038672f81151af1030e06192cf02cd030e030806b0a4e148c2908cf70fd604dc467852519de147c18a847b0cb605940c381ad1316105467f8b2b01c2030c32244a19c3a385c22f8db688f71a143e384de85c32f2434f40e18e061912035c06100d6038417084798d5e1912213c4bd077f0dbc25b42e180d60384030854d0c8a1ab43d1419585ea0ccc0ca93f92a890656030862f0d9e05bc36285f90ed105f6322806081d706c429f40e180d6018431785230c42038407587070e0a05f424182e106de109c075817d00c218bc035862101c21c1424182e10a4606541679211077e0bd416e8a0e877f288c1718c12832b01ac075870500c205f4317862101c2120c170870706de148c0ca8c99081a31aa170c6cf0a4605bc36285251a5a323c69583bf0f621a5a0bec0e102fa0b821dfc5230a4a0ccc1938af123c2315a1bbc69f25fa5512170c5250a4634ac6478a550f62149429182e10946342a170c061032b18bc367816f0d8a4e1a0bec06b01d61c1438380e100c2187c2aa86d706de120490385a1030614fc271817d06ce04220bec0610c5e1b3c36585230d8a32e46688ccf19a6306c51982e3094619b472d88050bf25582075c52101c2148c03586d90a4a349c1b78ccd0ab2103c20689a71a7602843ae83c7001e0dac25e860b02110386030861f00d61b5436b85250a42038426e944b031203ac0be84810e82343457985071c9a110c21f8dc5259e38c20bec06b00c203842ac84af062a1ab49f140eb80d61b5436c80610c3e05f407084dd03021c1c382853f272a12bc18a40e180d6018435786cb02de1b14292852101c203ac28e8d331a1a18bc0ca40eb80d614dc07541958c9a324412d92630f3105f6259875c81d701ac03086af0e0e038430f86d90daa12cc3ae85590bae143c030861f0c5e1b2c291817702de05ec362852501d61ce40be819514b2324c57a8d3709460ccc17a8c04832b15642eb80610c3e18bc2fc819505c2128c1ef8e2c85c3149452e84a11391065630f92cf0b9a371c72d84431c9d05f61bb8e5f1ca24b3c2218dc881d714946898d0f19062b942e583331c41038603580610d5e138c30f855d0aaa1b6436a86d70d9605bc1b784b30eba0eec1b380e1090247cc07587070a1e4e542d08109032a32f45658cc118d205f46ee419586ce04241bb83df02fa28c471640eb80c20d9c357851d028a008c30f86210c1e1494326933f04d603bc7038e4b1c5a370c05e844d08521cac07540e18a6e1fe2035c0610a4201ac07082e1032a187430f83bf06de36a4259875d0bca32ec68d94dd08f2164c5ba43bf81c201ac29185211a2a01840ca80e100d60fc41df442d81ba2fca1dfc61b0c42147c2909625246e4ebc70d419585c20efc070806b0a3e148446d942b06f21a142af83b90eba065423d86ec877f03840358da885c303840358cca81c30b8407084e300d6018431786cf0d96148c36285251a16143468983bf1a1e172c20a869b132620649b8880714923444241866d05ee2dc21dfc2e100d614941df824113250efe03085e50a4a01ac17085231a16485457280e10a1a147c04786451a9a5892170c42d081e0efc258806101c210b403585230a3e32e42868367082a32f42f282e0877f0dbc32b9239085a0384271806b0a462b2c65c8c690a1a0efc6604657881e10b603585230a3e10b48fc9371030606140c3870d132910b60358523090612c42168a4b197234642a88b72885b12c424180e109c601ac030862f0d9e1b2c36292150a1a10b45658a2f197e330432b82f716ad195e33688050fc21a7c1998c688aa316546ed442d80c212c41b380e10a1a01ac28f855105c3191421682e12c49154620683670bca0fc44cc80a1108d10b603086450a3e4f3c2f296251ab215441f080d900f9038603580610c5e1b3c0b7817b0d8a14f4955848301c212c42168909133625e44b482f506ce522402a8e6b0e1d10b62a1818501c20de429e84b1030e120c03580610c5e1b3c291851f02de05ec362842d081e231420a8cbd0bca195a216cc85149632e468c80590da1038603585230a4a342c955806b01c210b2368c2f5291110b6292899281c3) (ReplayFast.packedGroup 6 0xcdc19d442580924cac23e819686770f841f39078866f01e41b6833707c241ca19bc3e1035e47e403c81d5250a4e04a2493cf06da1b5430d907b016a086418a934b20ee0cec330862b0e4e0a8415182ff021e1b6a0eac079035e47e436c9381250a07541b68315066d0d3e21f84571f2d0cfe3308b78867741dc83d907120c219842208d2519160c9c6294091805e48343908090866f4e049ca85d707ee154c37143159bca175a17cd12d227e11347f342dd87ce0f7c7bd42ad85e651f2155ca6b05e2328a0eac61b03aa092e385821a83ab07541d086e8844357747ce83cf2365087e10f84890946297210fcd13092e294a104c2f114dd080e2ab85a283af02d40cb41d580f236120e2c55b0bad06e638586e8836f154c2d041498382573a082d20723d901e60d7800f23f21b6430d807907ee0f1c38585b9043501e6942861b2702003c033803b078650bc2a98078818306240af40798bae1ba203ac57912b5017e1a687070bce1bb2005c2550589002637e810323fa4d8a001d32b02bd000670a8349069a00046fc93a90432388c71b83db1b2100069dc826b1ba21fc41a4834b00020c14700939700f6389c03c802f06be000c71d93df27fa18847078db904d207a40a580bf0022005c0e281b70eaa35bc397872327b202442cd8e2a800707fc00083051c0201ec10d8dd1005e0d2c1a493971c4e4ee413587f10ae21f3c30887550ea61cbc3ef877f26b636e414b93c90196383c2aa81e9084a38ac00180090cc638cc30383a30b4900265f682f88007374400083051c0201ec1a58349272e389c01787cf0eaa1cbc9ad8db9277209ac14b8e0f0fe207a43a987df0e9a1d84308857106be01e40dc82dd00061d240eb820880070d341018b0c80034e841a58349000238049cb8e2706be374403d802f00f24ee413587f10372356419f8e0f03d207143a687550ea61d843918787040a082c110821f0b62000c0ea82ad0556002c03a80bb04d2188471d8009029205fc369834f0d2a0ce2004c33b01220cdc34a81a92431000e6e887f11c1e07a41a4834b165100069dc826b1ba21fc400193a11c1e07a415481c70a8e0002001d3b904d637443f8874d0ec21db40018e0f0182017c2a78251049a00240e8820480070aa4a0480030495017e3a680c10a8e017a060c76d0ec24ee41359279041601f4004829d062a094202fc2cf0e9a1db43b093b904d635643f88349067e153c2d785b104a209340048105017a03041588205043e2cdc02f89d9034a4b5202fc349166e36446e88d590fe20cfc02f8b3f048202c4497405f8dfe1b4c0bf81a500bd0b7619382dd0c7111d63f8834906962a92215c5770b3110961a4834b272e098414d93c91c4e38ec30784410ffd0c563098e3a85c30f841ee8fa285bf0b7c80e919f089a46e216fd4d508b2110c8cb4195834a06a4487417d8f1e1ef4a4b417bac3e1ada0bbc0152c6905be20e8b68821b452c89f844b089e44b49678fe6821302fc2278611085503860d7854481a315e40559384818704dc0d7850f02c501ae1a685ef0dd901860d68164803b149c00e806b0a460384061852519da12c4656848319f628fc2a88b66803b030c3ec80d10186038403580610a3e042438286811956150c955818109ba187c086816f062a479499a85b9096211c400e855f02fa18f425085e315be141c6e2814b1b4905be30f836d06ce00442588436821b362c99a86ba8213034406180e100d6018431786cb0a4e05dc0b786c50a4a04241b38315279e1914383861d0c3e52aa068c06101861494362816f02ee149c365862f00d60384287850d0212120c0688ac9138a2b842a88a7881a3030c070850f0a1a043403085270d9e01ac241942701a228ec5238a45143a4e443ce82cf24222832068c0610186143429286c502f605bc0bb85270d961b3c317806b01c2143c08486450c9a138c0ca80d119525434a5d833305ea0dda068c47501a24cf4619419599d6342464082f509bd05f603585271952103c4c2410d80c21494362816f02ee149c365806b0a9904262588cf515b2338451e847518ed03860618061021a038432b853f03024e9425940e18186043430d806b0a4e1494070817d15b103860308109018604341b6800f00d603848fc82df0dae1b542ac861f078a1092070c10900c2030c086836d0076004c007836709c64b3c30d865700d618bc365852702ee05bc362818103620dd40ca80e10d0a4cd49e584e0832b27144838a1d148e0ccc04782e0821b0184084806b0a4e148c0ca836d259e00ec08686b301c228fa086c10900c21b140b781770a46149c365806b01861494676836d00764b3c1b38c790c5e33f430294b5147e4f3c0704109818601ac030862f0d96149c291817702de1b142928109021a33b463c8cad032a1a5c67e8605296a01849e7874700d60f042dc84ac8d2f018435984ac8c0b28fc0d78adb08ea338a0cac52700d6148c0618c7900c218bc365816f0d8a512429e8a3f15b61c1c3828cfb19f2065467e410d8186186c084806b0a4e1494086860515b20dd456446058186195c03580610c5e1b2c293817702de1b140be8375195232d46338475145905f6061865700d6018431786cb0a4e05dc0b786c50a4a1812086c0c30c36195c03580610d96149c0bb816f0d8a14940be810d0a9b31dc2a68ad88c37))) (q (q (ReplayFast.packedGroup 6 0x4749cd866d01b24db2559c5f12a452aa62b9838d245505e60d18179016527269b1941d292d26ae22f844d2281208e807882313562722553c6f727ea0d4a552c6070dd12a8622b8441232510f62298451087a4662548c4f10a1213f469f4a8b865a2f62544d0b7079e3cf2190c1c303821a341904a79833e067441744db89c2136c340851c94c7298c198832f15dd298e5fc8333153129865ba8a7b1692140c5bd4a5f882a0ff44834a5da3b6057a52cc6ff023d295e0d28def2875076637086b882c71a0c3828513263206bc09a86b903b2058a235c42308d605c42624a5587c2112c7c74a53977a3e241e48f7c949744e47af4a498e0a150a520d15f089645c251fc1810daa150a51ec1a52b2528ee2e4930294670bac17b872694630bd40b642af86660aba399c73308ae10fc8a14a2d8666303499893549447067c0958152941f19dc37b869e8f071e0c969418f831e1bb2506c13506312816147828d203d238e914912c91c3238c47043d9a35e28148c483d91ef528161e883e91f0d153612982c7058a1b7c2a649e5a1b207ac84346f583f207cc81b44e989d21bd24ebc1a52ae1272680f844d237526b636f86b69357120cb0a447588ea0b6a4d4c2bf03cd269eaf181f92bd1267e37c859113ad26760478154930b45cc8bf844522c1249e8de844d204124968db919b0896471a475c28f209523a631884a329e5239e1b4816091cb194c17a936f283a19b2471c3330175238605d8ab71795235e17b82f3145509de13b828f05b509de13b8fc104f23eb213bc2770522413a26ac6ed09aa1812469c6b10d561bb2467c8cf0956129450048cf97be12a44fd48c984a60c02463c13d2a9523061939388908f139c28084f915cd20ce27f84f916f520362da85b70dd9202e1ee83e51ef51ffe1778b168e9315cc3a447f9882a0ff449a47f786ea1fae32f91b08f930a24140917c8f8f2d445a08327172d1e8e24d87a28f8b52bc4e680e514051f065758c891a36140c69147b1853a0c023d1c9e109522de230ec6bf0c391e76a95879d15660ccc631479d864a2c223ccc1d70cc20b823bfcb6b080e2e323bac0ed05451da6839907f089a3ee22b5c61f08710ef605283bc8ac357542b590790ac241da3a4c03725f11d1e603841312a91d06843866321151cfea3291c881472a840518ff108ae3ff2051c45908b64592043c34d0146021c0cb4739866a30fa399d12b088244d2396d00b08a64012395c72b203a115c814472b88b2118c8e6434f869e3e442258f9e88571f8c215472390720ffc46841d783ae3e940eb83df1efd1c86803845b23551c4636b82cc8e1f0ffc63d470d87fe2da236dc3c922751b4e1f08f608da30f8479446cfa0b6198482f46cb87920f847c343bd877a1d72362c57327611a5e35985d68d2b125c0818733292d18f62f2953a8c73197ca58461d820a4b1a309c5c109a20f1a302c623087117be269815b0a2d179e25f870a8b63132c21c447584fa0a3c1498fd685b70b6c13d828d22050b6e7fe82751fb9094613594c484170c9496c415582520cb40aa414d85b64c9a016ce19030e063423a8dc102be00b40a58d9c805b00b40a68a8f0fe20d3454481d114e1053623a8dc1051a375a05dca91156e2b1c554402d9c32053473180bb1c0a4e6472485b1000236749678dc1005a4d6c39687530f9e375a0a6c0bb1c0a16c4000834906961884134801106d902ee6eb8e19048a09446fe814d08ea370415180331b3a01dc05d854704dd053623a8e57030e38641288dfd060a0d240c6834d1b82058c0a6820a88eb16c4967800084a30d341a493a91c7e086472e83db1b39082e23a8a8a817709d4906874d0eda1d8403b8305041615d4936854f1c9238fc128861f099602ec21c45b187c236722d7c52d2635169698b82688b3708c49234565982a29aa2a8c55114ca0ff4520455187f64fea2a6c18906390abe37b812b09ee0aba293c65905960b3412b83008a471a1ca6c451f8de655ba26fc2f325a112ce309830504991096ae495d681f3074407c42e185c23ea41ef8f82823f047c1fbc1a5247d0dee1f283e31f01093e062824e86770f3c8b54337879e0f8483742e187c20f9c8d641d787c20f9c8d441d58b720f1a0a3c1a52c3503360a38d80818303047ab83c91eb103061f083cf225101e61ef82e080e7186c0d791f90dae01e40ea86dd0a5201cc06084810092075c06a951b265501ce039861b289206bc8fc86d700f207541b686dd0a52056c9198337090203342ae929a866f0644087934304d601b417f87fb070e3d5c7ae8f29265e10fc22b8f5b273e3d92066c481032e03349664073835e47e436e852900e609ac19d8337035e47e436b81d500f21b74294837a87870fac82e437b843651640e080b503121094240433b816a4d0a19bd285035e186c8fc807903aa1b749c081c500920cdc9f7932b016a08640459250866f075403c836f00d901ce0d791f900f20db436c9381250a0cdc1bd93cf00e615cc2b88567272a46ac1fb93e680e74a149c0837b038a0cdc0d791f90dae01e40ea86dd015e0514294809100e60cea1bdc3370c3606bc8fc807903aa0db436e9381250a02bc0a284b3012201cc37483c3078e02d41bd855b24a112ce2b995d5068a12b632284a18aaa168a23ec5652bbd0cee8f98481016a109219bc07906da) (ReplayFast.packedGroup 6 0x55416c814f11e60c9c456414f85b22adc12082d3064e053a1e9c879064e21aa17dc49d28010b662ad81c1117a086c1e982d882ab055443681c104360bec0df8013038a0db430383e129150bee0df8f3d1ed23cac9ca81ed269d0b66209882e82ab055447981ab10f205240e0821b05a623d42ed82d885a7090416942d98b9206fc47a939525ae42dc0f6906285a7104c41d41558382086c37b82d30f1a1f840aa82d90ab60bec1e9c2410bad0bee0e0821b0292087400c81bf0026220412142d989fe21ca169c357259656520aac6f7000a055444c86a084df10444314155838219e4456821b0b9206ac37b81c50826090441a414f882620b2092c125000a2adc0a288b1029e21ac120807e829f053c13782d302aa142445b415582aa21b2169c1c115ba086a137c24114f105560aa87430e4a05240df8241105e02540598f3d039b07ac795414f8a16203c3c687e10dee070456688c0824b00140a288b1024a05061208ab6824b052410e824310f201fe0df88692b8a0704303821a800b070c0e0814106360c6456d86750daa04940c08135039a230c43c889f11da219c16c819f000a053c03f84c6829f1f443ca83590dfa23da002c1c1000a086a03fc4e309d6150c4794005839a21e456d889f0386070418c813510ce05240e881bf000a0b4c79e4005839a21e456d889f0386070418c813510ce05240e881bf000a0b4c79b4005839a230c0e181c1063204d4433832f112a21e456d889f0292074416c81bf0b6601fc002814f05a63ce479d8f4904de0a7478942d38ab6175c120808f1075053e0df8f27205a40fc0a5829d1f550016181926d0ec21d343b2876f039a230c0e181c1063204d4433832f10f22b6c44f814903a205040df80051e4e053c28d88d8800b070c0df87cf000a00bc79c41cd8386070418c813505a60bec56d83d315be215416c814902820744092831b0cea0c0c10d861910aa0cc442781c3037e07040e68f271e723cdc7a08aa71e7616cc03f87650ec209bc3b7874d1e260a747a480050f9d073642a83310292217c0e181bf03820734573802f07aa426c851807724f2151c2ee857501221324400876b0fa10f560df81c124da2b8c1ea909895cf06fc0e0902b24da40ca0e6cae30ec21d342ad81bf15ce1cf40e690cb0c0e175a573c1bf20660f548184ae380260db256fc1490386070418c813505a60bec56d83d303a2050418181bf0666086c30c8adf15ba3c9a56fc335038606fc0e08adf1e723cdc7a08aa70b6601fc3b0826f0e9a3c4c39e92cf1e7d2b7e1998add8ab6175c0478241105d2a9e0df81c11e6e49b47a048d9837e40e47a2818b0302052410e873d039a432486f8607273a02e4121489983822b3230cc55d0ab6155c46644f78c324f5c2ba43d3912e0ccc42842fb90da0ccc42542d382920bec16981d111b10bee0e181c1063204d418d867515b6050444b889909ee2142169c1bf15b623641e9826b05a60bec85348d98386070418c8135063619d40a0886d10e2212c27bc19f09ee2b3498143d38282070c0e0831b0cea0c6409a81bf024a236442a884f10be1bdc16c83530f261e343c487e115ba2a9c35092e10c5e0f4c15192cf21692b76277885a91b3050456e850909ee236256ec1bf217605040e181c1063204d428d4adb838606fc0e0831b06321b7ca4f4acd8b92086a55bc55b038228b62eb821a91bf070c0e08acc91a307bc81b488b8c7212da444c1c3037e18e446f483591824b8c41a488791a20fec477488590c20c944564831905e20b419288268feb42c48a981ed20b91c8eac187f527ed056631c84b88293056411f823d029220c43914883837e21fe4d38e751ce521f60c8823a90d300640098068906b20d40a0882c909b0c9cadb483187fa10544184149815617c40a442db83da3dc20acc2db109a21fc43e888b0666056400c81bf00260904434918f1103181c56d487d82b221ee0e0882b8baa086a16dc1591056221416d84e312ad20ae16d84e302b213fc273888b11061c0c2ea86810d750b6e56f887d02b2090441582db08262212420c67926050b6e43f81a912ae144c440888b0dee0c9c33c884111120bd4318837682b3056416d884d10f64a14442487b8822221a360d18120ce09f487e42db82b21a9443e8add10fe221c37f81c3033e1b0419282a30542036416782da8d8321ec36081590d4a21f443f887b065e067c44386ff15e20b6e1aa87930e8a4b04271815915ba221c20884f5110a220c38291fe82b32b7443f888b156e2134199815910f62b8c3c9878b0e8a1e045168883028221f49698af501b209fc16d4a2d90fe04ac27b8a2d10810566445887f156e2134199819f15ba070c57381590f261d1415180d915ea21f40a0888309ee288a57ac87f0a164b02573cadd03860b3c1504ab795ba070c57382cf156e2bc643f82e710812b9e4458adf10fa19e443f8327110e1bfc2e58841110206943f9878d0fc214143504ae390fe4d544204adf838607045064add910e18bc4448881108221fc0d282f5094657044344adb80d2571256cc1c30aae43fc8808ad78c0e168a566cec1060a3b1255bc2a110f5046e0d1805702351b0606e884085b7070c16d906c8643430483681eb1dc905060a083208d4b070c0e092b68bd717ac11d46a38d4a1b04351466d8caa040439b877b100e)) (q (ReplayFast.packedGroup 6 0x7e4a6d40f78dee5322062c1f5215d01fe2839608803f0c8c56340198262554a002c00510f603dc1118153024a06fc54481250032088c0a99063079e3caa00cc14903a6006411181c1043617240028153244e0504057807f024a05142ae81c3003e06d40df81e903da055431c843b04062b648b990ef1ee20d7c0628201005e1c7a0aac149112e22742ed8722828301fc0a481410402088c0578125003205140e181bf002603dc0e8909f205e3cf412380910ae60d4207bc0f710e90506111807f024a00640028149068e070c0df81c1212e43946fb81d105620aa4436887527ee054c2ed86ff0f16489c3a5867b10e101fe0a0807f0032070c0e08005256e0904942817e824b0b640a980050382006412081c3256e4a14092817f0646055404d82290ebe221a114c0a10eb905fe45784111159055644984111121054e00280190aba156c2ab91df119a053e288806081ef00640028411250a21ca03fc1c30382001495b882d082a22ba00cc01902aa05040a78863082a209a00cc14f02a608a442a8019037e05fcae2884a8033054c0e1814f037e03dc00c9047213e01fc87f40f7829e054c07b81bf1f8a3ec47fc807f83da212a00cc14f037e213c002815300fe08a442a827110960064ae2422982a6053c0df82291095054e0e181c1000a4adc0a7885302a6213c191885482a7053c42a807f05b2070c0e08005256e053c4298705037e0904431884b02fe3a6c167883d034a09bc0a9885684df164c02e88de82ff55fc0a7800500fe0b3c00cc7050032004c41e806d034a054e9b884b110b62194241961b10b9053e0a48153029d03de00f801301ed054e0bf824100fe070c0e08005256e09bc435886d10ea067c10587930e8a04a438292ab09c621bc0a980df107d09be0bf80050386070495b886b064a21b20bfc07f000a09bc286817e84df06c4524800482ff01fc0e081550436001438281c3256e15742ad8557119a09bc0bf92ab000a1accaf6426f837e004c1698a8906da0cec0f68336845321a4ae242278e0a4c2a111c149043a090a0d0c54303060b320bfc17f11420cbc446417f864a0ca4447407f828201fc092c8bf082222f203fc1c30382001495b8125110a050403f81c30382001495b8125110a0504137407f864a01fa092c1c1000a089c1e981251056104444e412587a6070c0e08005256e04940bf88a10386070400292b7029206840e8886a8343070c0e08005256e01fc0e181c1000a4adc0a48241105a0254114417f8386070400292b70292176c41588ae824b0f4c0d08521024a00140a48347038606fc0e082db213e0c1c18485db04460c3c965879302fe04044158848861f050445f430986120c3c1e94309838606fc16d909f048e0494184814907a614841a381c10e024b2c114878b012a1d2c327821b000a175413781bf1bce1fc40028501082242ec41c88930136234a114d2cb249e08a216dc3d302920744002918f0baa0b6a0d0c1ab034221521e9c22711360f4c0a481bf1e7a074443943d3829206fc009887303a20f841a8c36d2169089e0e08149037e004c11388bd10c2067c1a88837048223bc2ed86ff07a6086c2e4887325ae0f842c5836d29150f4e0e181c1000a4adc456959b0a0e236a1a8c2270382001410d85d5082a23ba113c005029208740e082271056090a113c241044e0d44280826e86a3222494e4125824a22f4187c141044f104445f4125824a070c0e08005256e0524187832510c2212c38083d30e0609044188095080e21642f293470b16219426f82f30f1e1e2c4038767044e089436681d106a219c21e9c125061e0c94137886086a32224428430f824a06fc0e0909720820f4c43088730252067c0f481ed06a21e2c3c08141061e23bc36492d707ce3d2a1e9c1c1208206fc84b855702820b6c0f685a321dd0b6e2088874824b070c0e08005256e22b409282d98292053e10e8243028307044158004824b070c0e08005256e090403fc411115d0016092800500fe053c436887910e20f4c0a0882903520f349a8414f80fe049400281410292087412182db11da20ec16c83b5081e104c0a788d5119623cc458870724720e8c90442db8aba007c00982db07920f5c19388bb105e0ed420788b5116621a41b7884506da22dc21c83d511710f5e1e4855d003e004c455882d076a103c45288a310d20dbc421836d0872229c45483d580ae108c77442db82920874121814f87660f3c0e0821b0c0e0b4a03fc005029e21b40a4821d028220bc1218413117a5134458807e829f156c0e08a2d0382086c00281250482053c16cc1bf0026181c1e783c906da4b22169c1bf15120b6c795414f838221e443588290dee21343c687e1043617241e588c0825b0f5c7764125800a052410e8125029e04b4436885502820b4a096c12d116205041e98149043a0b4e12188690aba156c2ab81c10026086c3ec8607119a220c1f0836d1dce41bc0fc918c825b0b4c096886b10a605040a4821d0aba156c0df8557048621a4a2688cd216e418c0f58eda85a7052410e855d0ab606fc2ab801310f2219c0a0824310d25714303944d06da23348ac83df22d904b60a0812c82ab0904101412d82920874121812d00fe212a096c8690cf21bdc2ae855b037e155ca2688cd216e418c76d81eb10e220a4adb84f30f261e24096414f800a) (q (ReplayFast.packedGroup 6 0x140b2816700724caa4cec85f116926268338edf03f245fa48dd36b14f5236e0c4808b23e104f60c4813d0c520b3227fc4ff11b504fe15180cd966a208a03ec0cd00f904f609f813d0d1d24661a591f10042065c06982cc917f3cac1f29066827704ec70f4337866e22fc79648f79da245340fc905889d3320c6438a1f191a13a464248f59d6e0f941ee92c89107476c926925b11050f2e1f283cb07ba3dda479c0c901e123be27e84fb150d23b64d38e7c91cb140427c8a7a828f2e5c4f68b5316f62e0c17a814691bf1d7c32248db8a162a02460c4b707610bb651988c105ca0bb451448c191821c9a281c503191523661c4920e91ab42a482988d383da44c2467c1f103ee40c2461c1e921c5230617b82f313f122fe19b8f2e917b0f741f08f5e8407080c79448bb89ca2bfa3f3c5670fcd22de45b8399071a44c245cc6d727c922de765838b1da522d616588c9059922ce1e68f8a916347c417f47e783e61f9a457c9df16da0bd45a348ad8aaa1912455d5d3219922a617b82f118e1229e0028020914b3cd41e7907c813f027c51248a3aa3a44f2450c08500410c5e1a5810f0cbe065c18b8618913f4e1431c489d93aa276c17489ea9137421c0fd8ea49133043c32f82530599225e23f89d0912b1d7c38f82a290e7217c164486b90e621aa449c4a917e5224642f82cc8efb1d2c2d1467b967a19e45c8456f8ade15cc3be90948cb70d2430c867b0cb5223e4ee8b5b14ee50d45ab44a5a8ce29ac51b84a514c92236067882e91131a34a3948878fa21a3a442c75f0c8d044600a811091070f5c1c248818c4610da43dd4af0f8a293a0f0c3d70705013e02781e090f3217c30c4797950e2d4c4f68b970f2e2e4243ac45f10011a1e4008463254916de2db865b8d0e157a2d7c5af0cb6157a281caed1a3a140c6924119a5620e2c1cc8eea822f046474b81171e051cfe9ac873e90e749cc73881171cfd21c634294fa90df11342318f968e331c6421b486d9e323c942258f1c90d749cc73b48699eba19847b04867aa724032432c86508be118489a4865a25e118c8a8486388ba3fa2430c45908b611548d3485f8cba19642af435b9be20d6a42ec41110b917062e0861890bb104c4d7485b8e56467a088c01b0221215642a885b230a19948bc485b8cc6199c8be4859a2460e6476448579f36544c7bd4855a24e448c330911e90a71c543744851800a1c0caad86b6909f161c4d441198232044c80e4517839e1fc438f82c30fa2157a26dc47309b6145a426c84d1d460e6483b484d87160e3475447238e4648dc28a484ba24e0a4c7ef48498d5a1d7a422c52705fd210e15b8db48fcf01042bb87e6907f0a2c836483d907a20fc47e80e511f120fe06f80e3123120f6484894d01ba248a41dc8cf0e4d20e60458020906f08542e34565982a28442b248358ae200cc9f84831852645f2417c71f04c907f60fe8358905b181c2d4482ba59a02e2414d3010c55209e0588ee487a711d41e98fb0901b302496e84c48d4718c428486a29013029c11d404f809e012c0cb443b8c2210ea402c95b166909fe13f942281eb006c07a48019002201480b845d2001201622284472015200680890228fd302140cb466f8b220bdc33744eb8526484a0e3c56d038d0f5e27583d68fb713ac3ed42db89d60b6a0b0c4eb02c10c262758308810f13ac04347d189d6203226ac4eb09a9181627586048f9f13ac46945a589d61692035c4eb00d51ece27593428f4713aca3b476b89d650fa3b2c4eb2bf1188e27586228ebf13acb12474b89d6514a3a1c4eb1e111c8e27592248e3f13ac98b471d89d64d3238cc4eb26b91c062758bf681fb13ac07e46ed89d64aea350c4eb10111a4e27592928cf713ac91d40c989d6032230cc4eb0dd9065e27581968c2b1bc4a6345ff81be128ca9445e9833e0c944c492c08a5f4a34322452b8482378a275d29509d63684295852f07ce0f3c73093ef1c851776115821a8b6700a498945a1805207ac9bd455b92ca246c4c14557a5d608fc95745478aaa1922247d62b0fd10d96018836486b7243c485848f122506f60de835a8a5b14b417582e5143514b64ee82e7168914a61928c9689ef0c1427b45218b1e164c54244b389662b52275c5290a5a1f52249c4931a19137e2048ce4899328ec30644c78a1a4aaa111c719044512cea9e8ab888ff4b944df8327138111ae40d878910321ef4235447d88fa1e8c5bc849d13d511f64f38b8f09462dd221dc0bf089a10a221cc19d0a162672203c08f055d0f5e028944082c32fdc0b043d5a65605821afc51306be2df21e9d06d04fe411a1dec0a900410d7e2098411127209045bf43518a0250021a3c2150abd0cee2bc86bf27090c3e2049480861316e42be839f06d600340078383078e35ac34285ff0b410c1e11f93a885b71604afd42d98cde119c3d9880485a7128c21188e485630ccc0b692fd0d4509be31384cd0875035e30a80d6848f18e417f42238fe237640f88dce84073cec0f68f60831f06340c7420188a62a820e9c6f71181070613c84b2837b07bc38e41ab8a5a11fa062c0c51d5d055637e8154832b15cc23e41078356065202fc52900bd002e083800a829317a41de40a7843a052405341b58a622c2a06bc1bd01ad05feb07959682ab0bd4a07415383364b6a0a0c2ef0d2504c617394f6824b) (ReplayFast.packedGroup 6 0x9ac17f8191046a02ac166925f05320334450416f848605dc10c826b2756173c11d85f1156622840b793410aa2128c3659189079e4b22450c16f109f0cdc344d32f0c7b2f8c2f0d2c903da0f3c8c645cf848605dc9d5818b030a02ac0af933517bd16c618082ff0092213c2bc82b70b2e162411e92ad043606fc19f956d2c3d0cfe2eb87090fa109be38586be83330ae406788a1032d04fe9d486e880bf0e9409f854503061c1c120817705fe0e9c0cc88b92ace183402f81e50bc222d498e4199874a15140c18199035e1c1cb19804904824ab46078177000a0c0413582ff074e4eac1c382cf00aa180411f85d50ba215e43fb885f10f20b3445a826f0c260a6441185b1066e4cbc19f95c718350cfea9f948b22c20cfc8b245b195ca2bb434a89c6827f012418082ff074a4eac11f813f0532274431e87d505ba18242ea88de8a430624344413f847e012412092ad02ee001418082ff074e0e949d582cf0546095c129813f0a421f5416e85d50ba258a45ef8371078914862bc800506ea173cb14950e827f0a8c12b8241181e0e949d5805502ce138c2d8813f0faa14842098d0d190e347452681070d2916c60028375240e58a42d886e89613274443ac7d505b91e6635f92c68b9f090417f836f021e149c2e78799266a0f2a3ccc2dd0f324d4a2e7c3750a3a1c0c2e7860c9003102cb05473d8822524a398c28d0e79187630e85788d0f00d439840cf819e2c22230c6871002118443a4a4b87d63d0a1e8d1391496314c1e88f5898bb128c7f3486790ce0f6c1f58ffe8b7b16f41e04c59a8ae15642d84c078e4e301c58c859117c1301e2ca95d097d716f41e34bdb8d2e1acc9da45c1945e2f6c06e8aca8b7b16f42e04bb196ea2ddc20e893689972fcca008bd0886b132c21a4b1b96460ff458d494b976210541fe894a976325541ff8bea86c70d8c2098411127d2da660383fb17d514b65b4852d17622f3244ed3ed1ada17b411447ff85da22743ff8c5785ea53c23ffc7ff16a1314e89c8f56985300dc61441b7836e175a21dcff920d246148b991611b5637a421d4c4d8cf22b9a624c85f0f9d21e61a58878907300649958838988f026cab24c3f8ba6217c61bc09b0f9d30ce20a8b769863184c30c4239909e08e430c42ad8a22059a155d5f7055a0aaa104c209194d30ae8ce901b08c6472a614c02f00663c62611c70b0fca4ea2610c4452375307e4ec832713d906360d6816702be06343e7818e98372cec5a4832716f52bbe5a48b7b066629ea556c33318611dfe5568aef064e2af2248cae915ca12444e344dfa4c2148420e84de8a4325a4a008996861f14845838595150505bea41877f29060c3c0b744019152100218ec253063a1b7c45a4c15a4d21a4a609d2070c562742607c011252d30363fb87d49813302414682751fb5302687f827b1ff12fbe997919c8bff066c2ff45b383f216ca169c6fd05a511ae277846a91d31bc44744003800a000a446c1a517dd064e0c9888c980b0014632400985ea00223c2c50b0f092ff63109420898f1c142634bfb806e4da22e7c5cf17ef00142af4693839e1a4a52ac3c914a923a617188e897df1224b0d4009892e00223c2c32d0f092c960028b2497db1afc2bc4be3a1860f3c79f4bdf8a3a0f2a578caf10a0a2c125eed35715e22ba25ebcf5d079e44da369c6d322612f2e17b8972978348440ef94cc90c30a341478fee85bb0b748cf83e11f3909662e2813b04b11cb65e088610e592f068cd91a108c2400a5d2cbc11fc2110c8954b0b974a2c2a5e4d19f07c6466a5e0c43f08b23f925b3c12918192d0e5a18b6706620ccc54e4bbd851e09e482642eb977a28945e982eb16992ef65de82e705ca279a5deca0105e22c825d8c2f113f52df66508505190d027e04f8b7c90e721cc0df82c494a70f941ee8f6687970f2c5294875889221d48cc4ba587ba0f8c8994b9d96f22d2417a89e093e70bcc17889f2948b0bcc1788a44813f027c17882f7193d2df65a68b8f05ea279a368c6d120a52da62968b1896cf2f4c19a8ac096872c14650832f18152cbe646833515790dde378837696574a3c2704b29a9ca4bd2177c2ef19152bf617482e714a1282e45e8afd07ca3d5a168cb1305a20b9c5054b0ba29e0f7c8974b0981a6065a249c4931a392bde00292cc95eb2bdc57a4afd917a44ba558cab115fa2f4c1948c3895fb50c41978bc495632b04a188ab095ef5264199832516852bd654394a514e92bc6283850b1a3d2b9e0cf86f7183d2b8e68f8c4f064e321a56fc6f727f21fca545cf9907c2466a39cca8b1781007e00f873895bb4ea42918c1695b70c946234085810a085a343d2a50d0e4afc4004ad9952a2f341998be4959b368c0b34ac7965618622d7c5af0c312a26a47826093cb0f34773418f826e063a0e8c1d11511221e07680ef00411bd6aff86f513c9063e0c6818f026a221a55bcab703ea07bc8174ab79d4207a47584aa7954e2adc83481f51dc12ade0fb81fb1d412a9e891905103f23b224d4c9a920a240bc0f89068935326a40fb81e921790d4e37e835295430f7c1f38f669513493c04c4a79a4b23b2a524d057228e07e47674a3b8ea24832519c1f503d23ad2349c7f10d2528b6a23857926ea0df2508c4d10a2927462bc8638915322a450d82f3147126fe0d880b89353429c0f69122934f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225e11f857918f512a6a49847f095210ea23fc47f112e28ac1928a1888772ad421d45c38b861a3a65bcb5713ba128c5af4ae5892e2b92524d385149132ce15287fe995f2e744f1848913d532a63a491188f931f245314c99993239da650c1e91d6532667b081f91e51323e55f8441215607ac82a4c858af242b25f1cbe31fc2116c89a4c7b9d5631e61ef8a7891a32344ad94c7790be0b2a524c95b06fa511c2c282ca83df56ac0f78a491d6931ae2f88c6296b724cc2098b5a98cb3194780838b1dd531961cc838d233907be0f881ef1e0129260fd81ef21b128ce05889329137292444d81f71465318e055823a98ab23ec4a082f51261314e986855e988f0034aba4be388ae11647f74a39946e164451c4805900a4e5a320c3b1267d18ee0f590a68a9319042a4863a965f2fb4963486990d23d92519c1f51e011b2636495be91a328cc4684af99dae2afeaf3905e955f50ac11448d191a23a923e4c7c920ca0a14845484b90964142531d057223e0a3c8a54a61819e099a478c4150822254a45fcaf50f3a2f8c2c8843a917745ec1f38f6c913b2ba46438325189d20e6ac98359245a35123cdca9109f622ea3bfcbc5064e302a344c3e122c516c62c881d6887716c461e832d194d0f2e2dd923106310dee5318b2f17a10cd662a8c73066a2ae212ccc531975017e9d0805e847309ec87d418d88a2114c12c4073912e16c44e48aaf15f20c9c55f405f80be4ad4180807305320bfc02f806f047a4ba41e5818d04360dec2a9865d115a085c962870529421a0c11c437ba5da18e46b6418d80de23c41bd818c8797017c25e933f05ba01cc18082ff00be23c403783cb06f7026c1bd43cb80e6017c0c6c06f027f09049e7407380be3e3497488f100e600e4024802080e70c04151830105fe017c16782bb05720adc95a806f295a08f4039813f043501ce03780b5016e065c12b94ad1f1a4ba40c683cb01d601cc0a184cf09a6481c44e43cb80de09042d4933f079630dc40591c72032466c8e19085071613aa1e5d33f00de09042d48f8d25d22b346d183cb0a06135c405917e831b01bc25e818d0e0a30dc955418d897211a403780b5016e065c13582410b523e34974818d02ce0f2c26b868908de10ec529838b22bd1a2645f8b5689af29843bf879b19190f2e23084d70795063625c8469097a01bc05a80b7032e09ac12085a90a6e063406184cf09a620e42d4879d081a1a220c6c06f016a02dc0cb82411f1a4ba40a18c47031920e621d83370b9e20e41c5932e907320e42e74689866e2ce4a93868896732d845a2832716713156198832f15a904ee09d838298a750046344c3986662b9a195cc39065632825f2d38d24062f92614c1d5079522fe45f932f29152fa62ea86010c12237a5f1caf50f3a164455a4b099612460a5efd17b0bf245e2584d16b07b63dc22dac5b50ab2190c2eb45b5a4f619141bdc5d30b6901e603c837a95bf18c456f4a8d882a55aa530cc550efd28a64c98909092e266a387c70f08260fec4b3470f8e1e25ba1bdc37b234a0f9c7be4919ab46570a159c3fd056521d6220845b1f6d20e61e483e110de3c6a3edc7d10bad1f0601c815d02b61f6a281c5030f821644530481587ce471203fc07f15d11c461fe8ce48dc71b8c3888489092e287a388ca290916322a371cc951442128c641463d8946278a2f9d07f1f72113c84545e188220ff45f441c18e9a1db40e043d39e2e0f3c7f942778bb617645464259a19e46ac0f6907a849f09dc1e9419997c6178419b418f831e057a078cd1f24a6344a02fc0f1074a017c9b886d5047a019c9d5819906020124002821b04b21ba202fc19901e2017c1d293ab0486086c108820d049e195c0dc424fa7560e941d382ff0602090c11587f700924ab4607856104d60a9c1c385f30532394c31e81d728ba05bc3a6876d0dc60b7c127879d15ea172c2c88ab5194d093e12783eb253d1b8e997824f0f3a2bd42c89290849f43ec127915a8c7b06bc0af923903121c422f9c0050546095c2af837110a50666078805f074a012410c819900ce08f4039937101d615e436b8705016a02dc17f800512324e5400288db102a146a2e7d159079e3d9a0ccc005043203c402f830105fe0e9c1d293ab0092090c0bb92ad0332174c382813d10be14f493d87ce8b632ad4562419986020bfc1c381990b62173c2f585d68b9f4f4410e830104d60bfc0c581910156495c18e93350c720a6419b85cf15ea18f4365932f08ae1164a0c8fd28b9f028c99790eb22c916c60d7815f2472062c36c823a83334f3c8e9416f9852483209ec2572ad903c607883a52756012409e80b5016e019c11e82ff000a086c0cc8b08827b017c9d580f10b620bfc1d28243043608443fb8874827749a416d40f182de019c05b80b5000a017c2d8830105fe0e949d58049027a174c04d885f0fee246461b801b134e16d4078813a8b6b1ab435388788277001415187d50572065c09d83d8827b05bc11e8067016e02d40028219074e017c2d8830105fe0e949d580490e124f4409e86e50b6a24642f983f111b620e440a851b079504f69e88067000a04f44e886e3272a08a209ec2b9019e0aec0cb80210fa204f430c416f80924ab402f8243000a08641d385b106020bfc1d293ab070e05bc2e9885f0fee173c11d88a18be254ea2e7c2430602) (ReplayFast.packedGroup 6 0xc042e9814300be086413b80a310460a8c65b8253299a474cad8857d181909de0a1805f052e362c10c82cf05fe03243ea8eff210a09dc0f581f92386119695790d68193086495b80c883bb13e42838a9c82730c6c18c86270271050e0a18777208a478c0b385d3000a086418082ff096e12f407680ef052e217c1668b25048607740ef80212656587c04588710f55050e3bb85030906086416781430cf609de5a68a8113ce2e3428380df0dfe2964a4281312b62583459041438a06050c27c814309060b3ca008ac08287069c3bb850300be08642e482cf05fe28745608301096e20e4b06878f0f221ed43f6814304d612f425b8483007e118415191d30842095475b858b29c2202412180af06de119413b80df0aa109de58082772b0511962328fbb1f9a2aa47494ac1896e12f41b79474943b0bfc3bb850304321f6c9808a1d060129a62838ac08fb713b42838afa8eef0bfc1a584b70e12197c3ed467b91ca580a14ac2cf13ce2e445c68b4d034a28f43c78777052a283459e867b064e2b7c5c7429581b20b3c1228297164218dc198829494b32cc44f38b8d169a040452b49b394d2351c4d9805714b1222e44582fe9523524c9808a91160b2c142778afa8a0712f425b82ff0a060c04668816701da03bc14b8639164a41142e980050432090c0ee81df26560084b0f808b29da1eaa668c3010a06086417f960d143b12f425b8a1d02870a5c6c580c98c7215a431c810f000a174c42f834b048606cc0ef82312c3e03240cb887102852876002813d06ea587a281c70905fe12dc32f834b0fa212f41c3830104d6120c0028219059e4f3418a850302ce03b482280ef052e18e450685690696090c0ee82332656008430c808b0d1e0eec50e45038a062f748d1932f21193336a5691d309ae5712665cb7511ca200a664d07b1de607ac8674cc59dd6431c0f59072998726cc20a8d46996f0a5c414846098f701c42304bbd977a18aa62ac16725024ffa629d3cd2535063637a818d1d6d123624692c2981b1bd4606933e977b4c0490046c1977a1b02608cc1120c1035606a95e0983f3ab484981f3207d304622e8445210509e675682791d392bb6315944f24010d960ca836495cb2b945764b59a79a2d6428d4bcba46a093a5decbbd211e09d488948eb979609e44754bcba22209d484546e78dbe1b9437385ae973b16e470f4493a3da31aa246c48d09252d6698082669653111c8c8482990524e5a589c0cd049d29165fa8415129923c616d855e890b1074242849d12151d1e4788746943b0acc93041fb9ce607ec7994a1b948a31fc17b8a1c90df07d40fd908c90db2c545388325162d2196acc92bd2026112c80347e990da21bc7bc8f8284e71424540427184e20a2c1398fd684e33ff413891028ed7492c35b46ed90ca3832040c0810fd1178e3768c52838f032c3b541bd8bc6071c2e885d514362d6438380050c021fec3ff8c7b1d36217c16382cb10f2095c0c1868f0a86485426693c109a22bd40de4a5194a2287c17489fc90af215c5898e81071e39ea589c39107363dfa2f1c5e3070e286c0e38b590e0e4824524ca490ff5178e0e38b590e0e18342f188b924122c4c2008a1a9627286c0e38b59076212c41c2800d002a2ca43fd4ad99eca0f8489a4a1b838e32da44bc6f12789071e3039445038e1fec4ad84b90b3e2d643838603112e2a9216acbcb18a90b4658982d114360b5460848659b9e09d46ff45c3928624c4193892e86270c4c2e14863aab2523448e4335866a2b621e3c8651fc2218c7f7408381060f1a5accc1f16b22e7420087fb12b612ec0e3860718c92e765ce8cb7916e32da49ec40f081624f25e4cbc907ba0f7c8e24c1f973a0e1c1d88c1f196f3a6c2fa86d30da2159c65b8617039106f60de83e10b9d32e60c888da837b06f47b58f66996f1d3c3f185990aee42a41f08f3a995f020c0cb4c8b9286104c5c84c7b8ff615343ff4c1f8ff6256c25b4b9d8c0e071c25b895b2439200e5a4940116e919a6401866896b32d6430384830c812d6624181c6837b3d9c7b88f3d037a39e2533d1311d9607e482941c7838e07be11f8578838f071c2fa83b103de0ec411f87fb080201d42438c6483df07bc5338e9b196d123e1248d7c83df07bc8a38ecf229242b489685772b220e4c2cc848f20ad276e0028d9a8c27307c4ed435b96be277424b8b58838f071c967835b0e0e48e40e38d8b23f2061c29e86030dd2184c3a58897912e086a399c7332c39071e2e681c690d73b5c745844f1d990b165b889e1092e2de20e3c23f0af20d6ca228751047e1fec03a870723f2060c16281c701991d465ce9535143e0bdc64541c786b651143ff87fb0e0e47e40c182c504a60b2c2bd9415047e01d4005843704d648e400285f50c8a157c34885ab10d60b7c63d8caf0ed215b43a881c6995f32bc251848b170131ee46883df24b23a3c2218ee890d72e7455b88d125220bcc371411790d6045a5e5cc7b05e22f2a63dc90305e6244a50eca45143921ae1f3886a956b0a849e382a486b70d6c11f85cd156a238c04f840b08012ad693a857900ea1fec63d84a686b70e7c1ad470daa421c3449e4897982e0c1c38593af0e3e1f9224dc7270936128c500435b847e09042bc8897013e1fec03a835b2c020b7250cc75103910d6e468841306b5225e44b847d11c5)) (q (ReplayFast.packedGroup 6 0x1ae2225d1f10599111e24184b706de137a1ecc1950ae2159c8d543cb9306105466e406188123202029cc15248d008e011816700c206bc1e58053052e4f3462a40538046059c03081af02ca478c00281af06020bfc077932b0a861b5c02982cc8797008c942806081e33bec27481f909b1008e030805f000a08640788023255e538418082ff052e095401f8809048606c4415402380460c0214ad5cb18d6090a011c0f10046017c14a832b852e091416782ff199a094c5a48b7b15de29ec5bc8b3b0f060d4a14ac0f100c2086438286b90dc2150c95581850486495411d40f180be001410c829505fe4abca708de501e10a560308219061e0a5401184d70046017cad08a5306550ce6311928e86572624833874922bd09de9b28b948403470419541438a0e1414543402384320ce4011827707962ef40a18200879732dc129922f00e509de13b8bbd18f509de14b8cb704aa095c230846f086d008e011830080e701cc24c88bf0796114422991aa80e7140c45f91c3239e115c8d1402385460ce410c802304ee050c24c813908fe050c17f843b117e128c03983cba39611748ce42778402140c09c847f05fe10ec45f84a3238601ce6f284a10b524abc3fb928e80470ce4011807304ed0cae8ca844723550c3e18d8a3f063109de282850709da2bfa039c2ff04324c0401184830672018402f8005059e0f64674827700e64abca7080f190be0b340c8957901e101ce1958073130a30440fc8505028d01ce21d879d08fe22fc37c89c900e614242948c5a84ef12c431c85a90af208f413b89850a0e0c3c1e5443d95b631ca1e5c5050a0e2b5213bc8bf087a3c3422e8eee80470bfc13b82a3188e09ac19c800504320a9c6298465062a136445f83030796008c2748567241a13543a6876d2a824414225910a89d3423c840907489ab444c2ba91be84ef0bfc10c93010546362c19c806100be0f6477d8465117e135436a84d904ee168a26cd1cf2346112c8de44d584324c0445f843b19d2017c26c8af508fe015c1a582cf266a572c1218ab324be0afc30c86ef087a2724258895f134911965209180887b11fc57a805d00ae156a1ecc2a3279a37ca19cc0610e0a1ae434082950c5658dc2304295852a0c02195cefd1dd2111c779429580c21c1435c86810546362c6144277a4ce4aac121418d97e6140454c4143887a050c22e8b28828710f461091a080c3018418040f18476090a064c33906560cc41918c5e80c303c40a1805f00c2032414b8167031a2f720e0c91b16e9063614b8167031901fe423807e831b174c00282cf05fe095c15b961f04ee1fdc2be933f181a332a064c06101e2050c10c82a301922f7407680ef208a001417f870909aa09da08cca2f16ae015c4bc40c98546070415180f10286362c17f80c904ed0186078814300c20a5c396845d08a256f2030c0f102860864151811908ca03b40778219028603c42329045000a0bfc38484d509f20bfc10c814301e211948f1805f0b920a54030937515ae0632030c5c904320bfc14a87d506961c2406c814301e20b3c15f87d116fa14141ec89b323be018226ac34b240e197c31c805303ca008499584d50115119624c84f91521046615180f108ca046224cc49908a2114c8b24499a2fa11748ae44658546070607680ef01e2050c17f80050ba6217c8f182cd208a08640e082778faa202a0e0c5d310be014c2c480212656587c045887107820dbc99f880a8233362c16782ff2542032427c8a690a0e272c4468af281e30c0408c814300be0864167826b0ae603c40a28167052e28340e0827715c50706078821902ce0a5c506814500be050c08c826b0ae60b3c0e0827788ca1f5424c946b06de16fa0e0c0f10432059c14b8a0d23c6017c0a1811904d6189c2b940f180be050c08c826b0ae6086407881c1034e135a0e0c297059e174c0d3889d038209dc248c2ff240e1f5213bcf99280240640a58abc83830a5c16794cd166a20a48e9857d06ea3adc99f8802834f094c17f40f1834e086416782a30382036426b8277260204e418d83190dbe062424084e9280203c419984908ae745dc76f906722be0e449974277990e346c57495930dfe1e4c2f48745189e4c0495b8d151a3e0ccc51141198232051410c8143040204e4281805f059e19ec13b8bbd0d820ce4232849d13ee281c19389f886731dfc5e942778232059c10c8143040204e4281826b052e09dc19c44659dfe3e64879919b210a500488780770ae60c14048937f142909de167864121e6471ca00910f04ee0c143188c3c867304640b382970cf6050c100850302ce086409c805f0b920a5419c933f0faa0dd42d183b086733bfc842833903d6119233dc3010286080408c81670d22478c10c81390a060b3c13582970c4e09dc320c499093a479c1b785508c4f174c02f800504320bfc42f82cd255e190419cceff21e6421488791c3060a07e459e42779f3243cc84291c72802443c1ae83050ea61e1c19c41198432050c10081390a0609dc08c847f093a2a2a08cc3010ba6050c100850300be08640e08297019a32dca6682b706ea15f4606933f0232223a0e0c2a31b16086417f82a701921f547cc90f3210a471c88781c106b909de10c8143040204e42818277292504e6980862b027108064928201234e10fc8df4503a2ee460422b915e84ef) (ReplayFast.packedGroup 6 0xffc6824799936a0ff44c747638ec610541ff8cf08ec726841fe89868d47110c22d9174887b384c3cc4439953626f44468a9285631d8c21e82b1087219e45738ca312e6102463f443d887a128c68483fd1a9110e66258c6108122582158c4a30c621a8c158881b120628543a284388ec71d8c25188f9138a10244e6476392522c1c2048ae087b300443b1419587b2065483d856320ed228620683f9081e263244fccc30822104c4db48939fe20a4c8b245cf85220a3c78883e11f65137e26f85ce911f11fc39348718caa0404a44485d869209823d9ccbd0b2232fa0afc7b302bd215e38292aa909f18e4516484d8e4e52f41be4295852a2532423c1850a850ace159899907fe339a41ccae5138d20ae244890a904b13d469f404d809a02b2401c0ef23e613623fcd62109651fae5428a7b28da26ea0eec8ef038106360ee818c8fb7224c3934799a3ba1054208897c84032a14047894080a700340294085835e0594940808481e32bd445f820101e1021e29c81cf0fe212c43cc88a1010e0c1629b8c30840b0c1410247b5805600d474247ab986e1ac43734339966a0ce4151477f89b2311a0bfc17f0822569a2adc6a70d5a190c2ad477797862f341928a9480ff211c3ed807e8ecb0c8c539473d90ba1cf233dc67b156112ce0c5818502bd10f65238915081229b21c4c38918c90cb6259843d155a0c0c19684b28e7331bc66e833315a11c5e78681eb21c5189e0fc81ed1d790d96834932f22c1072631381c920d240bc8308ea11afa1c5c1b241c98c2e0f640e440bb83da3a1a00fc7390176238400f473991c21ce405d473d951a262c1fe89ae8e5b1cf43ce43bd814a0ef2365d0b503d63b62360c323155519ee2088bc6839307243a4874d22c242d4a9b8ed883b31b640ec4641819e1692313cf2b0e923d9a011c0230c4e4f3a316c6552725189e01186ad0d4e017c00286232c3e190c18046238b0a0b6c035927c8aeb57ac9f7455b8d26587a281c5b5048513a6373848087130e5c1c483951ddd13660ae815b032d13565f08415129112665de9206891b0a34147900a86fb2f64601888d140d0a5647e8947111a253a07ac00f01e9008e011830084b323ec49d94e3127109260dd830520863afa0ddcec3214207ac82441999d6607b47774091a7de024499a40a383320f841e488ec81231f646c54023849216a401181bb04920964051805f04320a54135837d028a135442b884d21e20f6403b840f01210df628d930109ae54c426a4295849209641218005004606ec35886ab0ba60bfc1be823310f1096612481bb0146008c02f8005059e0a54926848d0d561ac43b28258891b4f4428e89bf2b96547a12cc4e30ba61aac358809b0a9616bc2468c6504b1111e18a83b0849315d40ddc4470b52028c135802300be001410c82cf093213a49e88295048608741a685030a72143c26a884d2b4243c4a34861707b2483426c874d05464aa486a876124aa075460d81bb04920662281c48309c6384c12c44e989d2126622385a90146008c271805f0432172416784990a364c0426b95a1159631a46608c4d1881135665e841512f1111e28193d10b46008c31184d504860e1c051826b00be086422385390a1e0bfc2ad92a923a60754635884f16ee2d8c2048936888f0b3c2718446866f0cdc3a485ce8c47017c00282950046017c00282ff067614749e884b10a72220a19dc34b187d0a560d680b9aaf602e2123c0b11d4507860f58ebe82df3bd40f590d081a31fe475d40a382de16a419d80d10046017c10c82ff06fa091c05193d103c1028e15180a3104652b4315861b267e319437a8b38848f16a428e851b052a4c0412380a308ca22fc615424785fe16a414b8d8b113e189a0f0c2ff0696091c0ae815b03c10df61a580050432174c35586b110be30dc1218c6b00d61fac1be433b804605bc06882ff23a60afc31193cd14120cec58181048c4f121c99a86cb2a7e22fc8ce44d982ba1362311c1cf0fe230dc3e78233048513660ad8529032d09261c5838d1ded03460b7805f01a2188c8eb85a904d60bfc25c82a708de3a4448c8fc910ca35f41ec8249241903460b78023039e1fc417f84bd0972043c32f85390a6e1f4406884d90675188e14b815982b20bfa2dfc6612b99091e14b82468b072bd423286f482df05bc2bac05f0ae748bc1d8448fa3da079443c416f80be008c26a855b0546140c13582ff054e474c12b82550ae62cd474889191f920c541ec816f091e21922b9c05f007e08642588acd048653f4404455b800a08640ae815b01de0bfc1a58529032e043c15e88db096e1f6414a93ee8a5355ecb1082428a071354274c0230d621aac28985d3096e13a417f800510f204f4b0244e9800a174c35886ab052e05740ad80ed01de0bfc1a58879021e18e40cb85831049137e1e483e114aa3e1226ac0230932017c17f84d50546474c12b8255007e001410c84df048649ec40444df800a4b344df851c89ab0bfc0118297188e135412182190a3a12c429c834b27a20e1492b8c6b0d7e0af42dc84d9a84a065a26ac02300be08f428e84b10a72220cabc857926e9126601185d30d561ac424c8243000a0bfc43c885f046649ec12b813d0a4e18b431c8d8b031212dc9f9945728851266002809b10f20bfa23fc489094627fa232c47f094610ea229c0052496))) (q (q (ReplayFast.packedGroup 6 0x2c7c58b94b92ad1126e0d7800289330cc4893426f84de31aa223c4132abd0fa6432891903f23a421dfc7050a1a47fa0ecc6c51ecd058e5ce8caf03a9029e24d87db13f901ce09e80a7077e01cc19b82a1054a06bc00c8005043214a4121834d07d2058c382851303b216921f4c2a501de4f449e68ab526961c74370947b10110efe03980a7066e0a9415080ef035e006400282190a52090c1df80910b72477c2f880fc877f32e4099930900410cfe2aa865929d5029e039833f077e0cdc96780ef000a086499082a10486029c3fd8ab5272e15548f780c127de07542f883e8867f4f341df833700e64b3c07680ef04320cfc121939523c6411400281330042111c9848ab4888f0a8412987fb01810fa62238c62867f08649e683371bc20efc039800502b614549808ab5279a4f449ca833f0d0a197c59543bf854a0cde09e8337077e01cc12184990fb203d41f44499866e1d1a223c01503cd0cde0398337279a0efc13693ff27a2001410c85b726950efe142807304860efc0d780c325520fa60ea86bf12950efe3a38285877e052c142883f1f610a1614282831f810efe425886120be0a447d74337827a01cc942874704860cdc03987ff25e609b49ff8625069a4b3c39e85f10f9e282a19bc073066e144c0b343378e8e1cf41df836f066d0dee36b86e685d70bac209895c866f1f543e4425f8af23a6a11ad2cf01570ec402492ac814f095412b837a810f274c58882f5161901ce04380730e7a090c055825e80e7021c40d8073054a1ffc10c82430e8e1cf44258c6b0cf62fb49808b9d250501ce0388243010e206c1508073259e029c12988430a3a0c5411a8337074a0d965338c9907d223da19bcaf50f2e13fc8904235813e0aac20e82d4814f021c40d92cf0ff6029c28e8a0a814f021c039881b05421fec96782191416032c33e81b3069a4b3c35888bf096e362c2d280a7046a2acc26d8196814f17bc060407380e2021c40d80050542032c19b825700e600f4053824280e7021c19b836510360a84129844700e511fe828932f2231111e421833680e70c5428e807317ba135c89043658486021c40d82a1066e095c065800506ca00f4053d27b014e0dec9e887090bae086428b85ea86cb0d9419b437bac3e49ec0ef821910110d96043881b0542094c135838710860c5428e807317622f7426b906703ee0d9219bc243010e47b410c862284e332a4828425faaca4e543ae41938b6e0c7a0a5c28705020a247fe408783260e1c0a58087073a1ffc038813d0432097c82891191fbe13ac893425f803e0dec09c8424810f064c18a814b096204f49e682a505424b3c623928f2532090c078825f04a609c474d8aa705820b0c04384d684e32bd488c83e11ea9097e1528d8b259e2ad4a2781d504bd03c6155841505a9021e04380f084c7137c19b425f8a360f420a5c47f03260c54223813d0432052c13885d68297064c223847f0486087410c814b0ffe04f400293950bae5594131801f261a06040c5823b04be14fa131d0511fbe43a489387d32235097eab2821906964f349e88517046214ec12f8a60829711fc3ff8193088e04f4131824f0295098e10c93cd04ca098c069930d0bad11fe223813d054909c68fa801f10aa1c9c138936084bf097c5ac4447a5324b3c0c9844688732154393419383261594382843904860d3409e82a1054a032c10c8843259e4a6433e882923da1df43998e9b16f229ec49b808f10d110e60c988430ff5064e09e85650e0a00143ff8243029609b410c85d315da11fc3738439090206240c1819103264a0c544447f80e2212c1368aed14c60d3437185cf065e2c4c3f5836d002200ec4358c8f04661c7c41781df2c3d052e393814b06de2914038847f0932023c54f8409152d052e038814b1489173e371832f1071126641e8c5d11f911fe7b28f1508b63d7221cc4992421052e23f84391eba447c0a58fe68acb15942e78843827a174c002885f04325534b0f824324f6077c43e82ca8b9f01c409e839d0ffe210c2e7884a90871ffc1ce8219027a12c446d40d19d3603422b2c843027a1c1415282a101964b3c6c5867d0d72246c47f84150ac9246e28681d50181173e2e78ad891b701c43938a4511b60a542128139082a2f1a421c39d00e227d409e82190486124c159894b17961092418c7f710862742361c831140a1b0c7dc463d8c7a2e0424589ea8c7b122431e48ef811e2662412c50b104904f640d813d0432008c96781670a26175c18084b3207617ac12148ed8b1a284a470d57312be258c192892a827b04f4426c36700450df6393807106f621341be84390a120ccca19902291b7291439382950872023c78b84150f8904f6180813d073a008a158c3ff16d504f609e881b0432175c46d813d27a2008c2eb9395103608642e482cf00be168c121821d0d7e4b3c81d85eb030a14fc15984e30b060ac47fa916721da45f43e9906491b74c04986851b030214fa09ec81b0e0a086401192cf06da0a8c008813d03b21ae433e91d30486211e423823a827b206c38286ab00464b3c002813c90eb21d484184431f8104ce099808a9037206c12148bfa69653e2413c8271ee920c67fa883120c9206e18082190bda0bfc8e9862398d61cf22f6d2cf004504f602f82ff027a188cb0f43838eba17b41c147638ec6125c3ccc799082a) (ReplayFast.packedGroup 6 0x12cc35e942d0cda4a143ae865b0e7a0cac29a868f80be0a92344c36f0e791a1636b89ac8cf74f6c3e041b98372086a336c66d245d19d635786a90ef919b62e687030baa491433640b3835202ca2adce91123207ac7e4448d891a156a2c0c04103d61602336c21b0e162a9232dc7030c1918f61b393850379188e2b68a188c3f4304817827d213d17be36786670cca424a2f5c0ef007d178e35988de823b178c22c811c8bc741c42218fb28927083424944c5834a125c32982f52725125608184952be905d6329867708464dbc3dd87bd0f961f740ba84c48bc33354a008c6e8b9f4fac03845c98482532a2e1c05f288916d6120855105e251d22d2c0890435161e3c1880e8383292c86d4127824e07022c1c50f26e5160601494128af700b44264575aaee2b4a2b7c4bd1e01136e2bc884e82cb06b40b280ed01de136a218c4310a35156e44990608a6b06b452e4381870212c41c245138b024922281c46f096d13de239871886271c7c189861889bf128432444db95ee13621fdcce707f6346a17ccba505f1132634187050d6d02460488eb686fb1ddc1be832f0d810776aec81dc889307dc0fa8eee887f10947e481e91231107eac395f30f650d162b78344832700140c943ef848216a21f4d12f13563fa2068c0d111ed0f465688411159d0df6aa78ab8825b5764096427984f209d41478ec6847308e4830433983d2432a19bca09047631aca96432b8bc22da2182c5ad09ed0b16568850b19b90a5640095a484e724fc2e5894284c7196c0e34259aab6559a123caa1048d09361ef8e8284933adc43f83ed2a65091e3448f72846b40941f58f2084473f441f58f12825b3bc40968ee683bb279477841d983b23caa0e4c85d105d06ee3e888f0835750dc4e041a1889244aa0c5c63d0589049e0ee82731721047621f8fb681931bc434d40a38de2144a048c55b09bd01ae0d481270165014e5ee935715e100b6016805300d64e845f4406b800a090c18085b505fd014e016813d047e181c02985790ba2001430486010baa017c18082ff07620d2c41892cf112a0ce42af8371012248e4035409186020bfca5682a300be0cac2c195c50c7a01ce8be916f089e3fd2035c7d50dea1c32029c02d000a014c18082ff06962fa42814053873a0014016813d0ba20bfc42f834b00a6181c30085d5047e182402f857900d601cc14b825702ce157c195837506721182039c2ff0342222a035c02d027a08fc02f86070af2001430086090ba20bfc43c885f0696014c2ea82cf04320e1c03584b10a720ce4039829704a6095c347818f09a20cac1f4809080e70d2c002887900d612c419c885f054e09ac1c382a3059a03ec0c4831900e632e407780a301232bd4131407381b2001403584b10a62138c33a85f5090617241c3809109a20fbc1b888cd0c1e01cc43f95c507c233240dd8249049a1dcc3b787a70ea6107c1ae824680e7051c03980c9039218c4413825881931bc430985c31836068c08e86312ac21cd2039c9eb16a225045a081a3064e1322035c4b70a2a0dd43424053860200b6016860700e60c5456b86a70d5a15ec035402d8192014c10c8005005a4b3c1b6829f00221884a1385d50d4e14ec12185b524f608ec134818b25e100b6064802d0c12175430088df069606363fd9616805b03240298219000a4f3c35985d30d5a14ec321802d048649ec423402da79e190c002855f0d5a1a9c0c684b70faa00b416d418d800a157c1bd806b80d6090a068c86f1e0e07dc75340c980a60a949678073047e17ac1d280aa80a7032402980d10c12175430086070c8e22140d581872c2600b42a2960081a303240298bdb276e1ab429e8243069a014c9db86a70d5a1df45ed87ff0192086411a816701a21924310926f0cf643d2068cbdb0ffe029c0c691448193014c14a87ff00a6088c064821917b64edc32486ad0d4e090c1a6877d02ce187c310926f0b9e43d411985f10aea0f441d580d08447014c14a87ff04450a562ea864c8447014c5ed93b704861a9c356834d0efa1924121834d0d5a187c3af82330be215d41e883ab020f3a6c58d40c98ce64b3c03880f5154619348f781d50ffe0f42029c219066e182411f85d50c02181c02980050ffe08d4142872710aa21a4064923923f2007c43181810bc60ffc0478371152d032614287270ffe029c2bc914720ae452c85681ed2972322a029c3370c0e08fc3ff85ef050a1c9c24185d5019212c414a84db00a6255c1be8aa722420eac5294053866e181c10c823f0c0218243ff85ef050a120c06484b10e4e175414a84db044614e4029851b2602007c4d48aa725da161c1d58177060a0302029c5d521aa4aa4a2681d501820eac1b680531d35032619b85d1000a182411f86010ffe17bc1428727090617542e484b70df60dec9c5810706b21e4c3eb80c902ce169429a8b432241032627187230a6a03222f7d2cf280e17ae2bc81bc876f2c545938327162d018e1db85672621001e38d800700c5173e31086ed109116de924871e8b4b01c4142818c8193254c50081a318162f4c5e280c9108105feb07817e8acb00143fc455b8a02209229dc1bf0ab5053e09b814e8a530bd4446451785c619b2289c49726bd0d1e352834689ef09d427b417b800a05ea27fcbc112b513ae167873e89bf4fa43cd8b0488cb119426b44db964e)) (q (ReplayFast.packedGroup 6 0x9041c386d107c20304505802f21ee03742dc869701922b6206ec3a52259032613e85be816b15a40018f3b27560f848544087a756021c0019444810f4eac0018a0b0182585c12085b90d2e4e5411e86ab0d620b6c2db817a80cb000c033836d2889008601094c114e1008606e95008017066ca7740038ad200143ff87fb059e0194033800b004216ec0438003016a0bc417b8c3c816b285c1798a148007021c03382cf0ff61ffc0058065000a00841c6895b04820aac1a180030df2164417b82f311ae007451086790ca602d43a886e30c6249da05ac2f305ee17642ed8a1b13de1afc1dd826e8007021c1c68209047a090415586f3010e1fec3ff8067059e002c0328005004216ec1c6895b016e0cfc0648c951736176c05a843b0006269c94784e30ea2172c208809f0a1e326c211881106be56143e640b584820aac0648b9b0bb6019c03280b7016a147c271850b134e2b1205ac2cf0ff6256c64a85250cf2090415586f30ffe002c0028021016e02d44098781271e193c163824506164b4c91e81ff158a04cc64d40c98cf2090415586f3010e0b3c3fd895b05e227cc1938a5b0bb614940648813103a1e049c787950c9e0d5c163816b25f5032604382f1016e019406484e3134e273c28487508193090415583270a3d021e3fd87ff00ce0b3c0058065000a00842dd838d01922e5c5a0823d16a2090415586f313d6069419383570f161e0433c82cf0ff6256c5c08525016e02d404385db271e193c16382450616161c91e81ff150a2e24099c133134e143c1dd81b5013d032603382cf0ff61ffc0058065000a00841c6895b04820aac05b86f9071e2d2c5a985250ca608f42dd8087166e176c33c938f0fde204c2e583910bfa2bd433189a709c603221c8c6790df24e3c3f788130bfa198c34e438f84820aac37c8067059e1fec3ff800b00ca0014010838d12b60bd44f185250ca627b43ff824105561fec05b823d0b76021c30989d90bb64e3c3c58813041626ec4d384e30a3d0e3600287ff0ff60904155838d0676215c208809e871b086c03382cf0ff61ffc00580650042026c044822904324eac429433f84ae0cfa1c2c5b524fd0dee359939486bf07c40fb9034867b0e6451941c98dae0aec0e441bb847a00b20c3c70723f2061c0c19239000a121c2ea85d109d20dec28d842f099a06ea184c979082632ea0afcc4725d504f61fe89de8027413c09e90a5002644540af8ec7073201047a982f98162049216fc3990082159c9dd857703da4b9c2d085b30e9a1d3c08a87590fc649942cc939b0caa17eca0d415f85be0be48838013222a057c1cc93ab1d8d057e9d5904f015e04f48528013222a56ec763401385f2441c96780131fba057c88482f9220e0d9c1b683a9001e004488884550886444c62c910c82bf17341e491068027004c88483cf1ea5004e09e90a5209e382c19e8ec703d601041af9107073e0dac7a9801301620c2488b856d185a0e5c0af435f827a429482781eb071a093c362433da73a441c17cc3e11ea5057e9d19110827b04f417c9114827b04f4827833d1d8e07e42bc823d0732057c88b802d054209b458c415f867a3b1c2bc822b21ce087482792210e9a1d8409e81f90b5a081c1819103054209b41db815f10d904f6827833d1d8e07e401485790456439c10e823f047a488409e874d222e1d842d68207220617e45a783270c450cf62bc823d05bf0b7c88b832b805a01ba17ccf530afe0f9c56b911685df17248fd42df87ce3d4a164c2c91e1a3bcc1c78f0485930b241c8839323950b268d5839b2341041608e810484bf03d4954415f814e047415690f902be1af208ec11d0ffd0636528818d15fa0bba0c6c72705ea2f4208ec18d01cf039c14f4105855a029ca2240e7831a0a9412f86af0d524a1405380e7020a0ab410d942d21f1041625b87fb26520caa073c25f031a0474152862f014e0ab433695d50a2218ac1359285028a04143fd8751240e0b7c3ea83df055a552490687530f0e14443368691028a46748ae9003232207dc19e80bf06be039c21184c51711041617c82c9267e1f5423e8387020a4cbc46990a885930be47f3911f225a44fcaa48731017e481208ec25f0a2218ac0c6866d014e09ac1569285028a04742b08faf20a6415482d82c9017e1a1c1c3838f097a415a08ec25f0a22063415692850ff64ca43a8862b054a047435786a90ed212dc195c95b0cbe15e4602861885933ebc829844d20a9097e0b3818d814e063435e829b263e478c16482ad0ff62c2a0c6c2ad014e1ba40afd42d0435029e0c6815f0baa0ab401185d3250a4ba403780b5035a053c0ea817f00922fb43ae806d134e0e0c04d80390d2e256c25e89f5050a029c5eb418da50a17540af825f0879057e016815f0a6a06b403380650005057e01681ad0baa0ab401185d3000a0cac01c8065043202d44d3932b26421a5c358815f01360a8419d818d0c81057e0af87ff2c2d0cae016825f847a06b42ea82ad0cda008c942925b04be49fa156d2cf055a0d9c01693ab0a690ab6257832b259e4e9c0b386af04360db4007800509660d9ca16865b055a00442b5803b001a1aa4290866d250a0b6c1c28535090222e4344465b8eba1afca15952f0c424c62195d2cf0d7a086ca1695550cda4a14259832b050a1d7432d873d00be14d2195d5550436) (q (ReplayFast.packedGroup 6 0x15d67888fbf07b63ed2014c0292b3d0ca6436857514ea0ca459b4575865e1d922b0c693248d14ae3108649053204120bac36d0022394a00ec01d02e9149600e938e8a430074389451f8c9a4a1425e43098612102c2078996866b2f9450683348a2b059c2af415b82b6169a288c02d042a086a1e0c71d078113de76a83e71ced01ce1a586a300e5132e1f383cd1f090bce5cc82f309962eb424b894503521bf44f88b0f06b2015c3c7873724822e9c1b783ff17450bce1798b98898b18bc26242f385e62eb2265cb9f092e103c4a242f385e62c3a24bc4cb048208f427b89f105e22eac51e87910fda1e3c40386ff034a14445d48497175a1644ac093630ce22e9c36685fd0a2a2e7c00184bf09621c142bc8baf0d3242e228ac23d048210345d54497847a2eb411e89f104822eac2558497173e2e9c1b783fd17451446120823d08222eaa216ca4d085a2ba227bc23d161d136e5fa940d1a4113661948b66899708f45cc44bf89624dc2259c6fd0cd6067a247c72713aa2c5c2628b1e824b03ec076406791aa019c092445588aa07a40fb90e088ab42440f8903c80030004a51444f800223ca225c0010ce9059600081648877000427b431380020c4a131c00104c5058e0008162886b00043be442b80021dfa20ec0010f550fee00084d887af000444043c1800229821c2c00117d5033e00080ce868700042de42db800216ba12fc00111bd071e00083d6832f000416d4161800205820c8c0010c09063e00087a282cf00043af415b80021d2a0a6c0010e8504ee00086a0821b000430c40ed8002065a056d439068502a61439006810300040408216811706940a6405184820e12027c0010baa090401680050c02182402781670966014444a9629011605fc9c18a1105b5022e0d78585031d0146218823f048200b42bc83670855013e2188609047e08642ea8241005a1744054800106d20014028817f0fb2255c0d792390782056c26c84b90116200c0878301009e06f2028c001000a4e0c2bc81bd06020bfc14b85eb10be28344488639089601441dd813a81530004120802d06d210c43048601047e08642ea85d1000a411427180ed02fe0fec05480a5110e145498081c7097a4cfc05683010ffe447c4759457021a132a076c001030a06443ec8163048200b41b48431047e001405685eb01da0ef420e82ff0c7902b60c2824104be4ecc18080ad17da06f2218c241065510ae18081bc883b0904037863d052e136a1fdc0010c1218042f143f784820f4e016836682ff14ac0bf43c98c86157a1dbc431090106fe0df86210c96157c35386ad0d250e963ce841511c10e5e22b845900ed0d2e0f28ffb07ce3c5a0f2c00106963fe47d883971d1a3c5c00283e507a601047fb85b91f8a47b40f281ef18924e521cbc39127563fc21c8c3e11e2d0d2e78b85cd07c23fc2011c02300590d262f7874120ad0aa62f88242852715e444c427dab5a56d2104c37b235106ae1fb943a81bb15d49b387ad1395001e1498006800300041b380010dd61b741cf83a127aa00041d0924d005901f62458d3880f70824a3881aa800301ec00087f101ba36040208da68003000403e83e11ac901f6000932900be0f846c6407ba77e1fc41a4834b01ba01f46d78d8f00f6362413e93a11b1a0a841548a8f176e2ed4193866d177d080e2e488d507c2080a1c7c24113d10e3623784350036167213bc27716c1067e0cf8e2e80d3000c034437fac4e247a011c241004506d684e839903690c160ff9300856b1d9c3bc82b484f71f7c40f412f856e2ff2084c3e71e660dec1f18fa102123e4c089c36d001e004462c4109a59e3c842b6837b017e04247d3836706da0e1c008803b1d0212bc7cd8443022a0dfc7b085811e8e044c135827b18323d42089ce810066044c2b6920c822702fc3a687550f521cbc07481131ec251447b88f51060a04bc2f38f4c82134b3c790803307c63e842b682930212113c25f8dab0eaa1d4c39787df2416365431f43058ada0c12003c033106a37d4003875486ff0a1c0fa8df482131d6c084437b87ce22ca185c7050615072637281c88097012c2cd411d859e04721afc5c900dd0d3600281cf0fe21c0c56341478316051a1a1c1bf091d0ce6002876a866f10541ff8cb086171a04a8b42f98baa089a163c3fb08221c42137c3df07ba0f248da4209833606740cf8902840b2adcac641f3aa0627520dace9507163a3a0bbca35120a107451b4125867241da03bc1250b9a01dc9d58e9880ef409c1cc90271e4a05dc8148077059e0a1415287270cce407c1ce852c80ef3f047f781b5043248847fe8fd50e9a01dc3b0857924aa0874102801283c300ec036417787ce3c92092d00b07c23c92020c3990ace00a40f98041024a05dca0241b587323f4c02082f91e4905de3a784150855018e2bb806282672824635837f066d032694c8133019201bc0aec02d0435032610c80c9259e01e2099c03900063612064d2cf000a056c0ae80c90cf6000c7c692e90e0201f406ec3e100010326120806f02ee1f041a68349005a041410d8c35042d02d6001802c810f465c8d6844f2011019e46788d480cb027c20882aa805f078484c400380be019c1b680030b921b4c05a8065010e000c1208387005e3d3c7948f57074a00dc7ae80c91eca22f41bd80c0805f02d403280870006) (ReplayFast.packedGroup 6 0x53c09b81ad11ce0904370944b08764f3421784b5179105860d681610f8510ee0d6817f0142000427188e70876202a1e8c309048214c4280840b07a10c2629884f906110d0638185d50d69096e20584130822139c4bd8241199d0966461909280db01b45c9858b00da2e4c2e08b8f082a0ff44a08b6d03620fc2100d0150bf2404a036cb510b822e3c43b82410e0e25040368a85250a2e5c10087c7066204d439392df04b60ffc2078b6d16be179401684290c1908061208941035217045c79285172e1bdc1ab87930f121c1c0d79215260a2de45c484e30cee4b8c1ff840f079a2db45af84c306de108c5c0406d80da2e5c2858241028a08045a883330dee2504adb87930e8a2de409189ea80db2d441a08241128206a42ea8241128217045c7887707fe103c11f8b6d16be2de4588836f2c62096404a8b81031627ac0a681030c9e17642868b89025601b42d645d9874658ca1a3d60d0cba19641a345c18b8209042088b928b83104c4a0458b881a2d7a2b9c9e913d6163c4ee4567abe228e22b1c9e9127e01645ae452180ba24421dac3b529862c620a9c80f06664cc40a94515826a094c40b416ba5c605ac4064503a59e0a7a25fc1872c6512ee25881ba89671d24239c32b08b202b2237c0ad051a44921c8c28705020e42144c28b05123efa234d47f18ae280c1748a6a886b06a40d18a26885705742d342bdaa9a587a11bc2bd046e03b2214c59f0abd10765f1832a8637216c395900908b646b210ac215063500ae3018514804b00ac30b8ea3004a3cb21fac64f1172162c25943f18006496a1f7d27509760caa1dfc10314ad0e6e25e832a86771bdc3d28a0e85b71bc4a4a869e808f011c0344043808601a2003c11508b60e6c003401788de0e8c6ef801727ba10da036c7bd0a4101a6034806c85533a6c2534291956e18ec76441cb805a09042f6417b84ae0a8a0adc0bf000a1ffc19d87fb017d0376120815b000602fc35980dd0ae5056e0ad80bf000a174c25b841d0ffd056e35886ab02b503769678cb2817f1ac435582a9017e03740adc1b1097e000c0cb888281bb1aac35881cb0ba6001415480bf01ba041435984b7083a0b6c03884b7073a0a44a4840dd800a0cac0dd87d5047a524416d40bf855205ec2a5817b06560aa408280bf02b600142e981cb0d66562c93a80dd083a20ec197885519b6104466b4395885617020bdc367055204140ad80050ba6072c35984bd077e06c425c86d30182058c20e841f08e605ea154c02d072a12f4016839506ce030400285d303961ac435586b3077e12e49f782a905b50e56082802d017e056c0e586b304320cac2718367072a0fa656c86610da50e564c08cdb18e22b4c65f86ff011e566c399813918890a4610e8291092d0e2e25e933f06550a46281842483971aac35992a682b7181c0ad417b80e210920adc6b10d5610d205fc6b10d560e1c0ad8387072a174c1c380050d621aac359869106ce22dc0cb81cb1ada50bc0bd846905b6183c1f883f51c7a4a1429c94d3015a10941c59119226244d48958563017e10a43d782910ff90e2e1c586da872b0d9c19588d9072a44c21e9c64d297a01da195cf5d07a63b3c195922307d24ad490d432b87a63b3c195939d22590cae1b088e307a60cac76743d380aa3d741e9921a87d30fa401643d39eba0fbc1e9921e87df3d7490d823d1d9e02bc82b85d907de451ca6f8567142632122ecc39f07d3451c82b80031d9e0e1c0578567142615a485641a187d226ac0d04035806e1ed2013c0350066009a2dfc9f505fa02b2236c0710695101e37e86f71a910ed6983892c855f103c20689b6806300c41578c6707fe2592157c40712ee25ec4c1891f055e0ed419983e7266d101e1ff8ac9195a101c65a4031881e0fe44c78967130e241c4c8846d1241008658d8031004204f22decbf517aa280c2948bfe8b730ff402240cf854a0a8c06782b904d116de4198b910a0a2dd22dac28d051e01da1eac1ad07a90c5649e8b5a83e70d2cae281f2837706ec01642dfa1823b9483682df2309079638286b30a7906ee18a8241000608649b8854b0db20ec49ca85d7259e08a42a981bb23b614d40c9857903ca57142d9c4650de9079657a81e52afa04f406f8b6307fa2dda09ec13d13d10c5618a937100590c563038705062916163b183a994be290c1ff8910873326ec47d89ed0f0a2762108c211048509466758a4709463422056cf15015a3a2c2c28398815b0e641288fe106ce3f7c10c85b304a23f840568feb0c0e01541d4802d23b614d41e78fe3272a152c941841107ca2ac4aae8fe88b6709447f080ad1fd6181c02a82191fbe0f3c7f1939506ce0ab41f2802d1fd2476caae9283178d0e661f38fec815b02b41cc80b1004a3ebc0fc87e71f8615e40f7823d127d02b62fa85f91fda3ebc1e78fe3272a16e41f280411fd23f0c35880ac8b0b02d495a82511fc10cae2e4832a84a30f8478a403184d61934128807100ed00ae018802b006e39ca215c42b0b0a270a2d7c5af06bf0e9c1af45af859e07bc3ff811d0c06182c12f81bd259e0a922d6c1032951168635486af0219167637e84ab023d166e85991548b3307c481f458581be03944fd442b81be038c54a40078ac607e4003404596c62d1c5b689df0a522d92021c043008a10aa2c0c1ef037915de7dc84632115))))) (q (q (q (ReplayFast.packedGroup 6 0x26c0f041cb82522a0c08f809b169e0c9c59f81cb03c3145412141cb82522a0c03694791666047c5a786f7013624fc4f481a316ee18c42518821018610c41058b8d170e158c16981ca8187047c04d893f13d2068c5bb88e905c6208406c80c3171904a64f48b77023e026c5a78129167e054c0958b87289e090a094c11f13d22ddc0948b4e829f12c42b1411f969e27a45bb8b95029e2a0c06f809b127e01b415586fd0946047c294856316fe0dbc15841cb89622dfa0a7d285028f2e3404d8413127d0506180832a81372d3c5bb838f029e2e34036809b250a2e540a381411645051e0a38b33029e2e34036809b250a2e5431881b1071e00140e58b3f29ce04d412986d50dc21a3418c8b8705a62dfcabd83168397053c5c6806d01364a145ca8631071e0aac0d28679064e00241bb4147829e2e34036809b250a2e54318838f09460aac0d2862c81370e3c0a78b8d00da128c37e82ab1506101c06f8705001204c42f48b23167e026c341810d068e2ccc17f81470bfd053e15581cb09f613f4272814e83970bec1c741c9864e0c32094c12902a5053e5ca8a83029e2e1a0e2c1a502fa38ba0bac44b095904fe00f802c820f041c20c841b14c9041e4888417121d03761f38f64814f029c06e81e105c1037600680a701ba0dac8d640dd86c20b82053c2e100064c3a03fc56d1d3d008e00f836680430a54ae5827c803f01fc0108003000a007c9678277043208f48ed95790a6a0db4006800f0022008c06e86ad0d4e174c941856102ea31dc74d84dd0012041c0ea8f6f079e45a2011c13f003f0084001824100fe008c11e827727a20864967836d0a6a0a14152800d23b6491c0c9801f03e501fe13b80030042090401193d10762029c03f84b70ad2256a03fc24100464f4403f82770006029c01091ed1d3649fa053c003097606c4441407f8482008c9e681c504824e5455740238046000c01080dd06de08f413b88570af201fc1ce83cb08623a6cb00407f8042037442b827700062302011c5d300420374001800500460f14007836d141607243fd40238042037400191db257209dc42b80a7048201fc068927e8043072c00180210482559411e857900464e5411485d7073a06ec13b853524fe57148ed92df0e59008600182410046001401082770432029c2e9957923b64a0c1ce85690a960c0417f85270fee2244b0f829704aa0dc41e840218042174c00286a70d5a065c1e4830082eb1acc001817506da0dbc007801123b60f1495c856a8043090401193a5272a0e7430e802104ef090491742698faa0caa12ec241094907ee0fd81f703ea3a02126c0cb265909261268e7a84170b8c43841478c5e049e35b80bf0d7103ce38b8c1e801303cc0049285024e2dd42738b73029e104c49b412781e6002494284e309f213b45c280a7020a490cac48300801303cc00485b7041609242828943024e103c5b04127a89a2e540a3836f024d092610580f30b6e002449b944d1865082e1058b7b09da2e2a105c50509e62dca093c3fd16dd00262db824101e6138c00481270a0a2ddc20f83fd0006050eae58b62824f090413b94490962051a004c06d04820024282849716ee27845a487510bb6172c12e400989c609040798b7b172a27b45a984ed171600245c1840d2c722d82004c00901b2030a079c0f3028629ec2858b7a81e72394093850716ea138c38292ab024e141c0798937081e2d5a079c4f50a0e138c5b989e1000a1a04382963b090612c45b8806d020609245b18cab0a862d241dc81810dfa53440798371163a108459a83c926de4a341a087bf16762ddc3ca820a84930ff417c8b76824f29ec4728a810e0a138c036812714ee14f44dd84b114fa14a453a412791ca2a0453d84ed14fe131c48b841b05f22a0a083c32915ea0a9414f864304d1008600181270376572c10d87150442000c08391db2af20924036812701d6146c9b886d52b9606ec10d871509c21b6436b89bf07620014120818b06ea10bc1db92cd007a19142af8309080a0d2c010826b05462c24122866105bd092674d95c505fe0c0418e8404824f000c08391db0a3a049c23e87d5049257141ba8219032612a2093c1070a3a000cabc91db08621bd41ea831d024e10148bb4249849211f2083c00304820ec48ed95790f8614d40b2803d0c9a1dc4180826d020d10c63fd82ff0655101e120838f169e2a0ca858b94880b16cc57a43d586020f2a1e8c4370faa1bd4022941f00e656c42028eba839315a40e443cb800609042b48e9b079655e416586d726e249fa1e5c0030ad23a6c11e807500060904ae5960100ca0caa0e4d57918ed070e14b80cb0392070a1ddcfc7051a522a19bd35909d60caa184c68b106d0abe24585ac84c7103c19b42158d16085201bc6ff080d00a601b80288387070c131425b8906124200ec4ef0039096622a87f482cb0594a2c41f1855e0f2a0bfc17f02c2118c033417f8b3609640fb859882c302b40b081f703e23eaa0b0cfbd03d23f3a063cbb9016a01bc120805f05de031ca2a8285054a301c3ff86d2818f031c21893ce826f04dc8109007088a404a09bd5a908be249a063c6b30d5a02d4adc806e80030c24120825b0a6205fc1e88137029e10ec11483bb000256bc4658505118900060d681c709c600040b08011018e0f5221dc53109c614cc12d830907a2) (ReplayFast.packedGroup 6 0x17c0bf40eb8d3203aa0bfceeb2bde332200bc1ed03d6073c02f855b002e3bba08fc0a7039e109420e83c702fe07240d6821514f2180c30583d9023d029e0c880a7012207ac02f81e908c60f7c74b41e987be3c3a053c1cf015a05fc0e48463037a181c1ef80a6832306440f4809128b641e20f4c09103d20f7c84a41e98122118c1ef8fbe83234374056411f87ae0644238811e829b05342bb9072839b07a475e41c982fe10fc2d484a103f607240e6821582fe10741d78a78839310fc0fd81cd015a118c0e441fb92b62cd46008436839b0a944fa41c982fe107455f83af1dad06b6056820314f2118c57c41a1840609f20cfc05f2b9506761ca834a817301c405680b90859061e1208c9d0482351417a8a6482fb335424e85e082eb163c2c9806c82e701b42559508808f121c195403b8076011a0b8c03900d1013e02785d515e905b604f84170801059e0b383e707ca453a0b3cf6307c63d7a0a6c3971f66116c83d413b8c0e4e5209cc1fb193104a619580ad0886116c8a141258052483208dd5e5157d03ee290809a81f320ac48940dd9566144a06dc48b0946268a06bd22f01ae2a9412080050c16180c0b38e6b085217142cf842a81af035c015860b0c06059c281864881af39ac11f80050c16180c0b3842901ae4a1c161813b0c89035e735802b04820014305860302ce10a43038649259e509c135815d0a22171440288a31cd600ac002860b0c06059c214813b0d220eb48eb85ab012a181c2fa87fb0ea2197c11080f91d56062a05cd51901be038c54e402b812a024405c80db053248bc735859f000a00ac10a823f04364ea411040b981725144048830105fe190c06b80dd0c72197ca1c812881bb1f54113843281af02e4180864304d60bfc3d8869128a2017c735800501ae024416780950c5e096c9038705031614f48fc81750d520604214814d0a5e16ac15f80dd268a0f9c79e81cd1cf1037606e91d70bea08fc10d8c2301f2229407d83cf1e46110c7ca40fb9df207ac86940f981d615d422184ca81d715b451d40dd8dc64a441fa88388173001405c40db89be151c324933b0aba00aa06bc0050cda02e64568c350056168a04cc1a10159009e0138fb2812b0e8c2d483a30b4e151c2bf80950532056204ac3a30b4e15fc177808d86ce06f2035c2f700ae067434a400b801601ac644400b9912293c0468bf505ce002c075801f012a4a1426d864d060203748ab409581d6002c0d683f1058d023600581ad01d6000c00280b88017046c6448aeb0016343c04680951a362eec1a84095949e152c69080951a450236527800b1a1e2bac0cd80eb003e023469080991a46131c68b80d7064a314426284c881af03ac69086530dfa120c52781030006125c1aa84c12b96339a04cca4f012b05f40b6408d896e002e00580eb06de0b1a005caeb01d612c404a836f0a96138c28d8ce71a460ccc527819b1a4228c43c98745011a1e2c3b3878f0ef6125c2ef803711ba4c5404c81ff039e03e462885e909b2161c005852501b6035a07ccd21149e2224122939b184a23244ad40eb81d6348c64486f7149e069408d8cbd092e026c1ac805d0f1e1e2c39b88070f0212546878d21294e107c07c812103fa19c461280fb02e2073c32788b50c72314412281c88237061c64440eb949e322409c8cbd01d632f41fc854b19ce12bcae5805f018e5112075c40b1a3502ce038887b0159025e17b809a812b12c4075406b8136293c4cc811b00d6346ca35926a80d7046c04b8aeb1332015c17881a9250a348c37b83590f1e1e4c39b878902420ffc2418ce700d605cc04a82f3250a348c0d7861b0a7e1afc68b84e307664b82035c2f11332025c57592851a461bdc02b80b300d5046e4cc81031a1e103c159836f1979025e4cc808f012d02ce4cc88ef07fe339c17881a915d64a1469186f706b21e3c39b81af000a1f6468b80b3064e0cc46288bf521aa04d400c80d901de0ef4092811a816706a41f39350812f0bc404b87250f22067c69040979332025c2078cbc812f266402b80b3012e339c178836f1a1e0714690418781360bc4527413985e2026a031cf9b1e62018c7a14091853e181c0f780910e0e04fc13b8005027217542e8805f0a7a47e491c818703061bd40ec82b115e907667b68edd067a45e209cc04f018e120c09f809104ee0b3c2ea860104320c0413583f702725714ad08933168a277453b8b61011e53d40ec414f827e0d9a09cc707029e4c0412f81390a360c3c14b846111ea2bba158c99d05fd0a7e13b857a812304fc1058277087a181c048827700dd024613b843d0baa013c11f82190af257140a79301012109de00f82411099082e18a8241052907ce34883d28057182c01541e180e220f405641198772146a02cc11900b2017402d890880b324dc02c89e083972d54499840916b9068e25f84a6829f2384207832c8123146404841478af247b450484ff240d04a61a692ae823f13340a640c39046063204dc09b018627a45bb8b2301c6047c31b86910c9a01dca03893f034601b437894cf16fe128c094814722fa053c7724129823e030c5918331169d030e08f89e916ee04a454181cb03c22ccc03686310946195406182e3170e002433b82da83c3072c0f08b3f00120aac08f8b4f013624fc4f481a316ee1fcc3c687e101ee01b20f0c1291506)) (q (ReplayFast.packedGroup 6 0x36e120809b12b60ff4022c0032b96011203ec241001601d41fe8003028501d603a800705d901d60018e9b048216a400f8eab00ea4eb463c407580063a6c12085a9027e3aac2a588d1016e01d403e8699040901f610f8a6f00fa349203ac0031d3609042d4813f1d5602dc102869901b64dc4377854b047a234403a836f0ff6094407b81a501ca0d6461781d1176503de12083fd14d9039612084a3034a002c24b8c2706b20ad43c540db80063a6c12085a9027e3aac2a588d1016e081434c8c8d1456128c65340b79d36035c05b8ed7039a3ab205bd5e70235027651480db013902be78f83e7203902861f38f02813b03e44844097809e4f3a037c00300dd022e0458ed907c239e2045c08b029e3b8a049c091043608ac121408b87ce39e2040cc6d08262592034c2e505d201b2028c0710339000666d8c6f0dfa01445688001001628dc20094a701be14a405981ab015a331c0808c1d29664844621958f27fa0c942f4803d22321174893405199b628dc04b8cdb0016000451b94a700a23374318832b097231bc0d2939300d219541938331183a310ca598be080d3002c3188a3706a606949c9878d0d8e1f84282861480a30474942839a800331bc51b94a719b6014466e8001250a2b440488227199e04ac00584f101be066c3828069059e549471785e903561e4c62181010e8a13243418c1d02a20a741b39487068e0e144334001946e335400582cf000205f2028ca37059e002c0288cd5093a13ec2f0405198de002c2828a3700d20b3c0d286f706b21e3c3c5878d0ece1f8402881af19b6529c294851701ee331c60e8c4304a6043c09a8899141a1c740e781ff046e024c1128ba080d3022c0348ad1146e147c637806915a202045f0408b80d22b445f08a37011631bc040c09d0102337204ec091059e002c94286bd09c605f2040c1a5001618dc198934901023352045ca3718de2f840348ad101160c8c1988c4319ba14ac98c408b834a18bc005806915a202440408cd5093a22ea040c00b0fb24a146678cdd09de0cea034cbe100d20cbc637406980162f84072814508d901460d286f70d221ce41ab87930e8a2b44028800b0a12048a028cad100a2333c09581530015014602881a50dee1a4439c83570f1a1f843c5876715a20f9c162808f271225fc6218003047a572c5d08cb1060a4c52028c6910e7233549a4800a8047008c09f804f04f9008e04880050b1247b415e804f272a2fb2007c00701223a6c09f8219009e026c1218c6b0321001e2b4800f00a2001c001957923b6059412082ff063a01a4011809b00da020420895b08103024400180af034617e42c681751dc641ac50990be80d309042d140078122086c001823d2af2476c0348015000d01a60d8824105fe379418e8080800f090404d819f0122000cabc91db02ca022c9b8854b05fe1b5c38a831d059a01a457a8299052e068c5ef8ee320d6461c003834a8117000c4df809d033e0e02034c241013617e41bd4051801e024410d8003047a55e400285530afa01440d882b101010146120802324fe0dc401040238122000c00ad53307ce21fa007c0150afa003a00ac00f002a086c2b480230006154c002957918ee1fecae587151145008e0018e9b0046090404d84bd02d9008e0018e9b06e2028200ac569003e000c74d8020801f003c001957923b605940028015003e0864b0f85a703260084553832d004601a2010c0030482008200ac00f0006476c002801525be157a00ac003047a086c9d4800f000a2abc00a808b009626fc02888a28143090493f408b8482168c0018e9b12b609042dc809a802b1fec451400f800608f4abc91db02ca09042aa8523001e005419f81e30ff6168c74d806d02ce09040018e9b0136007c045840d2939022e00180af03463b2482890a710b223b200ac00323b6148c2ac8555047a55e400a400f8006476c29185590aaa08f4abc800f002b024410d8217002a491c422400f8ab20904007821b02b6175a007c003047a476c29185592af2059410b800f0036558c31095da80d309041c385a9000622dc12081fa8093102c0c3400383b2000c02f8241042a0124006c40d0135000e0ec800300be00342e4805504821004034809b13ba2d1437f81a506b21e3c39b80a1165a022c1f4806c8143000c02f840103b208f41209445039615e49e8895b03d101a611e85790006017c20081d90405003610a800d018e07642e140498ad2080a006c1d900be003411e80490af2000c12081a08093000c524400d83b2017c05b823d0af2012400680690142511410ac003048210040fdc40d0555028600181d900be1724120939503ca0a5499f9547040501a62bc80a1000608a41c186d900ea47e403441e9800635b2034c0030ff610c410184a68093012403441d980064ad20e5ca0b02b651120e4c5670ae5068e0d19183029e45841f08f70835b0a8421c41a387ce3dc20b6c4a702da0caa075c04f0435010e90b80eb0ea6153c13d40398072010a0a3c04f276d049e3828126809f013c06381ef01220fdc0de404f827e174404881470482181c0378e9b03460cac21881d90ffe15340274177820e05da0c8c1cb0806106c49a402d805a10f203fc57100fd05fe221844100ed047e43a85f2802f005c7e591ed23a60c02053cc2b072e1c8200bc191014e047c0e781eb002e) (q (ReplayFast.packedGroup 6 0xffc5e740ed80b603ea070c2f50389034e0488226817f024405f40cf809e4f42066c2f50b390076378801c818706ec01640c1827e012a058c04f04820864635404b828e012c058804f0182053c048806f116d0306234841b04a102c602781b68097013c16680910c6602c4200804b0932337a058c04f0002029620a81a68097013c048946103e1011e027813f003500c63e2841b04f9006e17d801a804b09440f0401b833e0002008c02d0022013c0dd85a8802300440278240802304fc037813f0036053c0ca80910022013c10c802504da06b43938c07069248343aa879f00620cd42968b19017e0d92018c2c9026648444fa832b22624c8c769401b8c9a07940164011808e04fc01880910036012c018801104ca18942aa8261246a12046da81890456064a025c047006200441328555012204fc03785a7055227d41954047806200441328c3b0c5227d40278091024e4f3200dc9f507dd004601680d3003600c491a804f0022075423c93948023004409f836b00de011c4168388808f024409f803100220dac16880c0806304fc0168031035e011c025821901220d9c5de80a48097188432381bf0aa609ea018d2f700620244037882d009e1ffc1428305180e3b4a018c02d008e0b0402785cf27a24f34018804b078100c6065804f005a173c9e6826727a2011c16091d5248e012c119944f02c64a6c3ae92070061011e048882d12b602c406180cf0dae0b2c08580e125124ad406680468187013c06193cd0122256c416818103060b2c36f80e11f1a099c10c831e81c33a6c3ff832b02e60d6a067d1f90059030e01680910e0a030c2a087ff017d030e04881830596196432e827a816300b431081e50c8d0296903848700e2030c1954047831a011a050c1df0481008e011800e805b013c016409f83660c440764089819e03b2031c07104fa07ca01ec3fd03990016027809f000a58c41b78089013e0014027805f059e58c41b7803d070e0c0413591d7009e17d43ea81ef0dea01b4031803f0162028201fc15103d207141014005814a050404f8373007e58cc0708545030606149c180050aae2112002c119000900fe052830105fe00ac01e803f02f6001201fc5cd009e029401582ff007a017c01f830102820dcc0a488a700f209543ba851c828300ac2cf89da814b17340524089811209a2052c373074e155c0de409f8746013cb1884268113027c20982b4807b00f43838427011200f438187070a3a014c027836f0faa20547cc4089828202949c1808902b9050601e870706e60bac16f837305d600f4383836f084e1f540a0403d807a013c2f2860d06e605c42e68580807b013c2f2860d0b9a00f402785e50c1a167c0e1823f06e6155c06b8851061a0c04027815f27060a5412e8add04350a569c182ff1b16113c14a81b305d20464b19403d809e1794306859f038608fc01e815d061a308c9c1430d809e0a0e1f986e884931ba49de8078836b06d412483e71de1098e45583df079a430a0afd1f700f200e4374823f02be0c0410d82971845057ea2281bd0b5e057a0dac3e1049100d601a81b520b20a0c83341b5851a0a1c8904035a00a3eec1c880ac805302540da4027806a00a4013419f84c60ff40cf405186fa0142184c2751fb103c6207840d02a5000e00180f08127000c049408180060202064c003019100b6001802c82ef000c0bb40fb800603ea026c00300990c1600183b485f7000c45041e180060782083c003020d001600284288063000c01842f980061612179c00307310846001821082bb000c0ae42ef80060ea202cc00300b10bb600183a480f7000c03d42eb800a221a174c00511210b96001837e84e7000c13940ab800602aa171c003088d0b7e00182ea85b7000c3cc42d58006227a169c00507790b3600184d4858f000c3a341f1800607c2162c00309090afe00284e8857b000c951409d8006027215ac00305a90ace001894a8563000c607429f80061c3a14ac005116109f6001883c84f70014b0f4277800a11ea12fc00306c50976002932a84b70014b10425180062572122c003280d090e002924a8483000c12141b3800606ca11ec003121108de00189108453000c4a642258006256210fc003128d085e0018948842b000c4a74205800623f2101c003127107ee001891683d3000c49841e3800624ba0ecc003120107460018906839b000c4b341cb800624520d8c0031361069e00189648343000c482419f800625da0cec0031345066e00189228323000c49b41878006266a0bec003132905b6001896882cf000c4c94165800626820adc00312e1054e001895482a3000c47d4145800626020a1c003121d04f6001890a8257000c48941238006250a08ec0031371046e001891c821f000c47c4105800624a2080c003136903e6001890281ef000c4b540e5800625ba06dc00312e502e600189a480eb000c4ba406580062542024c0031219001e4b680038006001c1804021834e1f9200fd05f03f24552001c02100060e1c206825d00920e6a001c0750006007c10d4003800e1ffc0328075003e00840b388a30e2a147400187c280cb02e4010824100c902e600381050042090405c8411016501f628e80d080eb1004010838a808b286c45740218ad201d403e80db0ff6000cae5806d0482026c01083fd027a011425184b10655) (ReplayFast.packedGroup 6 0x1ba012c727082a009410a8203000a089406085cb005208a4a5e848928c500a600282250b96120c11482050a0a52f4064801d0a6e019490a8062804b105407881f306de085a00dc5950215001600d8705250a0094002963b23f201c40c18029267619cc06e864902d20afc3108221013a010420a82668083550c2df4029800a0104014870523f206140c1801b250a01c4b1d8657004a1a14aaa804f0902011a027c00b0c56044c127875d07fa2f9a023c00b082a0142020c0252aaa0014014870523f2061400d928500e258ec32b80410c56044c3ae824f03e5010600d8005250a01c4020920713ea0bf40944041800a006c9428071023e010444785b500e50106002801b00524a1403880250d8601c4078821f073e02bc13380710082105413e80ae808301c40bf8201082a09f2014d28500360094002802900e201040c683012889010617082dd0636115c22d83e71e310016257800500364a14038804f004a00a4185804705c212c40008119043d00a601281e1005100c620a809a8053009403c4005809e010400d928500e200142578031005201da028c229030e066c0b6823d02aa059a027c00b0906009400d9285044e1054114817d030e066c27a86f9047a04c40b6404780f21ba429c80470492063c2ac8082808f1fa41f083e7010d01069d5806f018e58ec00d928500e2009402f835f03c2013a012c13f0036011c38280910082150c0c18181250a086494180950ba602c40df8873004a014420d80b2812b114c1bc8a09016101063ff80be8037010409f801b017e023420684008037010409f870500360244058853b08a60a9415086b90142032c33e40418082025438286b70cfe5554264821b23d61d7400d8041012a1ba410d84c90e0a1adc33f91eb2aaa1d7419c839d06ea09941104095826e092a020c6430082086c38286a9032e08445fb4041826e1c14b1d86bd0d764c7c04a8243029a031c1b88343073a09bc09682092872517c0208262829b1aec12184b906f2006a09bc7050a1a150c0c081368297002c63a840902d904de34086b90d76190c0cb827681931934a5e91d0814f06dc20a80da809f02d406380c3014e0e840a680c9009e09e47de828b2125032606380a706920322053c0b5026e0e1c06380c3066e0e840a5815f0cca199c053932f2355057e0af866307be46820afc14b014e2fba09bc0b5029603261528726816b057c06480c7018602d4237827302bd02d613d8055016a057c1c3813717f61e843ab80c9015a1cc41b0847f0346035c142427b826e09e62fc800a82bf3ca402a80b5018e030c1e140c980aa057c0644273870e04dc02a932f016903260648387026e015405a80c7018641745fd87a10eae455c892835d1ec5057e1ef80b4826f015405a80c70656057c22b8451026e00e48a8413780aa031c064815e81334a2c09b81f70131031e02f80c70756000ca2241c5838a0ffc0ad40ab86be02aa030c17b00c201d2071c0e305ce122c1df41e181ba1ba20d8c41b082e06c2085c175013502ce0f080b281bb1acc08585a501ba05a42d0410b8c861aa435786b30436065c60b4005800a042a076c00501d903c600280f0814300140504031800a00c2049c005012500060028000800700140014177800a05da06ec00501b9002e002800a81670014059409b800a026a083c005020d072600281c884d3001421a4037800a00da133c00510f5099600282f884c300142de425f800a1c22108c0050421097600282ee84ab0014176401b800a006a128c00504e5090600282e2847f001416d4237800a0b5210fc0050599080e00282c683ff00142a841f1800a07c2006c005001907ce00282b283df001425041e5800a37920f0c00505ad077600292ae83ab001411b41cd800a31820e2c00518f9070e0028a6a82cb00140b2415b800a056a0a9c00502a506f60028ac28377001450141b7800a328a0d6c005193904060028100834f001469a419f800a35120cac005144d064e0028c92831700145834189800a29b20bdc005194905ce0028d48822f001412041158d32068a079c00504bd03ae1c4932e81a7090c2e38bf6811b0014155401384ea004a022c0452a65013e0a582892129011634c8021983e189c0794005800a017c07580450042013c0c58b2f02e5013e08b8707000a0bfc02f823f011a03ac2418045009e0a4c4e88c1303de0a5c0698583043611940ff808b2b8a0d2c08a82f2822f001402f80eb008a11f40f7817281d7008402786e90042013c2578220811b0c040024045811a0e7c022408d86ce01160108aa4800b02340028021009e228c15a83ff00890236010804f011a12bc374408d8042013c3748021011a2fb4037804f06d2045c451408d80de0232010c0eb000a01bc01081ef01190086180804f04360c1c010870a81030204205840f01c905ce027801481d71c54075417184f2022a08bc04f056a045c1ff8a1b13bd058e2d0851c82bf11cc05a414985760c4a0a2c1dd04c607aca2f4141811607e40d140b58266050403780b52a2a44ca0a0d3ab026704cc765814f09ed04ce1f08e7680fb00b403c405380a601f2093c1f92195046620a86350289042e078840d081e18d4080401d8de2194c157801d08d6588c3dc85f70cd1005e167801681f703ec5ea8415043d03ee10f80fb081e2f3207dc21f000a)))) (q (q (ReplayFast.packedGroup 6 0x3282005c00f001500c61408048801f002402a806f0082030c00785cd0076017c014825903ee0422007c00f00de0104055400f801e1a3c01880d7009e017c033404f809e01ba018c00f04d601bc02080c3070e014406b804f265e00c40f6822308b20702028c00f04d601bc0208387002e4cba018d32f046a11640ab400f804a003c01893ab048a1232018c0250562015406b803100764cb402f8029050e0582018c24501ae003c0128055006200a40fb80a88063035c007802505620eec0978031051a08e2018c3090695003e0128055001e0a0402f8028801f0d8403780410186091a004c1170062016c091800f000e01b417a80f3034a026cac9878d0fc20184128800903a6462c0f1805100490186003812303f6542c0c8405b800a03ca007c031001d012e7de8fcf03d63a5201cc03901e600740254039809604fc02b803900b60176049801480b7012c09f8057007201660398e9a80af0e8c025404f822e013609f85dc809712f4026804a808b0114ae2404d807a0a5c048807302b1012e002800d03e239ac01c8483022e001c200813300b2012c19994f50392068a025c00d007a12e4172847704b60fea01fc591057900f601f803d00e2143c2578005018206e201fc03d00e200fc1fd8477096d00fe07a802d095e00fc026822d043500fe0168282807b12bc03e8005018212bc03c4037805a00140a3403389a60c4200dc22b1d35003601e8005070e003401f804f02ea01b4003801b001e0ad409184ab034a55c431880588037003420d803e801b006c036800d070e01bc01e8005022e001c01982f102660bfc01b817503e2022c1998327031614540e64037870e01bc00d806d000e00f401982f102660bfc00681a5000a00dc73581fd039e015c025805a80af0bc40d283590f1e1cdc24a819d0836069a025c0911e1618e414c808b0d323c32019c00f0836070a00dc38700de00f4735801b00663c34001813301223c2c7548117000e0bfc10e8057022a003c002804a80af0a9c37e8133095603340d28dab1c5e1d343c787590eda1cdc403827f024219c476280ff0ca20adc0ed8eb88097106c0c44033800618bc00d800d04d60e1c0378e6b0266024414e82991e163aa474a8ec50ada00cc05e920d0eaa1cbc02b804b1e01015e24f84ab01d1012e241804b081e003a025c01b13ae001a006c38700de00f40028e6b004a0034025801b00ae022c1478ea88097003401e80050096016e0b9841b0239012e1c3806f0116012c0ba840f0201012e1c38005009601bc7358f0b0d32015e3268f0c801b0034027c05b00ba003a01fc0ed013500f60278107070e39ac00d806f007a12ac2b7403d820e0174105401d87460e7400e84b1018e04fc001803d082a026c0eb81b503f2517201ec007001e00fc07085b102c90076063839d000a001c01b84b1090600f400782b5020206740c3810301c600740d5802501b217ac24d8373047d00f6036839d027e031c0da841500ae070a00ec00f020a0194080400b8892299a003c007001609040d6400b8482001c0728c9f01060a7c0058a25133e0dbc648400b8102001e003800b081a0292005c0070002103c0ad4007800a020c030803d06de002c0038075194d001e371841501b6001c00780f702da18c400e400b82b605ec0db8269001618c403d403d807a071200bc0170031018600287d9010e01ac1b78060810b0d7c2e6814480c3020c053808d240e1084042825d05ee0254030814b01be023a04ac11b037a102455d408f8a0a18c416c84670b221edc0ad81bd0e521cec02b808f02f102362188085810a097201ec415007901ae3ec8087000a04fc035407b8106056c046819502f6064c02b80a280d7029c04186e300f6164403a85cb239207bc32291cd0c6205b455e8a1f00d6320a043c0a7010600143ec84b100f6164409f83a3073a075a03dc07b001602340ca81bd02f6225c0c940858946052a03aca2b00ea267c64b4083813610540f4407781221f5431c80738bba045a032c0df29ea295c08180b880c70a841368024809f06c40cf841902010126143834a808f001425e4019850a0a94012400f801e072c0028062801f003c08781d50b96142c007807b01f2054408781d502560ad42c886c91871003e0ea8019000a072c11e81d5081a003c0d0836f04b9003e0ea85cb027a01240ec8679001e0754379812b0c621a7440c8807056a011a024c00f01f20754027944f009213bc0328143253a07fc0bb836f058901963488051004a03042e586370c9a461a027c00f03aa018c2e5850500ca01241fe804f03a2103421181a106de04f2032c13525be143c042930080c7075400cc4110285003e00781ff01f20c9c0ec8331004a045c28a8492801f03e419381d9066200940ea81af001e435400c80ef05a60ff40e8400f835e0c9c0ec81d5026a0cc4012869107fa07440e381af21aa1c7417585bb0222084c463836f2512086c067813b03ce003a028c1af026a4bc428a820d0dc2159438e823b28f6033c10d404f83aa1bcc0b580f8804b009407d40478ca61224a6b4025808e00940dd40478406013c0f98c5700a2001401b872706de011c0d4826106b21e3c40380e117e252f4251866f091d0146101804f03e61c9c1b78005140e300c2948bf8809f00940788000808f00940a94041818e01ba014c133016a) (ReplayFast.packedGroup 5 0x4400480250436165c003801900560a8c00a8e6b022e083c175837310a50056012821b0b2e003400c81ef0056003c30b8345241a1d543cf8015000e0a8c08b82ff041a18e412a8005251e01dc6629089265e0fac1a74015801e022c01890b926460c82009c0090436165c00785cd002900460048007001e004c015801102e207ac039861e8027004c96781170bba0066024800f2a660fac43f4013800e11d4009802b03f23022009c007001e022c14682751d110046003828f0025001e003862100221922003c011000e093400385cd002200942da801900110046007801b052e475c1358299000e1734048807f241a1d4c3ef821b00e6002400c8021002254cc022887f1b0e0fb41ed8eb7003e00140f8801d0dea116c2a480430b22042200fc117045e0834004800f000e0bfc15d801f055a097c0a4810d099a13440b7401f8532003c0048117045a0a5c0d982ff04ae0ae4044809f0066133c0b7401b822e001c00485cd001e3a6c0a785dc802f006c0044007800e045c735804d0012005c0128301001e0a4414780b6802f007c92a826b000e035c00f8297001200dc00b800d265e009c0078091068a04943a987df0e9a1d8408b821d0062332401a881f0a9e184401c939706060834103802e8073003c77481eb2189009e007800701ae007c048826b052e002401b8017004e045c12b8253056e00349978031199200d40218039000a19b4208889c807300c40078cc9006a1a640f28017046e135c2b281af0112477c042401f8012003c01b800704d6007c1c381dd007602dc95988d0806f001c1d1801f9cd6001a00cc00f028100460078036800f001c00482ff001e001c04882b72a660f7c0244007822e00e400c803d0022001c9fe820d0435001e0128007001e01a40998009154e0a3c00f4039801e09ac01c829b0082002400580eb001e226c239845903ee07d474a4041801e010400491ed0189010608b800f001200e4005801b053609ac020804701ce025c10d4047801e045c00d80c5154e003416181df046608c412986210536011c09f801d0366014c0b180fd01a6035404c4047808e0cb2020c00d265d00e61358039001a0104007800908621fec0058133265e115c00f40418072003415282530082045c00780090036002c0628aa7113608c4160845104360344016800507f61192020c26b265e010201cc2a500720024007800b07ba0342024c04903d6049a024c00f033100de02581f9017500d60078ef103d64332018c00f0d9500660078025006204cc056828d2232068c1c98aa7003209c4259844d08be00dc88e8035071a5542020c00b001100ee0078a7924b2)) (q (ReplayFast.packedGroup 2 0x1c08b801702b9002e002945c800f002402f805c800b00440488007000a00540054005802200b4002826b0181002e01280110122053c007802300160f8409c401180260044003801581ae018a009c0090022003c02c4011802600440048073004a001c00a85cd00560a8c02b8078802b12bc00c40138026) (q (ReplayFast.packedGroup 1 0xc003800d115200047358009005200fc00240078006024473580068007000c2e6813f0015000e09f8002800b001482d4003800e003c00180b4801f) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31282 : (runProg 6 (evenMask 217) (s31282,get4 s31282 0) p31282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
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
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h76 h82 h84 h86 h88 h94 h96 h99 h104 h106 h114 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u35 := (R u99 Z1765 99)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31282 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7131,(R u1 Z4 1)⟩,⟨Z1037,(R Z4975 u76 76),Z1037,Z1037⟩,⟨(R u40 Z2035 40),(R Z5575 u124 124),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u88 Z2889 88),Z6410,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4342 u106 106),(R Z7279 u82 82),(R u65 Z232 65)⟩,⟨Z1299,(R Z5069 u84 84),Z1299,Z1299⟩,⟨Z2238,(R Z5731 u96 96),Z2238,Z2238⟩,⟨(R u127 Z3153 127),(R Z6728 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4739 u76 76),(R Z7586 u94 94),(R u15 Z518 15)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),Z5187,(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u38 Z2363 38),(R Z5833 u124 124),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3274 63),Z6875,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4866 u124 124),(R Z7729 u94 94),(R u79 Z742 79)⟩,⟨(R u99 (R Z1814 u97 97) 99),(R (R Z5301 u84 84) u124 124),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R u113 (R u99 Z2632 99) 113),(R (R Z6034 u70 70) u82 82),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3589,(R Z6999 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3881,Z7167,(R (R u65 Z34 65) u97 97)⟩,⟨Z1142,(R (R Z5006 u76 76) u96 96),Z1142,Z1142⟩,⟨Z2083,Z5628,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z6527 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4470 u96 96),Z7322,(R u79 Z335 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5113 u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2257,(R Z5749 u96 96),Z2257,Z2257⟩,⟨Z3201,(R (R Z6753 u82 82) u94 94),Z3201,Z3201⟩⟩,⟨⟨Z590,Z4760,(R Z7639 u94 94),Z590⟩,⟨Z1499,(R Z5231 u84 84),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5850 u106 106) u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3375,(R Z6898 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z762 15),Z4891,Z7762,(R u15 Z762 15)⟩,⟨(R u99 Z1848 99),Z5470,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z2694 u114 114) u124 124),(R Z6084 u70 70),(R (R Z2694 u114 114) u124 124),(R (R Z2694 u114 114) u124 124)⟩,⟨Z3641,(R Z7031 u70 70),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4062 u76 76),(R (R Z7191 u82 82) u94 94),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5032 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2139,(R Z5665 u106 106),Z2139,Z2139⟩,⟨Z2991,Z6611,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4546 u96 96) u124 124),(R Z7352 u94 94),(R u1 Z423 1)⟩,⟨Z1381,(R Z5144 u96 96),Z1381,Z1381⟩,⟨Z2314,(R Z5773 u106 106),Z2314,Z2314⟩,⟨(R u63 Z3232 63),Z6790,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4782 u84 84) u124 124),Z7674,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5256 u84 84) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2503,(R Z5866 u124 124),Z2503,Z2503⟩,⟨Z3454,(R Z6924 u70 70),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4910 u76 76) u96 96),Z7841,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z5521 u96 96),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u113 Z2743 113),Z6150,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3725,(R Z7052 u82 82),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z164,Z4174,(R (R Z7238 u82 82) u94 94),Z164⟩,⟨Z1282,(R Z5048 u76 76),Z1282,Z1282⟩,⟨Z2155,(R Z5705 u124 124),Z2155,Z2155⟩,⟨Z3085,Z6684,Z3085,Z3085⟩⟩,⟨⟨Z474,Z4674,Z7395,Z474⟩,⟨Z1403,(R Z5170 u124 124),Z1403,Z1403⟩,⟨Z2347,(R Z5817 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z6836 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4847 u124 124),(R Z7694 u94 94),(R Z719 u70 70)⟩,⟨Z1712,(R Z5276 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z5943,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R Z6979 u70 70),Z3517,Z3517⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z4930 u76 76) u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5548,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u127 Z2834 127),Z6242,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3774,Z7108,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,Z7135,(R u1 Z12 1)⟩,⟨(R Z1046 u22 22),(R (R Z4980 u76 76) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2040 40),(R Z5582 u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u88 Z2900 88),Z6443,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4362 u124 124),(R Z7285 u82 82),(R u65 Z239 65)⟩,⟨Z1303,Z5088,Z1303,Z1303⟩,⟨Z2245,(R (R Z5735 u96 96) u106 106),Z2245,Z2245⟩,⟨(R u127 Z3164 127),Z6735,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4744 u76 76) u106 106),Z7611,(R u79 Z551 79)⟩,⟨Z1465,Z5191,Z1465,Z1465⟩,⟨Z2367,(R Z5837 u124 124),Z2367,Z2367⟩,⟨(R (R Z3316 u96 96) u124 124),Z6880,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z747 79),Z4878,Z7743,(R u79 Z747 79)⟩,⟨(R u40 Z1829 40),(R (R Z5305 u84 84) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 (R u99 Z2636 99) 113),(R Z6050 u70 70),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3613,(R Z7012 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3982 u84 84),Z7172,(R u1 Z38 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5010 u76 76) u96 96) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2107,Z5644,Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6547,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4490,Z7333,(R u79 Z344 79)⟩,⟨Z1343,(R Z5127 u96 96),Z1343,Z1343⟩,⟨Z2261,(R Z5761 u106 106),Z2261,Z2261⟩,⟨Z3209,(R Z6761 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),(R Z4766 u124 124),Z7644,(R u15 Z621 15)⟩,⟨Z1506,(R Z5235 u84 84),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5854,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3399,(R (R Z6905 u70 70) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z766 15),Z4895,Z7766,(R u15 Z766 15)⟩,⟨Z1858,(R Z5490 u106 106),Z1858,Z1858⟩,⟨(R (R (R Z2699 u84 84) u114 114) u124 124),(R Z6091 u70 70),(R (R (R Z2699 u84 84) u114 114) u124 124),(R (R (R Z2699 u84 84) u114 114) u124 124)⟩,⟨Z3697,(R Z7036 u70 70),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4110 u76 76),(R Z7217 u82 82),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1248,(R (R Z5036 u76 76) u106 106),Z1248,Z1248⟩,⟨Z2143,Z5683,Z2143,Z2143⟩,⟨(R (R (R Z3015 u106 106) u114 114) u124 124),Z6654,(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R (R Z3015 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4574,Z7358,(R u65 Z437 65)⟩,⟨Z1390,Z5149,Z1390,Z1390⟩,⟨Z2321,(R Z5777 u124 124),Z2321,Z2321⟩,⟨(R u63 Z3238 63),(R Z6818 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z685,Z4816,Z7680,Z685⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z5872 u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3463,(R Z6931 u70 70),Z3463,Z3463⟩⟩,⟨⟨(R Z887 u22 22),(R Z4915 u76 76),Z7846,(R Z887 u22 22)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5530 u124 124),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2753,Z6163,Z2753,Z2753⟩,⟨Z3732,Z7062,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4194 u84 84),(R (R Z7245 u82 82) u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1287,(R Z5053 u76 76),Z1287,Z1287⟩,⟨Z2189,(R (R Z5710 u96 96) u106 106),Z2189,Z2189⟩,⟨Z3092,Z6695,Z3092,Z3092⟩⟩,⟨⟨Z483,(R Z4701 u124 124),(R Z7423 u94 94),Z483⟩,⟨Z1407,(R Z5174 u106 106),Z1407,Z1407⟩,⟨Z2351,(R (R Z5821 u106 106) u124 124),Z2351,Z2351⟩,⟨(R u127 Z3260 127),Z6842,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z4852 u96 96) u106 106),(R Z7708 u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R (R Z1761 u97 97) u102 102) u114 114),(R Z5288 u84 84),(R (R (R Z1761 u97 97) u102 102) u114 114),(R (R (R Z1761 u97 97) u102 102) u114 114)⟩,⟨(R u49 Z2546 49),Z5959,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3540,(R (R Z6984 u70 70) u94 94),Z3540,Z3540⟩⟩,⟨⟨Z972,(R (R Z4934 u76 76) u84 84),Z972,Z972⟩,⟨(R u38 Z1942 38),Z5562,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2846 127),Z6254,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3800,Z7114,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,Z7159,(R u65 Z21 65)⟩,⟨(R u86 Z1053 86),(R Z4988 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5598 u96 96),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u49 Z2920 49),Z6455,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4406,(R Z7290 u82 82),(R Z268 u22 22)⟩,⟨Z1307,Z5103,Z1307,Z1307⟩,⟨Z2249,(R Z5739 u96 96),Z2249,Z2249⟩,⟨Z3177,Z6742,Z3177,Z3177⟩⟩,⟨⟨(R Z562 u76 76),(R Z4748 u76 76),Z7626,(R Z562 u76 76)⟩,⟨Z1490,(R (R Z5220 u84 84) u124 124),Z1490,Z1490⟩,⟨Z2384,(R (R Z5841 u106 106) u124 124),Z2384,Z2384⟩,⟨Z3324,(R (R Z6884 u70 70) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),Z4882,Z7754,(R u79 Z751 79)⟩,⟨Z1833,(R Z5309 u84 84),Z1833,Z1833⟩,⟨Z2665,(R Z6062 u70 70),Z2665,Z2665⟩,⟨Z3617,(R Z7022 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4018,(R Z7178 u82 82),(R u1 Z42 1)⟩,⟨(R u88 Z1161 88),(R Z5015 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2122,(R Z5653 u96 96),Z2122,Z2122⟩,⟨Z2977,Z6555,Z2977,Z2977⟩⟩,⟨⟨(R u40 Z366 40),Z4510,Z7341,(R u40 Z366 40)⟩,⟨Z1356,Z5134,Z1356,Z1356⟩,⟨Z2273,Z5765,Z2273,Z2273⟩,⟨Z3217,(R Z6768 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4773 u84 84) u96 96),Z7649,(R u79 Z645 79)⟩,⟨Z1513,(R Z5243 u84 84),Z1513,Z1513⟩,⟨Z2454,(R Z5858 u124 124),Z2454,Z2454⟩,⟨Z3420,(R (R Z6912 u70 70) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z793 79),(R Z4899 u124 124),Z7809,(R u79 Z793 79)⟩,⟨(R Z1870 u104 104),(R Z5501 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2718 49),(R Z6099 u70 70),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3706,(R (R Z7042 u82 82) u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4138,(R (R Z7227 u82 82) u94 94),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1260,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1260,Z1260⟩,⟨Z2147,(R Z5690 u106 106),Z2147,Z2147⟩,⟨(R u63 Z3023 63),Z6667,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4638,Z7371,(R u65 Z447 65)⟩,⟨Z1395,Z5154,Z1395,Z1395⟩,⟨Z2329,(R Z5781 u124 124),Z2329,Z2329⟩,⟨(R u63 Z3244 63),Z6825,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z693,Z4821,Z7684,Z693⟩,⟨(R Z1627 u24 24),(R (R (R Z5266 u84 84) u96 96) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2524 49),Z5895,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R Z6968 u70 70),Z3491,Z3491⟩⟩,⟨⟨Z922,(R Z4920 u76 76),Z7851,Z922⟩,⟨(R u38 Z1929 38),(R (R Z5535 u96 96) u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u86 Z2783 86),(R Z6194 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3741,Z7066,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4234 u84 84),(R Z7251 u82 82),(R (R Z193 u76 76) u84 84)⟩,⟨Z1291,(R Z5059 u84 84),Z1291,Z1291⟩,⟨Z2218,(R (R Z5715 u96 96) u124 124),Z2218,Z2218⟩,⟨Z3096,(R Z6713 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4714 u124 124),Z7450,(R (R Z507 u76 76) u106 106)⟩,⟨Z1411,Z5178,Z1411,Z1411⟩,⟨Z2355,Z5825,Z2355,Z2355⟩,⟨(R u63 Z3265 63),Z6846,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4856 u96 96),(R Z7719 u94 94),(R u15 Z731 15)⟩,⟨(R u99 Z1797 99),(R (R Z5292 u84 84) u106 106),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u49 Z2550 49),Z5991,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3559,(R (R Z6989 u70 70) u94 94),Z3559,Z3559⟩⟩,⟨⟨Z979,(R (R Z4959 u76 76) u106 106),Z979,Z979⟩,⟨(R u99 Z2015 99),(R Z5566 u106 106),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u127 Z2852 127),Z6282,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3829,(R Z7118 u94 94),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,Z7163,(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5001 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z2048 40),(R Z5607 u96 96),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u49 Z2932 49),(R Z6514 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4450,Z7297,(R u15 Z320 15)⟩,⟨Z1318,(R Z5108 u106 106),Z1318,Z1318⟩,⟨Z2253,(R Z5744 u96 96),Z2253,Z2253⟩,⟨Z3195,Z6747,Z3195,Z3195⟩⟩,⟨⟨Z585,Z4754,(R Z7633 u94 94),Z585⟩,⟨(R Z1494 u94 94),(R Z5225 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2398 u102 102),(R (R Z5845 u106 106) u124 124),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3352,(R Z6891 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z758,(R Z4886 u106 106),Z7758,Z758⟩,⟨(R u40 Z1837 40),(R (R Z5457 u96 96) u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2670,(R Z6078 u70 70),Z2670,Z2670⟩,⟨Z3632,(R Z7027 u70 70),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4038,(R Z7184 u82 82),(R u65 Z63 65)⟩,⟨Z1168,(R (R Z5019 u76 76) u124 124),Z1168,Z1168⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z5659 u96 96),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z2987,Z6563,Z2987,Z2987⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4530 u96 96),(R Z7348 u94 94),(R (R Z401 u70 70) u104 104)⟩,⟨Z1370,(R Z5138 u96 96),Z1370,Z1370⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5769 u106 106),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R Z3226 u94 94),Z6776,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4778 u84 84),Z7663,(R u79 Z656 79)⟩,⟨(R Z1522 u22 22),(R Z5248 u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2493,(R Z5862 u124 124),Z2493,Z2493⟩,⟨Z3437,(R Z6919 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4903 u124 124),Z7835,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z5511,Z1911,Z1911⟩,⟨(R u113 Z2732 113),Z6130,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3716,(R Z7048 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z159,Z4158,(R Z7234 u82 82),Z159⟩,⟨Z1267,(R Z5044 u76 76),Z1267,Z1267⟩,⟨Z2151,Z5694,Z2151,Z2151⟩,⟨(R u127 Z3057 127),Z6675,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R Z4654 u106 106),Z7389,Z459⟩,⟨Z1399,Z5166,Z1399,Z1399⟩,⟨Z2342,Z5785,Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R Z6829 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,Z4825,(R Z7689 u94 94),Z697⟩,⟨(R Z1631 u24 24),(R Z5271 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),Z5915,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R Z6974 u70 70),Z3498,Z3498⟩⟩,⟨⟨Z941,(R (R Z4925 u76 76) u84 84),Z941,Z941⟩,⟨(R u38 Z1933 38),(R Z5541 u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2814 63),(R Z6222 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,Z7097,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4250 u84 84),(R Z7255 u82 82),(R u1 Z201 1)⟩,⟨Z1295,(R Z5065 u84 84),Z1295,Z1295⟩,⟨Z2225,(R Z5727 u96 96),Z2225,Z2225⟩,⟨(R u63 Z3128 63),(R (R Z6720 u70 70) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4733 u76 76),Z7577,(R (R Z511 u76 76) u106 106)⟩,⟨Z1416,Z5182,Z1416,Z1416⟩,⟨(R u38 Z2359 38),Z5829,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3269 63),Z6861,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4861 u106 106),(R Z7724 u94 94),(R u15 Z735 15)⟩,⟨(R u99 Z1808 99),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u113 Z2621 113),Z6023,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,(R Z6995 u70 70),Z3572,Z3572⟩⟩,⟨⟨Z986,(R (R Z4968 u76 76) u96 96),Z986,Z986⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5571 u106 106),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u40 Z2871 40),Z6310,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3843,(R Z7125 u94 94),Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,Z7132,(R u1 Z5 1)⟩,⟨Z1038,(R Z4976 u76 76),Z1038,Z1038⟩,⟨(R u40 Z2036 40),Z5576,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u88 Z2892 88),Z6411,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4350,(R Z7282 u82 82),(R u65 Z233 65)⟩,⟨Z1300,(R Z5070 u84 84),Z1300,Z1300⟩,⟨Z2242,(R (R Z5732 u96 96) u106 106),Z2242,Z2242⟩,⟨(R u127 Z3154 127),(R Z6729 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4740 u76 76) u96 96),(R Z7587 u94 94),(R u15 Z519 15)⟩,⟨Z1447,(R Z5188 u124 124),Z1447,Z1447⟩,⟨Z2364,Z5834,Z2364,Z2364⟩,⟨(R u127 Z3292 127),Z6876,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4867,(R Z7730 u94 94),(R u79 Z743 79)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5302 u84 84),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2633 113),(R (R Z6035 u70 70) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,(R Z7000 u70 70),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z7169,Z35⟩,⟨Z1145,(R (R Z5007 u76 76) u96 96),Z1145,Z1145⟩,⟨Z2084,Z5631,Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6538,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4474,Z7324,(R u79 Z340 79)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5114,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2258,(R (R Z5750 u96 96) u124 124),Z2258,Z2258⟩,⟨Z3202,(R Z6754 u82 82),Z3202,Z3202⟩⟩,⟨⟨Z591,(R Z4761 u106 106),(R Z7640 u94 94),Z591⟩,⟨Z1501,(R Z5232 u84 84),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5851 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R Z6899 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z763 15),(R Z4892 u124 124),Z7763,(R u15 Z763 15)⟩,⟨(R u99 Z1852 99),(R Z5481 u106 106),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R (R Z2695 u84 84) u114 114) u124 124),(R Z6086 u70 70),(R (R (R Z2695 u84 84) u114 114) u124 124),(R (R (R Z2695 u84 84) u114 114) u124 124)⟩,⟨Z3661,(R Z7032 u70 70),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4074 u76 76),(R Z7199 u82 82),(R u65 Z115 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5033 u76 76),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2140,Z5669,Z2140,Z2140⟩,⟨Z2998,Z6612,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z424 1),(R Z4550 u96 96),Z7354,(R u1 Z424 1)⟩,⟨Z1382,(R Z5145 u96 96),Z1382,Z1382⟩,⟨Z2316,Z5774,Z2316,Z2316⟩,⟨(R u63 Z3233 63),Z6808,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R Z4783 u84 84),Z7677,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5257 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2504 u104 104),Z5867,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3455,(R Z6927 u70 70),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4911 u76 76),Z7843,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1919 u97 97) u102 102),Z5522,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u113 Z2744 113),Z6151,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3726,Z7056,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z165,Z4178,(R (R Z7240 u82 82) u94 94),Z165⟩,⟨Z1283,(R (R Z5049 u76 76) u124 124),Z1283,Z1283⟩,⟨Z2156,Z5706,Z2156,Z2156⟩,⟨Z3086,Z6686,Z3086,Z3086⟩⟩,⟨⟨Z475,Z4678,Z7396,Z475⟩,⟨Z1404,Z5171,Z1404,Z1404⟩,⟨Z2348,(R Z5818 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3256 127),(R Z6837 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4848,(R Z7695 u94 94),(R Z720 u94 94)⟩,⟨(R u38 Z1723 38),(R (R Z5285 u84 84) u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2543 49),Z5947,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,(R Z6980 u70 70),Z3521,Z3521⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4931 u76 76) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5549 u124 124),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u127 Z2837 127),Z6246,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3794,Z7110,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,Z7136,(R u1 Z18 1)⟩,⟨(R Z1048 u22 22),(R Z4981 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5583,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u88 Z2903 88),Z6446,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z244 u70 70),Z4366,(R Z7286 u82 82),(R Z244 u70 70)⟩,⟨Z1304,Z5090,Z1304,Z1304⟩,⟨Z2246,(R (R (R Z5736 u96 96) u106 106) u124 124),Z2246,Z2246⟩,⟨(R u127 Z3165 127),Z6736,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4745 u76 76),Z7619,(R u79 Z555 79)⟩,⟨Z1469,(R Z5192 u124 124),Z1469,Z1469⟩,⟨(R u38 Z2368 38),(R Z5838 u106 106),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3317,Z6881,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),Z4879,Z7744,(R u79 Z748 79)⟩,⟨(R u40 Z1830 40),(R Z5306 u84 84),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2647,(R Z6051 u70 70),Z2647,Z2647⟩,⟨Z3614,(R Z7013 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R Z7173 u82 82),(R u1 Z39 1)⟩,⟨(R u88 Z1156 88),(R (R Z5011 u76 76) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2108,(R Z5645 u124 124),Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z6550,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4494,Z7337,(R u79 Z346 79)⟩,⟨Z1349,Z5128,Z1349,Z1349⟩,⟨Z2262,Z5762,Z2262,Z2262⟩,⟨Z3211,(R Z6762 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z622 15),Z4767,Z7646,(R u15 Z622 15)⟩,⟨Z1507,(R (R Z5236 u84 84) u96 96),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5855 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3412,(R (R (R Z6906 u70 70) u82 82) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z768 15),(R Z4896 u124 124),Z7767,(R u15 Z768 15)⟩,⟨Z1859,(R Z5491 u106 106),Z1859,Z1859⟩,⟨Z2700,(R Z6094 u70 70),Z2700,Z2700⟩,⟨Z3699,(R Z7037 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4122 u84 84),(R Z7222 u82 82),(R u65 Z126 65)⟩,⟨Z1256,(R (R Z5037 u76 76) u106 106),Z1256,Z1256⟩,⟨Z2144,(R Z5685 u124 124),Z2144,Z2144⟩,⟨(R (R Z3016 u106 106) u114 114),Z6655,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨(R u65 Z440 65),Z4586,Z7359,(R u65 Z440 65)⟩,⟨Z1392,(R Z5150 u106 106),Z1392,Z1392⟩,⟨Z2326,Z5778,Z2326,Z2326⟩,⟨(R u63 Z3239 63),Z6819,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,Z4818,Z7681,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5262 u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z5875,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,(R (R Z6935 u70 70) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z888,(R Z4917 u76 76),Z7847,Z888⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5531,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u38 Z2767 38),Z6167,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3735,Z7063,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4206 u84 84),(R (R Z7246 u82 82) u94 94),(R Z189 u76 76)⟩,⟨Z1288,(R (R Z5054 u76 76) u124 124),Z1288,Z1288⟩,⟨Z2212,(R Z5712 u96 96),Z2212,Z2212⟩,⟨Z3093,Z6699,Z3093,Z3093⟩⟩,⟨⟨Z484,(R Z4703 u124 124),(R Z7434 u94 94),Z484⟩,⟨Z1408,(R Z5175 u106 106),Z1408,Z1408⟩,⟨Z2352,(R Z5822 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3261 127),Z6843,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4853 u96 96),(R Z7709 u94 94),(R u15 Z726 15)⟩,⟨(R (R (R Z1762 u97 97) u106 106) u114 114),(R Z5289 u84 84),(R (R (R Z1762 u97 97) u106 106) u114 114),(R (R (R Z1762 u97 97) u106 106) u114 114)⟩,⟨(R u49 Z2547 49),(R Z5963 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3543,(R (R Z6986 u70 70) u94 94),Z3543,Z3543⟩⟩,⟨⟨Z973,(R (R (R Z4935 u76 76) u84 84) u124 124),Z973,Z973⟩,⟨(R u38 Z1943 38),Z5563,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2847 127),Z6255,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3813,Z7115,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,Z7160,(R u65 Z22 65)⟩,⟨(R u86 Z1057 86),(R (R Z4989 u76 76) u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5603 u96 96),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u49 Z2921 49),Z6482,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,Z4410,(R Z7291 u82 82),Z300⟩,⟨Z1308,(R Z5104 u96 96),Z1308,Z1308⟩,⟨Z2250,(R Z5740 u96 96),Z2250,Z2250⟩,⟨Z3186,Z6744,Z3186,Z3186⟩⟩,⟨⟨Z579,(R (R Z4749 u76 76) u124 124),Z7629,Z579⟩,⟨Z1491,(R Z5222 u84 84),Z1491,Z1491⟩,⟨Z2390,(R Z5842 u106 106),Z2390,Z2390⟩,⟨Z3325,(R Z6885 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z752 79),(R Z4883 u106 106),Z7755,(R u79 Z752 79)⟩,⟨Z1834,(R (R Z5310 u84 84) u124 124),Z1834,Z1834⟩,⟨Z2666,(R Z6063 u70 70),Z2666,Z2666⟩,⟨Z3618,(R Z7024 u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4022 u106 106),(R Z7180 u82 82),(R u1 Z43 1)⟩,⟨(R u88 Z1162 88),(R Z5016 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z5655 u96 96),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z2978,Z6558,Z2978,Z2978⟩⟩,⟨⟨(R Z374 u24 24),(R Z4514 u96 96),Z7342,(R Z374 u24 24)⟩,⟨Z1364,Z5135,Z1364,Z1364⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5766 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3220,Z6769,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z646 79),(R Z4774 u84 84),Z7650,(R u79 Z646 79)⟩,⟨Z1516,(R Z5244 u84 84),Z1516,Z1516⟩,⟨(R u40 Z2465 40),Z5859,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3432,(R (R Z6914 u70 70) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4900,Z7810,(R (R Z810 u76 76) u96 96)⟩,⟨Z1871,(R Z5508 u124 124),Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6103 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3708,(R Z7043 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4142,(R Z7228 u82 82),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1262,(R (R Z5041 u76 76) u106 106),Z1262,Z1262⟩,⟨Z2148,(R (R Z5691 u106 106) u124 124),Z2148,Z2148⟩,⟨(R u63 Z3024 63),Z6670,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4642 u124 124),Z7375,(R u65 Z449 65)⟩,⟨Z1396,(R Z5155 u124 124),Z1396,Z1396⟩,⟨Z2330,Z5782,Z2330,Z2330⟩,⟨(R u63 Z3247 63),Z6826,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,Z4822,Z7685,Z694⟩,⟨(R Z1628 u24 24),(R (R Z5267 u84 84) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2530 113),Z5903,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R Z6970 u70 70),Z3493,Z3493⟩⟩,⟨⟨Z923,(R (R Z4922 u76 76) u84 84),Z7852,Z923⟩,⟨(R u38 Z1930 38),(R Z5538 u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u86 Z2788 86),(R Z6195 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3756,Z7067,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,(R Z4238 u84 84),(R Z7252 u82 82),Z194⟩,⟨Z1292,(R Z5061 u84 84),Z1292,Z1292⟩,⟨Z2219,(R Z5716 u96 96),Z2219,Z2219⟩,⟨Z3097,(R (R Z6714 u70 70) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4718,Z7479,(R (R Z508 u76 76) u106 106)⟩,⟨Z1412,Z5179,Z1412,Z1412⟩,⟨(R u38 Z2356 38),(R Z5826 u124 124),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3266 63),Z6847,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4857 u96 96) u124 124),(R Z7720 u94 94),(R u15 Z732 15)⟩,⟨(R u99 Z1798 99),(R (R Z5293 u84 84) u106 106),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u49 Z2551 49),Z6007,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3560,(R (R Z6990 u70 70) u94 94),Z3560,Z3560⟩⟩,⟨⟨Z980,(R (R Z4964 u76 76) u124 124),Z980,Z980⟩,⟨(R u99 Z2016 99),(R Z5568 u106 106),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2855,Z6286,Z2855,Z2855⟩,⟨Z3830,(R Z7120 u94 94),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,Z7164,(R u65 Z28 65)⟩,⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R Z5002 u76 76) u96 96),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94)⟩,⟨(R u40 Z2049 40),Z5612,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2940 113),(R Z6515 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4454,Z7299,(R u79 Z328 79)⟩,⟨Z1324,Z5109,Z1324,Z1324⟩,⟨Z2254,(R (R Z5745 u96 96) u124 124),Z2254,Z2254⟩,⟨Z3198,(R Z6748 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z586,Z4756,(R Z7635 u94 94),Z586⟩,⟨(R Z1495 u94 94),(R Z5227 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5847 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3357,(R Z6893 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4887 u106 106) u124 124),Z7759,(R u15 Z759 15)⟩,⟨Z1838,(R (R Z5462 u96 96) u124 124),Z1838,Z1838⟩,⟨Z2671,(R Z6079 u70 70),Z2671,Z2671⟩,⟨Z3633,(R Z7028 u70 70),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R Z7185 u82 82),(R u65 Z65 65)⟩,⟨Z1181,(R (R Z5029 u76 76) u106 106),Z1181,Z1181⟩,⟨(R Z2135 u97 97),(R Z5660 u96 96),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2988,Z6566,Z2988,Z2988⟩⟩,⟨⟨Z406,(R Z4534 u96 96),(R Z7349 u94 94),Z406⟩,⟨Z1371,(R Z5140 u96 96),Z1371,Z1371⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5770 u106 106),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3227 u94 94),Z6777,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4779 u84 84),Z7664,(R u79 Z657 79)⟩,⟨(R Z1525 u22 22),(R (R Z5251 u84 84) u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2496,Z5863,Z2496,Z2496⟩,⟨Z3439,(R Z6920 u70 70),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4904 u76 76) u84 84),Z7836,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,Z5518,Z1912,Z1912⟩,⟨(R u113 Z2733 113),Z6131,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3718,(R Z7049 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z160,(R Z4162 u106 106),(R Z7235 u82 82),Z160⟩,⟨Z1268,(R (R Z5045 u76 76) u124 124),Z1268,Z1268⟩,⟨Z2152,Z5697,Z2152,Z2152⟩,⟨(R u127 Z3061 127),Z6679,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z470,(R Z4658 u106 106),Z7390,Z470⟩,⟨Z1400,Z5167,Z1400,Z1400⟩,⟨Z2343,(R Z5786 u124 124),Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R Z6831 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z704,(R Z4827 u96 96),(R Z7691 u94 94),Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5273 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z5931,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,(R Z6976 u70 70),Z3500,Z3500⟩⟩,⟨⟨Z943,(R (R (R Z4926 u76 76) u84 84) u96 96),Z943,Z943⟩,⟨(R u38 Z1934 38),(R Z5544 u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2815 63),(R Z6223 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,Z7104,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4314,(R Z7256 u82 82),(R u1 Z207 1)⟩,⟨Z1296,(R (R Z5066 u84 84) u106 106),Z1296,Z1296⟩,⟨(R u99 Z2229 99),(R Z5728 u96 96),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u63 Z3140 63),(R Z6721 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,(R (R Z4734 u76 76) u84 84),(R Z7578 u94 94),Z512⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5183,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2360,(R Z5830 u124 124),Z2360,Z2360⟩,⟨(R u63 Z3270 63),Z6870,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4863,(R Z7725 u94 94),(R u15 Z737 15)⟩,⟨(R u99 Z1809 99),(R (R Z5297 u84 84) u106 106),(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u113 Z2622 113),Z6027,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,(R Z6996 u70 70),Z3575,Z3575⟩⟩,⟨⟨Z990,(R Z4969 u76 76),Z990,Z990⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5572,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u40 Z2876 40),Z6311,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3847,(R Z7126 u94 94),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,Z7133,(R u1 Z6 1)⟩,⟨(R Z1044 u22 22),(R (R Z4977 u76 76) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 Z2038 40),(R Z5579 u124 124),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2896,Z6430,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z237 65),Z4354,(R Z7283 u82 82),(R u65 Z237 65)⟩,⟨Z1301,(R (R Z5071 u84 84) u124 124),Z1301,Z1301⟩,⟨Z2243,(R (R Z5733 u96 96) u106 106),Z2243,Z2243⟩,⟨(R u127 Z3162 127),(R Z6731 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4741 u76 76),Z7593,(R u15 Z524 15)⟩,⟨Z1452,Z5189,Z1452,Z1452⟩,⟨(R u38 Z2365 38),(R Z5835 u124 124),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3293 127),Z6877,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4876 u106 106),(R Z7731 u94 94),(R u79 Z744 79)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z5303 u84 84),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u113 (R u99 Z2634 99) 113),(R Z6038 u70 70),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3595,(R Z7010 u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,Z7170,(R u1 Z36 1)⟩,⟨(R Z1150 u24 24),(R (R Z5008 u76 76) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2104,(R Z5635 u106 106),Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z6539,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4482,Z7331,(R u79 Z341 79)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5115,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2259,(R Z5751 u96 96),Z2259,Z2259⟩,⟨Z3203,(R Z6759 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z618,Z4762,(R Z7641 u94 94),Z618⟩,⟨Z1503,(R (R Z5233 u84 84) u124 124),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5852 u106 106) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R Z6900 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z764 15),Z4893,Z7764,(R u15 Z764 15)⟩,⟨(R u99 Z1853 99),Z5487,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2696 u84 84) u114 114),(R Z6087 u70 70),(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩,⟨Z3690,(R Z7034 u70 70),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4078 u76 76) u96 96),(R Z7215 u82 82),(R u65 Z116 65)⟩,⟨Z1235,(R (R Z5034 u76 76) u124 124),Z1235,Z1235⟩,⟨Z2141,(R Z5670 u124 124),Z2141,Z2141⟩,⟨(R (R (R Z3012 u106 106) u114 114) u124 124),Z6619,(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z3012 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4562 u106 106),Z7356,(R u1 Z426 1)⟩,⟨Z1388,(R (R Z5146 u96 96) u124 124),Z1388,Z1388⟩,⟨Z2318,Z5775,Z2318,Z2318⟩,⟨(R u63 Z3235 63),Z6815,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,(R Z4806 u106 106),Z7678,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5258 u84 84) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2505 u104 104),(R Z5869 u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3456,(R Z6928 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R Z885 u22 22),(R Z4913 u76 76),Z7844,(R Z885 u22 22)⟩,⟨(R (R Z1920 u97 97) u102 102),Z5528,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u113 Z2745 113),Z6155,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3729,(R Z7057 u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z174,(R Z4182 u124 124),(R (R Z7243 u82 82) u94 94),Z174⟩,⟨Z1285,(R Z5051 u76 76),Z1285,Z1285⟩,⟨Z2158,(R Z5707 u124 124),Z2158,Z2158⟩,⟨Z3087,Z6687,Z3087,Z3087⟩⟩,⟨⟨Z478,Z4694,(R Z7412 u94 94),Z478⟩,⟨Z1405,(R Z5172 u106 106),Z1405,Z1405⟩,⟨Z2349,(R Z5819 u106 106),Z2349,Z2349⟩,⟨(R u127 Z3257 127),(R Z6838 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4849 u96 96),(R Z7696 u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1736,(R Z5286 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2544 49),(R Z5954 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3522,(R Z6981 u70 70),Z3522,Z3522⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4932 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5550,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u127 Z2840 127),(R Z6250 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3797,Z7112,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,Z7150,(R u65 Z19 65)⟩,⟨(R u86 Z1051 86),(R Z4983 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z5584 u124 124),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R Z2906 u104 104),(R Z6450 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u38 Z256 38),Z4374,(R Z7287 u82 82),(R u38 Z256 38)⟩,⟨Z1305,Z5094,Z1305,Z1305⟩,⟨Z2247,(R (R Z5737 u96 96) u106 106),Z2247,Z2247⟩,⟨(R u127 Z3166 127),(R Z6737 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4746 u76 76),Z7622,(R u79 Z556 79)⟩,⟨Z1470,(R (R Z5211 u84 84) u96 96),Z1470,Z1470⟩,⟨Z2377,(R Z5839 u106 106),Z2377,Z2377⟩,⟨Z3320,Z6882,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),Z4880,Z7745,(R u79 Z749 79)⟩,⟨(R u40 Z1831 40),(R Z5307 u84 84),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2658,(R Z6054 u70 70),Z2658,Z2658⟩,⟨Z3615,(R Z7014 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4002,(R Z7176 u82 82),(R u1 Z40 1)⟩,⟨(R u88 Z1158 88),(R Z5013 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2109,(R Z5650 u124 124),Z2109,Z2109⟩,⟨Z2961,Z6551,Z2961,Z2961⟩⟩,⟨⟨Z349,Z4498,Z7338,Z349⟩,⟨Z1350,(R Z5131 u106 106),Z1350,Z1350⟩,⟨Z2263,Z5763,Z2263,Z2263⟩,⟨Z3214,(R Z6763 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z634 15),(R Z4770 u84 84),Z7647,(R u15 Z634 15)⟩,⟨Z1510,(R Z5237 u84 84),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5856,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,(R (R Z6907 u70 70) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z786 79),Z4897,Z7768,(R u79 Z786 79)⟩,⟨Z1860,(R (R Z5492 u106 106) u124 124),Z1860,Z1860⟩,⟨(R u49 Z2707 49),(R Z6095 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3703,(R Z7040 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4130,(R Z7223 u82 82),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1257,(R (R Z5038 u76 76) u106 106),Z1257,Z1257⟩,⟨Z2145,Z5686,Z2145,Z2145⟩,⟨(R (R (R Z3017 u106 106) u114 114) u124 124),Z6659,(R (R (R Z3017 u106 106) u114 114) u124 124),(R (R (R Z3017 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4630,Z7360,(R u65 Z441 65)⟩,⟨Z1393,Z5152,Z1393,Z1393⟩,⟨Z2327,Z5779,Z2327,Z2327⟩,⟨(R u63 Z3241 63),Z6823,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,(R Z4819 u106 106),Z7682,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5264 u84 84) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),(R Z5879 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,(R Z6943 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R Z889 u22 22),(R Z4918 u76 76),Z7848,(R Z889 u22 22)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5532 u96 96),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R Z2775 u22 22),(R Z6170 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3738,Z7064,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4210 u84 84) u96 96),(R (R Z7247 u82 82) u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1289,(R Z5055 u76 76),Z1289,Z1289⟩,⟨(R Z2214 u35 35),(R Z5713 u96 96),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3094,Z6703,Z3094,Z3094⟩⟩,⟨⟨Z491,Z4706,(R Z7439 u94 94),Z491⟩,⟨Z1409,(R (R Z5176 u106 106) u124 124),Z1409,Z1409⟩,⟨(R u38 Z2353 38),Z5823,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3263 127),Z6844,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4854 u96 96),(R Z7710 u94 94),(R u15 Z727 15)⟩,⟨(R (R (R (R Z1763 u97 97) u102 102) u106 106) u114 114),(R (R Z5290 u84 84) u124 124),(R (R (R (R Z1763 u97 97) u102 102) u106 106) u114 114),(R (R (R (R Z1763 u97 97) u102 102) u106 106) u114 114)⟩,⟨(R u49 Z2548 49),Z5966,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,(R (R Z6987 u70 70) u94 94),Z3553,Z3553⟩⟩,⟨⟨Z974,(R (R Z4936 u76 76) u84 84),Z974,Z974⟩,⟨(R u38 Z1944 38),(R Z5564 u124 124),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2849 127),Z6270,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3823,Z7116,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,Z7161,(R u65 Z24 65)⟩,⟨(R u86 Z1058 86),(R (R Z4991 u76 76) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5605 u96 96),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u49 Z2927 49),(R Z6494 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4418,(R Z7292 u82 82),(R u15 Z308 15)⟩,⟨Z1311,Z5105,Z1311,Z1311⟩,⟨Z2251,(R (R Z5741 u96 96) u124 124),Z2251,Z2251⟩,⟨Z3190,Z6745,Z3190,Z3190⟩⟩,⟨⟨Z580,(R Z4750 u76 76),Z7631,Z580⟩,⟨Z1492,(R Z5223 u84 84),Z1492,Z1492⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5843 u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3326,(R Z6889 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z754 79),(R Z4884 u106 106),Z7756,(R u79 Z754 79)⟩,⟨(R u40 Z1835 40),(R Z5311 u84 84),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2667,(R Z6070 u70 70),Z2667,Z2667⟩,⟨Z3619,(R Z7025 u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4030,(R Z7182 u82 82),(R u1 Z44 1)⟩,⟨(R u88 Z1165 88),(R Z5017 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z5656 u96 96) u106 106),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z2981,Z6559,Z2981,Z2981⟩⟩,⟨⟨(R u88 Z385 88),(R Z4522 u96 96),(R Z7343 u94 94),(R u88 Z385 88)⟩,⟨Z1366,(R Z5136 u124 124),Z1366,Z1366⟩,⟨(R (R Z2290 u76 76) u106 106),Z5767,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3224,Z6774,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z647 79),(R Z4776 u84 84),Z7651,(R u79 Z647 79)⟩,⟨Z1519,(R (R Z5245 u84 84) u124 124),Z1519,Z1519⟩,⟨Z2477,(R Z5860 u124 124),Z2477,Z2477⟩,⟨Z3433,(R (R Z6915 u70 70) u82 82),Z3433,Z3433⟩⟩,⟨⟨Z811,(R Z4901 u124 124),Z7813,Z811⟩,⟨(R u38 Z1873 38),Z5509,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2727 113),Z6106,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3710,(R Z7045 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R Z4146 u96 96),(R Z7232 u82 82),Z141⟩,⟨Z1264,(R Z5042 u76 76),Z1264,Z1264⟩,⟨Z2149,(R Z5692 u106 106),Z2149,Z2149⟩,⟨(R u63 Z3025 63),Z6671,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4646,Z7387,(R u65 Z450 65)⟩,⟨Z1397,Z5156,Z1397,Z1397⟩,⟨Z2338,Z5783,Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z6827,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4823,Z7686,Z695⟩,⟨Z1629,(R Z5269 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z5907,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R (R Z6971 u70 70) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z934,(R (R Z4923 u76 76) u84 84),Z934,Z934⟩,⟨(R u38 Z1931 38),(R Z5539 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u86 Z2794 86),(R Z6211 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3760,Z7081,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4242 u84 84),(R Z7253 u82 82),(R u1 Z199 1)⟩,⟨Z1293,(R (R Z5062 u84 84) u96 96),Z1293,Z1293⟩,⟨(R u99 Z2223 99),(R (R Z5725 u96 96) u106 106),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3124,(R Z6715 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4726,(R Z7567 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,Z5180,Z1413,Z1413⟩,⟨(R u38 Z2357 38),Z5827,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3267 63),Z6857,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4858 u96 96),(R Z7722 u94 94),(R u15 Z733 15)⟩,⟨(R u99 Z1799 99),(R (R Z5294 u84 84) u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2594,Z6011,Z2594,Z2594⟩,⟨Z3561,(R (R Z6991 u70 70) u94 94),Z3561,Z3561⟩⟩,⟨⟨Z984,(R Z4966 u76 76),Z984,Z984⟩,⟨(R u99 Z2022 99),(R Z5569 u106 106),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2859,Z6290,Z2859,Z2859⟩,⟨Z3832,(R Z7123 u94 94),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,Z7165,(R u65 Z29 65)⟩,⟨Z1129,(R (R Z5004 u76 76) u96 96),Z1129,Z1129⟩,⟨(R u40 Z2050 40),Z5614,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2943 113),(R Z6519 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4458,Z7304,(R u79 Z331 79)⟩,⟨Z1330,Z5111,Z1330,Z1330⟩,⟨Z2255,(R Z5747 u96 96),Z2255,Z2255⟩,⟨Z3199,(R Z6751 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z588,(R Z4757 u96 96),(R Z7637 u94 94),Z588⟩,⟨(R Z1496 u94 94),(R (R Z5228 u84 84) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z5848 u106 106) u124 124),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3359,(R Z6895 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),Z4889,Z7760,(R u15 Z760 15)⟩,⟨(R u99 Z1846 99),(R Z5463 u96 96),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2673,(R Z6082 u70 70),Z2673,Z2673⟩,⟨Z3637,(R Z7029 u70 70),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4050 u76 76),(R Z7186 u82 82),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5030 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2137,(R (R Z5661 u96 96) u124 124),Z2137,Z2137⟩,⟨Z2989,Z6567,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),(R Z4538 u96 96),(R Z7350 u94 94),(R u1 Z414 1)⟩,⟨Z1375,(R (R Z5141 u96 96) u106 106),Z1375,Z1375⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5771 u106 106),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z3228 u94 94),Z6778,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4780 u84 84),Z7665,(R u79 Z658 79)⟩,⟨(R Z1526 u22 22),(R Z5254 u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2501 u104 104),(R Z5864 u124 124),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3446,(R (R Z6921 u70 70) u94 94),Z3446,Z3446⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4907 u76 76),Z7837,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R Z5519 u124 124),Z1913,Z1913⟩,⟨(R u113 Z2738 113),Z6139,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3719,(R Z7050 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z161,Z4166,(R Z7236 u82 82),Z161⟩,⟨Z1271,(R Z5046 u76 76),Z1271,Z1271⟩,⟨Z2153,(R Z5700 u124 124),Z2153,Z2153⟩,⟨(R u127 Z3062 127),Z6682,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,(R Z4663 u106 106),Z7391,Z471⟩,⟨Z1401,Z5168,Z1401,Z1401⟩,⟨Z2344,Z5787,Z2344,Z2344⟩,⟨(R u127 Z3252 127),(R Z6834 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z710,(R Z4836 u124 124),(R Z7692 u94 94),Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5274 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z5935,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3506,(R Z6977 u70 70),Z3506,Z3506⟩⟩,⟨⟨Z960,(R (R Z4927 u76 76) u84 84),Z960,Z960⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5546,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u63 Z2821 63),(R Z6227 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3765,Z7106,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4322,(R Z7270 u82 82),(R u1 Z211 1)⟩,⟨Z1297,(R Z5067 u84 84),Z1297,Z1297⟩,⟨(R u99 Z2230 99),(R Z5729 u96 96),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u127 Z3151 127),(R Z6723 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4737 u76 76),(R Z7584 u94 94),(R u15 Z513 15)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z5184,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2361,Z5831,Z2361,Z2361⟩,⟨(R u63 Z3271 63),Z6873,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4864,(R Z7726 u94 94),(R u15 Z739 15)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z5299 u84 84),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u113 (R u99 Z2623 99) 113),(R Z6030 u70 70),(R u113 (R u99 Z2623 99) 113),(R u113 (R u99 Z2623 99) 113)⟩,⟨Z3577,(R Z6997 u70 70),Z3577,Z3577⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z4972 u76 76) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5573,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R Z2881 u24 24),Z6330,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3848,(R Z7127 u94 94),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,Z7134,(R u1 Z9 1)⟩,⟨(R Z1045 u22 22),(R Z4978 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 Z2039 40),Z5581,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u88 Z2898 88),Z6431,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4358,(R Z7284 u82 82),(R u65 Z238 65)⟩,⟨Z1302,(R Z5072 u84 84),Z1302,Z1302⟩,⟨Z2244,(R (R Z5734 u96 96) u106 106),Z2244,Z2244⟩,⟨(R u127 Z3163 127),Z6732,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4743 u76 76),Z7596,(R u79 Z550 79)⟩,⟨Z1464,(R Z5190 u124 124),Z1464,Z1464⟩,⟨(R u38 Z2366 38),Z5836,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3298 127),Z6878,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4877,(R Z7732 u94 94),(R u79 Z745 79)⟩,⟨Z1818,(R Z5304 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R Z6042 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3602,(R Z7011 u70 70),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3978,Z7171,(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),(R (R Z5009 u76 76) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2105,(R Z5637 u106 106),Z2105,Z2105⟩,⟨(R u113 Z2955 113),Z6546,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4486 u106 106),(R Z7332 u94 94),(R u79 Z343 79)⟩,⟨Z1341,Z5121,Z1341,Z1341⟩,⟨Z2260,(R (R Z5752 u96 96) u124 124),Z2260,Z2260⟩,⟨Z3208,(R Z6760 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z620 15),Z4763,(R Z7642 u94 94),(R u15 Z620 15)⟩,⟨Z1504,(R Z5234 u84 84),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5853,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,(R (R Z6901 u70 70) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z765 15),Z4894,Z7765,(R u15 Z765 15)⟩,⟨(R u99 Z1854 99),(R Z5488 u106 106),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R (R Z2697 u84 84) u114 114) u124 124),(R Z6090 u70 70),(R (R (R Z2697 u84 84) u114 114) u124 124),(R (R (R Z2697 u84 84) u114 114) u124 124)⟩,⟨Z3694,(R Z7035 u70 70),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4106 u76 76),(R (R Z7216 u82 82) u94 94),(R u65 Z117 65)⟩,⟨Z1236,(R Z5035 u76 76),Z1236,Z1236⟩,⟨Z2142,Z5671,Z2142,Z2142⟩,⟨(R (R Z3013 u114 114) u124 124),Z6627,(R (R Z3013 u114 114) u124 124),(R (R Z3013 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4570,Z7357,(R u65 Z434 65)⟩,⟨Z1389,(R Z5147 u96 96),Z1389,Z1389⟩,⟨Z2319,Z5776,Z2319,Z2319⟩,⟨(R u63 Z3237 63),Z6817,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z683,(R Z4815 u96 96),Z7679,Z683⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5260 u84 84) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),Z5870,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,(R Z6929 u70 70),Z3458,Z3458⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z4914 u76 76) u106 106),Z7845,(R Z886 u22 22)⟩,⟨(R (R Z1922 u97 97) u102 102),Z5529,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2750,Z6159,Z2750,Z2750⟩,⟨Z3730,Z7058,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z180,Z4186,(R (R Z7244 u82 82) u94 94),Z180⟩,⟨Z1286,(R (R Z5052 u76 76) u124 124),Z1286,Z1286⟩,⟨Z2159,(R Z5709 u96 96),Z2159,Z2159⟩,⟨Z3091,Z6691,Z3091,Z3091⟩⟩,⟨⟨Z480,Z4698,Z7422,Z480⟩,⟨Z1406,(R Z5173 u106 106),Z1406,Z1406⟩,⟨(R u38 Z2350 38),(R Z5820 u106 106),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3259 127),Z6840,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4851 u96 96),(R Z7707 u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R (R (R (R Z1759 u97 97) u102 102) u106 106) u114 114),(R Z5287 u84 84),(R (R (R (R Z1759 u97 97) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u97 97) u102 102) u106 106) u114 114)⟩,⟨(R u49 Z2545 49),(R Z5955 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R (R Z6982 u70 70) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4933 u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5559 u106 106),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u127 Z2841 127),(R Z6252 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3799,Z7113,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,Z7158,(R u65 Z20 65)⟩,⟨(R u86 Z1052 86),(R Z4986 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z5586 u124 124),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨Z2912,Z6454,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z262 38),(R Z4378 u96 96),(R Z7289 u82 82),(R u38 Z262 38)⟩,⟨Z1306,Z5102,Z1306,Z1306⟩,⟨Z2248,(R Z5738 u96 96),Z2248,Z2248⟩,⟨Z3175,Z6738,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),(R Z4747 u76 76),Z7623,(R u79 Z557 79)⟩,⟨Z1471,(R (R Z5215 u84 84) u106 106),Z1471,Z1471⟩,⟨Z2378,(R Z5840 u106 106),Z2378,Z2378⟩,⟨Z3323,Z6883,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z750 79),(R Z4881 u124 124),Z7746,(R u79 Z750 79)⟩,⟨Z1832,(R (R Z5308 u84 84) u124 124),Z1832,Z1832⟩,⟨Z2664,(R (R Z6058 u70 70) u94 94),Z2664,Z2664⟩,⟨Z3616,(R Z7015 u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4006 u96 96),(R (R Z7177 u82 82) u94 94),(R u1 Z41 1)⟩,⟨(R u88 Z1159 88),(R (R Z5014 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2121,(R Z5652 u124 124),Z2121,Z2121⟩,⟨Z2965,Z6554,Z2965,Z2965⟩⟩,⟨⟨Z353,Z4502,Z7340,Z353⟩,⟨Z1355,Z5132,Z1355,Z1355⟩,⟨Z2264,Z5764,Z2264,Z2264⟩,⟨Z3215,Z6767,Z3215,Z3215⟩⟩,⟨⟨Z643,(R Z4772 u84 84),Z7648,Z643⟩,⟨Z1512,(R Z5242 u84 84),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5857,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,(R (R Z6909 u70 70) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z788 79),Z4898,Z7808,(R u79 Z788 79)⟩,⟨Z1864,(R Z5493 u106 106),Z1864,Z1864⟩,⟨(R u49 Z2713 49),(R Z6098 u70 70),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3704,(R Z7041 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R Z7226 u82 82),(R u65 Z128 65)⟩,⟨Z1259,(R (R Z5039 u76 76) u106 106),Z1259,Z1259⟩,⟨Z2146,(R Z5689 u106 106),Z2146,Z2146⟩,⟨Z3018,Z6663,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z4634,Z7361,(R u65 Z446 65)⟩,⟨Z1394,Z5153,Z1394,Z1394⟩,⟨Z2328,Z5780,Z2328,Z2328⟩,⟨(R u63 Z3242 63),Z6824,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z691,Z4820,Z7683,Z691⟩,⟨Z1619,(R (R Z5265 u84 84) u96 96),Z1619,Z1619⟩,⟨(R u49 Z2518 49),Z5883,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,(R Z6959 u70 70),Z3489,Z3489⟩⟩,⟨⟨Z917,(R (R Z4919 u76 76) u124 124),Z7850,Z917⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5534 u96 96),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2781,(R Z6186 u82 82),Z2781,Z2781⟩,⟨Z3739,Z7065,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4226 u84 84) u106 106),(R Z7249 u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨Z1290,(R (R Z5056 u76 76) u124 124),Z1290,Z1290⟩,⟨(R u99 Z2217 99),(R Z5714 u96 96),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3095,Z6711,Z3095,Z3095⟩⟩,⟨⟨Z502,Z4710,(R Z7441 u94 94),Z502⟩,⟨Z1410,(R Z5177 u106 106),Z1410,Z1410⟩,⟨Z2354,Z5824,Z2354,Z2354⟩,⟨Z3264,Z6845,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z730 15),(R Z4855 u96 96),(R Z7718 u94 94),(R u15 Z730 15)⟩,⟨(R u99 Z1796 99),(R Z5291 u84 84),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u49 Z2549 49),Z5990,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3557,(R (R Z6988 u70 70) u94 94),Z3557,Z3557⟩⟩,⟨⟨Z978,(R (R Z4955 u76 76) u96 96),Z978,Z978⟩,⟨Z1977,Z5565,Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z6274,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3826,Z7117,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z7162,(R u65 Z25 65)⟩,⟨Z1075,(R (R Z5000 u76 76) u124 124),Z1075,Z1075⟩,⟨(R u40 Z2047 40),(R (R Z5606 u96 96) u124 124),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u49 Z2930 49),(R Z6495 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4426 u96 96),(R Z7296 u94 94),(R u15 Z309 15)⟩,⟨Z1317,Z5107,Z1317,Z1317⟩,⟨Z2252,(R Z5742 u96 96),Z2252,Z2252⟩,⟨Z3192,Z6746,Z3192,Z3192⟩⟩,⟨⟨Z581,(R Z4751 u84 84),Z7632,Z581⟩,⟨Z1493,(R (R Z5224 u84 84) u96 96),Z1493,Z1493⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5844 u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3328,(R (R Z6890 u70 70) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z757 79),(R Z4885 u106 106),Z7757,(R u79 Z757 79)⟩,⟨(R u40 Z1836 40),(R (R Z5312 u84 84) u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2668,(R Z6071 u70 70),Z2668,Z2668⟩,⟨Z3620,(R Z7026 u70 70),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4034,(R Z7183 u82 82),(R u1 Z45 1)⟩,⟨Z1167,(R Z5018 u76 76),Z1167,Z1167⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5657 u96 96),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2984,Z6562,Z2984,Z2984⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4526 u96 96) u106 106),(R Z7345 u94 94),(R u88 Z396 88)⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5768 u106 106),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3225 u94 94),Z6775,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4777 u84 84) u106 106),Z7662,(R u79 Z648 79)⟩,⟨(R Z1521 u22 22),(R (R Z5247 u84 84) u96 96),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2492,Z5861,Z2492,Z2492⟩,⟨Z3434,(R Z6917 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4902,Z7833,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z5510 u96 96),Z1897,Z1897⟩,⟨(R u113 Z2731 113),(R Z6127 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3715,(R Z7047 u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z158,Z4150,(R Z7233 u82 82),Z158⟩,⟨Z1265,(R Z5043 u76 76),Z1265,Z1265⟩,⟨Z2150,Z5693,Z2150,Z2150⟩,⟨(R u127 Z3056 127),Z6674,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4650 u106 106),Z7388,(R u65 Z452 65)⟩,⟨Z1398,(R Z5165 u106 106),Z1398,Z1398⟩,⟨Z2339,(R Z5784 u124 124),Z2339,Z2339⟩,⟨(R u127 Z3249 127),Z6828,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,(R Z4824 u124 124),Z7687,Z696⟩,⟨(R Z1630 u24 24),(R (R Z5270 u84 84) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),(R Z5911 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,(R Z6972 u70 70),Z3496,Z3496⟩⟩,⟨⟨Z935,(R (R Z4924 u76 76) u84 84),Z935,Z935⟩,⟨(R u38 Z1932 38),(R (R Z5540 u96 96) u124 124),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z6214 u82 82),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3762,(R Z7096 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4246 u84 84) u124 124),(R Z7254 u82 82),(R u1 Z200 1)⟩,⟨Z1294,(R Z5063 u84 84),Z1294,Z1294⟩,⟨(R u99 Z2224 99),(R Z5726 u96 96),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u63 Z3127 63),(R Z6719 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4730 u124 124),Z7568,(R Z510 u106 106)⟩,⟨Z1414,(R Z5181 u124 124),Z1414,Z1414⟩,⟨Z2358,Z5828,Z2358,Z2358⟩,⟨(R u63 Z3268 63),Z6860,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4860,(R Z7723 u94 94),(R u15 Z734 15)⟩,⟨(R u99 Z1800 99),(R (R Z5295 u84 84) u106 106),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2598 49),Z6019,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R Z6993 u70 70),Z3566,Z3566⟩⟩,⟨⟨Z985,(R Z4967 u76 76),Z985,Z985⟩,⟨(R Z2027 u104 104),(R (R Z5570 u106 106) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2860,(R Z6307 u94 94),Z2860,Z2860⟩,⟨Z3842,(R Z7124 u94 94),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,Z7166,(R u65 Z31 65)⟩,⟨Z1141,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1141,Z1141⟩,⟨(R u40 Z2055 40),Z5627,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u113 Z2946 113),(R Z6523 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4466,(R Z7321 u94 94),(R u79 Z334 79)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5112,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2256,(R (R Z5748 u96 96) u124 124),Z2256,Z2256⟩,⟨Z3200,(R Z6752 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z589,Z4758,(R Z7638 u94 94),Z589⟩,⟨(R Z1497 u94 94),(R Z5229 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,(R Z5849 u106 106),Z2401,Z2401⟩,⟨Z3372,(R Z6896 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z761 15),Z4890,Z7761,(R u15 Z761 15)⟩,⟨(R u99 Z1847 99),(R Z5466 u106 106),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2679,(R Z6083 u70 70),Z2679,Z2679⟩,⟨Z3639,(R Z7030 u70 70),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4054 u76 76) u84 84),(R Z7187 u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5031 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2138,(R Z5662 u96 96),Z2138,Z2138⟩,⟨Z2990,Z6610,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z415 1),(R Z4542 u96 96),(R Z7351 u94 94),(R u1 Z415 1)⟩,⟨Z1376,(R Z5142 u96 96),Z1376,Z1376⟩,⟨Z2295,(R (R Z5772 u106 106) u124 124),Z2295,Z2295⟩,⟨(R Z3229 u94 94),Z6783,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4781 u84 84),Z7673,(R u79 Z659 79)⟩,⟨Z1553,(R Z5255 u84 84),Z1553,Z1553⟩,⟨(R Z2502 u104 104),Z5865,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3452,(R Z6922 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4909 u76 76),Z7839,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,Z5520,Z1917,Z1917⟩,⟨(R u113 Z2739 113),Z6147,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3724,(R Z7051 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z162,Z4170,(R Z7237 u82 82),Z162⟩,⟨Z1273,(R Z5047 u76 76),Z1273,Z1273⟩,⟨Z2154,Z5704,Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z6683,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,(R (R Z4666 u106 106) u124 124),Z7392,Z472⟩,⟨Z1402,Z5169,Z1402,Z1402⟩,⟨Z2345,(R Z5788 u124 124),Z2345,Z2345⟩,⟨(R u127 Z3253 127),(R Z6835 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4838 u96 96),(R Z7693 u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5275 u84 84) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z5939,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,⟨Z3510,(R Z6978 u70 70),Z3510,Z3510⟩⟩,⟨⟨Z961,(R (R Z4929 u76 76) u84 84),Z961,Z961⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5547,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u63 Z2826 63),Z6234,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3771,(R Z7107 u94 94),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4326 u96 96),(R Z7278 u82 82),(R u1 Z213 1)⟩,⟨Z1298,(R Z5068 u84 84),Z1298,Z1298⟩,⟨(R u99 Z2235 99),(R (R Z5730 u96 96) u124 124),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u127 Z3152 127),(R Z6726 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4738 u76 76),(R Z7585 u94 94),(R u15 Z517 15)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),Z5186,(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u38 Z2362 38),Z5832,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3273 63),Z6874,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4865,(R Z7727 u94 94),(R u15 Z741 15)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z5300 u84 84),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u113 Z2624 113),(R Z6031 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3585,(R Z6998 u70 70),Z3585,Z3585⟩⟩,⟨⟨Z1023,(R Z4973 u76 76),Z1023,Z1023⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5574,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2886,Z6402,Z2886,Z2886⟩,⟨Z3849,Z7129,Z3849,Z3849⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31282 ok31282)
