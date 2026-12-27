import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s27239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (node (lf 3557138473) (lf 113254932742196) (lf 3557138473) (lf 3557138473)) (node (lf 7315529741) (lf 8707754996888236507156) (lf 7315529741) (lf 7315529741)) (node (lf 7584211051) (lf 129757136912476) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033271307) (lf 1008885487811067920) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964941) (lf 8322416712) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929188018558074372242) (lf 120958225186866) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9150697582724241866934)) (node (node (lf 114909770817677) (lf 774704901304713244) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802102669479) (lf 97865662087176) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 7231970451485188653106) (lf 6241869853) (lf 6241869853)) (lf 3219847)) (node (node (lf 14698127515) (lf 954855487496159272) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 7453331359479384997900) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 120958896275516) (lf 15906676933) (lf 15906676933)) (lf 3490121))) (node (node (node (lf 1409359877) (lf 11544059948) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 12214403126) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967695) (lf 134150351650836) (lf 131405666967695) (lf 131405666967695)) (lf 13577312605488510992464)) (node (node (lf 1140957195) (lf 954842293356625936) (lf 1140957195) (lf 1140957195)) (node (lf 25841409253391) (lf 5460866824533992112136) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 111063291478076) (lf 121510330785941) (lf 121510330785941)) (lf 1121531563521933496)) (node (node (lf 14161191059) (lf 10469900316) (lf 14161191059) (lf 14161191059)) (node (lf 31339638497305) (lf 107761266884616) (lf 31339638497305) (lf 31339638497305)) (node (lf 123160135155924) (lf 9003056040948131495986) (lf 123160135155924) (lf 123160135155924)) (lf 3277077)) (node (node (lf 85837127663780156267462668) (lf 963864884029063212) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834058006599) (lf 8707800028486463782924) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 8707773037675025088580) (lf 15503777959) (lf 15503777959)) (lf 3473755))) (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 14630469704) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434513) (lf 129753513033766) (lf 62127843434513) (lf 62127843434513)) (lf 16846315699)) (node (node (lf 774698310208405636) (lf 11543085080) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619585683) (lf 8117233999950018412552) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 114362497499206) (lf 135804116164807) (lf 135804116164807)) (lf 68727329366077)) (node (node (lf 85771907383428) (lf 774711498374479912) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393267) (lf 9002947931467330224136) (lf 138001394393267) (lf 138001394393267)) (node (lf 140752589652128) (lf 114361557975096) (lf 140752589652128) (lf 140752589652128)) (lf 3195173)) (node (node (lf 121508719730829) (lf 927836086473392172) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259986953) (lf 114359142055956) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425576) (lf 9003074065242245660740) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342697))) (node (node (node (lf 22541666230281) (lf 1008919577168183374) (lf 22541666230281) (lf 22541666230281)) (node (lf 102815948431499) (lf 15033303136) (lf 102815948431499) (lf 102815948431499)) (node (lf 15034097808) (lf 114360618450986) (lf 15034097808) (lf 15034097808)) (lf 136355885383892)) (node (node (lf 13892706443) (lf 589848) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 8560054936911655288840) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139083) (lf 127557442535506) (lf 138003542139083) (lf 138003542139083)) (lf 2105591)) (node (node (lf 963870385950048390) (lf 116559507521576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860085) (lf 103363488743436) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 8560172059089269456956) (lf 1990851) (lf 1990851)) (lf 3359031)) (node (node (lf 1269911) (lf 116559910174766) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 101165002326036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 129755928952906) (lf 15772246187) (lf 15772246187)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 10939924496) (lf 1106053) (lf 1106053)) (node (lf 1315106070263562244) (lf 123151745351732) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 7315628045) (lf 8707773011286746021908) (lf 7315628045) (lf 7315628045)) (node (lf 7449927727) (lf 134156257230956) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033517067) (lf 123154966773776) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723149) (lf 8265123242996786741326) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995625029) (lf 103366441533496) (lf 51132995625029) (lf 51132995625029)) (lf 13872528070710259515448)) (node (node (lf 936828446616682632) (lf 85766739230748) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 828762948696850582) (lf 8560117987306438590472) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555767837) (lf 8117414167024857743410) (lf 53332555767837) (lf 53332555767837)) (lf 3350935)) (node (node (lf 14698111115) (lf 1008898683024703528) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 7453367388276404027404) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 8560280145480326545468) (lf 7047274567) (lf 7047274567)) (lf 3408207))) (node (node (node (lf 106501) (lf 1008900885470511148) (lf 106501) (lf 106501)) (node (lf 8486285992611741450374) (lf 136351656640566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071971074416656526) (lf 9003074038853966594068) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1990771)) (node (node (lf 1946296333) (lf 1008885488885170192) (lf 1946296333) (lf 1946296333)) (node (lf 131403384971431) (lf 7453115184498247565320) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 127555966140476) (lf 134705007206597) (lf 134705007206597)) (lf 8389615707)) (node (node (lf 14161240211) (lf 981870486714122268) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297257) (lf 7453376393276635529224) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510666338460) (lf 9002857885863061717048) (lf 121510666338460) (lf 121510666338460)) (lf 3424537)) (node (node (lf 121506572230805) (lf 94566321913900) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 134149814779916) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227529) (lf 8707800059272789360708) (lf 62129454227529) (lf 62129454227529)) (lf 3408225))) (node (node (node (lf 79187223900077411688054791) (lf 13826023502) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 127555698237606) (lf 1015880) (lf 127555698237606) (lf 127555698237606)) (node (lf 7584096337) (lf 8560136018197622521894) (lf 7584096337) (lf 7584096337)) (lf 68727597867093)) (node (node (lf 1171471) (lf 94565516541976) (lf 1171471) (lf 1171471)) (node (lf 837769598262853778) (lf 6272640657369000624136) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135254360342726) (lf 129755660517446) (lf 135254360342726) (lf 135254360342726)) (lf 114852675792889672658419772)) (node (node (lf 116558702747780) (lf 774711503206318120) (lf 116558702747780) (lf 116558702747780)) (node (lf 102816351084699) (lf 129751499767816) (lf 102816351084699) (lf 102816351084699)) (node (lf 13060808272824844976194) (lf 120958627840056) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3326245)) (node (node (lf 8117414157133615939724) (lf 94565516771372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729796874249) (lf 129752305074196) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 8707800060372300988486) (lf 7449976939) (lf 7449976939)) (lf 3408241))) (node (node (node (lf 79790579942186610048679940) (lf 85771570872336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167022219) (lf 1015920) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020455122562727954) (lf 127554758180906) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8121147447)) (node (node (lf 7600842263877932630150) (lf 16643981336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852204085) (lf 101164197019656) (lf 7852204085) (lf 7852204085)) (node (lf 138003407855771) (lf 1900648) (lf 138003407855771) (lf 138003407855771)) (lf 2023663)) (node (node (lf 10330320810210796666888) (lf 11275206696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538661785629) (lf 1146892) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 108864268189756) (lf 7315726437) (lf 7315726437)) (lf 3440955)) (node (node (lf 2214830105) (lf 12214255668) (lf 2214830105) (lf 2214830105)) (node (lf 5436432397) (lf 8117414150532183326740) (lf 5436432397) (lf 5436432397)) (node (lf 68726792478765) (lf 120960238452816) (lf 68726792478765) (lf 68726792478765)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 89619862257680) (lf 1138823) (lf 1138823)) (node (lf 56627600613383) (lf 113257214492724) (lf 56627600613383) (lf 56627600613383)) (node (lf 44535523139655) (lf 8707800032884510294036) (lf 44535523139655) (lf 44535523139655)) (lf 16040943791)) (node (node (lf 13624254603) (lf 79172353982480) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 8265123246295321624660) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 114361557975096) (lf 46734814781461) (lf 46734814781461)) (lf 136905775456441)) (node (node (lf 1204243) (lf 1008892084880834588) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 7674692286165279014920) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369941) (lf 108863597101106) (lf 8389369941) (lf 8389369941)) (lf 3244301)) (node (node (lf 15944730714125) (lf 783720896652492844) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 8707745985290935238668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 9003074060844199149628) (lf 16040927463) (lf 16040927463)) (lf 3162451))) (node (node (node (lf 9463472261) (lf 11678277678) (lf 9463472261) (lf 9463472261)) (node (lf 3825541159) (lf 116560715481146) (lf 3825541159) (lf 3825541159)) (node (lf 5436465225) (lf 103365233573926) (lf 5436465225) (lf 5436465225)) (lf 7718199347)) (node (node (lf 86321394720907) (lf 85765396856856) (lf 86321394720907) (lf 86321394720907)) (node (lf 130853629149326) (lf 6272559592575707807752) (lf 130853629149326) (lf 130853629149326)) (node (lf 1098999269653364932) (lf 111063828348996) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16846315707)) (node (node (lf 29139004497941) (lf 8265096193911231774748) (lf 29139004497941) (lf 29139004497941)) (node (lf 136351858475176) (lf 8707754990291166740488) (lf 136351858475176) (lf 136351858475176)) (node (lf 1585320401323032608) (lf 8117450199120411656248) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3391773)) (node (node (lf 88521223348365) (lf 113261241024556) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177349128326) (lf 93468420816916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500509225) (lf 120959433146436) (lf 66527500509225) (lf 66527500509225)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 14631329882) (lf 13355786375) (lf 13355786375)) (node (lf 127555698237576) (lf 119860995244116) (lf 127555698237576) (lf 127555698237576)) (node (lf 53331750363153) (lf 8707773021182350671910) (lf 53331750363153) (lf 53331750363153)) (lf 112434528969722038816768052)) (node (node (lf 3154239495) (lf 426008) (lf 3154239495) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 9002758780282980319240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108003719927611542) (lf 120959835799626) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852675792886373586534460)) (node (node (lf 5838675991) (lf 819747494782468136) (lf 5838675991) (lf 5838675991)) (node (lf 846779546229620890) (lf 8707908112678497615880) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876163) (lf 8707854095871248138296) (lf 1876163) (lf 1876163)) (lf 3244331)) (node (node (lf 270359) (lf 927836088755142700) (lf 270359) (lf 270359)) (node (lf 6107521035) (lf 7231925398996240449556) (lf 6107521035) (lf 6107521035)) (node (lf 16040960235) (lf 134153707094086) (lf 16040960235) (lf 16040960235)) (lf 3506545))) (node (node (node (lf 92918464454789) (lf 756683910557270032) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 1008922871206674504) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 118211795902611) (lf 114360618450986) (lf 118211795902611) (lf 118211795902611)) (lf 16712130791)) (node (node (lf 10035389081661512728588) (lf 116555749425176) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 114358336749576) (lf 64325524299797) (lf 64325524299797)) (node (lf 1126020317460381850) (lf 129757136912476) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 8658067553)) (node (node (lf 10330428900450345582600) (lf 954855485617012776) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399599773) (lf 6936777489418304241676) (lf 103916399599773) (lf 103916399599773)) (node (lf 893029) (lf 9002902924058358759484) (lf 893029) (lf 893029)) (lf 3547567)) (node (node (lf 6509830169) (lf 13825065012) (lf 6509830169) (lf 6509830169)) (node (lf 7315628107) (lf 7748515297854340235284) (lf 7315628107) (lf 7315628107)) (node (lf 8389500973) (lf 8707854109065387671632) (lf 8389500973) (lf 8389500973)) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 119855089664052) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967755) (lf 9002956945263654748180) (lf 131405666967755) (lf 131405666967755)) (lf 1076488969238724782)) (node (node (lf 13624369291) (lf 8265069165716397735952) (lf 13624369291) (lf 13624369291)) (node (lf 129753983303820) (lf 1008926170815397978) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327672045589) (lf 129754720993336) (lf 64327672045589) (lf 64327672045589)) (lf 141303956185273)) (node (node (lf 5570453523) (lf 102265050841116) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136309) (lf 8707709954294892953608) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890978005) (lf 127555295051826) (lf 123709890978005) (lf 123709890978005)) (lf 3457297)) (node (node (lf 51131384569877) (lf 11543150636) (lf 51131384569877) (lf 51131384569877)) (node (lf 125357547602052) (lf 8117477196528920117260) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 8707755023276515573828) (lf 16040911047) (lf 16040911047)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 1597492) (lf 13221601413) (lf 13221601413)) (node (lf 3825541129) (lf 12483264570) (lf 3825541129) (lf 3825541129)) (node (lf 62127843434569) (lf 114360350015526) (lf 62127843434569) (lf 62127843434569)) (lf 16443662515)) (node (node (lf 95117487743109) (lf 85769423388696) (lf 95117487743109) (lf 95117487743109)) (node (lf 32439284441139) (lf 6936642379230459625480) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098999269653250196) (lf 120959433146436) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1130536563082215610)) (node (node (lf 83418980840614172431630340) (lf 981870488995971100) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104750433446281242) (lf 9002920909869565952008) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 141302345474257) (lf 8560181064089500958776) (lf 141302345474257) (lf 141302345474257)) (lf 3473695)) (node (node (lf 121508719763613) (lf 123156845821996) (lf 121508719763613) (lf 121508719763613)) (node (lf 57729259987013) (lf 103364025614356) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899561) (lf 8707854102468317904964) (lf 136904835899561) (lf 136904835899561)) (lf 3260771))) (node (node (node (lf 13355901063) (lf 16644333688) (lf 13355901063) (lf 13355901063)) (node (lf 10994736881380318601226) (lf 14228095060) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 15034097870) (lf 103365502009386) (lf 15034097870) (lf 15034097870)) (lf 1117027414004498644)) (node (node (lf 9731956871) (lf 7516618776) (lf 9731956871) (lf 9731956871)) (node (lf 4094074931) (lf 6936741458422261956616) (lf 4094074931) (lf 4094074931)) (node (lf 12765696388745191309338) (lf 127557308317776) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1007727)) (node (node (lf 14429642899) (lf 100066832859176) (lf 14429642899) (lf 14429642899)) (node (lf 1126002723126591642) (lf 8707529812508821061644) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892515) (lf 7674728343549600366652) (lf 1892515) (lf 1892515)) (lf 3457325)) (node (node (lf 1288047087359016974) (lf 1116987273641852972) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1053962173398212802) (lf 8560090972305744085012) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 8117504252211544850506) (lf 16040943819) (lf 16040943819)) (lf 3309941))) (node (node (node (lf 92368641532038) (lf 9664102416) (lf 92368641532038) (lf 92368641532038)) (node (lf 3020251149) (lf 1008926169741606984) (lf 3020251149) (lf 3020251149)) (node (lf 133605092909203) (lf 111062620389426) (lf 133605092909203) (lf 133605092909203)) (lf 16577880247)) (node (node (lf 114908697059469) (lf 756690502795198492) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957927) (lf 127552476479496) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 134156257230956) (lf 68725987057755) (lf 68725987057755)) (lf 17249018081)) (node (node (lf 6107389979) (lf 8265069178910537269288) (lf 6107389979) (lf 6107389979)) (node (lf 103916332482716) (lf 7674674273965792755724) (lf 103916332482716) (lf 103916332482716)) (node (lf 15906709733) (lf 114361826410556) (lf 15906709733) (lf 15906709733)) (lf 3293509)) (node (node (lf 15100813457) (lf 15033172020) (lf 15100813457) (lf 15100813457)) (node (lf 7315529797) (lf 9002893894868871446548) (lf 7315529797) (lf 7315529797)) (node (lf 15906717868) (lf 129756465823826) (lf 15906717868) (lf 15906717868)) (lf 3506557))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (node (lf 1315079681447624708) (lf 116553870278708) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 7315628101) (lf 9002902902068126203924) (lf 7315628101) (lf 7315628101)) (node (lf 7584211047) (lf 134155183489116) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885804043) (lf 79172353818640) (lf 2885804043) (lf 2885804043)) (node (lf 4094009357) (lf 136347764326472) (lf 4094009357) (lf 4094009357)) (node (lf 8929206032956583854226) (lf 127555295051826) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2039929)) (node (node (lf 114909770817673) (lf 94568469331996) (lf 114909770817673) (lf 114909770817673)) (node (lf 100617327796375) (lf 9002812823478508863496) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 7305757427780161077298) (lf 68725718605853) (lf 68725718605853)) (lf 3285391)) (node (node (lf 12550627475) (lf 9150539916047970631720) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 103363488743436) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 127555966140476) (lf 16443547845) (lf 16443547845)) (lf 3391821))) (node (node (node (lf 73733) (lf 13087637548) (lf 73733) (lf 73733)) (node (lf 127005875364007) (lf 116560447045686) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717255) (lf 8707854076080038838292) (lf 131405532717255) (lf 131405532717255)) (lf 13577380161132323242064)) (node (node (lf 24740957888523) (lf 954842294161932304) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049777679) (lf 76974940848136) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319301) (lf 114361826410556) (lf 134704470319301) (lf 134704470319301)) (lf 1153058410315186360)) (node (node (lf 12013723795) (lf 136349911810076) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 8117450172732132589576) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008927827197329564) (lf 7674692312553558081592) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3293461)) (node (node (lf 85837127663781805736230924) (lf 981879282806980652) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687883271) (lf 120955675049996) (lf 56630687883271) (lf 56630687883271)) (node (lf 9076870068535266164902) (lf 114362363281476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490139))) (node (node (node (lf 4764803079) (lf 12483584058) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 15033172040) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223433) (lf 134151559610406) (lf 6510223433) (lf 6510223433)) (lf 16309182643)) (node (node (lf 774704907479523466) (lf 927836086473162776) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133603213631667) (lf 8559955857719852957704) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 115462009143366) (lf 118211661586583) (lf 118211661586583)) (lf 68727329235005)) (node (node (lf 116558702747794) (lf 94569274638376) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399583387) (lf 115457848393736) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214430625952) (lf 8707800052675719594040) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3227941)) (node (node (lf 6936696433977169445004) (lf 954857684640268332) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729796874309) (lf 1212436) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093864) (lf 8707773038774536716358) (lf 136355080093864) (lf 136355080093864)) (lf 3211631))) (node (node (node (lf 40133852274697) (lf 113260637323342) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167038635) (lf 136354475212896) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 115460130095146) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 11745222791) (lf 14227767320) (lf 11745222791) (lf 11745222791)) (node (lf 4094107701) (lf 8707628889501600137224) (lf 4094107701) (lf 4094107701)) (node (lf 121510733373595) (lf 129756465823826) (lf 121510733373595) (lf 121510733373595)) (lf 2105583)) (node (node (lf 13745439023113) (lf 117659019165736) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064438813) (lf 107761535320076) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990819) (lf 8707746011679214305340) (lf 1990819) (lf 1990819)) (lf 3424567)) (node (node (lf 1269903) (lf 123156980039726) (lf 1269903) (lf 1269903)) (node (lf 5436432453) (lf 8117396136133673811988) (lf 5436432453) (lf 5436432453)) (node (lf 9224444023324234301610) (lf 134153975529546) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 13087408144) (lf 1138821) (lf 1138821)) (node (lf 1315106070263595012) (lf 7516782644) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 12249124504285802479628) (lf 9002920916466635718676) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7449731119) (lf 8707908158857985982556) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 9664593936) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 1008919573745631310) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672045651) (lf 107764488110136) (lf 64327672045651) (lf 64327672045651)) (lf 13872528070710259417144)) (node (node (lf 936836693155233932) (lf 927827290380206108) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1107986675685277862) (lf 8707691939896383438856) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8389402717) (lf 9002857882564526833714) (lf 8389402717) (lf 8389402717)) (lf 3457287)) (node (node (lf 14698373275) (lf 1008898683830009896) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 7674728317161321299980) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 8707854098070271393852) (lf 7047274535) (lf 7047274535)) (lf 3440975))) (node (node (node (lf 172037) (lf 1008913530458210348) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 12214829110) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071971074416623758) (lf 8707628905994274553894) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 7852679251)) (node (node (lf 3020038157) (lf 1008885489690476560) (lf 3020038157) (lf 3020038157)) (node (lf 131403384971407) (lf 8117197971152999383048) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 129754989428796) (lf 121510330671253) (lf 121510330671253)) (lf 8389615675)) (node (node (lf 14161436819) (lf 1008892084880998428) (lf 14161436819) (lf 14161436819)) (node (lf 12416630952) (lf 7674737322161552801800) (lf 12416630952) (lf 12416630952)) (node (lf 123160135106716) (lf 7305793459875714990136) (lf 123160135106716) (lf 123160135106716)) (lf 3473689)) (node (node (lf 103914386186381) (lf 100067101294636) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 8707854071681992327180) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 115461874925636) (lf 66528037642313) (lf 66528037642313)) (lf 3440993))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (node (lf 127554691580040) (lf 116562057658446) (lf 127554691580040) (lf 127554691580040)) (node (lf 6510223377) (lf 8707709970787567370278) (lf 6510223377) (lf 6510223377)) (lf 68727597867061)) (node (node (lf 3154255887) (lf 94566321848344) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322978) (lf 91268592222216) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211594469526) (lf 134153707094086) (lf 118211594469526) (lf 118211594469526)) (lf 114852675792889672658288700)) (node (node (lf 1237015) (lf 95668786282536) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 134149546344456) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 127555697705016) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 8117414155484147122316) (lf 1116987273641525292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12101532530700077023240) (lf 134150351650836) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7315742795) (lf 120959567364166) (lf 7315742795) (lf 7315742795)) (lf 3441009))) (node (node (node (lf 79791760605864921497911300) (lf 702640711539064848) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 16644014200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020456222074355730) (lf 129753781469226) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 7986798679)) (node (node (lf 1187857) (lf 1015832) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 103363220307976) (lf 64325255864341) (lf 64325255864341)) (node (lf 990912328639266970) (lf 1933420) (lf 990912328639266970) (lf 990912328639266970)) (lf 140754267586798)) (node (node (lf 10330428900450345598996) (lf 136350717116456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570810925) (lf 120955675049996) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047258181) (lf 8117459208518689669180) (lf 7047258181) (lf 7047258181)) (lf 3506491)) (node (node (lf 2214830097) (lf 100063074762804) (lf 2214830097) (lf 2214830097)) (node (lf 6241738821) (lf 8707709960891962720276) (lf 6241738821) (lf 6241738821)) (node (lf 8389533805) (lf 127557308317776) (lf 8389533805) (lf 8389533805)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 1335320) (lf 1204359) (lf 1204359)) (node (lf 56628003266567) (lf 1008922871206674484) (lf 56628003266567) (lf 56628003266567)) (node (lf 12322920481182758551566) (lf 9002947938064399990804) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16040911055)) (node (node (lf 11476787339) (lf 1116971880478736400) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 1008922872280514644) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135158293) (lf 1507384) (lf 64327135158293) (lf 64327135158293)) (lf 141303956283625)) (node (node (lf 3422724115) (lf 85769423585308) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 103363220307976) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 9002902918560800620594) (lf 6241820701) (lf 6241820701)) (lf 3375377)) (node (node (lf 18143888187405) (lf 95669054717996) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 108861046964236) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 7674737355146901635140) (lf 16577798375) (lf 16577798375)) (lf 3277139))) (node (node (node (lf 10000343173) (lf 13087653934) (lf 10000343173) (lf 10000343173)) (node (lf 2751782921) (lf 123157785346106) (lf 2751782921) (lf 2751782921)) (node (lf 6510223439) (lf 107763280150566) (lf 6510223439) (lf 6510223439)) (lf 16577896691)) (node (node (lf 95117487743115) (lf 10469212184) (lf 95117487743115) (lf 95117487743115)) (node (lf 130853629116558) (lf 81372987424776) (lf 130853629116558) (lf 130853629116558)) (node (lf 1098999269653364884) (lf 114362363281476) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846250203)) (node (node (lf 46731190542357) (lf 954848890426392604) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513960) (lf 111059801817096) (lf 16644513960) (lf 16644513960)) (node (lf 1585337444088905760) (lf 8560172056890246201400) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3490077)) (node (node (lf 103914654638229) (lf 116559775957036) (lf 103914654638229) (lf 103914654638229)) (node (lf 1035945575395639430) (lf 8707628896098669903892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 127556503011396) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 123159530176596) (lf 1400875) (lf 1400875)) (node (lf 62127843385361) (lf 9002920926362240368678) (lf 62127843385361) (lf 62127843385361)) (lf 112434676543674628493180980)) (node (node (lf 5301723143) (lf 4832264216) (lf 5301723143) (lf 5301723143)) (node (lf 3825639475) (lf 93467615510536) (lf 3825639475) (lf 3825639475)) (node (lf 1794139) (lf 129755928952906) (lf 1794139) (lf 1794139)) (lf 1056891)) (node (node (lf 5838659591) (lf 11274715176) (lf 5838659591) (lf 5838659591)) (node (lf 1126003273486450858) (lf 81373255860236) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876131) (lf 9003056044246666379320) (lf 1876131) (lf 1876131)) (lf 3260715)) (node (node (lf 270351) (lf 981879284283686956) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 7305712375291212873748) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 8707854103567829532742) (lf 16846266603) (lf 16846266603)) (lf 3539313))) (node (node (node (lf 79174032212100) (lf 774698304234946576) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 116555749425224) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361361107) (lf 129753781469226) (lf 133605361361107) (lf 133605361361107)) (lf 16712130775)) (node (node (lf 10035389081661512728584) (lf 123153624596504) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7852171285) (lf 115457848393736) (lf 7852171285) (lf 7852171285)) (node (lf 1810525) (lf 134155183489116) (lf 1810525) (lf 1810525)) (lf 8658034801)) (node (node (lf 1269787) (lf 1008898681950765096) (lf 1269787) (lf 1269787)) (node (lf 103916332482716) (lf 6936804511016068513804) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852564549) (lf 111063291478076) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 6509830161) (lf 14227767348) (lf 6509830161) (lf 6509830161)) (node (lf 6241738765) (lf 107762072190996) (lf 6241738765) (lf 6241738765)) (node (lf 15906717924) (lf 9003002014245277368400) (lf 15906717924) (lf 15906717924)) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (node (lf 96218610196615) (lf 123152819290164) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300559) (lf 120956211920916) (lf 114912858300559) (lf 114912858300559)) (lf 62129856946281)) (node (node (lf 13624500363) (lf 927820696397660176) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674252) (lf 1008926171620704346) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 134152767569976) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315284712)) (node (node (lf 10134659219) (lf 10469572636) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 9002857859474782650376) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890977949) (lf 129754318340146) (lf 123709890977949) (lf 123709890977949)) (lf 3490065)) (node (node (lf 51131384569869) (lf 94562832252972) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276495052932) (lf 8707773006888699510796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 7674755369545411149892) (lf 16040911015) (lf 16040911015)) (lf 3473751))) (node (node (node (lf 13221666949) (lf 10939334708) (lf 13221666949) (lf 13221666949)) (node (lf 7046897705) (lf 13825065032) (lf 7046897705) (lf 7046897705)) (node (lf 44535523123217) (lf 115459861659686) (lf 44535523123217) (lf 44535523123217)) (lf 16577880275)) (node (node (lf 95118293082253) (lf 11274616856) (lf 95118293082253) (lf 95118293082253)) (node (lf 11289668611578937106450) (lf 7305577260705321746440) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1761367) (lf 127556503011396) (lf 1761367) (lf 1761367)) (lf 68727732084845)) (node (node (lf 83418980840616371454885892) (lf 9150593952646429409308) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11585104750433446215706) (lf 114358336749576) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123709890896033) (lf 7674755362948341383224) (lf 123709890896033) (lf 123709890896033)) (lf 3490079)) (node (node (lf 103914386137229) (lf 11543642156) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 107762072190996) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093924) (lf 9003002007648207601732) (lf 136355080093924) (lf 136355080093924)) (lf 3342691))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (node (lf 102816082665643) (lf 123159932829786) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027440272) (lf 107763548586026) (lf 14027440272) (lf 14027440272)) (lf 136355885498596)) (node (node (lf 11745239183) (lf 8321925144) (lf 11745239183) (lf 11745239183)) (node (lf 33538661834773) (lf 7453250292487068925960) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 129756331606096) (lf 121510733439179) (lf 121510733439179)) (lf 974959)) (node (node (lf 12282159239) (lf 102265856147496) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 93467883945996) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 7748515319844572790844) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 1319067) (lf 94566322405420) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 8707664924895688933396) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 8707800062571324244042) (lf 16040943787) (lf 16040943787)) (lf 3342709))) (node (node (node (lf 92368641532036) (lf 79169669464080) (lf 92368641532036) (lf 92368641532036)) (node (lf 7315234859) (lf 119855089664072) (lf 7315234859) (lf 7315234859)) (node (lf 133605361344659) (lf 114361155321906) (lf 133605361344659) (lf 133605361344659)) (lf 16577781975)) (node (node (lf 114908697059465) (lf 92369446043676) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957911) (lf 129751499767816) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869909) (lf 6936804531906789441586) (lf 6241869909) (lf 6241869909)) (lf 17249009888)) (node (node (lf 10537361555) (lf 927833889731887144) (lf 10537361555) (lf 10537361555)) (node (lf 12684984476) (lf 8117396131735627300876) (lf 12684984476) (lf 12684984476)) (node (lf 16443580645) (lf 8560226102284798001212) (lf 16443580645) (lf 16443580645)) (lf 3342661)) (node (node (lf 1368227) (lf 917556) (lf 1368227) (lf 1368227)) (node (lf 5436383245) (lf 7453376399873705295892) (lf 5436383245) (lf 5436383245)) (node (lf 130307833233580) (lf 134154512400466) (lf 130307833233580) (lf 130307833233580)) (lf 3539325))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (node (lf 1315106070263595048) (lf 117653516124212) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 6241689613) (lf 111060607123476) (lf 6241689613) (lf 6241689613)) (node (lf 7584211023) (lf 129757942218856) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033287691) (lf 9664266256) (lf 5033287691) (lf 5033287691)) (node (lf 7315365933) (lf 8265096221399022469198) (lf 7315365933) (lf 7315365933)) (node (lf 8929206034056095482002) (lf 129754318340146) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528306077753)) (node (node (lf 720655664502898824) (lf 7822194192156302082076) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 7231952413996934955016) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321749) (lf 7674692309255023198258) (lf 6510321749) (lf 6510321749)) (lf 3293443)) (node (node (lf 14698111123) (lf 954855488301465640) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 8707709956493916209164) (lf 1614019) (lf 1614019)) (node (lf 1099008067021611204) (lf 129754989428796) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3490125))) (node (node (node (lf 4630585349) (lf 927836092177694764) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 123157516910646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071971074416656582) (lf 9003001981259928535060) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 13577380161132323209296)) (node (node (lf 1946263563) (lf 8265123208911926280208) (lf 1946263563) (lf 1946263563)) (node (lf 1360147563759845390) (lf 7231754255613330292744) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 117112149942421) (lf 1540156) (lf 117112149942421) (lf 117112149942421)) (lf 1153058410180968632)) (node (node (lf 14161207443) (lf 10469998620) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 8560172030501967134728) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008927827197329564) (lf 103366441533496) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326229)) (node (node (lf 86322065875085) (lf 1008900880973856812) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 127552744914956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 8117504248913009967172) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 13087752250) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160329) (lf 917576) (lf 128105521160329) (lf 128105521160329)) (node (lf 7583965257) (lf 8707664934791293583398) (lf 7583965257) (lf 7583965257)) (lf 9224480056519836713138)) (node (node (lf 774704907278172292) (lf 954857684640038936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133602945163411) (lf 8707529810309797806088) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164759) (lf 1622086) (lf 135804116164759) (lf 135804116164759)) (lf 68726792364093)) (node (node (lf 116558232961156) (lf 774711499716657192) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393259) (lf 120955406614536) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752589553824) (lf 9002947957855609290808) (lf 140752589553824) (lf 140752589553824)) (lf 3260709)) (node (node (lf 8117288054694580748428) (lf 981879282807144492) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535120437257) (lf 120956211920916) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080077480) (lf 114362497499206) (lf 136355080077480) (lf 136355080077480)) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 9663873040) (lf 40134926016521) (lf 40134926016521)) (node (lf 129204227498123) (lf 15033401440) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438020456222141603906) (lf 1392682) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8121147495)) (node (node (lf 13892706439) (lf 15033171992) (lf 13892706439) (lf 13892706439)) (node (lf 64325524332597) (lf 9002776794681489833992) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139035) (lf 134154512400466) (lf 138003542139035) (lf 138003542139035)) (lf 2056439)) (node (node (lf 18143619751945) (lf 119858042454056) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570860077) (lf 111060070252556) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 9002893916859104002108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 1237135) (lf 136351119769646) (lf 1237135) (lf 1237135)) (node (lf 6241787979) (lf 7674692292762348781588) (lf 6241787979) (lf 6241787979)) (node (lf 1941613) (lf 8707854105766852788298) (lf 1941613) (lf 1941613)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 927831143100301328) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 8322089012) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802430476) (lf 114359142055956) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 110620845065368920025317422)) (node (node (lf 10403029131) (lf 9664692240) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 1008919574550937678) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995624981) (lf 108863999754296) (lf 51132995624981) (lf 51132995624981)) (lf 136905775554793)) (node (node (lf 936836693155233928) (lf 954848888547082268) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107986675685277846) (lf 9002839845076273135624) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510321693) (lf 107764085456946) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 8043618171440365453450) (lf 92367299149864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 107761535320076) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 9003002003250161090620) (lf 7449927719) (lf 7449927719)) (lf 3457359))) (node (node (node (lf 4630683653) (lf 94568939651116) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1116992771199991862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071970524325265550) (lf 97867675353126) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7852679219)) (node (node (lf 3020136461) (lf 79173159616528) (lf 3020136461) (lf 3020136461)) (node (lf 96218677297294) (lf 8707493781512778776584) (lf 96218677297294) (lf 96218677297294)) (node (lf 134705007206549) (lf 134153036005436) (lf 134705007206549) (lf 134705007206549)) (lf 8255135803)) (node (node (lf 7748434236364146507923) (lf 85770229055516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475176) (lf 108860778528776) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843297) (lf 7453367412465659838520) (lf 1843297) (lf 1843297)) (lf 3490073)) (node (node (lf 121506572230797) (lf 102266124582956) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035945575865442498) (lf 91269397528596) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642281) (lf 8117513256112264724548) (lf 66528037642281) (lf 66528037642281)) (lf 3473761))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 13825343566) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7583965201) (lf 8707745999584586399782) (lf 7583965201) (lf 7583965201)) (lf 66528305913909)) (node (node (lf 5301739535) (lf 11677319192) (lf 5301739535) (lf 5301739535)) (node (lf 1089971177395601554) (lf 6936723444023752441864) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135254360342678) (lf 114362765934666) (lf 135254360342678) (lf 135254360342678)) (lf 114852675792889672121417788)) (node (node (lf 1677910023) (lf 783718698971414568) (lf 1677910023) (lf 1677910023)) (node (lf 138001260109979) (lf 8707854069482969071624) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 129754720993336) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 8117414157133615890572) (lf 94566322077740) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663051) (lf 6789203541226405904404) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 127556637229126) (lf 7315742763) (lf 7315742763)) (lf 3457393))) (node (node (node (lf 79791760605869319544422404) (lf 92368640737296) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913991695816810658) (lf 1008919572671742024) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410953392339) (lf 7453367404769078444074) (lf 120410953392339) (lf 120410953392339)) (lf 7986667575)) (node (node (lf 44531361882121) (lf 116553870278680) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074901) (lf 107761266884616) (lf 4094074901) (lf 4094074901)) (node (lf 1126020867820241050) (lf 1998964) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 8658067577)) (node (node (lf 10330428896601853558792) (lf 11275305000) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570810909) (lf 129751768203276) (lf 68723570810909) (lf 68723570810909)) (node (lf 860261) (lf 8560181066288524214332) (lf 860261) (lf 860261)) (lf 3522875)) (node (node (lf 6509830173) (lf 12482723892) (lf 6509830173) (lf 6509830173)) (node (lf 7315480645) (lf 9002857866071852417044) (lf 7315480645) (lf 7315480645)) (node (lf 68727060930605) (lf 129756331606096) (lf 68727060930605) (lf 68727060930605)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 1597464) (lf 1335431) (lf 1335431)) (node (lf 10847144907794660253702) (lf 116555749425204) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12322920481182758518798) (lf 115458653700116) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16040911023)) (node (node (lf 13624270987) (lf 79173159288848) (lf 13624270987) (lf 13624270987)) (node (lf 103365704237196) (lf 1008922873085821012) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327672045637) (lf 120958627840056) (lf 64327672045637) (lf 64327672045637)) (lf 141303956283577)) (node (node (lf 5570207763) (lf 85770228891676) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813353) (lf 8117414143935113560072) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718556701) (lf 9002920932959310135346) (lf 68725718556701) (lf 68725718556701)) (lf 3408145)) (node (node (lf 33537050976269) (lf 819749693805723692) (lf 33537050976269) (lf 33537050976269)) (node (lf 125358554259650) (lf 7674755338759085572108) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638257863) (lf 108864805060676) (lf 15638257863) (lf 15638257863)) (lf 3342675))) (node (node (node (lf 13221568645) (lf 1335348) (lf 13221568645) (lf 13221568645)) (node (lf 7046766631) (lf 12483166266) (lf 7046766631) (lf 7046766631)) (node (lf 7583965263) (lf 108862791794726) (lf 7583965263) (lf 7583965263)) (lf 16846332147)) (node (node (lf 95118293049483) (lf 85766739034136) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071952929991475342) (lf 6567707497755597504520) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098995421161226388) (lf 115461874925636) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16846250171)) (node (node (lf 46732801155093) (lf 954848891231698972) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 8560199052099731406856) (lf 1531963) (lf 1531963)) (node (lf 12987084341976316379168) (lf 8707746009480191049784) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3522845)) (node (node (lf 103914654638221) (lf 117659287601196) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489704943750) (lf 97866467393556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 129755526299716) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 10994736874783114616842) (lf 14227996756) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 62128917192721) (lf 8707854085975643488294) (lf 62128917192721) (lf 62128917192721)) (lf 136905641320661)) (node (node (lf 5301985295) (lf 113254932578328) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 6567806576947399835656) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278219) (lf 134153975529546) (lf 51133398278219) (lf 51133398278219)) (lf 1056879)) (node (node (lf 5838921751) (lf 92363808997416) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486450842) (lf 6789068428839538032652) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1925351) (lf 7305793462074738245692) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 221199) (lf 1008900882047959084) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 7674647256766074994708) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 9003002008747719229510) (lf 15906726091) (lf 15906726091)) (lf 3178869))) (node (node (node (lf 756683911430455428) (lf 8264916043329066860560) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1417261) (lf 1117009263874179144) (lf 1417261) (lf 1417261)) (node (lf 120410819158163) (lf 103366038880306) (lf 120410819158163) (lf 120410819158163)) (lf 16712130743)) (node (node (lf 10035389081661512712200) (lf 136347495825432) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1499191) (lf 1114120) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 129757942218856) (lf 53332555817045) (lf 53332555817045)) (lf 8658034785)) (node (node (lf 3959660571) (lf 92366493515816) (lf 3959660571) (lf 3959660571)) (node (lf 12685099180) (lf 7231952416195958210572) (lf 12685099180) (lf 12685099180)) (node (lf 958565) (lf 8117477222917199183932) (lf 958565) (lf 958565)) (lf 3195205)) (node (node (lf 10805813393) (lf 14362001460) (lf 10805813393) (lf 10805813393)) (node (lf 7315480589) (lf 8117450179329202356244) (lf 7315480589) (lf 7315480589)) (node (lf 130307833233580) (lf 8707908152260916215888) (lf 130307833233580) (lf 130307833233580)) (lf 3441021)))) (node (node (node (node (lf 7158066364012550996100) (lf 11275624488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 123153624596532) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967751) (lf 127553281785876) (lf 131405666967751) (lf 131405666967751)) (lf 62129722695761)) (node (node (lf 7453250302387237781643) (lf 8043735258429244735504) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129754989961356) (lf 123153624727648) (lf 129754989961356) (lf 129754989961356)) (node (lf 121510330785989) (lf 107764756545596) (lf 121510330785989) (lf 121510330785989)) (lf 9445854497302812360888)) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 7305793433487435923464) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733455517) (lf 134152364916786) (lf 121510733455517) (lf 121510733455517)) (lf 3522833)) (node (node (lf 85837127663781805736280084) (lf 927836086473228332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026937276495052932) (lf 114358605185036) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 111063828348996) (lf 16577781959) (lf 16577781959)) (lf 3359067))) (node (node (node (lf 882786900221427845) (lf 116559171977268) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7046766601) (lf 14227767368) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192783) (lf 1359910) (lf 62128917192783) (lf 62128917192783)) (lf 16577880243)) (node (node (lf 95118293049477) (lf 92367298560024) (lf 95118293049477) (lf 95118293049477)) (node (lf 11289920813158069854226) (lf 7453151213295266594824) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1540295949585891350) (lf 129755526299716) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 70926889558125)) (node (node (lf 117108525670547) (lf 1008892086760243228) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648939) (lf 8560226073697495678984) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345375905) (lf 8117477220718175928376) (lf 141302345375905) (lf 141302345375905)) (lf 3522847)) (node (node (lf 121506572181645) (lf 136350985551916) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874311) (lf 108861583835156) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425576) (lf 8707908145663846449220) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 1335420) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 14630649946) (lf 96218878664843) (lf 96218878664843)) (node (lf 123159329751184) (lf 108863060230186) (lf 123159329751184) (lf 123159329751184)) (lf 136355885498580)) (node (node (lf 13892722831) (lf 12214255640) (lf 13892722831) (lf 13892722831)) (node (lf 3557187605) (lf 93467615510536) (lf 3557187605) (lf 3557187605)) (node (lf 138003542139091) (lf 134154378182736) (lf 138003542139091) (lf 138003542139091)) (lf 1720445434587955310)) (node (node (lf 14429642887) (lf 11274879016) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 97865930522636) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925315) (lf 107764756545596) (lf 1925315) (lf 1925315)) (lf 3162419)) (node (node (lf 1319063) (lf 11677368366) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 9002812830075578630164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 120959835799626) (lf 16846250187) (lf 16846250187)) (lf 3252619))) (node (node (node (lf 1138699) (lf 927820693310439440) (lf 1138699) (lf 1138699)) (node (lf 33538124898317) (lf 123152819290184) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056162730178) (lf 115460666966066) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16577781943)) (node (node (lf 88520417976457) (lf 756690504137375772) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669491) (lf 134149546344456) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 101167015591986) (lf 68725718605909) (lf 68725718605909)) (lf 3162371)) (node (node (lf 10537361547) (lf 8043735271623384268840) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 8707691942095406694412) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 9002947960054632546364) (lf 15638241477) (lf 15638241477)) (lf 3162439)) (node (node (lf 1400995) (lf 16643981364) (lf 1400995) (lf 1400995)) (node (lf 7315628113) (lf 108861583835156) (lf 7315628113) (lf 7315628113)) (node (lf 15906668716) (lf 9003002015344788996178) (lf 15906668716) (lf 15906668716)) (lf 3359103))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 774708755769425936) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1315106069726691332) (lf 119852807815220) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 7315431437) (lf 8117477200926966628372) (lf 7315431437) (lf 7315431437)) (node (lf 7584210991) (lf 134155988795496) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 116557896908816) (lf 2885902347) (lf 2885902347)) (node (lf 7315234829) (lf 954876378217087054) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 134152364916786) (lf 1744981) (lf 1744981)) (lf 113643749955258445950943288)) (node (node (lf 7674566190327676371080) (lf 10469408796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135801968418967) (lf 7305739390291907379208) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057749) (lf 103366038880306) (lf 68725987057749) (lf 68725987057749)) (lf 3326211)) (node (node (lf 12550627467) (lf 981877086065737768) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 9002857861673805905932) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 134153036005436) (lf 7449944167) (lf 7449944167)) (lf 3359055))) (node (node (node (lf 1409392645) (lf 981879287706239020) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 12214730806) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 936862535504150670) (lf 9003056024455457079316) (lf 936862535504150670) (lf 936862535504150670)) (lf 13577380161132188991568)) (node (node (lf 24740957921293) (lf 981863891926204432) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 7305541231908302716936) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 120958896275516) (lf 134704470319253) (lf 134704470319253)) (lf 2056315)) (node (node (lf 12013756563) (lf 954848888547246108) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 8707745983091911983112) (lf 66524279021593) (lf 66524279021593)) (node (lf 123160135155868) (lf 8117414170323392626744) (lf 123160135155868) (lf 123160135155868)) (lf 3375385)) (node (node (lf 103914386186389) (lf 94565516607532) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821732469624815622) (lf 129751768203276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 8560226106682844512324) (lf 66527500754985) (lf 66527500754985)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 1597512) (lf 4765048839) (lf 4765048839)) (node (lf 101166412513416) (lf 16643981384) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436416017) (lf 101166210285606) (lf 5436416017) (lf 5436416017)) (lf 2007157)) (node (node (lf 774704907479523460) (lf 981879282806915096) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213598867) (lf 9002677715489687502856) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 127556637229126) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672658419804)) (node (node (lf 954848892909928580) (lf 774711502401011752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393243) (lf 127552476479496) (lf 138001394393243) (lf 138001394393243)) (node (lf 942181) (lf 115461069619256) (lf 942181) (lf 942181)) (lf 3309861)) (node (node (lf 8117414157133615939732) (lf 1008900880974020652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729259970569) (lf 127553281785876) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 8560226107782356140102) (lf 1925227) (lf 1925227)) (lf 3375473))) (node (node (node (lf 40134926082057) (lf 79169669234704) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082649227) (lf 16643981424) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 120957688315946) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8121147479)) (node (node (lf 13892968591) (lf 917528) (lf 13892968591) (lf 13892968591)) (node (lf 3825639445) (lf 97865662087176) (lf 3825639445) (lf 3825639445)) (node (lf 120410684874907) (lf 1802332) (lf 120410684874907) (lf 120410684874907)) (lf 2056431)) (node (node (lf 31337759285257) (lf 123156577386536) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860061) (lf 114358605185036) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 7674737350748855124028) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 87971266216078) (lf 11677958190) (lf 87971266216078) (lf 87971266216078)) (node (lf 7315529803) (lf 103364025614356) (lf 7315529803) (lf 7315529803)) (node (lf 7584194667) (lf 115462680232016) (lf 7584194667) (lf 7584194667)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 1008895936393117712) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 1008919572671742004) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 8117504222524730900500) (lf 1695823) (lf 1695823)) (lf 16040943823)) (node (node (lf 11476770955) (lf 1008885487811231760) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884139) (lf 113258020077646) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327135158341) (lf 111063023042616) (lf 64327135158341) (lf 64327135158341)) (lf 136905775554745)) (node (node (lf 936836693155217544) (lf 981870486713958428) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1107986675685179542) (lf 7305757404690416893960) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725987057693) (lf 9002893911361545863218) (lf 68725987057693) (lf 68725987057693)) (lf 3293449)) (node (node (lf 1286173) (lf 1116985074887098408) (lf 1286173) (lf 1286173)) (node (lf 5704851525) (lf 8117450174931155845132) (lf 5704851525) (lf 5704851525)) (node (lf 6912794663) (lf 8707908141265799938108) (lf 6912794663) (lf 6912794663)) (lf 3490127))) (node (node (node (lf 565253) (lf 94568939749420) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 12482838586) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 101166210285606) (lf 1712209) (lf 1712209)) (lf 8255332435)) (node (node (lf 80999653353768227677749252) (lf 774704900767711256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130853629149350) (lf 6124985639985762959368) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470204565) (lf 108864805060676) (lf 134704470204565) (lf 134704470204565)) (lf 16846315739)) (node (node (lf 1220629) (lf 8043735265026314502172) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 8560181037701221892104) (lf 16644513974) (lf 16644513974)) (node (lf 1585337444088905808) (lf 107764488110136) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3375389)) (node (node (lf 121508719730843) (lf 11543314476) (lf 121508719730843) (lf 121508719730843)) (node (lf 963883583311200390) (lf 8707610881700160389140) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129453998121) (lf 9002956971651933814852) (lf 62129453998121) (lf 62129453998121)) (lf 3490145))) (node (node (node (lf 11208302727) (lf 14631067738) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 117661971955796) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192777) (lf 108862791794726) (lf 62128917192777) (lf 62128917192777)) (lf 68727329169461)) (node (node (lf 5301723147) (lf 102258474123288) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376418857106) (lf 91268592222216) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135254360244374) (lf 1654858) (lf 135254360244374) (lf 135254360244374)) (lf 114852565098911132447113276)) (node (node (lf 3691192343) (lf 7600842277067709333544) (lf 3691192343) (lf 3691192343)) (node (lf 138001260044443) (lf 9003001974662858768392) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 134152767569976) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 270363) (lf 8265069181109560524844) (lf 270363) (lf 270363)) (node (lf 6107553867) (lf 6936777493816350752788) (lf 6107553867) (lf 6107553867)) (node (lf 7181262891) (lf 129755660517446) (lf 7181262891) (lf 7181262891)) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 756683907067609104) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633859947400709554314) (lf 113257214492744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605092925651) (lf 7674755355251759988778) (lf 133605092925651) (lf 133605092925651)) (lf 16712130803)) (node (node (lf 10035389073414974177288) (lf 1008922871206674456) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852236853) (lf 111059801817096) (lf 7852236853) (lf 7852236853)) (node (lf 1126020867820175514) (lf 127558113624156) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 8658067569)) (node (node (lf 10330428900450345598984) (lf 927833887450136616) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570745373) (lf 134149814779916) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 8707755018878469062716) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 2214797329) (lf 589876) (lf 2214797329) (lf 2214797329)) (node (lf 5033730061) (lf 7453367392674450538516) (lf 5033730061) (lf 5033730061)) (node (lf 7584194605) (lf 134154378182736) (lf 7584194605) (lf 7584194605)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 774708756574732316) (lf 1204363) (lf 1204363)) (node (lf 10847144912192706764806) (lf 1008926169741606964) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 114912858300615) (lf 8117513229723985657876) (lf 114912858300615) (lf 114912858300615)) (lf 16040714415)) (node (node (lf 11476885643) (lf 7822347307946563190800) (lf 11476885643) (lf 11476885643)) (node (lf 129754989961386) (lf 1117009263874408532) (lf 129754989961386) (lf 129754989961386)) (node (lf 51132995510293) (lf 127555697705016) (lf 51132995510293) (lf 51132995510293)) (lf 136905641238713)) (node (node (lf 5570256915) (lf 100066027552796) (lf 5570256915) (lf 5570256915)) (node (lf 31339772813337) (lf 8560136001704948105224) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369885) (lf 9002947954557074407474) (lf 8389369885) (lf 8389369885)) (lf 3440913)) (node (node (lf 51129237020685) (lf 837764092583641132) (lf 51129237020685) (lf 51129237020685)) (node (lf 116561454579844) (lf 111060070252556) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257831) (lf 8560181070686570725444) (lf 15638257831) (lf 15638257831)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 548916) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 136351925076026) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412361) (lf 111061815083046) (lf 53331750412361) (lf 53331750412361)) (lf 16443662547)) (node (node (lf 86321394720901) (lf 1008892084880637976) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 6789068426640514777096) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1605700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846119099)) (node (node (lf 46732801187861) (lf 8265123215508996046876) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064487979) (lf 8707773004689676255240) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585337444088807456) (lf 108863999754296) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3359007)) (node (node (lf 121506840682637) (lf 119858310889516) (lf 121506840682637) (lf 121506840682637)) (node (lf 44535120453701) (lf 101165002326036) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915945) (lf 134153572876356) (lf 136904835915945) (lf 136904835915945)) (lf 3228003))) (node (node (node (lf 11208417415) (lf 1597552) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380184383498) (lf 136353669906516) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 123709085573265) (lf 97867943788586) (lf 123709085573265) (lf 123709085573265)) (lf 136905641205973)) (node (node (lf 9731956875) (lf 123151745187864) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 6789167505832317108232) (lf 64325255864371) (lf 64325255864371)) (node (lf 12765696388745191374874) (lf 1704016) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1007735)) (node (node (lf 12282159251) (lf 954855485616848936) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486385306) (lf 81373255860236) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1990887) (lf 7453367414664683094076) (lf 1990887) (lf 1990887)) (lf 3326251)) (node (node (lf 188431) (lf 1008900882853265452) (lf 188431) (lf 188431)) (node (lf 129206509461643) (lf 97866467393556) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726059) (lf 114362765934666) (lf 15906726059) (lf 15906726059)) (lf 3277173))) (node (node (node (lf 92368171745412) (lf 774698308261478416) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094009387) (lf 116556554731592) (lf 4094009387) (lf 4094009387)) (node (lf 133604958691475) (lf 107764085456946) (lf 133604958691475) (lf 133604958691475)) (lf 16577880279)) (node (node (lf 79724190736521) (lf 8322416664) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512781245968597014) (lf 120955406614536) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6510321755) (lf 134155988795496) (lf 6510321755) (lf 6510321755)) (lf 8657969249)) (node (node (lf 6107144219) (lf 92367298822184) (lf 6107144219) (lf 6107144219)) (node (lf 12685099164) (lf 7453313345080875483148) (lf 12685099164) (lf 12685099164)) (node (lf 827461) (lf 8707773033276978577468) (lf 827461) (lf 827461)) (lf 3260741)) (node (node (lf 15100813469) (lf 14630469684) (lf 15100813469) (lf 15100813469)) (node (lf 6241787973) (lf 8707745989688981749780) (lf 6241787973) (lf 6241787973)) (node (lf 130307833233580) (lf 120960372670546) (lf 130307833233580) (lf 130307833233580)) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 837764099630121004) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 8322416692) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858267791) (lf 129752305074196) (lf 114912858267791) (lf 114912858267791)) (lf 111225898279995991999184976)) (node (node (lf 1155085) (lf 8265096187314162008080) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1117015861212676192) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 108864268189756) (lf 134705007206611) (lf 134705007206611)) (lf 1153058410315284664)) (node (node (lf 12013707411) (lf 123155772080156) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 7674728314962298044424) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890928797) (lf 9003001997752602951730) (lf 123709890928797) (lf 123709890928797)) (lf 3178773)) (node (node (lf 85837127663781805736280076) (lf 954857684640104492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 8117504218126684389388) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8117477227315245695044) (lf 16577781927) (lf 16577781927)) (lf 3391835))) (node (node (node (lf 1006706695) (lf 12215148598) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335497) (lf 14362001480) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412305) (lf 127554489745446) (lf 53331750412305) (lf 53331750412305)) (lf 16846315731)) (node (node (lf 702640716170477700) (lf 94561490010136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920815357093109778) (lf 81372987424776) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1540295949585793046) (lf 134153572876356) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 68727329366109)) (node (node (lf 117108525670533) (lf 1116978477817331740) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648923) (lf 8707800026287440527368) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709823778976) (lf 8707773031077955321912) (lf 123709823778976) (lf 123709823778976)) (lf 3178789)) (node (node (lf 121508719730837) (lf 11543740460) (lf 121508719730837) (lf 121508719730837)) (node (lf 44535120453641) (lf 111060607123476) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542568) (lf 9003056050843736145988) (lf 128108541542568) (lf 128108541542568)) (lf 3309929))) (node (node (node (lf 1122313) (lf 1597564) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 14630748250) (lf 129204361732267) (lf 129204361732267)) (node (lf 123159329751184) (lf 111062083518506) (lf 123159329751184) (lf 123159329751184)) (lf 134706416615636)) (node (node (lf 11745222795) (lf 100063074762776) (lf 11745222795) (lf 11745222795)) (node (lf 7852171315) (lf 8117333079141820743688) (lf 7852171315) (lf 7852171315)) (node (lf 121510733439131) (lf 1720402) (lf 121510733439131) (lf 121510733439131)) (lf 2105595)) (node (node (lf 14429905047) (lf 113260972589096) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504349) (lf 101164465455116) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 8117450201319434911804) (lf 1925283) (lf 1925283)) (lf 3277107)) (node (node (lf 1319055) (lf 11677532206) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 6936804515414115024916) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 127556905664586) (lf 16846250155) (lf 16846250155)) (lf 3408249))) (node (node (node (lf 2885787659) (lf 954842291477315600) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723179) (lf 123153624596552) (lf 59927477723179) (lf 59927477723179)) (node (lf 8043744303020015894674) (lf 1458226) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577650871)) (node (node (lf 114908697043081) (lf 7822176177757792567324) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107859607) (lf 6936777487219280986120) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 9002839868166017318962) (lf 8389369947) (lf 8389369947)) (lf 3187075)) (node (node (lf 12550643867) (lf 8265096200508301541416) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 7231970430594467725324) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9002956967253887303740) (lf 16443613413) (lf 16443613413)) (lf 3424585)) (node (node (lf 1466531) (lf 1015860) (lf 1466531) (lf 1466531)) (node (lf 6241787917) (lf 8117459186528457113620) (lf 6241787917) (lf 6241787917)) (node (lf 1957999) (lf 127558113624156) (lf 1957999) (lf 1957999)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p27239 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7fc16442cd83fe0b32242c38b090911fe1c5847e87670e1c1d942d183fe0b42165c1ff05950b3e0ff82ce84e707f413943b5870e0ed21d8c38707610eb61c383ac875f0e1c1d743dd87120f721efc38907bd120e1c584829c570e247154f15870e3c5277ac1fd1de907360ff81cc9c9300e47244e5d83f63972723c03b1c8d3cb62bd865a9e57043402982289e5305ac793c7ab0e531f8c3944225844a08ac2cd82b09e4b00b41c84f238aae196a3b1c7e30ec53c860bf81c29e3f19441c887790fb13c760898f069e371c8c3ec4f198b3e165c34e4f178b020e7278ac05b0b420ed2789c0e301be00721c8c37d07213c465e28ca7032a2daa710c1871c41305660a8493091e2fca60acc15093636aa787c8e114420c6c4ae4481871612026d6c4931b593c360c480d703cd1cd63b88734873700d41cd4f0b8f561f863f187e0863b0c7445d831f12b10c76193831d11b93c2605d81ca8b7b165c2de4dfd984a36ec2488dfc9e0f0df401681391da20e42240c643090128a651488e89aff2fb46bf84911ac9339665f8bcb09223392240c12b09013c161c485e10ac91d5e3b78756945325ac18d8a289e0704842414f0185a20074133818706ad3bfe2cf859b0dd53bf612d83529df70e2c09084809df30e2c24047bf8f7e1c3e3d2870e9def0c3c0ad80768efb332c66a841119b91d6e3be875a9deb178404d82709de71bb432586ca96b707d405d810a84ff2d6c5b0827f16d93bc62b585b49ddf0abc776c6150c221592775c07f04ad3b9e7738db307823652773c3c707763732772cee51dce2e3c1f68baa9dcf3b9477383eb17213ba61e3856b07213b9e1f88ee597362e642018b889dc70ffc1fd83e91b3d38ce7198ee313d20c7c4fe4ee39c662342770c6e50dbe1a8a76fc6ef0d953b7631a863906b13b6e1f983ef1b713b6604482568ef31e943bc4ed7822a00ac17984931cd23b5673181388e471e9439147938aea1e4c3c887c50fd61d143ea8209064e1942769c57f0cb53b463bd87258ede1c92767c403080a2ab2766c54d0a9e1ae26d4c5a11b513b2e22b8ec981ba10a2763c6ef0d5217ac27f86cd0c463b163f887f30f913b0e06d810a9c2b02ec05a8e1500a60072760c5710b9a01fc73b82551d7f1d3c39f4ebd83f238ea75dc6910d321baa4ebc08904a91d763f5875c821f17bc2f589d68213043c0ef8108820f03740834dc18aea15c46e04eb9846630ca75bc12b09091c3638687749d6b0e1c02a80e707693ace2018de8858b007472082c506193ac604883da9d5f06040be83da9d5b17f400e817b03cd3aae1198bac9d471ea4398c7f30e6138ee06d810c818f176430c40c38186002c063422983f608a26edc09107b936a60fd8e3a999b336c1f68ccc97432e846d48ea31b352e866ed83ef07da2e826edcddb080e2e52754c5dd07ba0f6400c86af0ac93a9e0ea80f09d4b05dc26c4ea387ea0fb45c54ea18c0e1892728c0e71ca13a7e04883de9d3b1abc23984ec9d373a6c6d4840517413a6e201840917153a665cf8df1080e369274bc5790baa17da74ac0db02111ebe3d887ae9d2700dc72a801c9d23147c2a04e8f8d6e1baa1ccc03b07310736321812b0599072e0e581db03993a36170849b022604ea745c56d04113a261038e8780d63a163a0870d8fda1c32741c03702813a0608f86a49cff063c2944e7d831e134c29446a5806e06ec0a046a18d4a1b843504e7b847a081a73cc6bf0932194a73bc029050e082a73ac34303cd39ce1778e718d82194a381c7030fae194a737c67f02be0c32736c011001601ca735c493022a04ea734c57505e6082a733c67f02be1332732c13b1cc71d14390c7c50e41398634686930dd5397e01c83988fcf0544333816f0e5b1a2c0a4c72d0f621f9a0a1c1df03ba0acc374830e80f70524006814280f301ec00480789cb30e2472c4e5d8b2e090417f80570455396e72a81409cb3178404d83dc9caf159430c86350dd5395608e811b03cd394e3ae87eb0fa9394630b84289c9f185c2164e15834a06c405a81e7023607ec05f801d034a06c470a4e2f83fe38ba3a6c3f119611c26384874c8efb1ffc3e346ff8dfe1df2723c3851c8d1d3e3f5874e9c9b0fc465c4e4b8e061e4a3dec58907491c0638087bc9c9315f4722475f8e061d7a723c583095e0e72722c38507311d2e3f5874a8ea31f743a84e438f5a1c663e787188bfb05640ae801c8bf317f42a685f89c83056c0ab801c9c7f06042764e3d8be202ac2054e3b80b608aa71cc7650ffe1fba71bc11f059938d603780710039198612e82b08cbb19842a7865c9c6738cc192831911b938ce514831711d138c65ad828718d538be08f8639059938b60ee81e1039138ae0be818107bd38a67148d3f080e34b2714c3f507de34d2713c4071aad38960ef81e30391388e1dc83c71659386617c832e858707ec2ab82c3045933fe67f8e231c312e1e5b882df170d388e17482d31a15388636f826106ad33fe1718cfe9c370b8c70d4e1f8dbe05fc1aa4e1d85be31d270cce1919ff0bbc16c8cfe9c370bbc64d4e1999f60b7c694489994da2264448ca7d0896224244cc443088e10c444c4a6d888a112421a8a6c9c2f014c70ac05703cd384e01c839c9c2300dc0a34e0f804600ac0148aa085130a2413f8b5a9c1b38345d384051c01383620384031745) (q (ReplayFast.packedGroup 6 0x17f42674e93811e07f47495013811e0312087d013021e2752751cea30a6540663b28f86a02f0c7c0a7866905ed40561438b5ea027043c2f88a9c931f16ac4c7501199d60a1c5b444d182be1342807c6a91e95403633386889b3f3b943eb8d9f080e3792805c129024a079a804c4750a4d3e766f08f9d174d24e6285850d09ee24e2803c03500ed401646585eb119123de2f885ef11ed400e2168458926b142c286850512693df60f88f7ca003002400880c49fff05fc0f34ffd82fe0d5a7d4c0631f511e7e161879e9f7f09bc3078fbe9ff7185c073842a9ff3023c2eb826e9eaf1ab47ab45c583d61bbc054877e8b87170c2a585c49d4f07ac38d87331d4d390e72180f08e6f1cdc0784f7583e63dd40794fa583d604c40318fa502e13fde23684cc9fd73fac0c282c89feb010410b4fd78c2e3f5a7f9c2ad03ca0c427f5c1cd1fd60b2a7f8c5df04e13fbe35486cc9fdb0b7c57e4feb8c8213b27f4c03300e53f9e0ab83089fcb104c7f1c78d0f593f860bd813d038939e628381f11cf13f7e08f82c89fbb057c2674e798a6639e43654f4b8de23d2a7edcf1305653f661c5838909d53f5e07382b29fab004c0a04f838c9e04dc612478b9f061e2a7e9c18503cd3f4639a819e8ff705d435587fb033d3f3e10c82af055a1ba40f2830e9f9b096c672c0e719c93c5e01c8f169f971ad413183569f9300cc70a801c9f8f361c5f3849b1ab93f1673c85329f87078c0864fc1806a0e5a7dfc5e108513ef62ce83b29f77060428d81c89f73047c0a24fb781ae042a666cccd19653ebe1308fae9f6b3ddc1c84fb3850a336a3bfc5eb0efd3ec63738f5c9f5f0b0400e417d82f605f471a4fad816e3ab27c2c1751f093eae0bd817d00393e161b38f849f53053c0b74fa78b5e0194310871d01e91e7e18182cc8e6f1c6439b47898f3e1e227d2c71701e53e8e0bd813d038d3e8629b8f2702e13e7e5b58b6307d62d927cec3ef19793e6e33b86ea9f330f3c30584129f2f1ac41aa8f958c7a1baa7c9c7010e813e46715842c9f1305fc7c44f8f9f1e10141f98cb09f1f32e41f78cd09f1b1ad41ab477f8196181c3e943cb8f561dfc1e54f8b8a1e1bc429a4f8984b63d7437383569f0f05d47c2c6ab06753e0e3cc84be9f03018c0794f7f9e02188a7bec5371e4e05ba7bdc039072d3de615682b30c2209c238bc7290e2d3dde3a4877a9eeb390c29b4f738d5a0f3c26c4f7180e202e40844f6f9c820c3a7b6c0d508293dae35b84f09ed30a4c0844f67817202cc00e4f6589e213bc236852a9e73181479c4f618d623d827b1c0d902193d860c182c706b13d7e06d8f5d84b60ac27adc1cd06b11b562f586ef0a2e05dc35483cf0d9a1b5426c47fb8d9a1cd639a87fa9eb303740864f5782f213627aac2c106113d4e13982989ea3036c5ad4f4f809e08a27a6c6f10a1617c47a5ce8d0a693a9e753819e9e93165c1144f478b020e527a2c1f70a893d0e0c084ee9e8318142094f3f8b420eca79ec6a909b11b563c087f88c4f062c35b84ee8c43189c36a86209e77036c1584ea39d46067a79cc0cd08253cde018809101893cd61fc8b629e6718141d084149e6307e42a04f1f83f21512780c7af0a6d3ba60fb85409db70e841e54ec18a6a1ebe3d787d09d531c740794ce58c2e0ac260acc1519c93a6e2be83949d331aa426b4e8d8d9a39e63e187a89ce7390c07947578eae1ce2734cc991916101c5af4e15809601340f347b783b21eda3e9c0f10c461c7638e87d2945315cc78f49d78d523a92402c0cd01e51ece06f82ac8edb1db43d948038256190c16748018012004c0a347ff8fea1ca40b747fd83fe3c023f9c0371c291fc62bf85f2844b07ec112479385d21e4a3f6c6f50a651fae2b78e788fc715d473947dd9d363a623ebc3f51db51f3e0128ee8863b0c7451447cd850e3b023dec5cf13ad1ec61bf87bc8f4b00ac73447a387123aa23b8c02d1d190e9e1bf83a688cf0e0c23343a586fe0e92232c38308c911ae1c1846a8e171dc4385476d8ee21db238ec7710e3907663d881d88e671ec439947858f621e123c7c7b10f1d1e063d887a28e371ec438d476f8f621e02003c76f000d1d263b787488e0b1e9438240498f9e01223e2c7cf0f991e363e7878c8eb31f3c3ac47998fc61e623bfc7e30efd1f0e3f987f08f3f1fcc3cf47838fe61e0a3b3c7f30ecd1ed63ff87b48e0f1ffc383479d8ffe1e723cbc7ff0f2d1e1e3ff87868ecb1ffc3b247618ffe1d823ddc7c50fad1c463ee87108c1b1fb4306473b8fd61cea37ec7eb0df91e463f587908dbb200c36e47b990021b723dbc8050db91ed63fe86dc8c1b1f0c30645498f72152239ec7b70a911cee3da85488e731eec2a441d98e76076239bc73903b11c2e39e81d88e0f1cdc0ec40498e160122003c707000d1c1638280068dfb1bf40034f2f807612ac1ce4469870611a278bc3851e2d0e6e1c2839a9c270e147094f0583fa3c12781c38b1e053b662e78ed89d5f0e247574eb187123ac275bc6431d6d3a7e1c48e9e9cef15c473b4e9183ee3a426edc3891bb50e661c283989cbf0e1472f426b83fa09aa137c1fd04dd09b60fe826c872f0e141cb439d870a0e721cac38507290f861c483e087b70e241ed43d987120f6271bc1ff1c6d11f61c5847c845707ec115422783f6089a116c1fb045909c60fe82708593) (ReplayFast.packedGroup 6 0x399473b471f87662aea235c46b09ab00d401d8abe88d711ac1c984930c5604540508035003e0bcc3ea8aad1cd61c7c39087910e8a11a43d2827504f217ec2eb85d515be135456d4aad8faa00d40cb8b449553175c14785fa8fab007c3ea87a504ea17e23eac2f3092618ac08a87d4954f0bb40ca8e6504152a862ea83dc88d700d400f839308d62bea3eac73f0e8e1e4439184691cfa39aa3d8c26f0aaa08a22d3c5e107bd11ae17984931a2911962b490a11f26081a1c9c0351695028601c80350076160c2c083930afa0284004800b001a007c232849319d9119660e8abf0a9e15342b3854b16ae169c232854d0ace11ac60245e78a42060429545cb8a4214ac0c084f088d70f7411e8287040e1cfc37f840f074a2ff42008417181911966148c090c5608f423283df07ba1cfc3a384d3081e1bfc3c8870f074a30041d984170976304423583c901da001403545a787ea307a232c23d0b9641f45ed40a1803e00340058009216e02842d38b5308ca307a2e5c207050609e45f58bb3067a0b3a232c54f0a9a159c2a585cb080208f414382070e7e1bfc2328c1307ea302c1ee8417081e0e946014465847a0a1c10387410e021cfc1c1862b08ca0fd42f3846317f60ecc2f4ce6705991196315823d050e081c39f87910dfe0f7c1ee84d3081e11a4232800509760ecc3d88bfc8b97159c2e5873f047a428a2e5c54d0b95179e2c483c10e76179c2d945cb97ae1e4485783f509a60f7c60245a78a9e15341c18ac5158e2a8431585a71cee1cfc3a2874f0f221eec3f18ab90b962ad485784d307be0fd455e45cb859e0cd419e8c531561169e2a7856705be0bbc1748ab515722adc16682cf05f20cd419e8aaf1562162c2e6875718a502862a685670a96007c005800901422b94315811507060bcc6ee8aad0b4e119c23484bb09a60ecc1ef8aa7155216242e584d50a922aac3908e7f1cd5169e17987951c961e443a487d51d161e9432986510b4e17a42a44ddd96920bcc68ac62b022a39dc39f87470e8a1e4439187bb08d239ac3f584d3031e14a45a24ae58c5604542a6856715ca0bcc11e82090e7e1d1c3c8872308d239ac269818f032e0f7c2948e0107ea37721d2c5890782010c1d247d985e239c40ca87d90e4639aa629c5cd05023baa5a0c3c11b9d2b96315811505e608f4104873f0e8e1d143c887230f7611a4735865309a6063c2818ae496730be41154b0d8b163fd2572c529174502860508ba895a316241e085b48277115c1d840a19c12153c2a68567003e003400580a115a2045473b87470e4604ec0cb8b4f031e0fd420080a916722d0443f852b08ae0f72568c28705ba0bb45818b1b161a0b3c5688335067a08d485a8ae4961b0b9c16682f916190286200828707ea37bc00f823d0ace081c3a3870f0e7e153c2a580a10782378c3af8dd081431e4408a823d003e0034004838308c6270c0508041008637441d883b3082e107420f84bb1cce314c233822d0c623d741688d148143028437e50bb85f20b32050c0a100d51ec61e087b0a17317ac53950b7983a381c08a8567003e18ac7028ba5050e0bcc85b87a508d21d1c3a284d30e461eec73587eb031e14a46ff50b785e61e543c887490faa1e942f88652a16b17341038ebf1dd53b5676a8e7689a319fc268475f8a9a152c20b83b10ea700441ee4547805e082a19bc261030e0d4212bc02b066e044c12b87530e9e1d7c39f82bf0a8e082a859c017018942c62ba862d04120af43ae873ea15f04643188468a15b15fc32f50ab8bca0a5a384c7090ef542a600880c0a0d300c483450a7801a005c05f50a58af216ea738c4930c5639c23e9c5eb0fa5428e1438206a143162430e83bd0b65427e03587bf0b6542762c485b2a137288418f8a46a133156c139470d804a0e44386806aa12f0a7414a85d704e542562e787571db1424e2aa85f28f371e343cd50918afe1964806c55b0be505ae0a8900d029305240b550438baa376a4a8d04312a13c7624d8f1ca11f156c32d44a78c6e04842538ef8a11b00240098144a1173ed410450898bce1cea843c2cb0592155c842c0130459420e0478272a103070414b507f8bc2026c139507d80460b7c745507b8b9a1cea83cc55507b941de7428206a0eb0ce476c50738e7e1bfc3d850718c621cea837c7050e8d41b62d0805b045941ae2be8398a0d301cc833c011017d419614b80c4a0c7105c72c506189b63a7a82fc051076541762c184a91c25416e095864305a141662ea85f2a0af15f47094f1b82723c6c3284743802e0512388c7110e8541560de8e10a0a7023c13543a78782162402183a68737160c1cd4e63805604e473182089de30ee42c48ef0a0a316541d9504f8c620464233504d82420512825c20b0ca241263dd8744a08f00d472250458c5a1942821c95306362342820c6070c4540fe4f78361145d3dde7bb8206a07b07f40fd82ae9f2b19047ca503b8d561b32330c01d1e26198281cc02b040540de2c18e5e84bf0ac4159825f043a159281ac6e30a8940ce2eb85f29fcb07cc0668fe50a6d40c67428208a05f062c35b84eca05b1be434f502b81ae036400e50298a3e409e37c8ee8a04b19f418850238df2116c2a2502183e6114429b42f78cda055417b44bd82a2199c25e47fb8a2e1fea80fc57707211fee1b387faa03b2ba411e8c96a037))) (q (q (ReplayFast.packedGroup 6 0x2b162c885930dd52b0e2be90469577147455d4abf86e2054e12d8152957b023c04582b0957711b471f4ab983ee14fa55bc059075d2ad655a83c5077e365255acb2d076e2c82558c5d10af21592557c599076122a602a81e6888f110c223844511512a4e10f830e81db2bd40768b688fff0bb416c8bd68feb07d406c81e68fdb2a4c3f687ff07821fd23f6ca930fda2c7c1de8b2495272abc3ff8a930fe92abe3f68b1c95271ffc1e48d928feb1fd46d347ff878a1ffa543ca8705ba0bcc68b4a8798260b7c5ea497992f20b7c16e8c0292f32f4c1798d129143228469082f317b1228616f82dd184d1ffe1e383bb1b8d1fd61e483bf1b2d1fb63f68b3d07722caa3f6c3c3076e2cba3f3cf95059d1f8e06e81e68fb71f6c20183ed1ae91f6e6af83f11aad1f363e687db13e604c447147db826e04cc46847cd9166241c09a891c8f77303c1798df28f5f183c2b247978bda1bbc31147958132138c1ef4793811e09c23bbc1ed033d0af631682bc8ec30a4406047558c7242ea3a2c6390cb51cf60158e6504111ce65438a93087e2282393c7a51d7e1ef2392c43512f11c862c18e128e3f00b41c887730eba044c15e90171e0d1c1e017908a8e0b023c137470385f20b2a36ec5811cbd1b362b4907a8cd70b341ac4665802e0502329c11f028119462b68e7a8c1315b410345c18ad60f1c11e85b48b1b10fc0668f748a9300cc11f8547809e01da26ac7af0c4512fe31c846b823e0b3a234c57f1551119e2bb854687c33c2c34543a382a207c43788f290a650e4e38187768673156c24242f7866a0dda161c09b0bc20f82069c639059d033e06780d30df90ade29a82a18f5e189210ac2f90655084e1c58eb684230bcc10441938baa0f620c8c051075d05be37886d082a71adc0c58356829b0a4c06141199f1e3e7a08bcb53177e0fbc5dd40d183f60922050c05b1e7d012628386490fda3c2c344404585f20b0c1664007800e0e4c315846b090e007c2ba804909aa0bcc3ea80a1056e034402282790f4a1cfc3a387450e9e1e4439187bb08d239ac32986510322065c37686a90d9a1fe43f787810eca41d426c40d185e618ac2438035001639dc39f879108d2134c1ef83f51665011600f8049072615d4235848709aa1f54179862b070603443d28ed70e7e1d1c3a287910e461eec23484671cd6194c3288151032606440cb86ed0d52199c36687f50ff21e643c084bf09b20204382804503b10346050801f00920e4c2ba846b090e13543ea8007006a002c13a8add04e20cf458940a180920e4c23584d5000e028401a80d104ea0a1c2fd8b4881a3007c2ba84870faa0bcc31580350f4a3b5c39f87470e8a1d2c3ae87910e461eec23484671cd6194c32881510326064435486ed0cce2c0415f82bd063e1f9c0b787270ec21d943cb87070f6a0bdc7c384bf0542163411a80a5808e0852051c5971671012601d80350091001e01a803b000e012608a8abe800f11ac1c980d10ab6171c3158487006a00ec00f800d00120e0c0038abd0aea0204051873f00921d4417782e9059e0b3455c8ab7066a0cf417c8ab1155e09e47758207212a1d541088704814715542e383830f221cec37e846709760e8c38f40499cee082c56282790bae2ac2003c39308d6001c17085c70c56121c00f83830aea1f540518e770e423b5439f874503261d743c8873b0f760afc15e846908ce194c32886ad02aa0c7c35e816f0092406439340a3872615d4235800705c2171c3158487003e0e0c05287a51dae1cfc3a387450eba1e4439d87230f760af42338e6b0ca6194418f80a303261bb42c487e6814b00d413c8afb006a175c5694007890e00d400f80a50aea1f5408b8749000e1e9458c82790bae2b6208bc57505e600d405280d10aaa171c31584870142007c1c187950fb61ce423386510d06028c2c483a3022e1e941048279045e17045a885d715c1045e2aa873f0dfa020459b90a51669028e004855509760ecc01a8b2c800f007c2ba84870faa0bcc05285c70c560e0c39287491cd604e43d282090326065c13c80a3000e053408b85490f76392c329865108d21aa437683270ffe1b3208bc22f0aaa028401a80090422045c08c815315aa2ce4564415395522bea08ccad715522c2a08bc62b090e00d400f80090f26119c25d83a307662cb2052c56f0b8e18ac1c18117014a1cea08bc73f050e1e92052c01f01a215543158487006a00241c1879108ce12ec1d980a5022e1bf2052c2f3014a1c8208bc3a307ea2ca2068c119056e003400f803b006a0284243873d0bc217542e3862b070615d40688abb022a045c39f8745158a2ac43a7873b0f760a1c3f187cd1dd6194c32886090d561bb433287b90ece0ce208cc0350076034408c81151569034624385750012003400f803b006a028439e862b0baa178455d87450f76194432986ed0b8e0e0c39f873b0f221554234846709761aa41d98ac315ba0126335807f0f9a1bf4304815301a2084c1d180490db92b0e5718b3100fe0e8c37e4abb9cee082c13c8ae28e7b1cf43a8c2df05e62ad239ec55b0c560e0c16782cd066a17842ee85d90baa15542e382f30aea0ba45628ab1156e0a1c62982f90e9e1d44557873f0e7a081c2c5822f15863aec2e0462f8c5e18c419c4aad8be615542e985d11d764292553c59507611f561418aa68e43) (ReplayFast.packedGroup 6 0x56c02e50ed8a9643b287ec0150022002410f8e4100b928d6534892106ce28d2694cd2917be0b8467d50fb95260b1280dd095203543160ee90c4a1f323940f4891ea1ab18e486a50f783fa0a6287acdd71b460fac6f450f38bb60a62878c6e70dc643be56290bd21db153430c44778dce1ba42b0864508ee0072875c6e70dc6437a874c35906ed439e2ec83dca1cb037422c50cd811a022c0f34dc785520aac6e34e75a19a2a0c73a50e3824e0cfc164405580aa0ec2482c08d1209438604b81e6a1bf3bfc11650dd85d2382286dc1a5018943662b184829f87076c7e150d78bb2376a86ac82b0969434e1928952a1a3104451d50cf83fa07fc4278f751085430e0ee90c29c7338e481d419d8d52140c0bb819ca19b176c13649578266255a465c51d11953fce0fe81fb03fe3fca6f9c5991be5432e2c885bea19300541d850c783f6091a779c5570ab6186239ac99d079e268a0cec19d0e6a3bca0a4c14f0cd20522862c1e50219430e0f2810a88df11bc26646cb8a2a1b2a299c6ed0a651f96379864b0bd61f94343453383da14ca860c07b17cd42fe0fd81ff06151a262ed87048a670db4287864b0d1214ca85ec5910b7542de0118e870ca142d62e885f68f5f184c3d74f279e4e05a25fecd7717fa358a858c36d1205232e2398e3e918f232c36a88c69b2b053c0f883171b29428e10c83291f41428626684c902ba0ec284ac38b070e1322415c1ff0716190c2b24829905220ac2b2507b80120044482c1ad01891ab6018807689af1ab40bc84d6918b07f40fd8c26915f241445f88c5026e22ba297c6f10a1614ba344c7ab0f521f843e186890dae3bca586c4cf20f61322541c09304dd23fe5418a770c9a28323c4cdeb1b460ee46e24531961a1e2458f4415826a23fa0aac1f1029e14c206ac0d502aa1052365c6cb0e6a0672336c64f13f90686288864f0da102b605681a0882b0e8433684149f8b1bc47be4f2b8d0a37aa4e3c9c708662702794cf4f1e552cae288838f081901260f880490c921b5c595414982921a22298cf290a61267e0af831082df3f140b74933933e24cc489499f826204cc50a4933826a24ca482c99f120a24024cfc1310266267a845c21904911f2e2d587ca8f170ccc64944158f16105276dc1f50fc51dbe21c86f30b56187c3b78eda9fbb07c47ee507d865e092283dc159090541d60f083108fbf1f0c3ef50358dee14da818c6f70a5d3b9e1258219065e0942711cee71c45068609881a09b8f371c0f35019a06201a280bce5502c1403e36a8a069ff31ba41888ff58692079a7f2c4571e3d1a2e334831f0d153f7637b8c110a6d3f4609381e6939f10e422789ce9c5338a45be8b7507da2dda7ddcdc50776368a5a0cb49168238127d4c0230ca20f040218e869f43057c1874d19802601ca3b7c76f0fa110ee441843b142102962c780a4983b307416e8d189e67049c7994eeb820a3bac0844b03a016120a563c1771fa23fba3a8cb491b6a0eec6e741d18ea22b1c16e8b02839f07e481a41a38bd636120d0c1a1039e068a0b8c02b040d05b60b881d102d93c5678a8eb505593e7e1d880e305593e66735805b0c2e2aba516ca11110610fc50d49eb830638d247ace331925237e0e0837a86330c644fe89eb063e236218cc8f5064a0c6446f48f5945a0c5c47a4f8f92f610cc4c44f8b864e239a7c4c057045539ee2bd8e7a9f0f02440604f8390060c427bcc0ff20213dd60c583589ee700e46ee4a818be22a02735c05b04512ca602b8e6a8e5b19a43968b289e7f193409a8c209c472d1c7118b209b8f078c6e382ac9e670cfc1674f0b8c2e1162783c1f508b20432775c1f908b13b5e37186e90d453b56005801100ed1ede334814f0f6d3ade027804d062139fe37a8e7d83e214da73dc69f0b8539e60a78f7c9cef00246ee4e718c2e116a735c2ff045539962f589cc9c971b8c374869b065d37ce20e805b0761377604681ab01891c36021870c9b8f0d0c04b8f7887c31bd41f04da78bd626a26cbc1bf00f536560988c0f9e5214da3d9c4191cb21eca3f2cc0f0fc9364e0f281049aeb1efc0354d5f8382030a6abd00b0909348637186e90d350f861f085369a2b266419288c0920b04d44824d1388323962629c051154d30a64dd85eb137d1f2e37986690c3e1a2c3f087ca984f036c1564c118f5a303e3e2861e9817299c4fd832511cd30161548618980726645c0c9ad06c226fa5bfcb8107da2dfa600c0db03ea04325fec3ef17092fee0ed81e302091ece30c87b307b92f6e09182cc97b30d5c7fe818701892f5601880c097a707d40e14947928e17c44c64bb38832376a5abc1511ef92d4602883b0857f18b408982be967307d408242bd82260af23f9c54f0a960be459c801305a10b6e0fd87f284af0b6c12b4661a07a198212fceed04bd2cf60f88fa0966b17641ef42c58ac20b12599c2df21611f5601487d480931bb402447d98ade1f62598c4f9201d2cbe21f8fe48f3f015c3cf4b2b8de239e2594c1ef1f51171622685c4964b14547c14ab18b222ac258fc0d51f312c761b88f88961b05e47b94b0b88723cca549c15b15251946011865095cb08dc5864ae383ee3eea570c1ed1f151f3e1be87ce95bf0a447fc4add83b6078c0854adb83fe07f456cc37515af0dec0bf835895ab136c1ef41479caa051a564c67f1fb9)) (q (ReplayFast.packedGroup 6 0x40fe81f8a48a3d3028415986172201479e37c8540a3cb40f400e8f13009e0aca43ec1fb056910ee21d91e510f610e443e51e588a61104500443b8876282a3adc36114610a9630382a50eb645ae379916a8fbf1f7c364447d8c6e11f28f1c2470b2e16ea8c8d191196d43262ac90c8a3c326bc8efc9ef06d629223b7c6050edd47762ab8054a06340c465c8cf309362f1203ac075009601442154ba19742325a4c1ccb9078e2bda4c0c9830b5626028edcce1197612445e340a783d60dbc0538ac6a3b300ec1cb51d78bba0f628eac5d30be9474e57b83f115dd0a86379844f05413e0e0af8ac91cce39ac7c151d1a1060a5a837c6df0dca1a6a26cc6f90a89080e8378202856f1bdc0f682b688270f3c30286ef0bd613fc354861f0fa21e043c784d903aa104a703ce07078237422f3c5e717a614aa8e7c19703362ee28e6c5810be5472e37b86f114d1472624d8fb48fb316bc3104027804e1f623cfc1230f3d30162ed8c0488df19dc237511b8de6446a851c67521453db63058f6c91971abc4654fa18cfe3e82735c5a11cd52ece2ec8bb2955b15e4556477f889a1dfa7ccc231187d166e2cd8f989def3bdc18780312185471e20e8aae974308d46174b7788020f9c5bb4b9b97422e6c1fc840107ce2e228ddc617071246ec87351c583f2150a793c1f11e4d470e006801300ed47061fb83e5196146fe2c8857d0b7d46f626f818c97372e6c1f483fb1b412e6e5c883e3173546ee00c8eeca37325d42248972a36f368c8dac405173946ce007801500ed46c60288aaea35f2e746eb83ef1b4546b62c88618a35733a411a8c3ca35315e42fb4e3198ca33b45e18b691c62333a4c4c4451311469e1db83c31ad92a2e222844308622a2a8d2c581208d108e2cc842316a12e561f58b94952314042868a909f1f112426a4c31986232a2392cf8f08921c92818d031179612545dd50318932125c65f4e3184f21c9a618c235186131ce7188c72820f07e422b810689ab1bdc26a90308f7b036c08247578b9e1d5c3de4ec18dee3b043114c118dee304429a4c058b3630128d1c56d0782010c10451a199ea08f457d4c7398e609e45d3519f88020f9c5cb519d8b32107430c519b992e322c1e38ae8952f16c42d78a969f6b119c2bb802f1f692b2e11c8acaa33315d467c51978ada15c42bb8dbca32b33e424d8bc8a30308cc8c0519398ca09ec675519199da126c5e150b384762be2624c00d21652b366248b17046a2b32624c233047a31228c7cafb15a709ec569518d95ea08cc61e518b998a32dc1dd8af49d0f3a1c66b4c6199b609ec6305189998a2bd41e08ce8a30f2bd46748237187946162bc85bea217442c8c283c307922bb28c2caf9078a32ea8c1d0c51f8604343f1805492df25d421a896e94df2bd411e8ce8886710cc537518180820822718c27b1c613a1e57a83c5196d08260118e87041145fe6da8e09091e37e28a3c1ff228d45f6016849b1451450e3219142a2f715c41045179991632341dd8ae8a2ef0a1c5b3517599d6335c1f38ccea2e3331465b83b919d109de13b9170a2e70f9c1fc8cb0a2cb09ec62d4c5984f631723c4c78922ca32ec1db8cc684ef0a1413b8c6a8513176c30c428198b20a04655427d84fa0a24635517198b209ec6555163a2c645be22484451485444e5be83e91a7d052618f8148a1f3444c87c447fa01611fa8b6c00f00320312150d0350b560a828b5c5ab0c4929f6374859921424402536ca6d14f9305e60b848f17e945a65b48cb707de333a599c1131665459e6738cb707d6333a8b2c3bd078632ba342cc9319d21a146764f7f8dee3dfa8b1ca45088629828b0cd870d0a360a8afc25d01660a627c2c12b09692b860c1913906b11db6570876d1f0945767fb8526a233061488c515b8a4e12e28acc4730a55455e2bf874497c32f8416e8cfc9dcb176420c83d89b3f176c139912f0126079a3ebcee51b3e1f5c20484051b41455628d8ee8a2a71f345f0515183fa0a52023c047042d453e2f5903a9c7338e47c2435f86be0d844924f438a363d0a0cec36d0339453672f8e22a297094417f824a98270bb46094f2b9a823cac6f751498ba217ca67dcbdf05ba33ea8a3d139003945168538e82a27b44f447051438256120a83bc03100e501761d5805c80db41dc0365141824212c289fc00f003202fa89ec32513dd419e0049066a2770ee44bc4d379a6e352c1dc8d2ea273048c7e8513784c202724f5c18713d544d60fc80dd08ae042a899c30d226308fc188512f812e3eea5f9c02f00562fca896c1ff024e38d2895ce67065d28ce48f8a3306ce299268bc2d91a2d341668282df1af92e0e5c18d7307de3572894c07b0259449e0988be6a24b16641da51238bd62cc288cd11909e144862f58f4aa23f18e4166511d81ba109a88dc6f514c1446627784750a55445e06c805c88f711ec32251158dce0a341aa8fba9d13008c7444c4f808601046274533864a14ca596d115222e0f241de8b2ca22f2d1c1df8dcca22b2cec6e283c11bd5444e0f681f1116544466d88b450776372a503ca0d141213e4503510f92f207441dd8d0d9b6e0b7c686510d9b0635741e38b129f77176c1394ab5956a3eec59d510b9676368c1e38deaa21315ec85e51078afa42f2882c1f501760412881cf3108b144062cc83ac9b2707746c950ff81b2) (ReplayFast.packedGroup 6 0x10d420943cb889e0f2c81a52818df23f92750c5af0dee113c7505041889a410213ec35b04fa09fa141c28505062db24cfc67f133d321e64382dd179549fe131927d8d6a0d62935c49f24d513862ee84e107bd49ee04a841b07b549e62ab854f0b7549de27091d6a4eb12ac8ec52738ebe105c7228009001641e41d85271882e0ec2937c6ff074949b620783a4a4d718dc934c4db0905499e16f82ef05e62f3a5eecbdd05ba0bb46854bdd97da0b645ee526584320aca15bc449056d1f2e18f87ca958f140c5634fa788a63e9a91fc54d247d3ea611e8fa8a4c712bc03d4919920e0d7c48c525b8af217ca929c48700f640c23e9c6ef0fa548662a785f29e3712e456a84b49d9718ac08a8f1a83a712a42c1839c839f02440e78eca81eb07d40e340ef81de074c07a470b829e1c2a891c4492245453e0f08354a2870ccc1874e4d87da3932898c5f919f14386377914ea1b3152c2ab865e960718ec581509184d641f604990e0a02f08c41198ae895972b2c6174f838cea1a8a5c8c3ff07fa2e426b0c5d507bd35566b08d59077a355269bc5b70b72159232cd01703cd0cb62af85530bf508d62ac85530b75064e1fc925280ff01fc90c8ab90a3e07dc2a286e1046a064c84a84d91a6e057c86181c1065a07fc32c832f19fe20d269bc5f91f82425426684cf00a234dc0f387e301ae03dc1ed8b9a98db17e4808432d81ee02c40d68e151f5901fe90c8ab90a3e07dc2a286e1046a064c26c8f5100fe31b419680bb21850cb684a84cd099e450c028832d1a6f04a486c8faa865b133c05d81c30fc60dc4629832d1cde44c47c1432da0da41f41968e3316bd31be93090f698db02ec90c8ab903ee15143708235032606a486184cd17a2158c7814bd1a12a13340f38121205501fe92d8ab90a3e07dc26c807f0cba02ec90c85450dc208d40c98fc1212a4984861810b099a40ac8a18121150e0fec040cbd11a1e0b745fc407fa4322ae428f81f70a8a1b840c98fc10dc6136492d909100fe159c2bb85750ada41642f98dbf1d96156c6298b0c80ff2ae492d9261017609d490c851f03ee1514370823503263f0484a80eb031e1c4403e808100fe17f480d84cd00a23eac00e81211a6e070c1478c6f07f631b292dc0bb24322ae428f81f71f8234dc5cd519f8986079a8bac4071bd91c46014820b015f1c440574d4b87f232da5d3cba7233e375c1fa8b9c974f37b45d383e91bc12e4e198831d1925064e0fb85450dc62ae490c8193017602c40d68e1524b648a41ed85f922e9064e11a81f71a963edc9308193238640ac08541939572352c0fb85450dc6147c90c84d900de44d40c98191172549862af85530be52e4e8488fc124722e4c8d7525f87de2e725c9cb9324bb2e341f48d9c97270edc1fd8b92a47323fc5d48db707f637ba7dbc55d0aa217ca0c9c19320b203742158ef78a960eca6a5c1f7243244d408580d707b645d269bd1351f6e0f6a623c5550a9a16ea43ec1fd10f908d60fb80b71d8602dc89a81f724322ae428f85450dc202dc11a8c47001a2d442ab84832471311e86184ce846b01c40fb84d90b8600d405b800b0012151437186e12432496c91483db24be497477b8227063a311c6a08d4b1a6e08d44b7525f80e20cca77bc071006a02dc004925d04523bda92ec5550a9617cc5cd525b875e0ecc765855507bd49665648e6b1f413f460ab8fd124af19d418652559f56070a2d9c58b0b65494e1c687dd07f60fdc5d552519caa00cc0a2460b983e36d42488df881ab182c06a51cfa39e2d4c0cc8b60a49f1124906416f8de205ba926c58120b1492e01c80bea49306140964f938ada08f43288f9315a1491e73580e70181491633984c8a487195c32a8564a48307d405d81c89d4707b4751522d8b2a0eb20c4c189245948560189214a47f156c32f523d8af616ea91dc1f90a7d48e686184cca46f1abc2b283d309dd48d6295902ea467062c35b8354a463165482f46598aa6158c32c43a98c260ea4215522f8b060e5290ec3890afe487285cd0b914ed48b60c2801c8ccb002c332472d863e1cb28fad1f50ac948ae82381089ed7062c7b546af8d5e1acc2b2522981ba10aa913c03b0739489604c83dea44703745ad52218b2619dc2b2521f8072024405f521d8baa159290dc6f91e01486628d8ab89e071284781521781fa1f8a90ac0910039484e0458091085148462438396874f1bfc1d3520f882e0302906c6f70a69482e22a8441141d40362bf900d1da5482683f8428a40f19d437545a78136169a825c4c30fc5030602d904a8033003c00c80c0a40b385c1164bd185e60b7c5e84ba5971a2e4c1dc8ba4a09716841d84ff18cf6133a604c3451fe123fe47f86491406192c53a4bf78aea412a336cc2317ee0fac60446498c9219b2901c28d0185480628b84ff121d2dae6788cd107ea2daa31dc63f0c761baa8ffc5811c89037e5508e5901be0ac28fec49d1e8d47ee2cb822a8c6718d431986eaa3f309042de51f78ce219bc2b24d4f8c0a11043114d479a8e353c2478d2e9e0319cc34d4ea19e023a8229bc6f703e6115429b51f580320f7a67eccfd05be353a8f9c4c300b20eca8f8c673099d3e662a5854f21422c34241801307612e8657a8ce9078e32da4c0cba104763e624b8c98112e147be1d6910123db167437551eb958a16ea8f1d1e30b85)))) (q (q (q (ReplayFast.packedGroup 6 0x13462b1855309a1205e073861710f9201e0fe81fb10620ab481e80c90bfe3f5c46285630aa646ec412913f24c231bc639882d102e201c41780a903d61f4e22687d2904b1b8c2a9800f1d220e7477486e71e8607f4930801918e631bc4128827079e28a200cc1fd210200626a0c55f0aa617dc0fe801918e534e66c682df1a1134be0ff81fd06e21e32695c6ef0bda1b22565c18b1595304607880dd02be19fc89987e3225a02340854c0f83ee147c0e246d18cea0caa367c6d10da61b3a604c2c106b12f761aa8351172f177c3824a7994fe24ac2818a7890ff284c22a887e8b4719c42d14b8da1ea470466883e319712d9670e8cac963f0b7c5fb4b09a39e3c42583c36713fd2b2e0ff81fd0d6e0d62514cb651962101c66949d782ce2bd242fc5730721216e1e08d2a90af020489d88a090ab0a346044851960e0ee4584484d87760f1c69c484ba02e2b2a424c675061d211e6788e4d19a105260f781488fb71f6c6bb8d6307d6362a396c6f30b561cb2422c1f1181d20e60fa80bb0f7902b61b480ac90670c8419389fc9047036c932481b83be3d7240acc8b191e0fb464c480b87c6323a3dac45908c21e8606e842c8f2f181c760478f846230f2185c6750615011e3a580468f1b05fc1a846d59ad20ee46c14385870a36da365d25f24ba46ba333c2ef05da30822b0cd411a5d15769448d5c87173e741c58d9d07ea2e322a8c5271ed60dda268c65b2052197a1c5c3ed080e2e5a1c4c2df14510e1e2bb8206870b2ea41f78de285e332dc1f68cce85cb1b9436f869e808f163c02340f181e2217a0d1c1bf096903c607885eb10ad03c642b838510aa068c279838b070e03c441986070de2157440a81f1241a3d2c3d387a90f6a1f0c26886c71072216c17882e5074642520d1c38510aa068c40d8fd910a213e47db8cf0870f0e1c1c4842f087a4474424438b81e220cc303880b03e6115476043858346206c333851f10ae3edc2f5884b0ac215441c2838b0cbe45fa333c66710ae3edc2f5884d013e10bc0d1881b25c2214427f80f110660e246f283cf1092115c42b880b108e1bbc82086cb25b9199e0d1881b25c2214427f81f7070e0e242a186e310ae3edc21285eb1ba621246f884111bc915761c4838b0d564b5a0d1cfb710ae068c42a81ed0de2145c0c780f110660e141c383890716181c2f58449249e30443d487c3108e4b6c4228f6b0a4e374c1dc8db8834703c4419838707120e2c0d18367108a3dac333884910ae17142ae880a8ccf214428b80f110660f3c4eb87a10f1a2c7c21a88568347215c0788833070e0e242e2880b034621242aec4572239068e07888330bd6181c3778517070a0e241c586d5086a21447b5884521c21fe43fb878f0f8a3db430f8847077236d2078c83901e20e2c1c481a31ed6214440d885f06da4b5442486d510ad068e078881b10be0db41bb885f1f6e068c42b40f19f6e03c4428885f10ae4b544248385070e0e242f583cf0826370c6d083b9108d03c6078855d1ea24b5497084588abb208c42f88570bda4b5442485510aba17d41c4838b0cce3dac5ee46679046217c42b86ef0c0a21141b284350f2e3b1c3e488510f863f64279866697bb21441e78cd2909b0e141c487d69083499c5ee46678bda40ea268c387071619a4333884109a22132365c385070e374c1dd8db88a6f04dc32786ca81e314dc96a884910ae1814405844125be4b6407887d10c4617ac42f40f18882033438d878f01e23d0405483cf10362144970c51b1fb14b7e377885e8a6f4b54424885710aa202c0f98605108e14dc150885a8a6f202c4238537212b425442652dd8fa21c6c07752db86ce40ea96cc1ef10294b5630b92d4a5af21143548f6b10a14b561c3838901ce10b2969c1e103ba071a84ac673212937de6fb8db1091e380a7ecc1811fb1393e0738e4ea5a33dec8ec81c4a48f491c15852cf864e23aa6a2cd4505c635f2766c4e91d994b3622391b89b232fac1798d90955f3f5c55782b2a54f096c953515da2ba14aa71cc3671c714b2e20b8aa0a59318ec2414f2186e23c82963c59d0cfe417a89bc187226d4b166d18def09363032497c4f70a1a141449752c38b3a19cc82f52c18bbe0d1413952bf89ba1ae295ec50b0a0a261295dc94b1eda257a95cc43714354ade0fc84d8a56b0c5c4ac51b78ba2174c37551b5a36a46dc1ff8b8ca127152c8494f778aee3dda0b7c64f02dd375e61082df17ad05be283816e917324cc45c813711b131c66f78c0d1bae1c9c63852b39f5607d40f3810b01623902958c5d10bae3cea957c1bd15714ab67eb90e72559423e2a6908ea55b39641574f458df23d12513ca2711ce0c5c4fd52ab88e24aa60ac8b0aa54f0ddc14e52a58c6e120a1ebc0e107ad3dde0178f769107286c22588829eef3ddc1c852a383f2042a950cfd71cb14a7e04c81e6a53b0db451c529b84de09ac94cc5df06a94a5e2ce867307694a5633a8310a52714ac29384db09694026804852aa23344642935291895a365a6a0cd4107f23532947c0dd01ae0f72946cabd01894a266bc83e31ae5497e92f9288a36b0fdc8da528b853a023c14b525f87c6497a944cdd707f62e5a1ebc3d708514a1e2eb82910be91c1e2bb8706a50b1be433986a29fc7036c1594b0b8ce6133229bc0cd16163f8c29b52838bde11242868ec08827) (ReplayFast.packedGroup 6 0x16ea86acced175e31fa013cca516d233b4675802719bd433e14c83430539319e1798c8698b33164664427b98ce09ec67842118aea00ac1085015a02a3262409d02f20fd0cb61968812a14319cc8504cc386fe0e0c66150b79d423eba84ec3a119893e568df82b294230bcc5f24a0f9f2a0b3221cd09d141e10e495c4a0fa13a28442278a0e89d313a437550b38d5e13ba855c34f04e542a65e182dd18fd42765058a01087a282284ac187030600727dec4c71f79420658983bb1ad141d6251922ea0ab1fd4800504b8dba16049155049999a41068b98cd307c632f281dc15702592b5e56b8352a0570ca47e7501781c2035c22f4f2583ea3ffa03ad22900e93b4626084dd09be3abe3758503238d190e0f18eaf1c56183c215412b8256190c85d447d893e11f2612c5731e490af617082bc8ee3126c3b88ed110bd30662cd92471cd5305e256905497f300cc72d4bf1982e2fe460c849517e12fe6244848b17f1305e60b8c249ccb39ac83683291cdd27265408e6513913fce17991c8950317bc5404fed99ee08f457e4fdb87ba0f6c2ee84ec9fb3079c70e8e5a9fab03f407b8fad03cd3f262548e9a9f6f08e48594d578c76355a7d7cde50d3d3eb60d28e5a9f57140c1d84f9d8bae0a3c1368f5d0c4d3db602782431e913c762ab854f0b7d163e2c7873a9e031d04380909c979b15cc5e646cd8c561b32765c4ab1b2d028e12080a29a8300247ea4bcd85c23c72023c0470e7d2ed614e829904c60dda5b7c31714492d764ae832111c12aee0198140914f165c2df489d913a141c4534a8588822a12422c1511089285e00490a8905f39ac564482d85d6059c76546778cee056426547458af61a5c3a248298a1613fc50b48278e7e45ea00ac0151069207e2048cbc865b0c9418b832c901f0bcc5e648098dde17ac82045cf8ce61a7a268cf010dbe2aea00ac015101109e64cf832e84af31ec16f8cdc80332d7416f8b6e802b006400a800f00e6095c2688813011207fc00d855303fa003c676806305be0bcc62b8bb5028205140dd848716ba09e47bb8e4518ed1346030881284af07fc41340199eda1344044835b0ac6154c2af855904ae00641ba83351a82207c4178829224620b200cc0890aa6157c42985f318de06ec00c880f0b9d3db67b680889edf07ec7b745cf83fe173c5e24f6f84961a5c1234f6da27e31bc1bd48279fda2b9a40fc81f1596209a454c57b0cbd140e02c88a8814f140c0534ea781523a9a7b5c18b0d6e40bc24083549ecf38740e24f5d813617841374f4b81ce47a27a0c0e500391d8604787608cef13245648677059904e682482048003000400281389e5f2d246da83c51bd93c561a383769e27023486d4f119bb63daa0f6c1ed25053bbe37486e30d393aa60f780631d5245aa252c03b024212940a24eed8b2e07ec2bd8ed98d26398431985df0ac916662cc91ec81e303c49594ead81e23f6a69bc0f11a6d3a8607892429d2703c490a4e7581e247d272bc0f1246d1abe07886ae9c9b03c4910418981e20622721c0f124a9390607891e49c6b03c47d64e1d81e23eaa6f2c0f123ed371e0788f6e9b8703c48a34da181e23eba4f5c0f113d505f6078817c9b3b03c487e47af81e21eba558c0f11561198607886609ac703c4815425f81e2097a697c0f11d2531560788eec98a303c47e44c4d81e23d9a3fec0f10ff9312e0788eee85b703c416d4c4581e23ab2618c0f11cad30ae0788e408bfb03c42fe4c0981e238d200ec0f1003915960788564975f00ac58fc62d163d2b6e8258aa6952307fc0fd929490c3153c430477f8dde1dfa0e7c457039d064e217819294db07c475048599b8e2162427c08f109d210e2b1884294532b6c04442c58ac60b1243ec18318110e1e017838690ab023c42a43d78c1e0f5a431c0f1053e201c78944778ac611da430c55721a921765458a6c90b3176c73a484fa22a1a22421c67921f520fe11e90b6858b19e416248318a262a4240cc23d2345205e6728f14902307f48c9480f8a162172406c1fd18c1173e16e8c8088cf1404298432d90b2173c41f4089811209d40fe832d04ed0ae635386a90d56433a044c0891042119c15c88431a5e206400d800f106a204c0a091268b9f07fc0fd880c857307fc0fd82b9107e173c406c3290615173e41a885d0ac6154c42c865b0c9632b215cc5cf057220d22e7c1ff18e9119e410915110ba119c40480bb10320db441a446790ba119c2e7884288cf03ac8a88d2f227d0226044885d1042210c23385cf86c220d2233c1fd052e20742af81fb24b630c212bc85303e2204a107c44b1c8614d2044c85d03fe07f41a8817f1032201c408881d101a20fc1078acb06da213c281880f24c22b2c19a81ff0aa607ec0fe8c451856315440b8c510b9e022476c82570e9e2ebc39f8f2f08ce313240bc0f10ac6154c2af855923e9204640388171022083c40e4817901a20fa408c1fb0aa6157c40785f31895203e0fe90ab104120360ff81fb03fa0d4c1a886e520e9201e41881fb03fa309c4068831102e201c22e480d9062203c43188c5101a218421f881090c720c481e86e91fe620fc41881ff207a1b9c0fe81fb055a078c1ac8843106a0ae463d4861902e218a407c80710a520364038831102e2184406880e90c3201c418881708aa1104430480d887a2032412d0290665)) (q (ReplayFast.packedGroup 6 0x4c2c139448d891a125c6d74b67a2ea2db479a8b66a2eb4c348ba8cb2a61b10041fd8cbca6170a6419e829ca6130c8c5ae8954a60f29641b6891ca60b14ac29384df09694c0e16c8d1c9b8f42fc6e3530199ce2da41f98ccea16713c424e90b29bab0c9452b4dbb9c9209425a7cdbb1baa0eec5a7463b8c761332977c583208d4a764f58376a22f09841ac4d3d87da34f26b9c089222e0d5a592cb8903cd2a560c18dd68cd7005c0c3866a91e73244477cc8b07f62d7a46bc5130a2e2a5245bc8b711e6235c59288ee9a0f35cc6c283ed1ab91ffe3ff8be705ba341a8dacd83162620646b44ba393d636b2376d1b5174637a41fd8db08d0f1bb43258686a28f1abc322511784c6451c1aa4b07960e27b21afc35f25390556468815513d13ea62fe84cc9e1337fc6e58fa916893b8e05c80b30bfa375c88b84cb02523132297c50b0a5d2cde20383ef166d37f60f38dad812e09ca44ecdfd113a36b45f84e8da5820a62297c6f11d1a14ba2f3c5e71e112e669778ee31731345668a89bc9ec72a9c6298f629edb3db47d09230a163040c07d81e68cf719ec37549cb809e3f0c70b49c3a16226fa4e0d1390591193655a89cb1382266c32689c2a5ff0d04165525f8dc2497a1dbccd7198a0edc65b409981320f6a3bece1704511936326877ca5fb02c405b801ca5f708bc19952f98a1626fa3f3c3410fcd1e3e3c78c92a5ef386c64482e717714bd605b8e1c9e4b0dec79283749e332a0c78c52f382ba38d2751c36713590f265898d83079235e26adc49b0926356a567cea3120508c611c8231159d4bc62aa8e9ea247448c1ba482f905e267a024c9b9137a23044df804913654bbe6d28ee3171d10462088ca0a44b02240e481cb006638728b5c1e1013a30aa80ed2e3120d12062408c1486a70d5c0c18a0f06a53ede615801d03ce049c1884b8983124892368c50f124d0ffe368869a87cb0ffc1f283f7171123a625c84b5035e137c29348339c2a45aa290cfb720390c9e3138482864720cc193832311d10c9e19389fc8347149c0d18520864f0c9c46852ed9d722bb280cc02320314bae72a900b0969427e11b909e905b008441645938bfa164a974c09109c60f6a2c9cc2b0b25444e2ef86ea9cef08e45a44b7796ee444a713caa71cee3eaa5bfcb7f07ea389a8ebcf7523ad0a060af867f03ce0d3c375427f933e0304564427d84fa0a0413f436386c624628b2d16519794b9e654823d15d52b4e57a8ce910323312340cc590ea245941dd8ad28b27164c340436386de0d8c51c52e5850a33aa84dd09b11c14b8e1b4836b12494b8667483c3196d4b7e34289fc85070a0c5b0828719550586339816094f324e453c52dd9ac62ce28ccc57123314b5607e92d4a5b7185418644f989f2223a96cd2c9048d4b5e615832aa2b3456429345fb8af217ea96ac0f7242b3954604510f86b21ac490a41d192f202040e8910f0e194b262cb9204a57318cc31d84b49e2700dc78952b387d6378294ac70518c10aa61548246a5131ba4371869ea5071ac435a8d369fe316547f84e538d620d623f5ce530fd5499e6f2869a97330f8c5cc4f1990fa358a34ecf190d3a19d41164e35816238d2136c5df04d94996615832ea4bf00c40488e930bfa402c2664f758d6e3dd292ec671045917d62bf908f0be9495686680c4a1030044840419d82620672927ce6f014109b61a2826c926718ec77c48f1926622e447852478a060eca0c6cdd7219a0632921c1f5038948de2a68e44a2ff1b941a08310a10b3bfc9024f9ba10a0b326bdc1df1af5375e08080f903cd35ee54185552409319e36f8358912700444494b6f8a060eba512c5571df1228e6248e828cef073433b4497892e2fc244ecbf1093637f244ac9f916de2392449c00922fd19ee7cd867b0ac913e627c887a90d7319c6eb42718ab609c20b7c1f102dd219e24392c9182914ce5128d7b14c513e6435889510ce14cc44944f5913a13d427c88a2a45707c443252219ec20d6490ac6b50ac9225e44b843d113d47068e08b4897ff18ec49fd00b1df10d0e1a181ab06f124ee49f850712752b062cc83b08cf32ffc5fa83bb1581185633e86790ac9184614f88070c2a1844906cea11a4147de2ee86eaa3eb303c1bd4f279e4e39f28cad0370d41403e8ca8db4940324245068a0b201e28028ddc68f0d2a1baa6cccb27103236628d3c5d70ac9420600b8160910311244404fbda1023572510ca21062e23826bdc31f11c935b68dd8b129acf01647de4d559812358c04e4b179aaa469c6bd83b91acd2c3e2fe8ab6877f0efc58b8b0f16210efe8fa8d6d077e35ea8fad1f5161f0ef41e48b0ea3eb0f046b35161a2c234922fdd1b70bf547b65fd8bd2a3cb39645cd51cf811e2f7413551c99cb20e2a8e0c167183d46ee0b38be6a35f079c6159204a34708ac70e8c2b03cd45fe0098e40a2a3090c8a8517b83c6077c0e3513da27a246a50ac1b7035a079a43fc87f142945de672845c9ed7062c74e8f6aa2d705840f3473d8e7a00141045151809e1ab28a3c2c70ac928465088d7ca27f18cc2b2513d86de292289dc2f920d9427e020858b213d44b689e8a46a1a30ef48685127823e0072362c6bf0d8a32b2891c1f502fe0712134c2c104d2007288ad17719b543f60c484eca1f7098c2f150f582460582870c28f0139436e424830f0b26) (ReplayFast.packedGroup 6 0x190c03a80770d5a014403c80ff01ee00c42a391b3077a3c74715857b0d2e4c7466b878f0e4938ae03c807701fe1ab402883b71bbd190e03b86ad00a201e407f80fd1c2a40040d6864317190cc603c80ff0062151c1de407580f201dc2e186ad009a014407e80ff0062151c03a90371c561514370914306622602715c5c3077b335c6748cc523560ef48dc407580f201dc2e180fd0d5a385402880ff0062151c3c493091c56151429f86e300ea4ba4199880a9c57170c3c485c319ae46ac8dc4a33889228ca6efc27525b520f6435883c97e3060c9104a9d927e3052547c1b50356079a4c0cbb725bd244e89c8fe6915b152c791443f915a2a7421f8a8e921f2ee465682e118e90f8e1f18c8a913b44e400e44998d424832246c89d17e21264246490b8df21972467c6f91f0522c6199832b0df219d434d4413921e245448584131225168e0c085a28edb236c458876d119d16c62d88dde8b471474921454986424ad2111c2230b450fa69538298853746dc3f84117a3ee0f6203bced507d2045c01985472386051403b80510a923adc55d902913024ce4561807901f6040c22c829b00a24a242168e2b1c2926063508981095e45c44ae4eb78a92045c8e18abb07d201e4081803300ee0c8c5af8e150352325420284091916469464c4549822e470c55d83e900f203ec081803300ee01347ff814523660ccc19586751d6e152425f846b100606a42a79047096136be72a8144853712b432b881f20b2046208bc11726560a6c56192ef0d410a6e195811715860fa4823932b200e01342a791c3236600d42a391a500f219d475b829b059e4d5c9994ad595aa156c93444e187ba0e2a08bcf3509c2045c91f44e989d22c0a270ca672322045c1f4916920f2136e8b88a3c8537040c07d86751b5e42c479982cf06920a6a19ccbbd05e6332a08bc1170672136c2bd90cb26560e2c40f84e11cc1136e19c9339022e3c6c1c543398672045c99583e90716207c83c84e122e2136c7a7cb5d1cd1136e8dd84190d650ce608b91c31e9e0e2c25a84b91e36136c19c4f4fa6561a8408b83e906562b2483c838a822f299c995807926be195c1f480fb0fe241648a490930ba64ac47a791bb1302045c90392590df2417c9914117905a045c1738950a6bf22e48b4535da272447a64dc2f319d92ede5e58bb705e6326a26fc4df09094d6e8fb83de9c1b1c746a7481f9c1a2d8c40f8cb8a6b30c84460535798e60cf414153559c7e0dda46ec51b204d0c56190831511b94d067bb8c9ca6570ccc9064927a1263b321f4c3e919ad197e31c865e91db23b45018131124d39ee37486e31cf6432a906c32319250fa61f4920d249a4d02906cb6907f632da905c65f1de618ca8fbc5d923ed3c862ec86132419366e13a932a82db04c40b64b8b97160fcc6cd4bcb85ce0ba45e54a2d945a482c4404cd583ea3c825aecb5d13dd15262a48cd5062148fe91f87f0a1a732cc66e8ff317810c8e19188bb21a625aa994c25b06ed335601993290ca50dbe1b789fe98f331e416f8cd4a6a7048455d4f85823e3e129a8c427084a3fec0ef81e51b3d4d3e8ac84b4a69b4c2c16740d3a616034a6a5ccd71a9633aa9a5c32111c54d265e382f319ed4d1e2eb87f0a68b19d48db4ecd8d2a3b329a1cceb199e0fd45b4534199ae33ac2008b68a67f2d7c2008c989e9f15549588f4e92f71114218897a94cf4ce492d45b18b624c645334ddfa63225a26d9cddf07de36ca83cc41720f22d4299ec6f90d35439e2f082732466169a359d0e707ba0f6c35991ba9df33be460a533b8a52084c25a5099a1ce138437542d1869242641684ef599ca3bd47274f8b92d23e2c53353398aaa15342df53378dd63f8c96053358a12141c4965333a356250a161c2c320fd4cc622c842d265f169c919907ea65b1b9c32287ae858748cc161532b9eba31ca6fdc6fb1d1d12262448dfaa65307d4628532799da32dc24a8ce6950b115454253258af216fc2aa91a8877337fc6d883b91b954c8e82c9002a643155c242531f890a12c298ec7af08554c6e62a82b2a63316bc2d5896a996332c45dd8c5b0e4e32fa405cc911016322a98bc5d7052948662ad9218a62b12e425a851909094b8e3748310902f39ac2d088168903121c24050c98cce3292766c68f236e3a82416cc8f16be0fbc645426983fa09a2249c49310590d1e1a38ecc9c8702247214da78bde369a1f2c42f07c9270e97189c286870a341a14d7b854e35ea587d0c9161d1dc60168770a07b174c92d4eada07a3ab2430c55b10c1097e462825e9897231462552ff8c824bfa7aac1571ea9407e017901e9e73110479c48c5918a0052989c4db093a15341ef80170a9e120a29bc36d0a6d22e62ea8f1a8eaf121c45c42b78a1a0ada1c0c3810ead36860ff8da087d32da466b83e9199d235e46b851112794c4649a88d712614b969728ca4a0b72da465b83fb19ad35ce047828d210600740c18d729057416c131882aa61f2eec16e8c76a61b368c1fe8db0a5b732dc5e18ff319d945d665f82f317753cd66758cb7080e2da26ecccbf18ee2ebc5dd4be59afa356424d8be4833b07a40ce4daf9d6e3eda6d2c8e513f20c844b3495f864223aa1d0c9630742257a208cc9f0822328a5cfc30d217e30aa184d2db03f60c225ccc3e51bb22e7c1f78da487cb0f945cc44978532))) (q (q (ReplayFast.packedGroup 6 0x4f409f81a7037e079c00e8d63012a11840d740ed852a0ddc7ba80ed17f604247298ed30a4e12c40908141164a002c56492cb0a4e0462076c5e509f229e40768a34842b290c10a829506560ccc17f8b871fbe2fec41c87f51fcd3f7e17f8ff11fbe014c7f34fdf80ee3f7c25c4ff199ca3e825c3c32b05f20a541bb8f7512ba29e42938b86842b0a549308333042a290e8c3895c908b457408c422383c20cfc1884215825e08547f88109085e088c417c13d027e4b72111c32b06260ddc111882f108a290a7f8c32b05fe3fc40d9813d027e069c70b8fd901c23e827f8c2151a820ddc1118fe7a12608a2111c6110562088c0f18f409fbf1a5468f4f5b896a41bc7ad4fd5a12648127a0d06f06b120068c3923f1e8206fc4004fa192ba117c44c8cd9047a2bc27a0c52b10034c9c4b044a9845212a44004ecf8c22218c1584b8799de08f457b4b25a432190c293931e960f1d0c0a28c2b023e0c4251fc7bd22ed0d3617d82fd069a1baa48ccecd1da50d7e583835f1231088e766832b0b42088a1fdc9ef170e2c941fd8d04908b472c4708845147d2b364ae891715992c1e5838918946b277c5228a430c0e1352519ca33146936ae6d586ea81c303847a04e2ba36e46743754da39eee368a6fbc7af08b51e3e7bb8b251eee1e3a68bd10308b5253e3038605129d19ee33d84cc9a0b345c6824dbf8af22e526dbc89907c921ee505844d10f51d0e00587429b573bfc30c463f8c7e4afa6c3c09d0bf9144e2898d8089d313a437484c1126513a68db919d126613a48cf4b259a020b7c6b24a139fbe38dc3208ffc869b079c1a68b8e931f30ac188498d8aee15d42b68dbe86cf28d42d58366921b263c4c64489891237da3adc75b14b11256509850d121912262448495164912262448db6906324bc41845139b0e12546ae45058a0a144c4884d6189f6144c49b4d399052287216cc2d91a71356605480ee8fa718143e94d1f8d1e0a6a68bc2ef1a2d0b6617782d91a3d342e5b282ef260519ee37286e90cf52c962458daa9423175420d8b2493cb358429181ae87cb0f9450848839a42283c42048819102220a466cfc71ab228447da434b81360d2c13945dd8bba376a192c9dd13ca0c944664b2780ee14aa552cecf164e10245524bed8d5e13c25e7c8fb015221b216bcbed05d60b5c5e74bed97da0b546854d3b9f2e34ec7154f898e0a09da73bc50303ce3eac070801c9c573e5c73b4d518b3a388a3a9c3ad075e15543a9485ba52e1a8a428d13d135d213642d884d10a1288651089ee96fb2df44a14b2380c607cc7398e7c960b0c5464946bf995a32ac35f8ca680bb057402e492380c622ea072c40716450176072805c922f286c4f748b3a2261e4a18fc91711660c7c491485b9a66216c5824d3d83ca45aa5bece2b12d9298e4fc88e5064a298a5bacb7516fa10142038d5096fb2df42018b7a9a6b43d47fa4d2d9a6a34b42018d3c9a7f04f40d28503003934d669a8d5107d634fa7c1c4751c7d38ae1b5895286c3254c4ad836112d934c625a84c31c5534b669883f11a59393686680be96eb34d4698840916e9357e42483148c773fc42b28e4d0c7534ee131856481d3106c07442f185e233aa5c5cf750a4d15262be9226862b0c542a44af38b020e62551c4371e6108c61188b8a92a30fd469d4659a4f602641ed80110cb108ee2c0823a800f2a8c0038af2846317e411844cb895a132a118d2e5202208c490686f91abe237c79845498a9225426afc0c31abe409a49fd3151de6355a262c4c5127d1676060859c9e4744e41664d679ace10b278dc59508593b660fe8ed89c3716549234a6b9c3629ac1748cac93af324c4eb8bc297ef008c5fb45bd8afa16f230ac615061d16767d083ad156e16741874eb78c2e3ada15dc11305753b5617292069d6f039c15a4e779f1a1592715c4b5097213048ae4d2b8022004c8de85029a47385c97e4d1b8bb6177c73040a78bda1bbc0534d0f85de348a609c2e317cd15262a488ba86370b4c1748d1c862b0c54468831b13d1251e30382b68b3f385c7a444cb8d2618cc45444a9834e385a21bc583047712a41ca42399cce36a426484cb0b3e3e22118cc93128e10dc118823904762d1c546c57b114d10de5ae8953128e2a3445d864712ce10dc1b5896c886f07c421b896912da40d42f687a91efe1f0c36c8d2a928f324c4a383229733181c7bf4947928e324a5cac5950b7d251e54686a1264a251c4a98e7713fe17b44fd4947a1ba251c190895f0bda239a5c8c0db15052e3e89c82ce9717324c546c99926b2250a535ce1b191128de0328af4928f17bc4a34881889a22021b3c923146e0d9c5354a47a60e27ca50dca4906da246a498d02f26a9226e52385ad148911566c284551b051f7660f82dd1a35115630e8d7887cb0bbc60941938fba064c5c88db908022e3a0d7c3e5173206bc5c5443fa36e496a21ec43f087a22ac2208a8c887b10f422a889a906320c449849d1831202624c4d13700391ff617d833f03cd1e3e17782d91a1d1c9689c87fc8d5b185c89246438fe2151e37d91b6835f10145ca4077837206bc0f3407580ee1ab4026807900623f5403a4437888626221dec44314350cc64ea843713a101d603b807900ea03fc95b80770d5a01441de8ac306610ef603a807700f203fc95b83bc89bf12e426f84b4877b) (ReplayFast.packedGroup 6 0x1c42748a871a6212d40be8bd308e20a3c6aa4a8781be014484983b324c203ec081807500e20cbc0af8fd889d3037c028909307660cbc37d84e91ccd29d605985fd242d24660fc8f1f24be4a8a274d00b09d114f69708cd6864f0c9c06f80750a7a0ca448c805100e600cc00692c30d361be490c82cd1f42206c54389ee9233005448c453da01a037c0288073006641dc73683270a7a22e436543c3878623fa29ec53d1bbe45d49a483c319ad14f68c889f2864f037c19392c3002a118437c89190d350c9e06f805100e600cc0068075047e41dc73684612126486422d92cb0ef60ecc20f8ed3064e0cbc963899f02be3ccc16781e722fe14f47154327852a425c2eb832f1b6e399c25c8326838709d484b8ecd02fe07dc0e145ad94e616b453a4fa1888e335a7cfd25103853d167db832e8fab15b43ea4f3f81c23a4c2134dfd802a429c7494d71847e01d26b2c05120ed037e55680de969f0bcc5a74d3f86aa1b9c9984069804601a2677c3af20d92d9612088a6963714ec29c807703ce3c5437548e99aca35c41dd8b1a81bf2e8406f43af99ca23a2071d1e901c6039c1d74983930633ba474c8e90182152c7cf4b43988608cc57e40df955a037a54dcebb188d22de0d88d3e8a13140454d44958a5601ec32e8935262212542848f3f116d2a7e83f93509487311c92d493b8d2210fa466c0f9200522ae8a084b8891f2d2c2478b42914b4a8483f489f883245a2282d2050495125628284949123218c156488f913e22ac27e88a48a1324ec2848515153d20be6d08272903722442268449111d037e930891901bd19ae6628ce91f262bd206fc8cd0526498406f82750cd6358440d8dfd1485206e89a81f9020a035c550909317f608bc12584f916ca27bc17c8fa110d620bc6cb81188cd7037c335824b116119ae06f88b1103627bc11788cd051e0a4c13a866b06e206dc4358d0d037e4c9c7bb466b93de08bc90c909306ee3e84194906f045a19ac6a08f449f4338644358d0d00f6121c7bb4f45a6be0fea40dc219119a0a3c672845b01be206c7a2832e903723341478ce508b6037c19783771a42206c26c48cd9b5623327adc6370c7219548944c7189362ee2466cc71049636ac4664dfd83f2041406c8fe696cb07e46fe478d8f1a40fc5b24ecd922e327465693411fe6121c86048cd9d9a329446689169d9f1be49334ecd81be0a446528917207e07dc0bf81c90a36169c8b44dfd97f63f526dbc15f0a7214ec1408dfc9b57498448c4d6183f21ef2638c8b101bd286e6728f3b0562116c0ef84d88ef73f5c7f1845a8a2733942d38e4e87f7464451e43919a2645a206fc0df03fa0a3c14883fb0a26327c2438c7104ea257444e802f0aee0e443bd87490416286c9734c7181be0fec28981fd051e0a446388c9f97f620bc5e94c7181be144c243822f051e09d4625c9172681144e06f828f07f60a4408485d70fe2116406e9105147a14ac48b85128fe714ac08c43fb81be0a44147827507f6312c4ae87f3230d312e1fd80df05220a3c13a824b0fe7175c23092190fe21b2c04d90e705f238dc8b190d287f7037c148828f04b631c42eb8c4b0be61fcc3f883fa98e3037c12d85d705220a3c12592190fe21c0c1fdd03f08c20fea625cfd71f412b36125832920d9227665d823d15d921760fe82a70436097444e443390ba11242194a3fa432424c2bf921d229210b2497c0b5017a007216dcf77196d06de17c908681bf037c1258a4281bf037c566909301760a4c044827512320b6c0db88cda07e1e347fe906f1c3106de2308a3f119a24bc43d81b7035a2d9417c920485b70b6c0de8121027a122451e492f9896103c672892f045e40c49a04c4b9b6e27ba566c0df0526312c1258acc9897037c14980891232486448b8c4b18e1246690c9093123248fa638c9ef1f8e210451e8f852175312e90c9093006e3a0c03d8d41228a194c09080eb189608b41148ae506523b4c68591b4989733949588f3b20861fc4373911909612e1e7418b63a28a046c08e8dd6964b0bbc7bb8cbe95cb0284733906c925f39ac53c4831925e35844184a7999522bac64f8651008641ca51fcce508ba226465148e999ca030462591dd055920067bb8b628e130cdc4c746438432092a31fc86b10f512a63848ae4884308b41948228835f0d7c5c140ed83c6077c0e140df84ea037c07681ae842b2fec6c9810903ea18fa0d7d2db215a18e410a40ed852a037c07684210366069c0d784a88c7f1f8c22c44a9a12612a427cc24b06524812254d093095220020d7c0df052a03b43a181b31b2e33943de845d154206ba210c65d11fe33b210ad0a913dd03b606f807b247e03b20dcc24b066503b629591912622339a06fc295042a092c07684f908420ca414a926104ea424c76684b91a4223a40dc9205053e33943de8a3f01be2264638442186e2092c197914b06021bec8db82190c8612e425a80770c7e1bac6d5842120b513e60768215052a498427c832906ee424c76688e91eb513e6076821504960a5419782f906020ddc7ba864322b503b610a824b052a03b419484f9036604f409f81a71c2e3b3c51a44f9842a03b414a926106ee3504194824b09f228d6849822c89f30ca41258611043a0ac476681e320de0d6490c8e3681db0a5410a824b24c20cbc70c914b0602087c10c80ed0366)) (q (ReplayFast.packedGroup 6 0x1ebc214448b859e335a1dcca430771111e5598bc707822ef21dcc3b90665108e9668cd68823388400e43b98772011c8d2824a880b0bcc5d643c399da2f0c5998c7e877308fc11781af065e0bd417c8af519da2f0c63f836780422cca19fc5470be50b3e223881a85973d841bb42c39c0e2d2a157c21b0cc10ab627a888e83870b7c64141af95e6011a0d3c89919ad05562088a7881bf37a46f7848b1bcd011e06f804701db091403a4047808e01d406f40818daa3572023cdab010205543c48ddf0102011c07681bf05261bb2023c047010203b41498add051e037c038823f06ee194c1ac842320de0cba0d1cda106aa1b9438440ed810205543c4808901be011c0388081055a068c05d8b5b24460a546b180ed023e0b0c36541a3845e09d476640478102037c4c6823f045e055413a81af05ea0ca43c481a3052648e424387f310023ddc6198029008e081a0d1c27501be05541568081034e06bc7368a87002a08bc15781c300620a4483b8c2b009648644f781a30f1a07dc7ff82ce855f2a1c1178033078605120d3c22f14ea069a0d7c08101be055413a81af055e0dc43c4891921a62a1c164863e855f02040aa8789035e037c13a82af150e48644f782cd1081070e13a81c303450abe2f389ee835f020406f822f02aa09d453a81a705261e243658a751cda22e41fd41a78f12245c267408181be0abc07f807101d626340aa8275035e063c19f8081034e0b2c1dc82fb10ae49841b38c2a877342c4930817c85970b2c0be90b105f60e1e43589ee859707fc435883a834f0ca407d810301fe08bc02f85e5062604bc0df81a724a242c40af82fb05960ee41e142cb885e27f44f7876f0eda115c4fc4081835e0cfc1b8808124320b2a040c0df055e0cbc34181af045e055413a8313080a020441a817d243203ec081842f00be42c40a5838713f24cf481484c50a8b30544f94387a3963df44684081914225e40408ef10f821d241c344058a8a1c421dccba507721014686471181be0abc13a8155035e0cfc0d3871101f6040c1179251090e3ddc686471181f6040c07f80eb131a4984388476da3962cf4468471193de063c72a8c5106cf01f43888ba4867f06bc06f82af01f6040c07f806f00e20a54721833f013645a219fc089242906be06f82af01f6040c03881551cb606bc14783770eda0d9c448833f10ad224611f883513d642c417d80fb0206267c7ba83590dbe1b9c6ab8c15096a27ca1b3c76d035e037c1578071020603ec72d8155065e22441b3885691230ddc07d8103106a27ac1b38377051e3d023b6c1af06ee0abc06f876d11220cfe17d833f216122464f780df055e01c408180fb1cb621aa3b6c0df055e01c408180fb1cb627bc4358367a4323c8a0d7c0df055e01c407f810301f6396c15681550626022414a85d717460d9c194876d108206ba3b6c29501122c920d7c08901fe0a542eb8ba301f6017c3b691351cb206bc83783548edb094c21789f9239634fc3b68e7913d10d9e44880ff052a0224038832f216230ac130809b06cd1dbe4fa89fb0ede27c2448c07101fe040c07d8e5b17060ca44484b83852a02244f78841164b44e460482610591224619790b105f621044f742af8a8a0aba2f3ca87045e00cc0a289190bcd0abe4f782af01be2a1c448837112322e2443549199fd2227e0d981a71c29224606f827525b62a1c4f7822f006605142f3c487164a4d02157c0df14ea0abc1948a870a8a27bc48c886a855f0abc2a2c15522e10abe2a280df14ea08bc13a89ef22ea21ac157845b06820a4c06f8a75065e0bf444f86eb0df614e425c83fa855f245c1578c4a8a8b037c53a822f02aa09d48b8835f06ee133e7e38c4a855f31c465642ad9122037c11f85e7051e309c156804b1fd2079415786e902aa15141b88d210f120cbc8998803099e120425a8a3c923348641664545912205543c480df047e179c14782af0dce0ab40f1837706b22244613804b1fd207940ef86e30dd23f5c0aa82750a8a08bc44c84cf0902368a448c0df047e179c1478919055d179e06f823f0bce00c41488891184e2a1a2f3c0df02aa0a5412e825b0bce08fc3c4903f255a2e0a5c4d219059d29d66a08fe88bcf037c11f8fd7118a1dec53a845b1a42003400981030bcd2a1e0068d1894eb185c48c845b04ba302248ccc271ce10d9e5d28b8306ce36ca3f9cf77195d179e00b86e9052a0aac7a244e986be3292268c2fd06821baa24ac0e10855108e55d8377023a046c8bf83588787121c16d41a39036434a0aac15501be0f0c0d191b12446108c3718f1f0dce01449308b8d0d96446462643c382aa037c02890770846068c365432784ba22420d1c051238d05566d580df00ea08fc1938fe300e205540d192b725860144849926107620ecc9118ec90baa2e2453a90c322ba1bb20d1c32701be01d411f8fe302aa0144849926107620ecc91180dd1d9224640d18d3126a644aa0d1c4950a56380c6ff8db1078637a20aac0df00a201d4849926107620ecc22b841702aa068c69884b502fa47cc85841a3820603ec93080ff00e21fcc0be85e721c231120aac0df00ea13a41948103243203ec791805121260ec422b83b324c210bc0388313025e49447ec8bf90986134425881a309e6342c0aa89f889d3037c02890930762105c22b83b324c203ec08180ff00ea) (ReplayFast.packedGroup 6 0xd2c194851300b616845bf8acd20164aa47a583b48a270a5c125837304ea210410280eb1a520d7c9198d0e86e726844e086771c2e34d21a5c2a5052e0324080824b03f60cbc8a58643043e0c046eb8c4d0306367c37d8096868703e4375933106962332152c0c9020203e412581fb06e60a9402d8bdb01410a961b980c9020203e412581fb054a41bc6908bd304363cec1bd88df06863c1c97e8513201613b25e9c10101f20dec79281ab17a5215637388551e750dce064810101f2092c05c80b3051a1164672837316fe402c572437381920a3422c8ce5017609d408080f9049607ec07582a520de0ddc1b98ae1189a385c0c585091e112f6e71a837a97a7452c27c85550aae1c145ed8ad886e702ec1bb828d0a4e24f40c5879f1bad0a961258e1901d621ac56940c986e60a0c125829d17f610bc5e981f9020a1ef406482a50652349a152c20d1c32210415289fc97a70dcc141824b053a2fec5e98d931a3241bc1b78d290142483c3398f6522ba32ba694c0eb219246d268cc24b1c32301e42089988787149c362437384960f0c70c8c071a32036c59c8373067a348479d4d1984960f0c70c81b7159a4d5c68c4c07980e4c2c1bb43c39a520ca41e1824b10d6364c4cc8c7312f23c92694c3c31a52092a152c991134e0a944cd4d29934640444cc4d278df241bc84243c38786301c6888acd0d0609d43354d198d0619aa688d3290531343e2938f0887870cbc17a8e0f045e0f0a681d07f1bf6169a603c2991b262fec12581f51672490c41c89d501ae148c6cf8c070aaa481427c830112e61baa680c0b301760cbc61593051bad1b162848ce68d871b0c3628cf88d8333c43608cf299ab339c5b4840919d532be2848d8098e33a8c4df4c599e820cba628d28f0715312e71188ff13923822621d1f7251d16d66ba85b4980f27547a945059f8614125feca0d0bd6282a5f8c33d13812bfe0f1912f2411206607589c910a2206254bca83253242424f2c9c9195519064e08e370c82156c13783568b3316641d9452381ae3a320c9c52313ca064a04bc0970dd6177c85549719a022bfc1dd8d028ab315642a985be8b5b25c454b85ac97d34b641284b19811209dc6b191cf0582414a1f5cca7193a0fac65048199632363c40c8d6e97bf1c148e7855b1e4522ce375834f116515de2bb8dc096ff07ec02d801c8a1f35ac2878d88967f2d346e988191c152b3e6e48b3f103237d250ec9bd22362b3a4e1d0ed219509c604b834904e22e3a4a2d139128926861a489c086df270c1b74911a216414455a42c3a31641445d0420592220b0a034c2051d0a01a2386c70d18b1267620192b292e714e437d494d84963f5c6238704928f0284916824a86df0dbc4cc49459e463bcc50744e392ce23ec4a5894712d107b64a688fd12ea25cc0f689448133138c04c47118e221f3a15ac0a1056a3adc880457396fe2ff21c9c573072524fe49f84b4932b2f7c0844915933a26844ca80d5132114368178376858724542868a1c83870b0c0e182df16020f04688435d93520d747008e030d8236025efd0e50209226e2d8889a974b31346c941ed8c0e07b2168c1e722720b424e6d2b70a4d27164e284ff13992e26626810491132e240f78888973b32f467c8c850ee22f225c6c707197909961328263027a0dda5c5ce8f05fa48ca5c4c99711c92e0e1fb8cbc9197232c72b4acf959e26e25c0c40307da301a564c5770ada32ea238c01708e23ea233bcac90ced2dce10c8fd696ab2acc1798afc86df0dbc80e49a39c3221aa4cbc1f3245514c64ce8991134614c44cb4b3399da0b7c63f4b258e0e32da39ec73d17752c563838aec94333f6c275493d97160dda27bc4f71a7104b6295812d223124e601b8144926f4164980482986be360227bc82909ee2862284c509127224f427f8936926b4d3c29548d7a62224d446b49118a16145c48847099e561c244fe4af38a4e45648a34a8b9f26325a08ac1151af110461608410942f415450b4433951610ca56dd0671bf91426286850885a3025c1684a85918a4c6a41dc6df107529e600d8bf0838f071c5c0434b8bc20d2a53ac51d1f0528e6256865c93ab02ec66a497983c635ea155c5db055524ee0ff9126923307f48d348678dc2219a480c1fd1ae522e62ca8e26914307ec8d1418d8202063244bc0711aa9224656d9050911f1abc859487783f646ba43ac1db1f59215e2298ea890771b9c3f347398e722a1444b481ba5ee194c67f480183c207946c347f38faa066c0cc8b548a1f206458a44859c3a07221aec9a91202143c4d241c786ba0dac51c413d827e04f400e417b838e05ec0c084848fab2f7c693819716e51f0648f836913711e360fb8e42861b34f4186476f8a2648cc77a4405880a310a3b6d2a11eb90aae1558a8288971db4224844b10ed1db643a844d13a91d264318c5505611c4693787728e131c241748d448e13343c6a246d588d61b52330d3110a8d0b5e8b089fd05ae34a219bccff066e198236accff0cc30d7c31fd16113f9142628b85088bcf0e641ca851f039504566068de7022a2e743ea8dea8a8f2fa41798d8c899f011c1dc84f5099e1be42c091cd2126411c722934500120cac116893b049513d6230848a899f011c92684c5051e0a4c0d7829f1c61131602386dd262e4732096c017025a11d41ef442981c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aec69b87b30c32191408391590c4e088e2848b6a830b463c3408184833f02c46158a8e80bb017402d824106ea0dec05b80b1033e0ca411a8c4718563c948bf80db1e31067e02e837b03ea016c724824111be12e41ba817f033e0cbc2db85b90d221a6411190c51802460c13691f1156a104c2408a3c84470dec05881f51c92237c25c837502fe11647eb82230826073497f8c151d5e09ea209ca79221e3dd47298483182a20f2111c689266d067e72481f90e7a22e41ab88df097101764d1805b051a02ec0cf805d06521a4434c81d1044614ac2688413039a305498889f322c61eea268c2230a56040420990e3039a4bfc91a8c151d5e14244f98a3d169e19e2209c86b0a56494c4f94223897212d40e6893c80bb016c11a819f134609041468c27016602e413a822f065e30ac0e8917f00ba088c7e1835909023a1c16d422380b609041468c27033e02cc05c8235065e30ac0e8805d22fe21f462690ff128e358c4d18c47020234046eb919d082e1ff431384b9044621ac43389f283a302ec1bb419f8526016c4d1857704820a3461380bb016602e41ad822f01d607e439e84d10b6e16e419486910d324adc2a080f909e625141bb8a791eea14a424384b5127e118c0cf8b1b161e17f40e88834833f3dd405d809f0b4a1b9c1ac817310d6104c397819f13fd1cbe0f488d0833f067c397879d1d3227da268c05b046a02ec1978a3506ed017693c832f133e3ccc05d83770df624548bf84d100ba43ba51ac73d03f202cc05c8c2b051a09048bf887d189a358c87f87fd133e251a4d1ce4900b52686075898d998a2bd402191991d11245614680bb065e0ddc8bf835910fa07fc6264883962a313c104485986f245b4062808f221d1cf60fc80dd08ae0432246c6db07c10ef636f8f1e86af464413dd18b1479055639e89b8819311141de405b80b60324084412d93823c8c0bf86b117be0d5a071cef71c89032609680bb0bf207d402d824b1802043406480e30a0a41b44bc854b0aaa09dc9478e5f0fda47840aa40e38192016c09681f5021a30047e1824b017617e405b82f91632301a064c05b025a07d4600824b017617e40e0827b06522b340718e5f0fda0324435812b091a12dc51e427b825a0704125805b03ea300486280bb0bf20cbc1ba8e19060248ec37d826d13463dd427b827b13310d9e0478fbe867f10cc66b412d90b20d9c096805b04960be40958e1920de34841b785f9067e115488584b5182a29ca42cc12d049604ac17c805b1ee20d9c70c92b71a42216489d83c92452391421984b5182a0f944f94859849604b470c805b1a420d9c7af8f3b06be0a4422a90c913f510e66be8bf716210f262a5854f1f350d9e1bd812d00b608bc13a8f71049604ac70c8377256e34847af913b245210cc1b3910b0edd0d9e72283970a9a12cc7888526825b04b421c805b06de21041258367065e41bc6908859067f17e401c80c5251a023c5e9412d88722104044805b045e3dc4059824b1f8643140968643043e313481d833f040a4024673433f90823f0c91d8f1f0dbe0d541af83c9067e3f1c592433f893a0cfc78b854d23a104b6420832f256e41bc0968859a21627ba096c35506be081472289ef0a9a0efc6c0812d16fd10e61bd805b1f860a341bb927f1eea0d6474f86df0dce3c7c764893d0a1221ac21c8de8903331641bb436785ea08bc63a8aeb17720d9c656476fa58a368a39ec44913751c3682580468e0f1604023426d84da216437543f78bde29a2064c5f901d61fb44e48acf01920fdc59f44c587ce334219fc49d0739016e02d85f9067e131402d44d583e2234219fc05b0bf2135402d8293008e0a3c1258bfb1b261604335867d06520c0419f467d808e16041478a3500261fd42f9921906ee42ec93e466b8c86392c79d44d580b6135426285f88a27175c8e644d580b617e40fc8293008e2fec3de824b0b023d1c60781fb09aa13e42aa8ece89ab07ec0238581051e0cbc70c8221221e0dda1a5c32f0696135433e83ac86970cbc26a8271156e0c42165c9931376181c4df85eb05960d2a138c2fb04e113564cf815f04e309c40f34373922a266a1a5c4d513710b2e97c89b8854b19dc87a41858e1a4592071c54b0b0a3dcc90240c99b3236f202dc0c9020203e412581fb045e03ac02d84570182038c0c283290df20a9405b9029072e2634165821b25fa402c89c8c1503a2388c50142cb816e0e5c4c6818f08ae040407c80eb128a0b2c42091911c462c54383873c8597070479842a58df2115c0608c49054a0dec6908883251a206401c8e22854b400437c906f21bd0616071805b0192040412581fb065e452c10f8dd7219a4bd41258457018208bc0628039134646447118999141617bc5c640e381c6016c125868304ea115c060866a83070a3416540e3819202ec125805b08ae03040fd832f1c32452c321821f1bae31340c2818306ee0d7c14b88411b5a28042a6914c80b7032408080f9049607ec152834b0a260ca4690837300b62b340718abd1c6a0dbc0628039221a3f1c69889c91b22280a1b9cd21020203e41258459119a268405b8bd919ca0dcc3b74bd9a0de3d7413b8bd9180634a25e9c27717b2421c60349a186de34a2289c34b054a0324125832f1a32190c18082770d122e5c37d86ea86970a94064810101f2092c05d80b90166) (ReplayFast.packedGroup 6 0xa0c64f824b1c32099414443018bbe09ba144c221035e016c4d7836f1c46483c2b942658956342c1ae41398442016c0d780490506041c0448c9f0496030409c8e23135d04e66a0866517f6041c25284ab1fb60dbc09c422180b6364c5fd8049049607ec11087f504ca2ce2110c37b035f01240d78220850340cc14a422180b60a74024822123b201ec02d83711072365c14c907f0fad0886024805b17f6364c87b82210fea4414132c0d70279088602d829904960a0402486fb04421284293832f06ee15441808d131d1d0886140804900b60a6487b82890b0a01246a0824b00b62fec19782650442159474e83c28513129428683c28503012402d8bfb1b2607e40f380d721ee036409e8d61020e0d6c12582990a4630140608e5902720a044b987d685031bac18090de8273041c5fd84a5007649d4275893b0272280400c8b6b07e631e20e1c51709fe24a209cc0eb03862b4a02dc13900b6017638685f880b70a0409c90c51f86012402d8089006e01744518a1703ea02c40de8c0112764bf409e87e3239e04847ed82771c923d8c326405d809202ec14080370ca609046a0807b04ea04e4862822f1c920cbc2438311133e1b843748f1f00b90a0614085f9050204e438642818272016c0248281114606f405881f51e26022401b90c51802043450b87e31ac624ec09e8121152e3dec50c824b04ee03043f6899b138a0b62140c0490272016c01b80bb0ca609d4117824b052e0a041258fc3065e190c427932f1d9210cc0608d05165a27ba140c07b090e00dc3298fc30e7a3af478f80c10dbe0d54841835f0a9a11541df83990f1e282a09cc05b0112012401b80f902022e1c43a81e701624992096c9c919d5016e02481bb170e06ec4518e83023604746a0805b0482245202ed051122248a42198da280b706ec74188a3065e0a4c13a8121045e092c32180eb15ca2cb44c6404980b601243488699087e016c02486990d220ca402e8241027204b48f6825e825b16dc7248281025a3f0c862828903ea460c3f18ab5068710cc8f08d7885130dbc6558e87139104b607c810108b23f5c12f812d1082266413b91cf0d1222ca140ce490b6e07e439e854104be40a40d68fab06ad097e1b78ca48273017402d80490b7216dc194868304824a2c14e80bb052e39242bb813905023f0c1448ab52306077c12f83491056305425a89f3148e14ac330425f84ea3f5c12d825f08660d7c31483e517ca10e2144c91719490a0672486990d22022422c8fd70512107475d809705010a2622c810101f202ec0448ee306861ebc7dd89351ed612e4284847f182a27cc52385468273016c0248e4901761a6434883290b7216dc341805d048207e439e92b70a8203e41448fe304b6097c09c86e7138219146958aa685131a64348894506920a2404b43498d3202244278ebb050334ec2ef9082827309d4117825b06be27047e3884113de25c447481392089012602d82810092311c8d440498502012402e82cb852a144c023428180ba012414e80f5850643244cc40c981ba3f5c1b3404980b6311c724805d048208bc07a80c9235201247e190c5142e0a044a68277133205541f2428188662a9c9728ab50edd0126197805b188e03248d480f5009213cc93c809f00ba090407c8101082611647eb894d04ee301c17d8dd71ffe05cc87c89af1332264c4dd89bd143a181c15087c083471bdc4ec40c981ea012402d8e4900ba02ec02381a321924a4c4f780c9199909c691985268347017404480b91a0103d6024805b188e392402e8241045e03ac0fc873d01ea46a42bb832f05021c1406d834b04e221040d14281988e46a439e8ddb24f2392461390f1209209dc19781f901f214e41a68c06834746448c5888281eb07e402d8c4724f2017404482410172011c14b832f01ea3f0c0868e3b01b2068c84140f5816602e4615873d03f203e41a4404980ba016c623828123523924120831305963f0c07a923b06de01244a68ddb0fb501267e180f506de09dc02442cb80ba016c623828123520904217848108b23f5c4a682770595120608080f900b6311c14091a924f20174120873d065e104c240870504e23f8c373914f1ff1120693c8c472352104c197810101f2392413b8c0705f63ffc800836f154e3ef44d74413820203e43c98b8f04ee301a140c05b00ba392402382970176311c14084130972432446b89ef019237a2209cfc3017202240fc8ebd238a043484186df01b20d54208832e8503016c02e8e49008e0a5c05c80bb0166311c93c8089048203e4080841308b21bec7eb9083065e30ac7fc8dd7152a2e2c04b82810a12219c26f8a471b01104e08080f900b601747248047052e02e40598c4724f20224120873d065e30ac1a4cdd708262a541a48c4d133e251c87f44139b5a2e3c9718fe287c346445e18ced05e62c92024c4b900910d1614c930b04c2096c93f8619266d09b614c8d9306ee07d459c88391b3e148c75d405d80b601746c98bfb04da3c941bd81df01b203740e28995154e147c74d835684db016c02e8aad1b260a6413681f5167220e44ea80d70a4609cc6cf8a9a84db016c02e8109155a0a64637842f1b2609042d2831306ee4c2c1a2825b04c609b41979025062216ec331857d082643e443589fd07c227e2209c299020e4722136c05b02122ab412085b70d22)) (q (ReplayFast.packedGroup 6 0x48c206ac6e91b864cb2064c0dd00ea02941228add2186042c0fa80c901aa4a2403a80a50192006c00b80c7245248c4955819308f24aa20c9cec901ba042c0fa8d3707a6064a06ac01b0b721a3434980d51d9218cc8fb8d3681ab006c7ad87ae819301d40648c0901aa2d9a130c299251609841bb40d587ae496a064d26116cd0296623925b01aa01d412180c7019211647eb810301f603fc052823524f201bc038824505320adc20c809b0b4e00747e985931a050ade64c8b5f07ea323a06ac0750192040c07d80ff014a2b0c11a806f00e2290c14c838b0136169c00e8e3318563f4a064cc4724b603241a28074819302940638075048601c412285a50192037491180d5223a10ac37485ff056e371c187809121850ade2998319056e0c7a06ac0a50192488c03a82431fae031c12285a500be0e7c7b690f9213614cc1e5831881930294561823500ea090c122807500de035414c80f701fa032414c40d5a3ca01d403780f701fa032662689131c6502965618c47018e01d4121806f048a08bc8d480d501920a7c7eb80db1fc62abc21991091982336c61c8c9119663374052802f05d21d2c41340c981aa311c8d48ac3018e01d412182bf068610cc8c98f5d01922e6a1a1d29522290afe06a80c702aa335a06acc4723522b0c16540c7818e311c92d80d4851338cc71440d585120d0c063c289158601d412285b9018e07f406a85d71bca1fc481640d588ae03fc8e440c78df201d42dc85b70512115c6298ac301fe10bc1228243184e345c15f834922d21be43d180c7240e0d2c4d889af132626ac06a89b4869747c40ac90a10ce649ac81643498bf231ca15fc075051203fc14c85b920b22b0c8b44289a56e0a249518ac3057e311c947834923522e6a1a4d25b05310a2695b834900ea2b0c0598091048a311c8d482891a2a202a1a4c0750692302495b8234869301d41a4807100fe03121a4c0f703f20d2415f829701760ddc1de8ae086930d2c92d42bf86920afc2bc9286857f4adc15f434ba56e311a1a4d2b70b8608d41a482450486005c62381f91d8609cc7aa88f4857f2b0c15f9048869301c46b18c09011e4a8a1a2c24519250a262e18c4706860d1413a8ac300e201fc0628f37011e0a221a2c27503f24a8c7618a8318e50d0e07f8ac307160afe2e18235188e0afc165c0ff1e690afe947806f25463a4c0fc82450486244c71985608513410463042718b2a49c2136c6990b850996014820680db008c036422385c20afa110d2b9262908560e1892c835f320c11e8ae6830b17c41fb411da01e2e32083ccbf15fa0f1c67b405b91a628245068a0707462812024c05b02120124083805b023a04ee05d85f8823b00dc332870d0189016e02d8049020e04ec08e8089030a0b2c2fc418581f204045c381a51caa348c125411d8092016c083811d027716e4348869920d646dc02385f6823b012408381a90bf2016c194828f17f6364c125866b0cf9041e02d8329009204742dc86910732041c0848fc3218a4adc01b813b011206140fa8c010fea02ec058810d0fc62f4449d8a97086609dc6828372830b00dc2dc85b70482199403d8d41018a194c14b81af069104ee0848037256e06ec74086a50cca01ec06288ab051a24f2083c04900b604742dc86990d2216dc1208329045e10bc083818517f6364c141829d04be07d459c87f5132a1ef43f180d7027647c41b9822121224a6c1558f971c6d061604483990aee03ac01b80f902022e1c05d80b1037a06946eb8e551a2e17f449c8fd71c36121c465864117be06149ad8bdd18061f6a083c05b009206a408381f5037e409c4ca410786f6016c024807b023a06a434886650d32090414c933721ee176c69b85b70f661b9c5fd85b904da0d1498581070c8a2bcc2398222835306ec5c3411d835204241328215023a07d40d480490176069486287e3255e442c1a14265823a06a402481bb021108560d4810900b604740d481f506523004282854b1cbd04760d4805b00920994084811d006e194c95b821504e2442c1af84551489085603d88ab1d0504761948665006e0314741811d0ca60852132c1a90212016c0d4804900f64adc255906f094a00ec0a0811d09da142432986650652031410a83551051085614688188353012402d832904ca0a241a581f50f7a0d5c1ae82152436041c814874315c607d432c86f920de409c34d81a90cde38dc94d83550ae609f4601435d86ae0d2c132804924ea07d45fd81c886af099402d8049037e409c0fa834b13290d3603587bf15a10d2e13281f5009200dc07c8875016206ec72a8089003a0c4670b824a851309940fa80bb132a099405d829d04ca016c02481bf204d099602d832900920994144831120de0dbc1a5910d13c90d2e0448d4100f603ac252803b095639140a0865321fa152c955850907660b64287431184ca0dea144cb8700f607e408386f92436345c1bd836f0956146432c857284cb01245c3829d00922e1c125805b04ea01246a08329045e3444836822d0a960e6471189a0835f036c7f184771509068e37a81a2827313544fc405b8092016c09c906b035e011c74b91688443284c68541af809204e402d906b1e6904e602d8109035e17e4110813900b6012410a807a8443012409c91d900b606bc083824b0182312a09cc139044202240d7805b0092) (ReplayFast.packedGroup 6 0x5d415e862d0226126c016837d019e0cec2e6873b0332163c2c387b6833300fc04186fc819f19a40a78113005a0df43b4876b0ece1d8c3f081d90f721c7c34580cf0b0e186c2e482a30c19065633f8199032a2eaa33fcb85032e362a33ec90d12ed19e66ad8d7e8b1f1c2c3f4868a87270e4c42f434d8782010c1a6437f86fe163a336c025078e17bc84f439da62612741ce800b001a2b52335c1bd16c6305a2f4cb631c2100167318005203101a695485e880030004034466581fe11ee23d8fe88cc723dc802466185563ca215ac0e7056911c6006847087af1ba41eb4659865201d20c3c187222d19364cb88888c83042c3b044f989f20942186d0bf061917662ec87b28c6b00dc45b40d581aa2c1a314d261147d17f656682508bcf2a9c42d45d783ea38d22e8c8c50e91121604484848b83397c2f344cb8af63b62263c4cb14710cde0fc851923cd0b5e14e810b05290a460fc80470522032402442918df208ec2a041298df21a8c467925c821717e49a385d70be6496c38383a3268e042c09485d70be61c1c92d86a10a42094414881f9020a473490c87bd051e07f416b8e25193e174478183231a8e258216bc6a1064617ec644410b814a17e48d285c1008e01d40378129051e0a440fc93470bae07f48499219021603ec16b83bd244a147c7cf42d7814a1a8403a8071066e096c42e82d6866f0294350806f00e207f45d1822d03ce21dc1818336821701d4037807103f23c7c761810b21861b8411680d7105e44ca1c8c049065504a69a38129072202948d285f9051e1c342e086a1212623d405286a10e12029403a8f7107ca10e4845804f04ea131c82f8ae51cde368440144c78f123b321c8c1290bf20a440844129a68e175c2fc85f324b61c1c0948533093104a61c885f9051e175c2f98707268e496c35091cd243207f403a807100de040c07d85c108b217f43d080a10252131c372867f216241b439283bd13d60b5e1af86d505ad0e462eb85f9239a0a441c846279a424a2474d80468bfb1164081806f00e207f404d8a11185623d2094c10300e207f405085fd216241f42668ba3025239022fec1fd0bfa057c12e906c8bf70db44b645f78e0e17ca2fac7f30faa2dec0ca8be28ba32b7c28d8f9d15c5170602383f68b67174430c4331939e0cc2283c665127513f636e8046887b121c77c42ad8e7210f428384fd055a2a242208a9889573a7472b43a7806a12aa10bc3c102d708f4021802300da081c7448f93090607bc39f86f302d60e9a0a4cebb046101ae11b858b0082008c304873f0e96085c3a087010e8e1c3c2b683c70b8201ac2d984130de605222efd07720d2012c0268a148aef15dc4a44593a17a3c6c2dd45778d7e1b0c360456391a207bc3bf4561880632722a3c697065d14fe83b8365809e0fda1a5c6e30dd217ea180c1f906963cc2155c0db056d071e0e389ff18060d944f6409381260aac1808eba884b109415584268a670124128452380920cca289c1fb2272144c4c48b8e8a1f2ddc287451383f644e4181929f0039143e6a1895116f11056287841511f1143e09889568a0b3ec477e44e78b862d1a26fc3e50b2e212a26ac49b184913462bf91d5216a46ec2fa44ab80a201ca121c24300e9120e2b6823d0ca20f0478044818ada08f41e0804300d911ee6a0804b001221d40d88e1486db23ec1b6895288f333d457d8711199111de05d810888e727b47ab89f6887f238c6ea89f2887310bc2199223059d10a60448c9e88270104119806c856b0ad472743f18cda2e045fa83f117dd0ffe1978d9d06650fde124807487e702249798e2c87cb08bc03a852087af07946b343d393fa22fc4d3899b13220cb443943cb80920ffc19943c383163dd43cf81e6877f4b5c6eb43bd82fa01d21dbcd1519250e8e350898086e7072c584890286bb07348178fea86af0e0c3664161a40e05821a5c4dd16050d2622d853e8687191c350433f879e3ce2196c0cb0c0e215a18fc6ef0bd6353a18cc38f196d0c3e03a8230858f0dc47a942bf80de01d215bc0750219064e0de8b86830703e443a8dd681ab003c00d81448193469402340c7917e25044cd8991134e29b44d240a580ea01c405285b91c8a01d405285b9018e416416580c8818f032407f838b01aa01d406380c908b203fc05285b900de01c493091490bf21e8414a9231100242c470e929c81ab01d4038806f048602942db85b90192031c22c818301fe03541c5418384e2344c0fe87a11db2026c2f08f05114a169c00e8de50d620b1c23d40d5a4322462064c0c9018e0cfa064c075014a16e42db824300de01c47eb80dd019203f406a868d0326005c00d900b1f5248c498e842b0ab618d431c818302fa2d6c42787f115b20edc13b89ae8307006c06e931d0c6a156c3f88c491202060c14b4193814a035406480fd00ea16e42db80c700de01c40c98c091d263cfc62692fd011a484c04783d7085222443738edd1d4218e42e5835f10b20faa0c9c0c901121a9403a81ff048a20d41968be081ab01d412280a50b6e032406a82b700e201bc07e8193003a157c2dc928905ca48a4764923125860afc44884e71d3d0afe04485630abe07f426681e106b20afc0e08e3f1ce90afe1bb8088856f07fc6048193a512484a06ac07501ba01bc06480fd002e402c05280710b72006c06a92292552))) (q (q (ReplayFast.packedGroup 6 0x4145b480db188616cc66783f519d51bf62c886e30dd2441c1be8e9a8df7106422c46f5a3ce3f2494445d9871617645b346bba0ce013435d46f3a48a18dc58645158a2a339a372c98f0655166637286730b3101de23684c300ee149a36ac04b08591b4614e82a28d9b4324360886a8d870dec15146c186ee4c2c1bd46bf9d3e0d4a35ece59052e3e1a35dc04b151d1ac60ff90b101f6040c4f58b8e837338640dc42fd85fa0c1412346a581fe335a2dfc57b158a16fa351c41d07591a6e14f880718a91a2e1718c948d030924128804f21bd19fe63981bb04ed19b697281bb202119a63348cdb170633c2334d30d07f23aca328cbbb177e0fb45e4431192762e7a074c80310d5009e0138bc2812b0c44773914b03ce025407442a7854e2282319c86b05f22eda313d00b182914563138a7f125614545384627a66a1b4453b435386a6211a30dc57b227d18369278cee8bdf03fc6b245cfa4c2424c558857b214a173c2b24411882e014420845d78a3606040fb81c48b9f174c73045c9850e19422aec6f90b9d104622c92770a722b021a9c99d0e9a36d2149c0630ade1c5c0b441279b4e269c2f88a1e812702943de92c880af029436e8047048e0a4c05980bb017240f4093810b19de165c852857922923cec116905900ae024c7e188cd0b921be41a9835e81271b746eb80930ab9049e2cb90a50112011c08580a50af240ac4218c2b043e19d4558856524ae00748db8e610baa104440181271f0a1be45728bed0775172669280a51f7a28822dacfd11b3a31321f5c1c707d5113e36f8ad8877b191c90d43698a062a9a0acc15918990106020810c85d7175c59c42538092091a10ec6ef0ff508066d78033006e04120b6c0a50092170a0a1c80713c2050c0b6807b0f9a295c4f9865d14b2192c610416d828605b44d98a57087e036c52a89f3220a01d40528a3d076a16ac32e8a590c96354a0b6c27514ae29544f9865d14b2192c2f69130828727cc0a189b302da247403d87cd06d20dec5f3416d828626cc52a89f302da294c37c8a3d14b211141b592811496181476385b482db050c4d989f302da08044b0416d94aa28f422788e30dee14b40fa80db02da094c02f8f071672185c7eb8ce5157a02dc10e821b021617bc62283b31ef61d42129cb571cf2293c8518a2282db28f44718313062e288c8518b730b3a293c84e8a4a8287036c52a89f311c6094c52986f70b9210bc51e8e7d0f521f0c0a1891d017644140fa8b1d00be01d40378071077a28c46d78f6703ce29643ad84f302961aac7e28edf05d63c9a0a1c8e314aa1bdc73e87ab0e523654511816d12c20864194814282db019c190816c8b93295406d8b5b00f61f345298a3d089e3032129c253256d0f3e06d80c1075e3f8c557825b1a5629f2129c6f903f2150422b80db09e6094c91f862702160ac2129ca3d0df2295452c81e90dde094c1d78c271e760f3c0528e9b0ea10f3e70285af12c22d0411f8ed684a7292c129825b1cb228c46f08e39079e24742dad15514a116c62f68ec08b1f3bfc86f856518aa178a2c3cc8705be203a2b8c89300e5149617c92fe892715d4249406180c22382184c2510af6384c2b8857b03fa197468d86930b6e34dc319863905521c1484191ad109e0a3491981db03c205fc123830920da08b400483bb1fca39321ddc8310a4a36046d88b451b960eec48b45718af643642df4447888e2ef45e38ab3008605aa2b7c1ef1f0115ae584827d120509a61348f8c86c70d8c63889028a0b2d842038c9c89ab17144a544d198aa3cea24dd10b172a2ad2246c89b0b622572212c54d0af23e2414143c7a5aa01d2150c2a10b56113c246432780160c9a1dac8c501b644147a8807102fa032419790b122be30aa0a1c14301b623147e78219122609747f18c0905510e4e83b829486fb1a8c2dc90b6864f005c19342af855e3ab21b9c3130d3d0d4607d807e858300341608b9e85470a0c1b94285882e1d4a135c04709a1095e0f1841b17d908e67fd8f5d0849088e05092ab16fd08262be8b9483d329642f58a5483b3096c1a881e30a09066e34b910881272ad448b405592f625ba020c04104ea464c5c880db01ee4ce402a8247012601242ad8f2c80ab09d48c98b9100824ce40f289790482015492b8c4680ab036c13a91931722035c4bc8f5d04d6036407c826900724122020c27523262e442aa80f701ba010402a91888083010c06d80f704ea464c7ae80f900822bec57883e715dd010e2b8856d19e9010607c91930082010c0cd8cda8087036c13a80d704d603dc07c80eb050a0764651833d008631ec61c91810cda0b7412b8cb3178206ec93141d9804603ac30e909f01b609d47ae804307ce30da021cb910aaa036c0ef81e30cc214cc27c908e8083035c06d80f701b209d48c981e91722155413580dd01f2077c67a8cd9050a32a419e81d9008601046638c3f076a1984732908f0a6507a611787b1230d076664180eb04120fe460e82df197606ec03d84af19ed066e13a919301b63d7407c9049007233ac13a80db1eba035c14283fd07ce031466881c1194106662c58356832b0104012856b0b160f1c2da4175814a035c03a80d11811044e0ca8beb16b2066c61140cf895e1972016c239102d00862b7862d00420e4c26a917d0d7a1aec3b987750ee22f340f4875d0446) (ReplayFast.packedGroup 6 0x393c11640018afa3914007802700ee097c37c83950b6e42dc2ad83b100020e6472484370996398414c928306ea0a8a1d8c57d1c8a003c1d88df685d7009c2be9047048d0826013857d072a01dc12f86f920523914007800b237e082499c88a71bca40b421b907523ce345c2fd81dd03be1854216831507be1434692425f8afa39140058e490b4a118422c80c701ba097c1049339114e1e841ef82eb1f2a0e641ca84610b46138a175c57d004e097c45390471095097e230845901ba031c03b8027000215f41ca8e45001e00248238e490b6e097c8828d9317f60a6426582eb0956169c3da905108de2ed42b242eb88c20a6416b90471b26116406e9105072a3914004849d16160b941d987a11e0a19bc360864484bf118422c80010afa392412f80dd208e0e6459c86c284bf01dc2be8395093a10dc34180270002392472290470732097c137c1851851097e0038e091a9a307c2498df8842b1b0c0e5d123039501de10a8027800215f4722800b072a0e6472480270b76155c32d816d08c2116c13780770d9a241a03bc0270afa392400085bb0aaa155c2c891f90ef6196c0b684611c8a002c03b825f05324b048f58539092e0e6443589ff0a2e339a137c5bb0aaa175c60783df03c6164a12fce490afa0e641ca8e45004e16ec2ab8591000215548fc877b0cb605b42308077001609bc12f8c7310d60f4a12fcf3323e901de013857d1c9200042dd85570cb605b42308399053a17041b78cab2192049a013c0770d2e15f41ca9047004e0124230902902930dec12f40278afa2d9403b869700023914006800b072a411c1cc8e49237e4ce40a4877b04de0bac151849d004d0bae63986970d06121c41d819a80ef09d434b8683000215f41ca84871c8a002c1cc8e49053a0a6403b8ebb0762118481486c1033501de37392c116ca1dea000caad000215f41cc8077072a0dcc6108e45001e48645588487003e00348e6924d0bf2311c3da82750d0640b433a82cd163e2f5a03bc57d072a0e640008e45001e486400490471c9216548288aa7083e16ec2b28673236e1be42fc84611b260b5c1758ff7099a01dc2848c1a842b15f482391e2800300042be8e4524320e541b98487001a411c72491cd155a49342fc9093188e09d43418215205a19d41668b01175e2d2a10ad0471c8a003c1ca846108b2364c5fd8edb111e14242938b448423059c6a440018a0215f41ca8373090e3914004904707320854179857504221d1c3918a67239a2ab481985f9188e174c123827513ae0004075859f88c2116c81686f919ca19d486f4575845e08cc4538c3c8a0315d410ac37319d9080e3f386ea83874af44c5851112fd02160428501042902160e18a7a807f00fc04282028a2b07d47b344eda08e152c82f4485a05e41fc57f84ea883b43fc0abc15717491066350836f103618fa1f5c57904a102fe01c80c3017e1b7494543cf9ff62a7a050c0a1048d0eee2ce8d9c871323642f588da82bb1334264815d154d0d9601a836500e50dce90c85ce864f0c9c95643318bf22792017c62d005e0e22112c12719d504d609a822511690c2619889c685a34b3c4b6422983ea3e8c04492fd039604fc2424225826604dc4694135826604d448441ed80ea2be20cdd0d51785061e11291aa825b078487182d120c9031e0cd80f9076208d42c880a508b2107411491852316031c882812c818f08d40cd80c708b2185c114841d07622e1c0c380a5231646340f64187846a116420e81870762029413a83ba8453031c0c3870e818f066c1b98309030e040411a8591014a116430b83cf0d12031c0248c92818f08a42cf80091bba3c4c13b90c9018d0f3e0cd8df3030e0ec4052827501762e1c1ddd18b25b50dce2c8918500ae0d2a184c1870dd21b8c1b983b10b2242940cd8bb305e1066e1d882350b220c248528f0b033643c2184c0a5030e0ec411a8591251201248c28459033710641c54187846a061c3078458830f029437386e30b7e44247b7857b046a16443748ea10aca18dc0cd8201030e1bec2e5420180f607d4100419b81ba036c61841878b22029437386e30b7e44247b7857b0aca18e4750819b076208d40c38bb301f20c241dd910515b22b5c1f543bba212029437386e30b7e3dbc2c882350762066c75082471be6462c28a41878aca18dc31c8ea10dc61b9c5fd8d93248613b433d86a307760dec1bb81871dba2aa459a87d6876308d40529107237e0ec40cd8f6f237e116430786fc876302948df91070dc61ba430c4235814a07e437a85b303f2115c2c886e307621c2405d8701046a030438789c3079e1502387c0a504a51c0602b9184846b16cc38480b3017203e41d881f908ae164437480a50e224a2411a85c324f243c480d8247053e086c3878e550e011c462d9870901f2115c05d83b103f20294024816d0ab23c744e18159053e1c3c72a8e828e1f07e4385814325d64c52385c48715391c261d881f908ae1b8c37480a50f7a270c878861980921a7a1d8c0a50b6644240cd86e70dc616fc863859108ae07e42a083b10af6452430c80f90b6a1c168c58a21192518662c880a50c311c0662686198f7a43cc30c4159a3e2364c0ae815887631b8c1d883ad14fa004c24f8ed125491bd688391bf0dea1a5c02445b38696115c2c880a50b66392486b82f08b6707e422b86e30dd2)) (q (ReplayFast.packedGroup 6 0xc1e73d8037003e00ec0068f1d269a0c1c263881e860f0a944a941b386e640b200fc1b3007600cc00f8dbf231615e4453884b12b906ce019801f048e40f41b985970af2478c01d80370012496c90c9033052a06cc677822d1c6e462c95882a50b3e21ec66b41b3806615e48f1914920b20dcc01d8037001219d481683070212364c4ca87b5036621148284307806615e48f18247207a40cc1b980090b3e122a170c59d0639007e01d80331742002c00f8037007600cc13a82e10a4209444aa8033006e0c1c66b810910de11344ba4307807600dc183811905d20e14256923e860f00ec019801f00164b2c2ea8aa1081e2b2417482070e7e1bfc18387f115f90c1e18387f119ed0c1e1d287f119950b862908ae9192e182439f88f3105a1bfc9658aa124da323215bc1bf0076207a152c31b19f90a8e9a682898ab6125a141c6f90b7239847d7427d837e207a112cd210c1e184c750420180f607d46d741e19a42183c3098ea10735073e91484328393107442441a38caa1ebc730419f845e0f82010c2e10041067672a8d2f181204120cbc68b194d015621782b701ba01520c8c5eb0dde192c0cb87e50c3e1b5c0c841978c961b6c36c87df0d0d064676286c8831310bc7ac830882eb100c57d415fa4f23cb20aac633080905062138f210855044e5f382e719f5014602886d4821f12a43e740f58c421c746ac40f1826a23b2040c07b22a5017e02f807f8bf20614675405f810201fc2fc815501e203d4460822500ea029406881f1137640d43d487c30dee02944df92f90bd6017c17183430d9d017e02f8d4281eb01fc4dc40f1876e0206078807f02aa335c03f808101e205541898075133220844dc88c10346017e02f8f7d167a052c09890b102fa240a078c081065e35c403f85f900ea01c407880f5028103c603f85f91ef201d403880f1086644547d9880d01ee067c65140f180ea01bc03880dd102203c2040c5f90102044c087815f1502336a0afc07f22c5043e03f85f902be043c6754141828210cc06e8fd720220d9c8c9415f822602042fc8443030a336a0a0d11520263182089c0810cb20c4c03f81550bf2336c0aa805f021e198c0a0814f1355020603a831300fe17e4038805f085e03fc07d810301ea2084089808102fa42c40a589b90283472c7be88c08227044c79a86571c89044e7e08f3481eb03fc636408d85be3212040c5f917f20dec07a407f80fe02342fc807b014a0dbc1bd8be7072a22bc07f828280ff02340fc807f01f62fe407f85f906f60a8c04685f900fe03fc1bd8283120607e407d8bf906de2f9c22b8519022604c4040407f811a01fc0fc85f9014a01d403892b706de0dec1978455247614640a088a3018a495404782fb04ee1ffc4d34141a26a0a0c4818113134e276c4ec819d13a502361d8807f03f201d40378071226a0d4404682011f82175c3c681cb1e4a0504194815f0cba064423f8c1502e905067e08201226a01fc2fc80a5065e050486c868f16a21bcc23e81750c1645c44e441759f82029426d414180fe0cbc7e0820103f201d403780a5243643d423f886b0a89023603a806f0a3e08a4814835100fe35c40fc832f06ea1ff42a086df15b21db4980407f80fe050489a8075014a0344046817d0bf201c48e483972052303c649866d1a2905061d8808d80fe01d4038901306f60dbc03a807103f201fc0a08be70bf202340ba41418ca6396c0a0811b03c6036c54b41758506240a046c12f00fe44d472c837b06de17e403a8071010204c42b986631c8a160c6c84081824e32aa03fc075014a03440fc85f900de01c4046913500fe0dbc1bd827d120602040f081e313a206247ec8be7022604c409387351aed044e46488c71185020603f808d0bf20dec13e836f066244d403a80a501a201c408981751576225c9518be7115e15ac2088519010248dc1ec411380fe0dec2fc80a5002e044c0e481cf01f6146403d8394822701fc04685f906f609f4481836f03f248ec07d8bf917ce044c2fa819705aa049a0e7c08d226a0f6c2fc807f06f609f40e480fb139a345428741c980fe0dec1b78331011a44d40fc80a500ea01c40f38b0f0832020203fc08d226a01d405280d103f217e4037807102fa01fc07d90b103920dd40e782011f8214542eb8539054a225c69e8ae11dc20a22152c41107a6045c18382a4839f07e40468075014a03440be807f01f607241ba91350bf201bc038851f181e073c44b83d30682107c87e84a5103d107e2fc807500e20f6491b881e87a70dd48eb8ad883933e7c28f81c8839f147c7f0408d80ea029406881f900de03fc07b83d3011a147c97e8543045244e4227408d81fe0f4c95b81f9014a01d4038836f06f6228c0629255011a073c198841f162e2dbc2618fab115a12d220fc37b083339142c1841887a703dc07f80a50bf208041d8837b07290ec607f807e872b0dbc5f3845511e10bae60480f72271065e07d80ff020644e4684819716e10ac672e8c9284bf1a6c158420986be341a049d08f07b1009e719832f16ea3ac46964001804e15f48238001114e212c104400180ee097c37c857d072a009c722800f208e39242db90b70ab60ec4175800103f23cc45fd8093086e3b52000c57d1c8a003c013807704be1be41ca85b7216e156c1d882eb0012116c00082e50d3e167c90385991e0a) (ReplayFast.packedGroup 6 0x6ec04481a5006e03b41df833301b606f406f40ed837a036c19980b101bf409c23040db99ae4abc06d807501be02ec09040dfa55e0b3a06dc037036206940de81bb255e036c06f82cf1f4602241148d6300de140c1ff81410865037e95781b101da335c0a280bb01bd051666b8037037606c40de80db1f464abc04481450c6a226424a843904720d2c13b844a828b02d4047844b0bf219fa090c1b101bf04ec020818881b706c401b816b05b2037c34880370362036c95781bb01124334090908d0656035421082a719ca198401941218d223ee42cb86e481bf051406d82d9006e3ee406f81210aae3bec2a58075037606f4709849b0912342c501416b83ca36ba090c671255e06ec0de81a5036200dc090816b03ca0ea40d3416b806e4134585412181120b6c5e840df834a06ec01b8fb9028a06f40d880db01be02ec2fc82ab00ea1df48e7918704ee15da06fc1b1034a036c95780df0efa46ac21140df828a0b6469081b1034a036c01b8fb9255e06ec0de812101ce226468280de8243079c59482b281bf218c09080df13e505160d880db05b24abc01b90d90d1e36bc846832b01aa198421080e70065036e16c81b1006e36bc3a18145055a436434b80db150e0b640d880371b5e1d0c0dd82ad21b21a5c06d8647209a051495492af025e0c4c1a180e71d6a391c44c826b2216465c6e28d79167637ac8ef816a86870b640d882ad21b21a5c0d284f881b706ec04481a503620f1c06d84f8855b1d0c0dd8089055a0f1c02442ad806e06ec7dc92af19ae0ab4685887e855b335c16c8037209a06ec0d88daf211a3ee495781bd034a12241a1854920de38fc15680e70bfa348413e4343848a0e9c652906f06aa38fc0e382ad079e0e4a16cc037209a00dc7dc92af037606f419982d90cba342c4f9888101bd0b663a181bb01120f1c32e8048855b0ab416c8a2c8663123c59040e5955603945a641cf885e073a18dc6b521f50c260528460860f09d421242378bee17e20cac23703290c1646284d085b7077416d42c3824a0b0a15fc2bf0d750b0600b82c08037006c23842eb8a263c8a0b0c1610dd50b6e0f283f285ab1be42f34183806e060a101ca0f060a080a164cc211a3a0b542c342c7983246aa161c4c3144a47ca15bc50b22410aa63e285eb0c410a266a0801f0a0d0106020810884fb10bc2199229059d092680683b90bf10876806853283ff105c22c809924ee14ec29c8503158103f62f5821c81ef03dc059805e81ef078407f824900ea078418980a501a200c4037801d01fa03fc07b8fd1181607fc8964249944e28840ffc44519ad078603a803103c2024456d80f700de03fc07e8c9303fe09f45fc824884fb0244062870d201631342af855320c2391433441ff81fa07fc175424983c22b6c04880750062031413a8c93047e4ab407f870d014a08bc13e8cd700860aa41248bb118d6315c631802b02e21874232873f0eae0a2462e4249808600c415b8c41175a30b461d802b02e2119439f8c350f220fe4124921118650ade021858b178605c415b873f18fa32141ab83f91a3a40dc63b42b78b1602440b8873f0f220adc67183830c621cec2e383df09a642bc24384911f8232f215bc1710e7e1e44015858b08ca17341fc82b7196a0e0c83842b780620e5c6628cdf090e0922154c043183a33d46348c3f190633845e390390b9a18c439f837f0f22331c12484871f82476a144c791049109f6146932e8493413c85784bb09a64bc482f41e180ea0d140f0414d829a0e4a0f0cce920d2078412486a507c603fc1449048849309f403a8249047e323a124c0750b4a0924669828989fa17e213ec0ff03c245cc66b41e1999e078483480ff07ce335a0f0c27d0b4a01d41d384ed1cbe154c2a58b5101fe03f47648c9318220784197427d999e41a407f911d0dba373c36e80ff21a237b213cc29f1e91016e24f92a480770b9c609403388be069a00fc01f00b64bec01b827d053a00ec13c80331b2e207a13cc05b0666007a019c05b0512007c01b827d04ea00cc01d800d0012090493c934d055209e416142a9890e00ec16d4289807609d4019828900f6121c151428984fa0a22151cba114de0b6a02dc01f0076011c02d803705120fa202dc01f0012016c34c8037053a0a6400592c1158a108475d803b0bb1016e02d8289806e0adc14e405b8512002c0068037003e0a74151829925822ed41bb90cf001e00ec2c28de51d9e00cc01b807b00b60aa4250881e8553132473385fd0655016e03d803300762e841898037001604bc15484a1058e2ccc02d42c7890e13c45b3906307ba103c4f78d0d0032101c23c42a9807600dc40f4289807600dc13e829d2522207a13ec01f0076011a00fc27d00660c1c1238037003e0034005930b05924d3410c828884fb00cc1838251048e165c01b801f05320a74007800b04fa1ba437185db05520b1c03d837d061109f601b801f05320c6c12d829d007609f41bb431b80660c1c12882470b2e00dc00f8299007600241168e6f06123bb415282c313dd0c26019830704a200241238597045a39bc01b801f007639a4161912c860f00cc1838521006e007c00683091e3a4d32184c037003e00ec01983070a42212c00491fb1cde39a45ae8009006600ec1614307860e00cc01d8ba106110c2e927830a861300dc01d801f1e9d)))) (q (q (q (ReplayFast.packedGroup 6 0x121c1009190828f03fc02f8029014a0a64057c04707ed02864c989b71362119c4d640298052017a046c487028e4642014c275021607f4068807500de03fc07d8103014a00a483786a106520b5c5f880a1015e05f40ce84a524ea026c498808d09ee2daa046cc7900320fd40468cf882fb028413a802901fe01d406880a50d420b5c07d810306522fc47e084870d06066a057c6830206479c93a8fc1090e03440cd40a181fe01d406880a500521a8416b80fb02060ca45f8810b03fa161405780a11d9e1be490d855b176a3a44435870b13e502be03a810b03fa01bc07f80fb02060a3c0ce40a188b200a403a80d1014a1a841948d711a4241bc0fe806f00e203fc07d8103014205f44ea8edb0a2a22943d080af25d612d42618832815f0b0c2e540a185ae042c0fe826106ee007480592eb071648d42d34029821603fc79a80d100ea01c407f80fb02060294722854f05ae00a41d180a106e22fe2014c0ff05ae01d40388e450a9a159c13a822f01d60a040c78371076a09cc03e8b6904ca00a40574281821607f403a807101fe017c197829105010a9e8f984c326410a560fe801d033a189a148c26113d630ac858428f81360e2a068c0d125de0b2a068d00d0afe042c023807500de02940689219060a424c11683f681a315fc82c8075014a011c068810b00e203fc33a8d3d061a18e4358428186ee13a2135c04704a1095e12d8f74849327cc9a58960848b31fc1698b24842308445a242418b6e1a34349823903fa346c1be423b978a100c5dd401f803e396a11cc69702bd08de2bd8b94844336a42cd9206843b41b4719917883e7215474a41b19c1a06c208dc1f308a239f408d8f26841f07cc378850b041d084e02089ba83bf1be4339815d06021baa08ac6d30db21892064c2751bb221ac7da405d88d243a2023c1df008e122c02381df08c1011e0ef81150216017422c80dd19ca084c1b985f9008e032483a824b15ca18a2109c1150092032402f41df83be153411b41df8bf2077c27e828083bf04542fc8047234a391400781df0002084c148821c8427011c8d281150002092c7228009051e116c6729093084209220efc0471e8e412c2678927201904562fc81df06661be408a8d1f099d079611e8bc683bf04542308cd7059e045608a85f90e0e13f449b4115866617e438380471c8a00247a384870732077c27e8075047647f45338d212126416408a83b303c7364c585411584fa1ed47b4811483bf07e40ef91e70665077e2fc80470476299c45841c5857a06ba0e1c5ed238106c622088048313186c349923c82d74c24649414d83c63e42050c3a30d0a11ac15289fc80a32884644404da4620282025c1b1029a05ac02881c322a200c405285df20ee41a40c4804d00960afc0fb90271ffe0a5c6239082838705340d880a50dc6177c774906882d702947368bd5029b01445618f3480a305ac2fc81c303620dcc5338245029a15e456180a524b6424c82c8c47205a4b0c02881df085a116c3654051a05a4b0c2ae86f923ce136422d8051085a00545438fe9044214a44998256838706c41b98a67048a05342bc8ac3014a07dc92d9149243240cc5438c470ba60a5437c91e72052157490381bf059a10f407e89f2829b05340d880a503ee496c2ef91e7188d05360188641014a419c0a680c2836306c405282ce83630c2466b41a783ea078c06b80d9027a07120d2c66f0c89064630286f7165d06365438fe9113e2aea0c4cfe30ae1048e6b68d2480b325a403a842f02160ebc735839f0bca22ec4a5881d0c0e06244b386f71cfa3f743d3848d0f0e4aec06e8b0510920c2c0ee80590245062645d8457031216744ac412382462e220c4c42f1b7e179422b894f0f9625ac94290930759061e624818c82d715e48a4414591ce248409889fa8283469429941218a2e3a9a08dc1d71ce503f62c382e9059103b60f580a901f901e607284f301da046c0e18121028a144445e8871030207dc968897700f20e3c0a04145823625820a0c06315d9048608d8121130a13ec4c341218a2213fc4be411b92da142c4b380e5023640a43c5411ba0520c8a076c96d01da142c4b340ed81da046c090867d0a2216b2090c4f301ca07d48f3411b89e603940fa811b23ce25aa08dc0ed023614444b0411b81da13cc072898505a213ec4c3818112ee1a0c0fa838f0b864b441998d3281db25b4072902909e613fc246896520520604076895d12d211144b583230322254a076c35b24822df2072c8fb0a2e25b2070c48d09cd037e22c8edb0a55036e117818681ab357c19140b59026169a04acaa501c901de01b81b1034a06f40dd808901b6037c0768077047e385c12080b5204e03548a58095219a04f41cb916681ab06f405a9027065d01de03b80b581da118406d4077837a409c06f80db016a01dc332824a816b06f40d88541204e046c05a80ed01be06ec0448037008e0a5c06a8fd708f6092c623927904e6387c7dc811f127638dc31a80e11b3903560de811b008e06c42a086df01da06ec01b86bd1e8606f40d885410dc2409c08d80b501da037c0dd8089006e0cbc06a898f0c6a11ec33b824b04261d14258411b8236199406d411b806e03b47c380df037a092c2fc8e4906a503b606f80db037602240d281b1006e02c46eb80ff0092046c615801d1c2e151c12540df81b6) (ReplayFast.packedGroup 6 0x11c0148643042a0a6405a9342804b0cbc002401780a225a2002c029000209440758c930a42005c3508079086e391c9178b451bfe306c243856d04220b9c002401780520004128920c802300940148bfb03f2115c00883690002462c00b40118052009c0088250804f009c2e1802908ae004400b80010162462a013c085002e00440138457005202340178521172649647c5859d26320e846e6408d810a005c0088457005202346a8831c811b005c008845700521be494280b71c4500be00886f915461a8200bc0270022009422b8029005e02140468017049e3bac02981292259005e1b98a43002e40b2046d3091e1e299c46740858022324a017c02f011a00a422b8025010a311c6288eea811b00bc008802904a205aa042c01100520004128802f002205aa017c6830022009422b80291dd6036416a802f1cd240545748c8d00022a2a017c02508ae00a477580d91b261be40138011005e0e2c0008aa30d3a09444248f0e805f39646cd8299135d005e33a8a208023115c00880290092005c012802f086e011c042838b0cba1464049408588ae00440148049002e009401784370a72011c0fc83290d1e0e2c08b91f707ba4204786402f809208e402381f923ce3cc436f802f0cba22b484783ad010a0dec51481cb034e04fc06784a707fe43f41ec87d6810b011c77590f717f64a3c0d384ef231202145b5402f808e0a74024865d115a0eb421480490472011c1b78d831ad2361458983c11391005e00b80290022012411c8457065e06e413f4017805200440248027004a07e422b86f90d1e479c00b86eb005e127c53e9244805f43b4905401780921be40fc91e70d1e078c24f84dd1f32482a008c1f90666479c0478011086e22c2008c45703f20ccc37c91e7005e0cdc046927701320f6c772927b03ce004400b8160811f0ccc0178337008e009422b933900020f641c5408d808e00941c5402f83f20094014802f01ae0412017c047004a115c017933900021382017c333008e009422b802f11621acc1c5402fa45e22c2013c02503f200a43de4025804a009c0478559005e02cc05c83bf005200bc013808f0b86156422b81f9004a011c11a826d1d761a4405980b9012e0564000918b01f202ec11c808d0d06150478e933909ca028414b81a926760322050c34f0d71025e2ac933906d248b40608b0f02ba18ec3bd8347012d00be0138025011e09b40fc85410002115c014802f23160da483d8aa6805f009c0478235004a170c75d826d00023c7499c8239014203143418047090e0cdc4e488510d7233e465e8cab068200bc64240c5804a009c047823904da00040fc80a10b863c7411a80f908ae077c2f4870b1479028603b8e9107f5023e014808f231229140128029011e46240238a490bd633aa047c457004e009402380c1235625a467580518bd625b2012c02708ae00a401286dd0276023c1f2895d00a2462416a80592001023e012802714cd009604780a10b4a4654341802708ae00a407580c515d2322c0128195018230ba012c02908ae009c04780a10b4a03146468c990ad22ba434180eb191600941f2834c818b03148c488cf1e1d031694286f9016f3b848f740a199d2023c050802708ae00a400080b1102a462c0148457004e023c0588559046a1be47879207061e0b9454681c8816348b411b855c81431be4013845700522ecc04885dd07ba47dc903854d267219cc142914d1e1e325a047c0272419014671182e12335009e22b8029025a36ec0a3823500a2009c411877b01821c12028c0510bf1009e014812d048e051c11a8029025a431c0288457085e165c0138009006e02dc116808f0df216e49038b9725061abc1b1818706f20c0c13b811313524804298408f828e165c013803700a204b401491e3247a023c18392f71331023e0288027016e0dea013c14700a207e404785b9004e4954158837b060e3452013c051011e051c2dc8597005204b46dd90c701f207e422b80b110ee241470e81810776009a047c1470b2e014411a8029025a431c07c81f908ae10bc8f186f9011e02c443b890523cd023e2cb8c49200249540628161011e4a0c357837904ee0284481414780520944096c14708ae00a4024823900a2092c0609037008e03e419781b905fe060c792812c828f115c01480490472014412580c1206e011c07c81f90df20ca42a0935d0cd6237c096ce230ffe4b944cd40518052014402482390496115c06080510052012481b82390c8e011c18980bb04ea03e40fc801f0259025e04b8296825b388c22381350545014601482510336015c22b80c1046a00a46dd90c701f207e402881d1052e04b4623814702f904b62cb80b901660624841829f055e086c97582950285014605d80f903f2007c0cd80570b2e115c0608235005236ec86380b901663d7c43b909503160eec758812d06360624435805106b63c540ce8a0080a3431c7af829700a20d3c48b819d850608720cdc029048d05f6028918b207d01467de8050828f16742da411b80c6046a0a0c3e906f5040e436892312b903de05d80f681ff3f0c71d8be881f702941298239048d034648f813113f101c64de89af054226e2037c047053100a602f81471ae20344052807501fe00a414c814102fa040c07d807100de486411782eb0c1a324c8b8824482fb034403a807101f6)) (q (ReplayFast.packedGroup 6 0x319a028c377013201041958005007a052401290c515220a347e18097013a0be42cb8e6b221e15f4028409d807a463204dc041007a0f2a04cc0410656001401e8149004a0a347e181f3184e0be48744051807a001455a8050812f007c4b48449011a259a049c03d000a442c028408d800a023491d405180a22912047c01f088a0142046c03d000a0424046808f00a2010401e80052216417402488b0811f007c01e8a4508621cf4526408d8082001411c92b702d9015601e800508ed0146028801f007a10d439e8a3a80a345bc00f404180a2023402085a1007a07e400291828083009402a808d03f607e400f803d000a136478f86e10dc648a402082511ee202ec05980ff021a272c6b182c506220b04796835f06ee048c40d88d5086a2362020c00503f200f42fc8041000a07e426c83b680ab02340fc803d000a198426f81f900aa007a046c08d1926023c4b48005256e007c2229308811f00f4123408d807a212a044c03d20d10216023881e810300f47f4407996862d541798eaa80df07bc470405f800a118202cc17f181d015e4718a23062e27ca012c025007b015c002803d008e2d9c5d3807500be015c01e804721ee01bc04d8c09047e0b5c00290c3114a0c9c2d38fc11cb24c2c23a84851d96492201ec057003e01648d2933f007a007c05286a1225a11146054059814a001429e80a500be007c02b807511de0fdc16b80051ee2430c01e8b670dda1b2c2ea928f25462d6c59384330a4e44b41ea8eef0446073a01ec03d00af03dc02f403d800a007c02b8433256e4bbc052853d225a00f202bd13500a3458c00f403d99264bbc02380051a9500be24e905680530bd408740278cf22f9a012c0050211007e0028cd6802327dc26b89ec801f0ddc1af8be6800b004400780051e69004601280bb002200f41bb828d01f2040400f855b0a9a097c2af86b515c2313401380510d89009e1bb80110052149c49e818b07863c8c28190fe803f009401e828d01760ddc07c8101003e00140088029005e149c295893d03162b2c6eb802710c23c8a017c025007a0a3405d8377005e0146012802903162b2c7ba8dd7004e0d72017ce9f005d00f601280bb001e0014008803d00a2329402b802501760d7c08080f900b2062c9198dd705f64d72028c03d004a03e405d8101003e014403c8be7001e00a497b8aeb195632240b3838880f3014401280bb001e0014008805700b3009405d835f0052062c0a992331bae1e7c123884b0bf501460448025017602cc05c800f000a004401483911856375c028835f0316015e29386be80a3009405c8089016600a41c88c2b1bae03e405d8101003e00140088be70f9a014427982050a1212dc0c58803121d014601280f90176040400f8be7017202240598029072230ac6eb8173002243e404f800f000a10bc0a28051239614d43d487310eee24942f593051b15014606888e4807b009405d800f000a0a5c2f08263041100be007800506a5009e0ad8156804b003c0138025024e326401289ff004a049c0178051001e004401489f913f6234401e850b03ea1ef40e181bd19e101460088139085e27e44fd89dd0a16181c2d84025804a00bc013800f030a3262012c02f004a257c008842f030a29944b68a6911d607c418b8a2b1efe29a42ff86071046279a012c011004a369444a8a6100a217fc303882313c501460288011004a29843778a63112a19d46d280271526214c017836b0be210bc763862314b61f443e487330f8606845298057123e145c0564057804e003c002851d04520dd41608056804b0144190802f06d617c4013800f000a10bc28581f102de00f47a68b31004a1a9c36c82b90b62302c5138a5d12d219d4549851d14ea015e97e881e80a300bc1b585f1002210bc47288e700a21b64297405191ca142c2f88f8e805f30a40078005002200a422c89af0ea2105c017402780a2003c0028011005211644d78999004e08e48c5841706a60e2c46f81932191009e0288027135d01460c2800f19d500f60c2800f06f60dbc655401d95ee05d4576401784720122007c5f900a2011c01490c700b20dcc2bc80c700f2042c002801123c6015c07d82d717f6005c1bb905925060d640078f850512080c01e88610dc2007454982cc80a301642bc80470052170c2ac8dbf114e014404081c90629020602c8dbf000a00a4023917900b24614014804709be257202cc047005209441f280590102257202cc5f90052011c12883e5000a2d7402c8e22810317e40858047000a00a442682c7008e00140148059109901e60238079010248fc35040818bf201e404085b7008e00a41f5800500221c046c98bfb20b2037c08c4081808e0044014823108b203748828081000a092418c8b5c80f3011c6498323008e324c0858e331f9e19740238011192617940028029085e44b4605843f14c60c945cc813903e223ac3278a43020d01460148047046100be00282f0804f00140148ba0804b29543cb8142802f07d400880291329003e80b809c8017378c1fa8ba8800b00040088459000a011c0128017206e10dc2c18e47245e3914005800f044a46ec008845901ba00a459c86d106f605047464017800a00a40248047004e254c03c80171c1238041799275183d009e000802914dd009600280290a4600940028001206e10dc83a8e470666) (ReplayFast.packedGroup 6 0x47fc0e6837319263e1460a8056805f03241354021808e0324649801d008e091c18a401d808e001400e88cf0042455c016c0470053094424c40218042013c0028047003a233c0409157074500860108047000a0074014824d093100a6002801d015d00860028047003a233c8ab401d808e290c33a81b28037185c87540038042006c00181ab0382011c00e802f0122011403580290cba423c456802d090e3a7c06e8669081e1d7c20d8a8f00da2724021406d817a026c197406ba216388c02dc417004900a60018077003607048188045003a00840c7805b096e00a44e4837101d22ff2014c047197a33d457d8b9d025607340148c4080b7011c85c88ff19f1011600180050382409a021c479197900be02380030382006c1a9402d81221acc8478dda8043012c00180770036070411c9031036a011c00284b91572035c1a9841704f5006e724801b000606ac0e08077036a4b4481b84b3003a00840028003036a06ac0e0882525a10086023824b19d604ac4358bfc8037000c0e08077007206ac0da92d11cbe40dc259854b0036462400ec2bf0159006e28180e30982130c00d80c28007028405a80c7003a02240018e491cbe40dc125854f217621ac0109189075e17f44fe89fb0b5633a2010d037070d000e044801d045e031c04c8275008e0c4c0178043008a000c0168647088e008465e8cf515f633243ee8f77090204cc4844021805e011c04c8089008a031c1898275000600b4323844700860074117805b026a3ddc9874003803a010c044802f0496031c05080b10042000c015402d803a010c016405b80862ff2022c01d00860224017824b041a08bc06380b50142011c67783af0bfa0be41bb8f75008a05545fe811c808b423c74f835300b62b92021c02f01122e82017c0890162011c017918b1d0e09c4178402f803a08e4016c0c7033d000e14f80b519ca027c05a809904ea031c00e822f049600b401780b11eee0fb41fc848719ae007c8c8890b0006317c32e80910d65000e3238ac917e6081c39f874f1eee121c1fc8403008e0c4c2e68255000601f4043808300862f14223865121324a5c32e404395ea3a24036816502c61cda017cac917e6316c5768bbb19764c3c10385cd0e7e1d3c12a8003010e020c41f806d02ca058c0608736805b031c04c801d045e09d405a80a1217604ac3aa855b182a376c7bb8cb0805701140db4021845e026413a80a1008e0c4c65e8f7703c2403c3aa824a803b01d4063809904ea0284010802b003a00bc8c4804700862fcc10387470ef20c4c1f0802d0c8e1d5447e844712aa04dc80f930e805f008404c802b018e007403a80b500a23064017405180ea2e82017c275005b011c02183e1196e191c0168ab3175a01ac5e3402d9eee121c20a8af5082630f200ec0470056010c010801d018e026413a80b50072074c0168c191ef612745e181710e7e33b461e8ceb18ca33a40cc8cde805b00ac03a801d0072074c01080c7013209d48c488fd12aa2f0c5aa9349067204c4240402b9c9201d4015918b0042031c016402b8042031c00e8075005600b611c83e08057011c0158afb15da0fe41f6802d19ad00ae0238cb7078a335c0ff82f08043007403a80c7013202d405080b1004200ac07d807900a22acc755802f03c901e67f68b43005f00bc03c4051811609d43d2873f0eba0144017918d00f315f401c8f4901462af42e886e7034a16f2028d1ab01b60bd417c81c48057026413a80c700ea0074010802a805b07fc577402b808e4b6c6a582f103fe462a010c23914dd007603a80c7013209d405a80a10162011c1898021003a02e407d808b00a2191c11c8721094646ac02180db005a1d5417a8447035e00ac16e820b0e7e1d7417b82ba80a3011c03c823d046603940288bc881cb33a40008cd707fa131203cd1d315f5014667c8c6b2342334c62082790e4d00760238079113a4bb42d282390146014400e407999ce011c2018cea80a301e49a480a310d500860728ce6803b0d6c1a98669003a008467c8cbd19e22f240728ff3234209c43a84021a0620144010823a80a332fc2018cf28043014465c8c8100424444138898280a303942018eb9113a31dc8fd82f500a1001600284f4820300141b240ff800a040a07dc005249503e6002818c806700140194015802a068a05fc005017d03de00a892e81d700542c740df802a425206ec01509550366002853e81af00141a440d1800a1932067c015027903260028a86818f00148a240c5800a2f3a061c0151ced0306002843a8177005469b40b9800a487a05bc0151c3902d60029202816700546f240b1800a419a056c00520ed02960028e6c81430014853409d800a408a04dc0151855026600280c2812f001443c4073800a01ca049c00510d9023e00a8564811b00144424055800a221a024c005111501060028868807b00144324025800a116a00fc00508b9005e002888c802b0054002c01703ea0104023803d000a023c1098055002f010401e801f002e0124049802480a318b43f582bc803f01041998097007a46340a48041008e01440128297000a00f47e1832b011a007c17c80991cd6213c13e409980820cac17c814900a2023400f81d914663292028c0250082014411c8093a06e024a028c149004a0a34002803d1f860104195809706ee01448d5809b05f2))) (q (q (ReplayFast.packedGroup 6 0x188448d87d120521c6c3c08075147a03bc0798511004b027c1f781d51e7a290428d800d0129005e016803900920e3c0128017009a03d46ac8a5908060fb4389871b00ea1e743e881151d4a297c28c8b44802f01241c68051002e00b42f58a6719d500960278049071e009402a9029008100960278049071e00b401081ed0096299c012902903d233aa012c039071a24942f587d90ea23cbc3e880250e36105c59b80ee809f01d4070404d807217ac07a4049800201d45764039888a1134046402d948a01d40248a37004325b4006896900421a0c24685c30bd63812010c093117607bc4b4803912ce25b4016895b0d560d84010403992d225b4049802d12b603b447d896b205225844b4896d0bd6257407f8075071e2d247a38aec805b25b44b486ef007225ac026896711ba23ec4b486ef009a259c04984d512d61be401a8943012625a44ae845301fe00e435b88bb04ae003c098804f005a3e940a58151062603544b182210ced013e04988bb03de075c0b4872b0e323562026c0351286024c4b4895d08a600e445d811b1646032c007894b02622afc47d403992ca01344b0803911f605fc4b6896912ba00d407f807512860dc47e585eb071e2d242f9858115d900e64b2896d0d5225a4377804d12c2024c45d81ef02ee00e2026c005012625a445d81ef12d640a44b688fb018a1bbc2f5836d158d002e0058e08807f07dc04e40278cce009a01cc537001d00d613a807e805333940194007807e001c03d8047095e12b440f4007800e12b425780770109001e03b80470e86197434a868f000a409c28d935b1c8e0e2a000c035009e00e4026800108020fd466b8ccf19da0e749398cc319be33143158007050e00a2003c39d15ea001c82380050a9a14ec3ca8e1500e500a62c485690b92120c844873e800300e4000802916d1013e21b803880534174014404d99d200060008cd7080239245b440398072000466b83fd19cd00e601c9037005100e60268b68805300a401c8005072e391401f80030a9a153c05f851f22f64b4c0fb8e910966035c0f3817b0dc602dc1d5814c80530404014404d8812339a021c2ef19d900f62038b52806b0034675402f8126019c01e402396260f146ae401f86f601641ba40118c1e178a007c0970022241c0f5800f13f602a402989fe8023003c207800d012e27ec220801113e627fc01a8023205227e400f85eb0a1637c2011c00f081e27f402b8035004600444f988d1001e27ec04b8e910dbe3d0c71f83cd005e1e6c79c4035802227cc007840f0a3a015a011c09713f6003c22088d113f239fc3d5879903220f3400889f3081e015c0c0802f09d5004600888d113de008c0074011801e103c02b851b204e146c4ff8649090e19742888e02801f27ec04b844d13e2010c04b89ef001a27ec468804d0b4a16bc4a98005009e00443e6800f13ba032c0168035029e4a1419489e8802327cc00689ff13de27ec0fb80110bd60e3c288851b03024b446dc400f93fe27ec3e6807b001e3f344cc837b06de17b46c2404f801a27fc4fd9029120e004428b85190bd63802026c8d113f627fc154809713de018c4fd89ff0dde1eb481089f9002227ec04b89ff0bd61be407a9155120d010e4f889fb13fa27bc2d5809711a20cb4396806313ba27a45b985c303d900be231846d097a27d2011c09700c60132008c057012e27ec4ff80230022241c2e280ed009d00464fd89ff012e1134468801113ba032c40487d10e3615bc4f7401180ae039c011827513f600344fb89ff09fe17ac3778097089a20dc672825d0b4e3944727801100ba254c7eb821b16da33c466980f70bde06b40888afb008600bc107401193f600340088023013e0a7202ec09711a207bc7d389ee804727ec008800d13fe17ac01181c71955008e02b89f713f627fc4cc802313ba039c04b80a7120e02ac2f586ef089a05fc67282670b4e394472780430a5a017a021c9f709fe1aa404b89f903ee23440f38503008627bc03180ef0e2a1e0c3e1840d16561b1c1c689f30c8e033c28f84b68047025c0558562802327dc4ff84ff0d5217ac3778097089a0d6c7f78ec70ff21fbc3fb86010c0e180c38d87810f0a04843b287590f8a241c310801113320dd40558e3d05160cd407783d1004608f47458ebf04b100461ad89f704ea0dc44f68473002205e419d862f070216a44f74057812e27ec4fb89f1067e1e1c3e3831f13fd014e06687d2809f27b47e689dc809b27e4026858d012d013637889fe806b27d43e681510059001e01a8006808b01dc7084043824a0a9a01fc077018d00be011803e805b07bc14940078072001a010c449056d007606f8268802b15ec00a400d800a0084521801d001a011c1528021008e00742ae902d0ce24614026804b048e15e405985d50cde246433a86f925120b9450d90df00a610b4060802519ad008600e80470d424b7c0108047003a003467f80f901f90086016801da01a15fc2f985d32432173c00286f92066452400e804714361a04002857f229240cc91f8a1b0df20a6c2f985d32432173c8149059212600740068047044e46ac2fd802103b6077402e80d519110086023809d07ae0354649401d808e001490c900d0b9e233a006c005003a003416680470c7a447c816804711e900360108013003a003401790930455003608f8047001a) (ReplayFast.packedGroup 5 0x91c10c8a6b1c5e00c2004c005001e00340238011003e004c2438009049608e400a811f008a33ac0218504802b007c125823900410026243800f02560be41e4865f004e047c7dc80090055004e117800f001a004400a8007002e010c0094017801a0054003800f008600340238011003e3ef40118d7900b6341a00ac00f001a004400a82392191005600f8035045e003c0068011049644ec7118f7700260bb45dd4013806a4d02006c005001e0034008801f04a200c453586391e5a12fc45480bb02fe09047c6400d800a004400f8251001a091c2cb800f002618e42bd8f9b011e0bf45498031097e0074675803700f612b4734819705c61582009c01114d6003a008c011002606ec0df800d19a9004e008828906f500460028017001a004411c8639003e092c2928703067a06e411c801f04961d5400982f9025600d418986390c8e1a548dd806921be006c30886ad1c46111c078803f0051004600280170c72003400f8251048e15ec79688a901761a34349824123ee00447e7821b25fe03aa008c0170c72007c1288f2d01761a4c34691f71152121c1238597045e004401a800f001a3e6c10f802d1eee005469682e707e1005631c88a91e5a070424f837700d215441a089110a76005404e4011802e001400686c10c72007c1288f2d115202ec120868d0d263a4414c91f706ea00cc1a08010802f00bc0018016805f005c017800f008e33ac64d803c805f45d4007401f803e003c0178041000e324c1718ca48083007c01dc00f007332941768bc2806300ec649402f803e003c012c04319490086864800e803f000400f80f92152003a00fc0f901920014012911f005e0c4c194865d0006003401a80d3003e0344010402f8192009488f80a5000a00bc01880d90136057c12185b921b500be0648025001a034c1378cea805b324c1738bba804b003407c80170006003c6758c9b007a45d2010c0711375005e6498bcb001d0016002801700420094030808c804b0084032802e802f013c0168021006a00e400b85a50b5e0234524806f135e1bbc2f581b114760094814891b015235642e280ed0a2e0102012c021005a005c2d78a490bd60234377804f00de06c451d8035135e169401c8a3d0a22009448d80a91ab2171407680418e2a1c6c4ef8a2f0f061f0c3e8825b0816188c1e686d9056a0ef43634025804200b400b85af149228f428885eb011a1bbc027806f036228ec2d2803900920e3437c81f700ea00943e887f91012188c4ef86d90bfe039c363864724362ffc1984025811a01bc524838d0e361e04077802501e5005e0168039009e01241c68017011a292403785eb009a)) (q (ReplayFast.packedGroup 2 0x24003800b008e003c0008ceb0032101c686400b80060024003801f001e001416f8afd001204bc2b680350626003c00282df042e001c023800b008e3822005cba91ba2002c20092731bdd002600780012151001663f8001800200140048007001e004401c4009801e00440124005800a00440078009003e) (ReplayFast.packedGroup 1 0x7800119260b4c00240018002001c004800e8003003c001800110d608e460e400980022cca001c003001e000400480071a15002601d80038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27239 : (runProg 6 (evenMask 217) (s27239,get4 s27239 0) p27239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h76 h82 h88 h90 h96 h100 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u18 := (R (R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s27239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z875 18),(R (R Z5543 u90 90) u100 100),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u38 Z1940 38),Z7143,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2808 63),(R (R Z7844 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4822 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1086,(R (R (R Z5787 u100 100) u120 120) u126 126),Z1086,Z1086⟩,⟨Z2133,(R (R Z7497 u24 24) u88 88),Z2133,Z2133⟩,Z3068⟩,⟨⟨Z394,(R Z5074 u90 90),Z394,Z394⟩,⟨Z1376,(R (R Z6813 u44 44) u108 108),Z1376,Z1376⟩,⟨(R u38 Z2357 38),Z7578,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3320⟩,⟨⟨(R u79 Z648 79),(R Z5295 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6984,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),(R (R Z7723 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4270 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z952,(R (R (R Z5598 u32 32) u96 96) u100 100),Z952,Z952⟩,⟨Z2013,(R (R Z7166 u44 44) u108 108),Z2013,Z2013⟩,(R Z2882 u24 24)⟩,⟨⟨(R u38 Z251 38),(R Z4886 u120 120),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1141,Z6713,Z1141,Z1141⟩,⟨Z2169,(R (R Z7514 u24 24) u88 88),Z2169,Z2169⟩,(R Z3121 u108 108)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,(R (R Z6843 u44 44) u108 108),Z1408,Z1408⟩,⟨(R (R Z2395 u102 102) u126 126),Z7631,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,Z3417⟩,⟨⟨Z696,(R Z5334 u90 90),Z696,Z696⟩,⟨Z1770,Z7020,Z1770,Z1770⟩,⟨(R u113 Z2636 113),Z7746,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4428 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1005,Z1005⟩,⟨Z2040,(R (R Z7318 u24 24) u88 88),Z2040,Z2040⟩,(R u113 Z2956 113)⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4941 u32 32) u76 76) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1273,Z6744,Z1273,Z1273⟩,⟨Z2229,(R (R Z7532 u24 24) u88 88),Z2229,Z2229⟩,Z3195⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5194 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1480,Z6868,Z1480,Z1480⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7668 u44 44) u108 108),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3489⟩,⟨⟨Z717,(R Z5374 u100 100),Z717,Z717⟩,⟨Z1828,(R (R Z7088 u24 24) u88 88),Z1828,Z1828⟩,⟨(R Z2697 u100 100),Z7768,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3800⟩⟩,⟨⟨⟨Z158,Z4634,Z158,Z158⟩,⟨Z1057,(R (R (R Z5747 u32 32) u96 96) u120 120),Z1057,Z1057⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z7404 u24 24) u88 88),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,(R (R Z3017 u90 90) u126 126)⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,Z6790,Z1298,Z1298⟩,⟨Z2329,(R (R Z7554 u24 24) u88 88),Z2329,Z2329⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z5261 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1507,(R (R Z6948 u24 24) u88 88),Z1507,Z1507⟩,⟨(R u113 Z2537 113),Z7694,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3572⟩,⟨⟨(R u79 Z747 79),(R (R Z5457 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R (R Z7113 u44 44) u108 108),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R (R Z7810 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4006 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z5547 u90 90) u100 100),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u38 Z1944 38),Z7150,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2824 63),(R (R Z7848 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4855 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1096,Z5828,Z1096,Z1096⟩,⟨Z2141,(R (R Z7501 u24 24) u88 88),Z2141,Z2141⟩,(R Z3094 u44 44)⟩,⟨⟨(R Z402 u88 88),(R (R Z5105 u90 90) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1388 u95 95),Z6826,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2361,Z7584,Z2361,Z2361⟩,Z3328⟩,⟨⟨(R u79 Z659 79),(R Z5307 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6993,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z7727,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4298,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z966,(R (R Z5606 u32 32) u96 96),Z966,Z966⟩,⟨(R Z2027 u111 111),Z7172,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z2912⟩,⟨⟨(R u38 Z262 38),(R Z4898 u120 120),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1168,Z6723,Z1168,Z1168⟩,⟨Z2179,(R (R Z7519 u24 24) u88 88),Z2179,Z2179⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z450 65),(R Z5152 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1429,Z6848,Z1429,Z1429⟩,⟨(R (R Z2399 u102 102) u126 126),Z7642,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,Z3434⟩,⟨⟨Z704,(R (R Z5339 u90 90) u126 126),Z704,Z704⟩,⟨Z1808,(R (R Z7030 u44 44) u108 108),Z1808,Z1808⟩,⟨Z2659,Z7752,Z2659,Z2659⟩,Z3759⟩⟩,⟨⟨⟨Z113,(R (R Z4524 u32 32) u96 96),Z113,Z113⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R (R Z5716 u32 32) u96 96) u100 100) u126 126),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z2044 38),Z7350,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2977⟩,⟨⟨Z300,(R (R Z4949 u76 76) u120 120),Z300,Z300⟩,⟨(R Z1282 u90 90),Z6764,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7537 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3199⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5207 u126 126),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1490,(R (R Z6876 u44 44) u108 108),Z1490,Z1490⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z7678 u44 44) u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3496⟩,⟨⟨Z721,(R (R Z5379 u100 100) u120 120),Z721,Z721⟩,⟨Z1837,(R (R Z7093 u24 24) u88 88),Z1837,Z1837⟩,⟨(R u49 Z2701 49),Z7780,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3827⟩⟩,⟨⟨⟨Z162,(R (R Z4757 u32 32) u96 96),Z162,Z162⟩,⟨Z1069,(R (R (R (R Z5751 u32 32) u96 96) u120 120) u126 126),Z1069,Z1069⟩,⟨Z2108,(R (R Z7408 u24 24) u88 88),Z2108,Z2108⟩,(R u63 Z3025 63)⟩,⟨⟨Z349,(R (R (R Z5010 u32 32) u76 76) u96 96),Z349,Z349⟩,⟨(R u18 Z1303 18),(R (R Z6794 u24 24) u88 88),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2340,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z2340,Z2340⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5265 u32 32) u96 96) u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1517,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z1517,Z1517⟩,⟨(R u49 Z2542 49),(R (R Z7700 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3593⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1928 38),Z7124,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2762,(R (R Z7823 u44 44) u108 108),Z2762,Z2762⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4038 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,(R (R Z5563 u90 90) u120 120),Z927,Z927⟩,⟨Z1978,Z7156,Z1978,Z1978⟩,(R u127 Z2847 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z4865 u100 100) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,Z5843,Z1112,Z1112⟩,⟨Z2145,(R (R Z7505 u24 24) u88 88),Z2145,Z2145⟩,Z3106⟩,⟨⟨Z406,(R Z5111 u90 90),Z406,Z406⟩,⟨(R Z1393 u95 95),Z6832,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u38 Z2365 38),(R (R Z7600 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3375⟩,⟨⟨Z676,(R Z5313 u90 90),Z676,Z676⟩,⟨Z1736,Z6999,Z1736,Z1736⟩,⟨(R u113 Z2621 113),Z7732,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4326 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z972 18),(R (R Z5656 u32 32) u96 96),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u38 Z2031 38),(R (R Z7309 u24 24) u88 88),(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u49 Z2932 49)⟩,⟨⟨Z275,(R (R Z4907 u76 76) u90 90),Z275,Z275⟩,⟨(R (R Z1179 u88 88) u95 95),Z6733,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2183 u108 108),(R (R Z7523 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3163 127)⟩,⟨⟨Z471,Z5174,Z471,Z471⟩,⟨(R (R Z1445 u76 76) u96 96),Z6854,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R (R Z2476 u44 44) u47 47),Z7648,(R (R Z2476 u44 44) u47 47),(R (R Z2476 u44 44) u47 47)⟩,Z3452⟩,⟨⟨Z708,(R (R Z5365 u32 32) u96 96),Z708,Z708⟩,⟨(R Z1814 u100 100),(R (R Z7068 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2667,(R (R Z7759 u44 44) u108 108),Z2667,Z2667⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4536 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5733 u32 32) u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2048,Z7375,Z2048,Z2048⟩,Z2989⟩,⟨⟨(R u15 Z317 15),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1287,Z6778,Z1287,Z1287⟩,⟨(R Z2241 u111 111),(R (R Z7542 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3203⟩,⟨⟨(R u15 Z519 15),(R Z5222 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1494 u95 95),Z6881,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2528 113),Z7683,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3521⟩,⟨⟨(R u15 Z727 15),(R Z5394 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1880 38),Z7097,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2727 113),(R (R Z7790 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3831⟩⟩,⟨⟨⟨Z179,(R Z4783 u126 126),Z179,Z179⟩,⟨Z1074,(R Z5770 u100 100),Z1074,Z1074⟩,⟨Z2113,(R (R Z7469 u44 44) u108 108),Z2113,Z2113⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z377 u24 24),(R (R Z5039 u76 76) u120 120),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1307,(R (R Z6799 u24 24) u88 88),Z1307,Z1307⟩,⟨(R Z2347 u111 111),(R (R Z7562 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z591 u44 44),(R Z5270 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1534,Z6960,Z1534,Z1534⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7704,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3620⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5534 u32 32) u90 90) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1932 38),Z7131,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2773 38),Z7828,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4146 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z948,(R (R Z5580 u90 90) u126 126),Z948,Z948⟩,⟨Z2006,Z7162,Z2006,Z2006⟩,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z238 65),Z4879,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5863 u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2155,(R (R Z7510 u24 24) u88 88),Z2155,Z2155⟩,Z3115⟩,⟨⟨(R u1 Z426 1),(R (R Z5127 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1398,Z6837,Z1398,Z1398⟩,⟨Z2375,(R (R Z7624 u44 44) u108 108),Z2375,Z2375⟩,Z3395⟩,⟨⟨Z690,(R (R (R Z5329 u32 32) u90 90) u96 96),Z690,Z690⟩,⟨(R (R Z1761 u100 100) u102 102),Z7012,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),Z7739,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z984 18),(R (R (R Z5662 u32 32) u96 96) u126 126),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2036,(R (R Z7313 u24 24) u88 88),Z2036,Z2036⟩,(R u113 Z2947 113)⟩,⟨⟨Z285,(R (R Z4918 u76 76) u120 120),Z285,Z285⟩,⟨Z1236,Z6737,Z1236,Z1236⟩,⟨(R Z2188 u108 108),(R (R Z7527 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3175 u126 126)⟩,⟨⟨Z483,(R Z5186 u126 126),Z483,Z483⟩,⟨(R Z1470 u31 31),Z6862,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2494,Z7657,Z2494,Z2494⟩,Z3464⟩,⟨⟨Z713,(R (R Z5369 u32 32) u96 96),Z713,Z713⟩,⟨Z1821,(R (R Z7084 u24 24) u88 88),Z1821,Z1821⟩,⟨Z2688,Z7764,Z2688,Z2688⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4546 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1049 u17 17),(R (R (R Z5737 u32 32) u96 96) u126 126),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z7400 u24 24) u88 88),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,(R Z3012 u126 126)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1293 18),Z6782,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2319 u47 47),(R (R Z7549 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5236 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1499 u95 95),Z6899,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2533 113),Z7690,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3531⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5415 u120 120),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z1918 u102 102),Z7104,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),Z7799,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4815 u32 32) u90 90) u96 96),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u18 Z1082 18),(R Z5779 u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2125,(R (R Z7493 u24 24) u88 88),Z2125,Z2125⟩,(R u127 Z3057 127)⟩,⟨⟨Z383,(R Z5059 u90 90),Z383,Z383⟩,⟨Z1369,(R (R Z6803 u24 24) u88 88),Z1369,Z1369⟩,⟨Z2351,(R (R Z7566 u24 24) u88 88),Z2351,Z2351⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z634 15),Z5288,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1550 u96 96) u126 126),Z6975,(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩,⟨(R u113 Z2568 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3639⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5538 u32 32) u90 90) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1936 38),Z7136,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R Z7835 u44 44) u108 108),(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R (R Z2803 u102 102) u120 120) u126 126)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 (R Z885 u17 17) 18),(R (R Z5544 u90 90) u100 100),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R u38 Z1941 38),Z7144,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2811 63),(R (R Z7845 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4823 u90 90) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u18 Z1093 18),(R (R Z5788 u100 100) u126 126),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2134,(R (R Z7498 u24 24) u88 88),Z2134,Z2134⟩,Z3071⟩,⟨⟨Z397,(R (R Z5077 u32 32) u96 96),Z397,Z397⟩,⟨Z1381,Z6817,Z1381,Z1381⟩,⟨Z2358,Z7579,Z2358,Z2358⟩,Z3324⟩,⟨⟨(R u79 Z656 79),Z5296,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6987 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z7724 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4272 u32 32) u96 96),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z961,(R (R Z5601 u32 32) u96 96),Z961,Z961⟩,⟨Z2015,Z7168,Z2015,Z2015⟩,(R Z2883 u24 24)⟩,⟨⟨Z255,(R Z4888 u126 126),Z255,Z255⟩,⟨Z1148,(R (R Z6717 u24 24) u88 88),Z1148,Z1148⟩,⟨Z2170,(R (R Z7515 u24 24) u88 88),Z2170,Z2170⟩,(R Z3122 u108 108)⟩,⟨⟨(R u65 Z446 65),(R (R Z5146 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,Z6844,Z1409,Z1409⟩,⟨(R Z2396 u102 102),Z7636,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3418⟩,⟨⟨Z697,(R Z5335 u90 90),Z697,Z697⟩,⟨Z1785,(R (R Z7027 u44 44) u108 108),Z1785,Z1785⟩,⟨Z2645,(R (R Z7749 u44 44) u108 108),Z2645,Z2645⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4470 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1006,Z1006⟩,⟨(R u38 Z2041 38),(R (R Z7319 u24 24) u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u113 Z2958 113)⟩,⟨⟨(R Z297 u102 102),(R Z4944 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1274,Z6745,Z1274,Z1274⟩,⟨Z2230,(R (R Z7533 u24 24) u88 88),Z2230,Z2230⟩,Z3196⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5197 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1481,(R (R Z6869 u44 44) u108 108),Z1481,Z1481⟩,⟨(R Z2504 u111 111),Z7671,(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3491⟩,⟨⟨Z718,(R Z5375 u100 100),Z718,Z718⟩,⟨Z1830,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z1830,Z1830⟩,⟨(R (R Z2698 u100 100) u120 120),Z7774,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3820⟩⟩,⟨⟨⟨Z159,(R Z4638 u120 120),Z159,Z159⟩,⟨Z1058,(R (R Z5748 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2083,(R (R Z7405 u24 24) u88 88),Z2083,Z2083⟩,Z3018⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z1299 18),Z6791,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2330,(R (R Z7555 u24 24) u88 88),Z2330,Z2330⟩,(R u127 Z3250 127)⟩,⟨⟨Z567,(R (R Z5262 u32 32) u96 96),Z567,Z567⟩,⟨Z1508,(R (R Z6949 u24 24) u88 88),Z1508,Z1508⟩,⟨(R u113 Z2538 113),Z7695,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),(R (R Z5460 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1925 38),Z7114,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2750,(R (R Z7811 u44 44) u108 108),Z2750,Z2750⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4008 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R (R Z5548 u90 90) u100 100) u120 120),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u38 Z1948 38),Z7151,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2826 63),Z7849,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4856 u32 32) u96 96) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1100 u24 24),(R Z5832 u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2142,(R (R Z7502 u24 24) u88 88),Z2142,Z2142⟩,(R Z3096 u44 44)⟩,⟨⟨(R Z403 u88 88),(R Z5107 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1389 u95 95),Z6827,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u38 Z2362 38),Z7587,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3345⟩,⟨⟨(R u79 Z660 79),(R Z5309 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6994,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z7728,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4300,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z967,(R (R (R Z5607 u32 32) u96 96) u126 126),Z967,Z967⟩,⟨(R Z2028 u111 111),Z7305,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u49 Z2920 49)⟩,⟨⟨(R u38 Z263 38),(R Z4900 u126 126),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1171,Z6727,Z1171,Z1171⟩,⟨Z2180,(R (R Z7520 u24 24) u88 88),Z2180,Z2180⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z452 65),(R Z5153 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6849,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2400 u102 102) u126 126),Z7643,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,Z3436⟩,⟨⟨Z705,(R (R Z5341 u32 32) u96 96),Z705,Z705⟩,⟨Z1809,Z7032,Z1809,Z1809⟩,⟨Z2664,(R (R Z7754 u44 44) u108 108),Z2664,Z2664⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4528 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5725 u32 32) u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z2045 38),Z7351,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2978⟩,⟨⟨(R u15 Z308 15),(R (R Z4951 u76 76) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1283 u90 90),(R (R Z6765 u24 24) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7538 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3200⟩,⟨⟨Z512,(R (R Z5211 u32 32) u96 96),Z512,Z512⟩,⟨Z1491,(R (R Z6877 u44 44) u108 108),Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R (R Z7679 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3498⟩,⟨⟨Z722,(R Z5380 u100 100),Z722,Z722⟩,⟨(R Z1843 u44 44),(R (R Z7094 u24 24) u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2706 49),(R (R Z7787 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3828⟩⟩,⟨⟨⟨Z164,(R Z4758 u100 100),Z164,Z164⟩,⟨Z1070,(R (R (R Z5752 u32 32) u96 96) u126 126),Z1070,Z1070⟩,⟨Z2109,(R (R Z7409 u24 24) u88 88),Z2109,Z2109⟩,(R u63 Z3035 63)⟩,⟨⟨Z353,(R (R (R (R Z5011 u32 32) u76 76) u96 96) u126 126),Z353,Z353⟩,⟨Z1304,(R (R Z6795 u24 24) u88 88),Z1304,Z1304⟩,⟨(R Z2343 u111 111),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R Z588 u44 44),(R (R Z5266 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1518,(R (R Z6955 u24 24) u88 88),Z1518,Z1518⟩,⟨(R u49 Z2544 49),Z7701,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3595⟩,⟨⟨(R u15 Z760 15),(R (R Z5518 u90 90) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1929 38),Z7126,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2767 38),(R (R Z7824 u44 44) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R Z5568 u90 90),Z936,Z936⟩,⟨(R Z2001 u47 47),Z7157,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u127 Z2849 127)⟩,⟨⟨(R u65 Z232 65),(R Z4866 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1122,(R Z5847 u120 120),Z1122,Z1122⟩,⟨Z2146,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z2146,Z2146⟩,Z3108⟩,⟨⟨(R u1 Z414 1),(R (R Z5112 u90 90) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R (R Z6834 u44 44) u108 108),Z1394,Z1394⟩,⟨(R u38 Z2366 38),Z7604,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3392⟩,⟨⟨Z682,(R (R Z5316 u32 32) u96 96),Z682,Z682⟩,⟨Z1758,(R (R Z7004 u44 44) u108 108),Z1758,Z1758⟩,⟨(R u113 Z2622 113),Z7734,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4328 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z973 18),(R (R Z5659 u32 32) u96 96),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u38 Z2032 38),(R (R Z7310 u24 24) u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u113 Z2940 113)⟩,⟨⟨Z276,(R (R (R Z4910 u32 32) u76 76) u96 96),Z276,Z276⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z6734 u24 24) u88 88),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2185 u108 108),(R (R Z7524 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3164 127)⟩,⟨⟨Z472,(R Z5175 u120 120),Z472,Z472⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z6858 u44 44) u108 108),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2477 u44 44) u47 47),Z7649,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,Z3456⟩,⟨⟨Z709,(R (R Z5366 u32 32) u96 96),Z709,Z709⟩,⟨(R Z1815 u100 100),Z7080,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2670,(R (R Z7760 u44 44) u108 108),Z2670,Z2670⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4538 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z5734 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2049,Z7376,Z2049,Z2049⟩,Z2990⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u18 Z1290 18),(R (R Z6779 u24 24) u88 88),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2295,(R (R Z7544 u24 24) u88 88),Z2295,Z2295⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z530 15),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1495 u95 95),(R (R Z6887 u24 24) u88 88),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2529 113),Z7686,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3522⟩,⟨⟨(R u15 Z728 15),(R Z5409 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,Z7098,Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z7792,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4785 u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R (R Z5771 u100 100) u120 120),Z1075,Z1075⟩,⟨Z2115,(R (R Z7481 u44 44) u108 108),Z2115,Z2115⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z378 u24 24),(R (R Z5053 u76 76) u126 126),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u18 Z1308 18),(R (R Z6800 u24 24) u88 88),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2348,(R (R Z7563 u24 24) u88 88),Z2348,Z2348⟩,(R u63 Z3269 63)⟩,⟨⟨Z618,(R Z5273 u100 100),Z618,Z618⟩,⟨(R (R Z1547 u90 90) u96 96),Z6971,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R (R Z7707 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3632⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5535 u32 32) u90 90) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1933 38),(R (R Z7132 u44 44) u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),Z7829,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4148 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z949,(R (R Z5581 u90 90) u120 120),Z949,Z949⟩,⟨Z2007,(R (R Z7163 u44 44) u108 108),Z2007,Z2007⟩,Z2860⟩,⟨⟨(R u65 Z239 65),(R Z4882 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1126 u88 88),(R Z5865 u126 126),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2156,(R (R Z7511 u24 24) u88 88),Z2156,Z2156⟩,(R Z3118 u108 108)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z6838,Z1402,Z1402⟩,⟨Z2378,(R (R Z7625 u44 44) u108 108),Z2378,Z2378⟩,Z3397⟩,⟨⟨Z691,(R (R Z5330 u90 90) u100 100),Z691,Z691⟩,⟨(R Z1762 u100 100),Z7014,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2633 113),Z7741,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4382 u90 90) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z985 18),(R (R (R Z5709 u32 32) u96 96) u100 100),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2037,(R (R Z7314 u24 24) u88 88),Z2037,Z2037⟩,(R u113 Z2952 113)⟩,⟨⟨Z287,(R (R (R Z4926 u32 32) u76 76) u96 96),Z287,Z287⟩,⟨(R Z1256 u17 17),Z6739,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2189,(R (R Z7528 u24 24) u88 88),Z2189,Z2189⟩,Z3182⟩,⟨⟨Z484,Z5188,Z484,Z484⟩,⟨(R Z1471 u31 31),(R (R Z6864 u44 44) u108 108),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2495,Z7660,Z2495,Z2495⟩,Z3465⟩,⟨⟨Z714,(R (R (R Z5370 u32 32) u96 96) u120 120),Z714,Z714⟩,⟨Z1822,(R (R Z7085 u24 24) u88 88),Z1822,Z1822⟩,⟨(R (R Z2694 u100 100) u120 120),Z7765,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4548 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1051,(R (R Z5743 u32 32) u96 96),Z1051,Z1051⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z7401 u24 24) u88 88),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,(R (R Z3013 u90 90) u126 126)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4978 u76 76) u90 90) u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1294,Z6785,Z1294,Z1294⟩,⟨Z2326,(R (R Z7550 u24 24) u88 88),Z2326,Z2326⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5247 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R (R Z6932 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z7691,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨(R u79 Z742 79),(R (R Z5416 u120 120) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z7105,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),Z7801,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4816 u90 90) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u18 Z1083 18),(R (R Z5782 u100 100) u126 126),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2128,(R (R Z7494 u24 24) u88 88),Z2128,Z2128⟩,(R u127 Z3061 127)⟩,⟨⟨Z386,(R (R Z5062 u32 32) u96 96),Z386,Z386⟩,⟨Z1370,(R (R Z6804 u24 24) u88 88),Z1370,Z1370⟩,⟨(R u38 Z2353 38),Z7567,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨⟨(R u79 Z645 79),(R Z5289 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z6978,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2569 113),Z7715,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1937 38),Z7137,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z7836 u44 44) u108 108),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 (R Z886 u17 17) 18),(R (R Z5545 u90 90) u100 100),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u38 Z1942 38),(R (R Z7147 u44 44) u108 108),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2814 63),(R (R Z7846 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u18 Z1094 18),Z5819,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2135,(R (R Z7499 u24 24) u88 88),Z2135,Z2135⟩,Z3086⟩,⟨⟨(R Z400 u88 88),Z5081,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,Z6819,Z1382,Z1382⟩,⟨(R u38 Z2359 38),Z7581,(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3325⟩,⟨⟨(R u79 Z657 79),(R Z5297 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6990,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2593 u82 82),(R (R Z7725 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4282,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z964,(R (R Z5604 u32 32) u96 96),Z964,Z964⟩,⟨(R Z2024 u111 111),Z7169,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R Z2884 u24 24)⟩,⟨⟨(R u38 Z256 38),Z4894,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1154 u24 24) u31 31),Z6721,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2171,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z2171,Z2171⟩,(R Z3123 u108 108)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5147 u32 32) u96 96) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,Z6845,Z1410,Z1410⟩,⟨(R Z2397 u126 126),(R (R Z7638 u44 44) u108 108),(R Z2397 u126 126),(R Z2397 u126 126)⟩,Z3420⟩,⟨⟨Z702,(R Z5336 u90 90),Z702,Z702⟩,⟨Z1788,(R (R Z7028 u44 44) u108 108),Z1788,Z1788⟩,⟨Z2647,Z7750,Z2647,Z2647⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4472 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1016,(R (R (R (R Z5714 u32 32) u96 96) u100 100) u120 120),Z1016,Z1016⟩,⟨(R u38 Z2042 38),Z7330,(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z2961⟩,⟨⟨(R Z298 u102 102),(R Z4945 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1277,Z6746,Z1277,Z1277⟩,⟨Z2231,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z2231,Z2231⟩,Z3197⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5198 u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1482,(R (R Z6874 u44 44) u108 108),Z1482,Z1482⟩,⟨(R (R Z2505 u108 108) u111 111),Z7672,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3493⟩,⟨⟨Z719,(R Z5377 u100 100),Z719,Z719⟩,⟨Z1831,(R (R Z7091 u24 24) u88 88),Z1831,Z1831⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z7777 u44 44) u108 108),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3823⟩⟩,⟨⟨⟨Z160,(R (R (R Z4740 u32 32) u76 76) u96 96),Z160,Z160⟩,⟨Z1059,(R (R (R Z5749 u32 32) u96 96) u126 126),Z1059,Z1059⟩,⟨Z2104,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z2104,Z2104⟩,(R u63 Z3023 63)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1301,Z6792,Z1301,Z1301⟩,⟨Z2331,(R (R Z7556 u24 24) u88 88),Z2331,Z2331⟩,(R u127 Z3253 127)⟩,⟨⟨Z576,(R (R Z5263 u32 32) u96 96),Z576,Z576⟩,⟨Z1509,(R (R Z6951 u24 24) u88 88),Z1509,Z1509⟩,⟨(R u113 Z2540 113),Z7696,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3589⟩,⟨⟨(R u79 Z751 79),(R (R Z5462 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1926 38),Z7121,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2753,Z7813,Z2753,Z2753⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4018,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R (R Z5550 u90 90) u100 100) u126 126),Z917,Z917⟩,⟨(R u38 Z1950 38),(R (R Z7153 u44 44) u108 108),(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z2829⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4858 u32 32) u96 96) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1110,(R Z5834 u126 126),Z1110,Z1110⟩,⟨Z2143,(R (R Z7503 u24 24) u88 88),Z2143,Z2143⟩,Z3099⟩,⟨⟨(R Z404 u88 88),(R Z5108 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1390 u95 95),Z6828,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2363 38),(R (R Z7592 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3352⟩,⟨⟨Z669,(R (R Z5311 u120 120) u126 126),Z669,Z669⟩,⟨Z1712,(R (R Z6996 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u49 Z2607 49),Z7729,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4302 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R Z5650 u120 120),Z969,Z969⟩,⟨(R Z2029 u111 111),(R (R Z7307 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u49 Z2921 49)⟩,⟨⟨(R u38 Z267 38),(R (R Z4902 u120 120) u126 126),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6729,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2181,(R (R Z7521 u24 24) u88 88),Z2181,Z2181⟩,(R u63 Z3140 63)⟩,⟨⟨Z455,(R (R Z5156 u100 100) u126 126),Z455,Z455⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z6851 u44 44) u108 108),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2454,Z7644,Z2454,Z2454⟩,Z3437⟩,⟨⟨Z706,(R (R Z5352 u32 32) u96 96),Z706,Z706⟩,⟨(R Z1812 u100 100),(R (R Z7054 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2665,Z7755,Z2665,Z2665⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4532 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1020 u82 82),(R (R (R Z5729 u32 32) u96 96) u120 120),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u38 Z2046 38),Z7360,(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2981⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1285 u90 90),Z6768,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7539 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3201⟩,⟨⟨(R u15 Z517 15),(R Z5212 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1492,Z6879,Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R (R Z7680 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3506⟩,⟨⟨Z723,(R (R Z5381 u100 100) u126 126),Z723,Z723⟩,⟨Z1871,Z7095,Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R (R Z7788 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3829⟩⟩,⟨⟨⟨Z165,(R (R Z4773 u32 32) u96 96),Z165,Z165⟩,⟨Z1071,(R Z5764 u100 100),Z1071,Z1071⟩,⟨Z2110,Z7445,Z2110,Z2110⟩,(R u63 Z3037 63)⟩,⟨⟨Z366,(R (R Z5014 u76 76) u100 100),Z366,Z366⟩,⟨(R u18 Z1305 18),(R (R Z6796 u24 24) u88 88),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2344 u111 111),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5267 u32 32) u96 96) u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1519,(R (R Z6957 u24 24) u88 88),Z1519,Z1519⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7702,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3596⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1930 38),Z7127,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2768,(R (R Z7825 u44 44) u108 108),Z2768,Z2768⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u17 17),(R (R Z5569 u90 90) u120 120),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2002 u47 47),(R (R Z7158 u44 44) u108 108),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u127 Z2850 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z4867 u100 100) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5849 u126 126),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2153,(R (R Z7508 u24 24) u88 88),Z2153,Z2153⟩,Z3110⟩,⟨⟨(R u1 Z415 1),(R (R Z5114 u90 90) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1396,Z6835,Z1396,Z1396⟩,⟨Z2367,Z7611,Z2367,Z2367⟩,Z3393⟩,⟨⟨Z688,(R Z5327 u90 90),Z688,Z688⟩,⟨(R (R Z1759 u100 100) u102 102),Z7009,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),(R (R Z7736 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z974 18),(R (R (R Z5660 u32 32) u96 96) u120 120),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u38 Z2033 38),(R (R Z7311 u24 24) u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u113 Z2943 113)⟩,⟨⟨Z281,(R (R Z4911 u76 76) u100 100),Z281,Z281⟩,⟨(R Z1181 u95 95),Z6735,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2186 u108 108),(R (R Z7525 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3165 127)⟩,⟨⟨Z475,(R Z5177 u126 126),Z475,Z475⟩,⟨Z1447,Z6860,Z1447,Z1447⟩,⟨(R Z2478 u47 47),Z7650,(R Z2478 u47 47),(R Z2478 u47 47)⟩,Z3458⟩,⟨⟨Z711,(R (R Z5367 u32 32) u96 96),Z711,Z711⟩,⟨Z1817,(R (R Z7082 u24 24) u88 88),Z1817,Z1817⟩,⟨Z2671,(R (R Z7761 u44 44) u108 108),Z2671,Z2671⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4540 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1046 u17 17),(R (R (R Z5735 u32 32) u96 96) u120 120),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2050,Z7393,Z2050,Z2050⟩,Z2994⟩,⟨⟨(R u15 Z320 15),(R (R Z4971 u76 76) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,Z6780,Z1291,Z1291⟩,⟨Z2300,(R (R Z7545 u24 24) u88 88),Z2300,Z2300⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5225 u90 90) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1496 u95 95),Z6889,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2530 113),Z7688,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3524⟩,⟨⟨(R u15 Z732 15),(R Z5412 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,Z7100,Z1912,Z1912⟩,⟨(R u113 Z2732 113),Z7793,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3842⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4795,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1076,(R Z5772 u100 100),Z1076,Z1076⟩,⟨Z2116,(R (R Z7490 u24 24) u88 88),Z2116,Z2116⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z379 u24 24),(R (R Z5054 u76 76) u120 120),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1341,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z1341,Z1341⟩,⟨Z2349,(R (R Z7564 u24 24) u88 88),Z2349,Z2349⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5274 u100 100) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z6972,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7708,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3633⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1934 38),Z7133,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2801 u120 120) u126 126),Z7830,(R (R Z2801 u120 120) u126 126),(R (R Z2801 u120 120) u126 126)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4210 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z950,(R (R Z5583 u90 90) u126 126),Z950,Z950⟩,⟨Z2009,(R (R Z7164 u44 44) u108 108),Z2009,Z2009⟩,Z2871⟩,⟨⟨Z244,Z4884,Z244,Z244⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5870 u120 120) u126 126),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2167,(R (R Z7512 u24 24) u88 88),Z2167,Z2167⟩,Z3119⟩,⟨⟨(R u65 Z437 65),(R (R Z5141 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z6839,Z1403,Z1403⟩,⟨Z2381,(R (R Z7626 u44 44) u108 108),Z2381,Z2381⟩,Z3399⟩,⟨⟨Z694,(R Z5332 u90 90),Z694,Z694⟩,⟨(R Z1763 u102 102),(R (R Z7017 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),(R (R Z7743 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3733⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4394 u90 90),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u18 Z986 18),(R (R (R Z5710 u32 32) u96 96) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2038,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z2038,Z2038⟩,(R u113 Z2953 113)⟩,⟨⟨Z290,(R (R Z4936 u76 76) u126 126),Z290,Z290⟩,⟨(R Z1259 u17 17),Z6740,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7529 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3188⟩,⟨⟨Z492,(R Z5189 u126 126),Z492,Z492⟩,⟨Z1478,Z6866,Z1478,Z1478⟩,⟨Z2500,Z7663,Z2500,Z2500⟩,Z3467⟩,⟨⟨Z715,(R (R Z5371 u32 32) u96 96),Z715,Z715⟩,⟨Z1824,(R (R Z7086 u24 24) u88 88),Z1824,Z1824⟩,⟨(R Z2695 u120 120),Z7766,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3794⟩⟩,⟨⟨⟨Z139,(R (R (R Z4550 u32 32) u96 96) u126 126),Z139,Z139⟩,⟨Z1052,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1052,Z1052⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z7402 u24 24) u88 88),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R (R Z3014 u90 90) u126 126)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1296 18),(R (R Z6788 u44 44) u108 108),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2327,(R (R Z7551 u24 24) u88 88),Z2327,Z2327⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1505,(R (R Z6946 u24 24) u88 88),Z1505,Z1505⟩,⟨(R u113 Z2535 113),(R (R Z7692 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3553⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z7106,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z7808 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3854⟩⟩,⟨⟨⟨Z194,(R Z4818 u90 90),Z194,Z194⟩,⟨Z1084,(R (R Z5783 u100 100) u120 120),Z1084,Z1084⟩,⟨Z2130,(R (R Z7495 u24 24) u88 88),Z2130,Z2130⟩,(R u127 Z3062 127)⟩,⟨⟨Z390,(R Z5063 u100 100),Z390,Z390⟩,⟨Z1371,(R (R Z6805 u24 24) u88 88),Z1371,Z1371⟩,⟨Z2354,(R (R Z7573 u44 44) u108 108),Z2354,Z2354⟩,Z3317⟩,⟨⟨(R u79 Z646 79),Z5293,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6980,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z7717,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1938 38),(R (R Z7140 u44 44) u108 108),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),Z7839,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3986,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 (R Z887 u17 17) 18),(R (R Z5546 u90 90) u100 100),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u38 Z1943 38),Z7148,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2815 63),(R (R Z7847 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4852 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u18 Z1095 18),(R Z5820 u120 120),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2136,(R (R Z7500 u24 24) u88 88),Z2136,Z2136⟩,Z3093⟩,⟨⟨Z401,(R (R (R Z5104 u32 32) u90 90) u96 96),Z401,Z401⟩,⟨Z1383,Z6820,Z1383,Z1383⟩,⟨Z2360,(R (R Z7583 u44 44) u108 108),Z2360,Z2360⟩,Z3327⟩,⟨⟨(R u79 Z658 79),(R Z5306 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6991,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z7726 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z965,(R (R (R Z5605 u32 32) u96 96) u120 120),Z965,Z965⟩,⟨(R Z2025 u111 111),Z7171,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z2885 u24 24)⟩,⟨⟨Z261,(R Z4897 u126 126),Z261,Z261⟩,⟨Z1167,Z6722,Z1167,Z1167⟩,⟨Z2172,(R (R Z7518 u24 24) u88 88),Z2172,Z2172⟩,Z3124⟩,⟨⟨(R u65 Z449 65),(R Z5150 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,Z6846,Z1414,Z1414⟩,⟨(R (R Z2398 u102 102) u126 126),Z7639,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,Z3432⟩,⟨⟨Z703,(R (R Z5337 u90 90) u120 120),Z703,Z703⟩,⟨Z1789,(R (R Z7029 u44 44) u108 108),Z1789,Z1789⟩,⟨Z2656,Z7751,Z2656,Z2656⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5715 u32 32) u96 96) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z2043 38),(R (R Z7338 u44 44) u108 108),(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z2965⟩,⟨⟨(R Z299 u102 102),(R Z4947 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1280,Z6747,Z1280,Z1280⟩,⟨Z2235,(R (R Z7536 u24 24) u88 88),Z2235,Z2235⟩,Z3198⟩,⟨⟨(R Z510 u90 90),(R Z5205 u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1483,(R (R Z6875 u44 44) u108 108),Z1483,Z1483⟩,⟨(R u49 Z2511 49),(R (R Z7673 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3495⟩,⟨⟨Z720,(R Z5378 u100 100),Z720,Z720⟩,⟨Z1834,(R (R Z7092 u24 24) u88 88),Z1834,Z1834⟩,⟨Z2700,Z7779,Z2700,Z2700⟩,Z3826⟩⟩,⟨⟨⟨Z161,(R (R Z4741 u76 76) u100 100),Z161,Z161⟩,⟨Z1063,(R (R (R Z5750 u32 32) u96 96) u120 120),Z1063,Z1063⟩,⟨Z2107,(R (R Z7407 u24 24) u88 88),Z2107,Z2107⟩,(R u63 Z3024 63)⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1302 18),(R (R Z6793 u24 24) u88 88),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2339,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z2339,Z2339⟩,(R u127 Z3254 127)⟩,⟨⟨Z579,(R (R Z5264 u32 32) u96 96),Z579,Z579⟩,⟨Z1510,(R (R Z6952 u24 24) u88 88),Z1510,Z1510⟩,⟨Z2541,Z7698,Z2541,Z2541⟩,Z3591⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R Z5463 u32 32) u96 96) u126 126),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u38 Z1927 38),(R (R Z7123 u44 44) u108 108),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2756 38),(R (R Z7818 u44 44) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5562 u90 90),Z922,Z922⟩,⟨Z1977,Z7154,Z1977,Z1977⟩,(R u127 Z2846 127)⟩,⟨⟨(R u65 Z226 65),(R Z4864 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,(R (R Z5836 u120 120) u126 126),Z1111,Z1111⟩,⟨Z2144,(R (R Z7504 u24 24) u88 88),Z2144,Z2144⟩,Z3101⟩,⟨⟨(R Z405 u88 88),(R Z5110 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1392 u95 95),Z6830,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2364,Z7596,Z2364,Z2364⟩,Z3357⟩,⟨⟨Z671,(R Z5312 u126 126),Z671,Z671⟩,⟨(R u38 Z1723 38),Z6997,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2610 49),Z7730,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4310 u126 126),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z970,(R (R (R Z5653 u32 32) u96 96) u100 100),Z970,Z970⟩,⟨Z2030,(R (R Z7308 u24 24) u88 88),Z2030,Z2030⟩,(R u49 Z2929 49)⟩,⟨⟨Z268,(R Z4905 u76 76),Z268,Z268⟩,⟨(R (R Z1177 u88 88) u95 95),Z6732,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2182,(R (R Z7522 u24 24) u88 88),Z2182,Z2182⟩,(R u127 Z3162 127)⟩,⟨⟨Z459,Z5173,Z459,Z459⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6853,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2475 u44 44) u47 47),(R (R Z7647 u44 44) u108 108),(R (R Z2475 u44 44) u47 47),(R (R Z2475 u44 44) u47 47)⟩,Z3451⟩,⟨⟨Z707,(R (R (R Z5363 u32 32) u96 96) u100 100),Z707,Z707⟩,⟨(R Z1813 u100 100),Z7066,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2666,Z7758,Z2666,Z2666⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4534 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1021 u88 88),(R (R Z5732 u32 32) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2047,(R (R Z7365 u44 44) u108 108),Z2047,Z2047⟩,Z2984⟩,⟨⟨(R u15 Z315 15),(R (R Z4967 u76 76) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1286 u90 90),(R (R Z6774 u44 44) u108 108),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3202⟩,⟨⟨(R u15 Z518 15),Z5214,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1493,Z6880,Z1493,Z1493⟩,⟨(R u113 Z2527 113),(R (R Z7681 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3517⟩,⟨⟨(R u15 Z726 15),Z5393,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1873 38),Z7096,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2719 49),(R (R Z7789 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3830⟩⟩,⟨⟨⟨Z173,(R Z4774 u100 100),Z173,Z173⟩,⟨Z1072,(R (R Z5765 u100 100) u120 120),Z1072,Z1072⟩,⟨Z2112,Z7461,Z2112,Z2112⟩,(R u127 Z3045 127)⟩,⟨⟨(R Z376 u24 24),(R Z5038 u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u18 Z1306 18),(R (R Z6798 u24 24) u88 88),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2345 u111 111),(R (R Z7561 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z590 u44 44),(R Z5269 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1520,(R (R Z6958 u24 24) u88 88),Z1520,Z1520⟩,⟨(R u49 Z2546 49),Z7703,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3613⟩,⟨⟨(R u15 Z763 15),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1931 38),Z7129,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2769 38),(R (R Z7826 u44 44) u108 108),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4126,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u17 17),(R Z5577 u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2004,Z7159,Z2004,Z2004⟩,(R u127 Z2852 127)⟩,⟨⟨(R u65 Z237 65),Z4876,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5850 u120 120),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2154,(R (R Z7509 u24 24) u88 88),Z2154,Z2154⟩,Z3112⟩,⟨⟨(R u1 Z424 1),(R (R Z5116 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1397,Z6836,Z1397,Z1397⟩,⟨(R u38 Z2368 38),Z7617,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3394⟩,⟨⟨Z689,(R Z5328 u90 90),Z689,Z689⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7011 u44 44) u108 108),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2624 113),Z7738,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4379 u32 32) u90 90) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R (R Z5661 u32 32) u96 96),Z980,Z980⟩,⟨Z2035,(R (R Z7312 u24 24) u88 88),Z2035,Z2035⟩,(R u113 Z2946 113)⟩,⟨⟨Z284,(R Z4917 u76 76),Z284,Z284⟩,⟨Z1235,Z6736,Z1235,Z1235⟩,⟨Z2187,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z2187,Z2187⟩,(R u127 Z3166 127)⟩,⟨⟨Z478,Z5183,Z478,Z478⟩,⟨Z1452,Z6861,Z1452,Z1452⟩,⟨(R (R Z2479 u44 44) u47 47),(R (R Z7655 u44 44) u108 108),(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,Z3460⟩,⟨⟨Z712,(R (R Z5368 u32 32) u96 96),Z712,Z712⟩,⟨Z1819,(R (R Z7083 u24 24) u88 88),Z1819,Z1819⟩,⟨Z2682,(R (R Z7762 u44 44) u108 108),Z2682,Z2682⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1048 u17 17),(R (R Z5736 u32 32) u96 96),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2065,(R (R Z7398 u24 24) u88 88),Z2065,Z2065⟩,Z3005⟩,⟨⟨(R u79 Z328 79),(R (R Z4975 u76 76) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1292,Z6781,Z1292,Z1292⟩,⟨(R Z2318 u47 47),(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z550 79),(R Z5228 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u95 95),(R (R Z6896 u44 44) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2531 113),Z7689,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3525⟩,⟨⟨(R u15 Z735 15),(R Z5414 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1913,(R (R Z7102 u44 44) u108 108),Z1913,Z1913⟩,⟨(R u113 Z2733 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4796 u120 120),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u18 Z1081 18),(R (R Z5773 u100 100) u126 126),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2119,(R (R Z7491 u24 24) u88 88),Z2119,Z2119⟩,(R u127 Z3056 127)⟩,⟨⟨Z380,(R (R (R Z5055 u76 76) u120 120) u126 126),Z380,Z380⟩,⟨(R Z1366 u31 31),(R (R Z6802 u24 24) u88 88),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u38 Z2350 38),(R (R Z7565 u24 24) u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5276 u100 100) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),Z6974,(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7710,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3637⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1935 38),Z7135,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7833 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,Z4266,Z35,Z35⟩,⟨Z951,(R (R (R Z5585 u90 90) u120 120) u126 126),Z951,Z951⟩,⟨Z2010,(R (R Z7165 u44 44) u108 108),Z2010,Z2010⟩,Z2880⟩,⟨⟨Z247,Z4885,Z247,Z247⟩,⟨Z1129,(R Z5871 u126 126),Z1129,Z1129⟩,⟨Z2168,(R (R Z7513 u24 24) u88 88),Z2168,Z2168⟩,(R Z3120 u108 108)⟩,⟨⟨(R u65 Z440 65),(R (R Z5144 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z6841,Z1404,Z1404⟩,⟨Z2387,Z7629,Z2387,Z2387⟩,Z3412⟩,⟨⟨Z695,(R Z5333 u90 90),Z695,Z695⟩,⟨Z1765,Z7018,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z7744,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4426 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1004,Z1004⟩,⟨Z2039,(R (R Z7317 u24 24) u88 88),Z2039,Z2039⟩,(R u113 Z2955 113)⟩,⟨⟨(R Z295 u102 102),(R (R Z4938 u76 76) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1260 u17 17),(R (R Z6743 u44 44) u108 108),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7530 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3194⟩,⟨⟨Z503,(R Z5192 u126 126),Z503,Z503⟩,⟨Z1479,Z6867,Z1479,Z1479⟩,⟨(R (R Z2502 u108 108) u111 111),Z7665,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3488⟩,⟨⟨Z716,(R (R (R Z5372 u32 32) u96 96) u126 126),Z716,Z716⟩,⟨Z1825,(R (R Z7087 u24 24) u88 88),Z1825,Z1825⟩,⟨(R (R Z2696 u100 100) u120 120),Z7767,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R (R (R Z4552 u32 32) u96 96) u126 126),Z141,Z141⟩,⟨Z1053,(R (R (R Z5746 u32 32) u96 96) u126 126),Z1053,Z1053⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z7403 u24 24) u88 88),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R (R Z3016 u90 90) u126 126)⟩,⟨⟨(R u79 Z340 79),(R (R Z4988 u76 76) u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1297 18),Z6789,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2328,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z2328,Z2328⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5260 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1506,(R (R Z6947 u24 24) u88 88),Z1506,Z1506⟩,⟨(R u113 Z2536 113),Z7693,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3559⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5454 u32 32) u96 96) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z7107,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),(R (R Z7809 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4819 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1085,(R (R Z5785 u100 100) u126 126),Z1085,Z1085⟩,⟨Z2131,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z2131,Z2131⟩,(R u127 Z3063 127)⟩,⟨⟨Z392,Z5066,Z392,Z392⟩,⟨Z1375,Z6807,Z1375,Z1375⟩,⟨(R u38 Z2356 38),Z7577,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3318⟩,⟨⟨(R u79 Z647 79),Z5294,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6982,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),Z7722,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z5541 u32 32) u90 90) u96 96) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1939 38),Z7141,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2806,(R (R Z7843 u44 44) u108 108),Z2806,Z2806⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27239 ok27239)
