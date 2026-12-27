import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s21383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080976070419546128) (lf 57349) (lf 57349)) (node (lf 32439284441139) (lf 107764958093380) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108003719927611542) (lf 972892978165776466) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8657969217)) (node (node (lf 1155085) (lf 8855247889082935050268) (lf 1155085) (lf 1155085)) (node (lf 12953526455) (lf 90166933577764) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 7453313359374526644262) (lf 1876163) (lf 1876163)) (lf 3440961)) (node (node (lf 12282159251) (lf 918839889179967540) (lf 12282159251) (lf 12282159251)) (node (lf 1026930679425286276) (lf 1098986069003329604) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177957) (lf 101162049732664) (lf 16175177957) (lf 16175177957)) (lf 3211625)) (node (node (lf 4362346513) (lf 112163071623232) (lf 4362346513) (lf 4362346513)) (node (lf 130305886822541) (lf 801730903557947428) (lf 130305886822541) (lf 130305886822541)) (lf 2023655) (lf 1135014320561684532))) (node (node (node (lf 1335431) (lf 900818886352863256) (lf 1335431) (lf 1335431)) (node (lf 31339638579237) (lf 972854491702034444) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139091) (lf 7969741127546529169444) (lf 138003542139091) (lf 138003542139091)) (lf 3490065)) (node (node (lf 1140973575) (lf 8043645193033766928412) (lf 1140973575) (lf 1140973575)) (node (lf 35738222026781) (lf 990896932522786854) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 972868785957175334) (lf 7315693605) (lf 7315693605)) (lf 3457353)) (node (node (lf 10537361547) (lf 963882482523619380) (lf 10537361547) (lf 10537361547)) (node (lf 7896134315035445444742) (lf 1098989367538212938) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943791) (lf 108857020432444) (lf 16040943791) (lf 16040943791)) (lf 3228021)) (node (node (lf 1026919682161262724) (lf 9298122889031309770816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130855776862350) (lf 91269398069286) (lf 130855776862350) (lf 130855776862350)) (lf 16376332472) (lf 13691543636))) (node (node (node (lf 13221601413) (lf 900825483422728216) (lf 13221601413) (lf 13221601413)) (node (lf 101716973625493) (lf 111060607295562) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718605853) (lf 7969822192339821985828) (lf 68725718605853) (lf 68725718605853)) (lf 3490079)) (node (node (lf 1225023080250851340) (lf 1134992876326518812) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1564859) (lf 1062947375842844722) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 7969822200036403380274) (lf 16577781959) (lf 16577781959)) (lf 3342673)) (node (node (lf 88521223348365) (lf 9298140896832749518900) (lf 88521223348365) (lf 88521223348365)) (node (lf 12101532535098593321030) (lf 1062970465587028060) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1990771) (lf 891820485338775620) (lf 1990771) (lf 1990771)) (lf 79169333690384)) (node (node (lf 10994736881380117200906) (lf 9298122893429356281928) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 101165002522680) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 68727329366077) (lf 927820693310210064))) (node (node (node (lf 13422870660) (lf 138552156323864) (lf 13422870660) (lf 13422870660)) (node (lf 9076653869361651925158) (lf 105014366797860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 891802891542118436) (lf 778327) (lf 778327)) (lf 3457327)) (node (node (lf 14161207443) (lf 927837186387722286) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 12818645052) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 882806687403638840) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 1319067) (lf 8043645209526441345082) (lf 1319067) (lf 1319067)) (node (lf 129207314784459) (lf 7969795157547918180364) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007157) (lf 1098987168514834502) (lf 2007157) (lf 2007157)) (lf 810743601377476654)) (node (node (lf 61026049810471) (lf 963883575726997582) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672078421) (lf 107762072289348) (lf 64327672078421) (lf 64327672078421)) (lf 1056879) (lf 810727103401459728)))) (node (node (node (node (lf 90119) (lf 1134986279256752144) (lf 90119) (lf 90119)) (node (lf 92487031319405306755432466) (lf 81373256474636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106505241) (lf 1098993767732379730) (lf 48934106505241) (lf 48934106505241)) (lf 3227907)) (node (node (lf 1206980094371930122) (lf 819740899725983772) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 33539064487979) (lf 1098968476817285156) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 8707691956389057855526) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 963870385950048390) (lf 8043645206227906461748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821735768226848834) (lf 945864779774967878) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104127590605) (lf 972878681561825336) (lf 139104127590605) (lf 139104127590605)) (lf 3178861)) (node (node (lf 1319057) (lf 1135019269169315904) (lf 1319057) (lf 1319057)) (node (lf 1062970472097464460) (lf 90169886244900) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577880247) (lf 112163273834560))) (node (node (node (lf 1597579) (lf 963869282075574296) (lf 1597579) (lf 1597579)) (node (lf 64324987412517) (lf 1062926485121916940) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139035) (lf 7231889378995314442276) (lf 138003542139035) (lf 138003542139035)) (lf 3424537)) (node (node (lf 9731956875) (lf 900805693018800156) (lf 9731956875) (lf 9731956875)) (node (lf 68723570860061) (lf 1098983323579875366) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 7453313361573549899818) (lf 16443613413) (lf 16443613413)) (lf 3260747)) (node (node (lf 14698111123) (lf 927840484922605620) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 6980100176) (lf 1646665) (lf 1646665)) (node (lf 8855513644349823500462) (lf 111057654333500) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3252619)) (node (node (lf 1035923583015338118) (lf 927853686846767176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843385361) (lf 1098971777499824170) (lf 62127843385361) (lf 62127843385361)) (lf 8389615675) (lf 131955086876784))) (node (node (node (lf 1105927) (lf 963875879145439256) (lf 1105927) (lf 1105927)) (node (lf 828761849185206420) (lf 118757188690008) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1567320846287716380) (lf 882795691481989156) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3260709)) (node (node (lf 10805715085) (lf 7084360467899201519662) (lf 10805715085) (lf 10805715085)) (node (lf 35738222010401) (lf 972882535221231672) (lf 35738222010401) (lf 35738222010401)) (node (lf 7047274569) (lf 882803388868755506) (lf 7047274569) (lf 7047274569)) (lf 3277139)) (node (node (lf 990879889489084556) (lf 7379562420672666271798) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14564270277) (lf 1099008059235991647) (lf 14564270277) (lf 14564270277)) (node (lf 8255332403) (lf 107759119499332) (lf 8255332403) (lf 8255332403)) (lf 95668450738200)) (node (node (lf 8633913991695749628042) (lf 981897982155374670) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 101165002719288) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 114852675792889672658288700) (lf 1080943082922508304))) (node (node (node (lf 1006739467) (lf 981902372551442456) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 891802892548751396) (lf 1515577) (lf 1515577)) (node (lf 14765719712) (lf 972867685371740196) (lf 14765719712) (lf 14765719712)) (lf 3309875)) (node (node (lf 99516339626131) (lf 1135002771931168814) (lf 99516339626131) (lf 99516339626131)) (node (lf 1663171) (lf 891820484734795844) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 8707746009480191049784) (lf 1941613) (lf 1941613)) (lf 3490139)) (node (node (lf 1269911) (lf 112162668970042) (lf 1269911) (lf 1269911)) (node (lf 8043708269824413548682) (lf 828739304229896204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 112434676543674628493180980) (lf 7969939306820854759498) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 878307492130979886)) (node (node (lf 11745419407) (lf 8043744299713359953998) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 107762072485956) (lf 1761367) (lf 1761367)) (lf 974959) (lf 9297969740255699828752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776894657298456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213631667) (lf 765688908842614796) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777879) (lf 1098997066267263064) (lf 1777879) (lf 1777879)) (lf 3178765)) (node (node (lf 86321394720901) (lf 837755298235498524) (lf 86321394720901) (lf 86321394720901)) (node (lf 138001260109979) (lf 105014501015590) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 91266444918822) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741)) (node (node (lf 1261056277933662230) (lf 7600959377255090946100) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 98531217821735768159698950) (lf 1062958370959122502) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007368016167116) (lf 1062950674377801784) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309933)) (node (node (lf 417827) (lf 8855365002464456196160) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 90169886441508) (lf 44535523139655) (lf 44535523139655)) (lf 16577896665) (lf 963877535526600768))) (node (node (node (lf 2483134469) (lf 864791188308672536) (lf 2483134469) (lf 2483134469)) (node (lf 64325524299813) (lf 90169886367780) (lf 64325524299813) (lf 64325524299813)) (node (lf 1126020867820241098) (lf 9002776810074652622884) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3375389)) (node (node (lf 13892706443) (lf 112160655704092) (lf 13892706443) (lf 13892706443)) (node (lf 68723570810909) (lf 93464864358442) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547813) (lf 909820588183748650) (lf 16443547813) (lf 16443547813)) (lf 3457359)) (node (node (lf 51129237069837) (lf 9298086853637220974644) (lf 51129237069837) (lf 51129237069837)) (node (lf 48933703852103) (lf 990907373118521426) (lf 48933703852103) (lf 48933703852103)) (node (lf 70926084186193) (lf 118754235842620) (lf 70926084186193) (lf 70926084186193)) (lf 3391869)) (node (node (lf 7046750245) (lf 1080976074177642568) (lf 7046750245) (lf 7046750245)) (node (lf 1513271052884049936) (lf 945853788215459890) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 16980599003) (lf 117660831105108))) (node (node (node (lf 1368199) (lf 112163608395800) (lf 1368199) (lf 1368199)) (node (lf 1098979476296204436) (lf 129755191083116) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 139103053766861) (lf 972867685371576356) (lf 139103053766861) (lf 139103053766861)) (lf 3424553)) (node (node (lf 3422740499) (lf 7084387489496965791790) (lf 3422740499) (lf 3422740499)) (node (lf 96718788228421268288241696) (lf 107764957872188) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 891813885987225656) (lf 7315742795) (lf 7315742795)) (lf 3359063)) (node (node (lf 270351) (lf 918844287360761910) (lf 270351) (lf 270351)) (node (lf 12175328519692063694914) (lf 81373256351756) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662547) (lf 8117540277710028996676) (lf 16443662547) (lf 16443662547)) (lf 13086916632)) (node (node (lf 11476967565) (lf 119860458373204) (lf 11476967565) (lf 11476967565)) (node (lf 8929206034056095482002) (lf 108861583835196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139105067180253) (lf 7084252365015470014480))) (node (node (node (lf 5033517067) (lf 6862999529118679597084) (lf 5033517067) (lf 5033517067)) (node (lf 4362543159) (lf 90166329475108) (lf 4362543159) (lf 4362543159)) (node (lf 876647) (lf 972867686445547556) (lf 876647) (lf 876647)) (lf 3359031)) (node (node (lf 98966516703378) (lf 819754093865517108) (lf 98966516703378) (lf 98966516703378)) (node (lf 11953940559313576148996) (lf 945863680263340100) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639371844329750628) (lf 891813888269008952) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3277149)) (node (node (lf 1564823) (lf 1080966172667183162) (lf 1564823) (lf 1564823)) (node (lf 121509793849541) (lf 7969876222341210996748) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104664576181) (lf 129749620686928) (lf 139104664576181) (lf 139104664576181)) (lf 95668451049518)) (node (node (lf 1581231) (lf 9298239990318203011150) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215052822) (lf 972886381096009798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056431) (lf 864770298930003984)))) (node (node (node (node (lf 1335429) (lf 112161863352344) (lf 1335429) (lf 1335429)) (node (lf 8929061900174174208146) (lf 891789698409218060) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398278219) (lf 6789149506826970382372) (lf 51133398278219) (lf 51133398278219)) (lf 3375377)) (node (node (lf 10537246853) (lf 918839887569354780) (lf 10537246853) (lf 10537246853)) (node (lf 1126004372998078618) (lf 909832139229970470) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258181) (lf 7969876236634862157862) (lf 7047258181) (lf 7047258181)) (lf 3211591)) (node (node (lf 3959660571) (lf 8855337974269622157364) (lf 3959660571) (lf 3959660571)) (node (lf 127008023060679) (lf 972888576562495562) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194347) (lf 909834881834975292) (lf 16175194347) (lf 16175194347)) (lf 3457393)) (node (node (lf 1466531) (lf 1080969471202066496) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 882796796362391590) (lf 113813078204559) (lf 113813078204559)) (lf 16510779608) (lf 112163609141320))) (node (node (node (lf 1220741) (lf 864793387331960856) (lf 1220741) (lf 1220741)) (node (lf 134702591025331) (lf 105015709696056) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126020317460381850) (lf 7305739405685070168100) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359007)) (node (node (lf 7600842263877932630150) (lf 7896134290838605381660) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516155) (lf 860288695843356722) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 882798990822244394) (lf 7047274535) (lf 7047274535)) (lf 3211601)) (node (node (lf 10478164998020239958042) (lf 1135006070466052148) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57729796874309) (lf 118754235899992) (lf 57729796874309) (lf 57729796874309)) (node (lf 13577380161132323209296) (lf 129749620686908) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3383707)) (node (node (lf 1400875) (lf 981894675970031688) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 101165002358840) (lf 50033618214931) (lf 50033618214931)) (lf 16846119099) (lf 837748699420622864))) (node (node (node (lf 13356032135) (lf 13690896408) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 860278799299035172) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 7453367401470543560740) (lf 16980353181) (lf 16980353181)) (lf 3309867)) (node (node (lf 10403094675) (lf 864786791604420654) (lf 10403094675) (lf 10403094675)) (node (lf 106115624272032) (lf 12818448444) (lf 106115624272032) (lf 106115624272032)) (node (lf 16846266603) (lf 101162049568824) (lf 16846266603) (lf 16846266603)) (lf 3211609)) (node (node (lf 188431) (lf 7379562422871689527354) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 6789140486433576091660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 1098986069003403332) (lf 16846315731) (lf 16846315731)) (lf 878300893853155356)) (node (node (lf 1941645) (lf 1080981572004216918) (lf 1941645) (lf 1941645)) (node (lf 51132995625029) (lf 9932963900) (lf 51132995625029) (lf 51132995625029)) (lf 139105000128732) (lf 7084360451406527102992))) (node (node (node (lf 13624254603) (lf 7600869292068403839004) (lf 13624254603) (lf 13624254603)) (node (lf 35737953542169) (lf 972867685841567780) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 801731997163995174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277117)) (node (node (lf 1237015) (lf 918836590645035060) (lf 1237015) (lf 1237015)) (node (lf 125907840311429) (lf 107759119622212) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177963) (lf 909828286778523704) (lf 16175177963) (lf 16175177963)) (lf 3514795)) (node (node (lf 2214830097) (lf 900825484228100160) (lf 2214830097) (lf 2214830097)) (node (lf 121509793849485) (lf 7969939272735994298380) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104664461493) (lf 8707836095766389784658) (lf 139104664461493) (lf 139104664461493)) (lf 112163273736244)) (node (node (lf 1974465) (lf 1135026961187029076) (lf 1974465) (lf 1974465)) (node (lf 1108004270019068102) (lf 118757188632656) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1958079) (lf 9298023783451228373008))))) (node (node (node (node (node (lf 90117) (lf 7896134284241535614992) (lf 90117) (lf 90117)) (node (lf 92484965266054652776169490) (lf 12818645087) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777753) (lf 990907376675291218) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 15944059559941) (lf 9297969746852769595420) (lf 15944059559941) (lf 15944059559941)) (node (lf 12953526453) (lf 1062954526426628132) (lf 12953526453) (lf 12953526453)) (node (lf 1876131) (lf 828753596270444582) (lf 1876131) (lf 1876131)) (lf 3473729)) (node (node (lf 14429642899) (lf 7600923348458071916596) (lf 14429642899) (lf 14429642899)) (node (lf 1026932878448541828) (lf 909835982755938374) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104396091597) (lf 7969939296925250109496) (lf 139104396091597) (lf 139104396091597)) (lf 3228009)) (node (node (lf 10805813393) (lf 963882483328925760) (lf 10805813393) (lf 10805813393)) (node (lf 1062970472097464516) (lf 828752501322219556) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2023639) (lf 878307492667850806))) (node (node (node (lf 1597575) (lf 112162266054680) (lf 1597575) (lf 1597575)) (node (lf 64325255864371) (lf 990868890211549196) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439131) (lf 8707610890496253411364) (lf 121510733439131) (lf 121510733439131)) (lf 3522833)) (node (node (lf 3154255887) (lf 8855301932278463594524) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311931) (lf 105014501376038) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 1062940778773151782) (lf 7852564549) (lf 7852564549)) (lf 3162443)) (node (node (lf 12550643867) (lf 981896881033134132) (lf 12550643867) (lf 12550643867)) (node (lf 8486430125394151096454) (lf 115455096930384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 972886377069330492) (lf 16040911055) (lf 16040911055)) (lf 3277173)) (node (node (lf 1368103) (lf 8855419045659984740416) (lf 1368103) (lf 1368103)) (node (lf 62127843434569) (lf 1098969578476568614) (lf 62127843434569) (lf 62127843434569)) (lf 2056315) (lf 117661435715670))) (node (node (node (lf 11074183301) (lf 112163071459352) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025317) (lf 12819005520) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725718556701) (lf 828752498369429540) (lf 68725718556701) (lf 68725718556701)) (lf 3522847)) (node (node (lf 1225023081257508878) (lf 8043744272225569259548) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 1564855) (lf 882810542673657912) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 828760194950823986) (lf 16577781927) (lf 16577781927)) (lf 3162451)) (node (node (lf 121506840682645) (lf 9298239976024551850036) (lf 121506840682645) (lf 121506840682645)) (node (lf 119310502125765) (lf 1098999263142862940) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852679251) (lf 9002902928456405270596) (lf 7852679251) (lf 7852679251)) (lf 783715955024183312)) (node (node (lf 12550791339) (lf 8855419050058031251528) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020455122562727954) (lf 945857086750343224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727329235005) (lf 79170474541072))) (node (node (node (lf 13422952582) (lf 963883575726948376) (lf 13422952582) (lf 13422952582)) (node (lf 9076653869361651925142) (lf 882810541331480612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 7969885242734605287460) (lf 778319) (lf 778319)) (lf 3162419)) (node (node (lf 12013756563) (lf 963865983540953134) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 6980100156) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 7969876246530466807864) (lf 16846250187) (lf 16846250187)) (lf 3391835)) (node (node (lf 1319063) (lf 8855301948771138011194) (lf 1319063) (lf 1319063)) (node (lf 120410282221707) (lf 7231952416195958210572) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727329169461) (lf 972886378143219782) (lf 68727329169461) (lf 68727329169461)) (lf 819750800632234030)) (node (node (lf 11142328850567594852366) (lf 981897974504915022) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610181) (lf 945863683820109892) (lf 64327403610181) (lf 64327403610181)) (lf 1056863) (lf 7896017190651223769104)))) (node (node (node (node (lf 155655) (lf 8043744265628499492880) (lf 155655) (lf 155655)) (node (lf 102816619602099) (lf 860277698176778252) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972287513) (lf 990910675210174552) (lf 48933972287513) (lf 48933972287513)) (lf 3252619)) (node (node (lf 1206980094170578948) (lf 7084387479601361141788) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 94905178124558541550665754) (lf 860280998456541222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 882796790993616934) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 1261038684137005078) (lf 8855301945472603127860) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 98530627489893313900199942) (lf 972886377539240006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980484325) (lf 8707836081472738623544) (lf 16980484325) (lf 16980484325)) (lf 3195245)) (node (node (lf 1581217) (lf 927847081992372288) (lf 1581217) (lf 1581217)) (node (lf 8707854107422429315212) (lf 945846091634065444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781975) (lf 927848738507571264))) (node (node (node (lf 1597587) (lf 981883680853491736) (lf 1597587) (lf 1597587)) (node (lf 33538930286629) (lf 1098983321835044876) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410684874907) (lf 765702101975515172) (lf 120410684874907) (lf 120410684874907)) (lf 3473689)) (node (node (lf 9731956871) (lf 7896107269240841109532) (lf 9731956871) (lf 9731956871)) (node (lf 35738221977629) (lf 1098969576328912934) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676933) (lf 7969822195638356869162) (lf 15906676933) (lf 15906676933)) (lf 3293515)) (node (node (lf 14698373275) (lf 7896134304032744914996) (lf 14698373275) (lf 14698373275)) (node (lf 44535120453701) (lf 129749620613200) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 118753162035260) (lf 1974385) (lf 1974385)) (lf 3449251)) (node (node (lf 1035927981061849222) (lf 112163608494152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513271052884099144) (lf 828760197903614002) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8255135803) (lf 131955086458947))) (node (node (node (lf 4765048839) (lf 981890277923356696) (lf 4765048839) (lf 4765048839)) (node (lf 1098979476296319140) (lf 120956211945564) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853197) (lf 891802890870947876) (lf 14832853197) (lf 14832853197)) (lf 3309861)) (node (node (lf 1187981) (lf 918833291707449390) (lf 1187981) (lf 1187981)) (node (lf 70922862567481) (lf 105015709335608) (lf 70922862567481) (lf 70922862567481)) (node (lf 7584161865) (lf 7969876243231931924530) (lf 7584161865) (lf 7584161865)) (lf 3293523)) (node (node (lf 990878240020267148) (lf 918839889314185270) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118760746303684) (lf 828743704692326412) (lf 118760746303684) (lf 118760746303684)) (node (lf 7718199347) (lf 1062957271447371844) (lf 7718199347) (lf 7718199347)) (lf 107215269134360)) (node (node (lf 1400997) (lf 1080977173957705806) (lf 1400997) (lf 1400997)) (node (lf 981902380672499858) (lf 1062950677062189112) (lf 981902380672499858) (lf 981902380672499858)) (lf 114852675792889672121417788) (lf 1134986279256260624))) (node (node (node (lf 1812045835) (lf 918829991964557340) (lf 1812045835) (lf 1812045835)) (node (lf 35737953558581) (lf 909832139095752740) (lf 35737953558581) (lf 35737953558581)) (node (lf 1802400) (lf 90166933454884) (lf 1802400) (lf 1802400)) (lf 3326259)) (node (node (lf 99516339626117) (lf 6863008549512073887796) (lf 99516339626117) (lf 99516339626117)) (node (lf 1728707) (lf 909834889686761540) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 7453376419664914595896) (lf 68727060930667) (lf 68727060930667)) (lf 3539291)) (node (node (lf 1269903) (lf 963882482926272570) (lf 1269903) (lf 1269903)) (node (lf 8634004080183119200394) (lf 8707691942095406694412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724936101521842143284) (lf 9002983996548232970314) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 112161864310830)) (node (node (lf 16040452263) (lf 8855401038958056620110) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587207) (lf 1062957274131955780) (lf 48934106587207) (lf 48934106587207)) (lf 909407) (lf 7084369458605781860368)))) (node (node (node (node (lf 1106053) (lf 112160655245336) (lf 1106053) (lf 1106053)) (node (lf 6863008549520194945170) (lf 105012756185100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564384969) (lf 120956212019292) (lf 14564384969) (lf 14564384969)) (lf 3244301)) (node (node (lf 10537279629) (lf 8855274910680699322396) (lf 10537279629) (lf 10537279629)) (node (lf 138001260044443) (lf 882810541465698342) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 1062940778772791334) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 10330573028833030774806) (lf 900818887158333492) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 118211393167559) (lf 1098987168514957382) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211023) (lf 1098979471933636664) (lf 7584211023) (lf 7584211023)) (lf 3342701)) (node (node (lf 1351843) (lf 9298086860234290741312) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465358) (lf 1098968478964940836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577896633) (lf 981891934036115520))) (node (node (node (lf 4630618117) (lf 900819985864507416) (lf 4630618117) (lf 4630618117)) (node (lf 11363716799950966136882) (lf 105014501736486) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 990912328639266970) (lf 7969795170742057713700) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391773)) (node (node (lf 11745222791) (lf 963882480913006620) (lf 11745222791) (lf 11745222791)) (node (lf 11658900734477227950108) (lf 105014769811498) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15369543845) (lf 972870983906459690) (lf 15369543845) (lf 15369543845)) (lf 3490127)) (node (node (lf 51131384569869) (lf 963869282075836468) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729796874311) (lf 115455701016658) (lf 57729796874311) (lf 57729796874311)) (node (lf 13577380161132323242088) (lf 1062968266563715132) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3416479)) (node (node (lf 7046897703) (lf 1135019269706186824) (lf 7046897703) (lf 7046897703)) (node (lf 1728595) (lf 972875385979732018) (lf 1728595) (lf 1728595)) (lf 16980598971) (lf 702640708586242064))) (node (node (node (lf 1630343) (lf 109956800512024) (lf 1630343) (lf 1630343)) (node (lf 1499191) (lf 129752305074271) (lf 1499191) (lf 1499191)) (node (lf 121510733389981) (lf 90166933291044) (lf 121510733389981) (lf 121510733389981)) (lf 3162411)) (node (node (lf 3422773267) (lf 837765193840148526) (lf 3422773267) (lf 3422773267)) (node (lf 11806492703664705601568) (lf 107758515421244) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 909828284765143096) (lf 7315742763) (lf 7315742763)) (lf 3424599)) (node (node (lf 778273) (lf 112162400534582) (lf 778273) (lf 778273)) (node (lf 12175256455500754599946) (lf 945837295004172300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662515) (lf 972885278631592004) (lf 16443662515) (lf 16443662515)) (lf 117658683621400)) (node (node (lf 15906201765) (lf 131955086458964) (lf 15906201765) (lf 15906201765)) (node (lf 51133264076883) (lf 9932767292) (lf 51133264076883) (lf 51133264076883)) (lf 139104664527069) (lf 918820095554453520))) (node (node (node (lf 9597722763) (lf 7084360458003596869660) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558553) (lf 945860936114782244) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 1062939679261524004) (lf 942183) (lf 942183)) (lf 3424567)) (node (node (lf 98966046916740) (lf 9297978767246163886132) (lf 98966046916740) (lf 98966046916740)) (node (lf 97926681115941660810297348) (lf 972885278027612228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1639378441600868458) (lf 8707755016679445807160) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3293533)) (node (node (lf 1564815) (lf 1135009369000935482) (lf 1564815) (lf 1564815)) (node (lf 130305886871749) (lf 7969885229540465754124) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980549861) (lf 134148204068944) (lf 16980549861) (lf 16980549861)) (lf 981880387217866798)) (node (node (lf 1433745) (lf 981902372551442516) (lf 1433745) (lf 1433745)) (node (lf 119311441748167) (lf 108861584113734) (lf 119311441748167) (lf 119311441748167)) (lf 2056383) (lf 7896071233846752313360)))) (node (node (node (node (lf 1597573) (lf 95663149137944) (lf 1597573) (lf 1597573)) (node (lf 8929061901273685835922) (lf 909804096918732812) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 747687702123823140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408145)) (node (node (lf 13758603405) (lf 7600923335263932383260) (lf 13758603405) (lf 13758603405)) (node (lf 1126004372998013082) (lf 105014501179430) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258149) (lf 882796793409601574) (lf 7047258149) (lf 7047258149)) (lf 3227975)) (node (node (lf 6107144219) (lf 9298059832039456702516) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 990902975072010314) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194343) (lf 107757508788284) (lf 16175194343) (lf 16175194343)) (lf 3482023)) (node (node (lf 1351717) (lf 1135012667535818816) (lf 1351717) (lf 1351717)) (node (lf 130855776895174) (lf 91269397872678) (lf 130855776895174) (lf 130855776895174)) (lf 16510779576) (lf 109964249694280))) (node (node (node (lf 1351813) (lf 112162668757016) (lf 1351813) (lf 1351813)) (node (lf 99517816152213) (lf 107764958527556) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 7453313358275015016484) (lf 1810525) (lf 1810525)) (lf 3408159)) (node (node (lf 1187857) (lf 8043708243428550230044) (lf 1187857) (lf 1187857)) (node (lf 516151) (lf 882810542271004722) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 7969876238833885413418) (lf 6912794663) (lf 6912794663)) (lf 3244369)) (node (node (lf 85837127663781805736280076) (lf 8043744285419708792884) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333745221) (lf 1062968266563772504) (lf 57730333745221) (lf 57730333745221)) (node (lf 13577380161132188991568) (lf 134148204068924) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3408255)) (node (node (lf 10994520702000933650442) (lf 1080973869248577608) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 63228026183699) (lf 882806691967041592) (lf 63228026183699) (lf 63228026183699)) (lf 9298289549712696230074) (lf 864770297587499024))) (node (node (node (lf 9664774276) (lf 117661435084824) (lf 9664774276) (lf 9664774276)) (node (lf 101717107957911) (lf 860280998322323492) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053652125) (lf 882795692287361060) (lf 139103053652125) (lf 139103053652125)) (lf 3326251)) (node (node (lf 12013707411) (lf 918844286823890990) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 6375997500) (lf 1597507) (lf 1597507)) (node (lf 15906726091) (lf 1062950674377441336) (lf 15906726091) (lf 15906726091)) (lf 3227993)) (node (node (lf 778263) (lf 918839889582620730) (lf 778263) (lf 778263)) (node (lf 120410416455883) (lf 738667310071709708) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 7748542346939895201862) (lf 16846315699) (lf 16846315699)) (lf 878307490923020316)) (node (node (lf 129753781928076) (lf 1135024767532761174) (lf 129753781928076) (lf 129753781928076)) (node (lf 64327672045651) (lf 129752305074236) (lf 64327672045651) (lf 64327672045651)) (lf 139105000063196) (lf 7379508356586416799760))) (node (node (node (lf 11476885643) (lf 810733700471226396) (lf 11476885643) (lf 11476885643)) (node (lf 3825639449) (lf 990896932388569124) (lf 3825639449) (lf 3825639449)) (node (lf 1892581) (lf 828753594928267302) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 3691192343) (lf 837768492375031860) (lf 3691192343) (lf 3691192343)) (node (lf 1026932878649893058) (lf 1062957277017636932) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104127639757) (lf 8707773031077955321912) (lf 139104127639757) (lf 139104127639757)) (lf 3162467)) (node (node (lf 4362346525) (lf 7896107289032050409536) (lf 4362346525) (lf 4362346525)) (node (lf 130305886871693) (lf 9002956940865608237068) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135041812513980596) (lf 1062968266563846232) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 107214463991860)) (node (node (lf 1974417) (lf 1135039055815114836) (lf 1974417) (lf 1974417)) (node (lf 972895731106496662) (lf 120956211920976) (lf 972895731106496662) (lf 972895731106496662)) (lf 137455464202430) (lf 918844284810625040))))) (node (node (node (node (node (lf 155653) (lf 981863889644453904) (lf 155653) (lf 155653)) (node (lf 92487031319406406334308386) (lf 134153237332063) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106603593) (lf 115458653880402) (lf 48934106603593) (lf 48934106603593)) (lf 3187075)) (node (node (lf 9887580933094851559428) (lf 6863008536317934354460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105565532897460) (lf 1062939679261450276) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925351) (lf 7969822193439333613606) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 12282159239) (lf 864790090139303988) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 108858027147334) (lf 1630279) (lf 1630279)) (node (lf 16980517101) (lf 8707809059874974351416) (lf 16980517101) (lf 16980517101)) (lf 3309929)) (node (node (lf 12953329821) (lf 981896881838440512) (lf 12953329821) (lf 12953329821)) (node (lf 990904631520952460) (lf 90169886081060) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023607) (lf 900827140743299136))) (node (node (node (lf 1204363) (lf 927840484519739416) (lf 1204363) (lf 1204363)) (node (lf 33538661834789) (lf 105012756545548) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139083) (lf 6789167521225479897124) (lf 138003542139083) (lf 138003542139083)) (lf 3375385)) (node (node (lf 5301739535) (lf 9298023790048298139676) (lf 5301739535) (lf 5301739535)) (node (lf 33539064504349) (lf 1062954526560845862) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564517) (lf 828755793951522858) (lf 7852564517) (lf 7852564517)) (lf 3195211)) (node (node (lf 14698127515) (lf 1080976072835465268) (lf 14698127515) (lf 14698127515)) (node (lf 8486466154191170060422) (lf 120952655151184) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911023) (lf 108858631045180) (lf 16040911023) (lf 16040911023)) (lf 3309941)) (node (node (lf 3691372583) (lf 9298140903429819285568) (lf 3691372583) (lf 3691372583)) (node (lf 44535523123217) (lf 828755799857102890) (lf 44535523123217) (lf 44535523123217)) (lf 8389615731) (lf 117661435977814))) (node (node (node (lf 13221666949) (lf 927847081589604376) (lf 13221666949) (lf 13221666949)) (node (lf 134702591025301) (lf 9932890192) (lf 134702591025301) (lf 134702591025301)) (node (lf 1567320846287716436) (lf 8707691955289546227748) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3178789)) (node (node (lf 1225023081257508876) (lf 9298239962830412316700) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 1564847) (lf 101161445752888) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 972875381952970802) (lf 15503777959) (lf 15503777959)) (lf 3195219)) (node (node (lf 121506572181645) (lf 7084387493895012302902) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490512069) (lf 129749620686943) (lf 13490512069) (lf 13490512069)) (node (lf 7852679219) (lf 7969903274725300846660) (lf 7852679219) (lf 7852679219)) (lf 878307490117713936)) (node (node (lf 15772016811) (lf 113263388557390) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020456222074355730) (lf 972878684514615352) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 68726792364093) (lf 963849490866044944))) (node (node (node (lf 13422952580) (lf 131948912214040) (lf 13422952580) (lf 13422952580)) (node (lf 9076653869361651826838) (lf 882795693293994020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832836769) (lf 891802893152731172) (lf 14832836769) (lf 14832836769)) (lf 3227955)) (node (node (lf 14161240211) (lf 981880382318870574) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 129755190755388) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 8117450199120411656248) (lf 16846250155) (lf 16846250155)) (lf 3440987)) (node (node (lf 1319055) (lf 9298023806540972556346) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 7453313345080875483148) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936101522781798452) (lf 1098987168515031110) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 837765199141748782)) (node (node (lf 11142328850567594819598) (lf 1080977167783460942) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 972885281584382020) (lf 64327672045637) (lf 64327672045637)) (lf 1007735) (lf 8043591143241168617488)))) (node (node (node (node (lf 155659) (lf 810733698323546136) (lf 155659) (lf 155659)) (node (lf 133602945179827) (lf 738667311078342668) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549287205854937160) (lf 118757188763736) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3285391)) (node (node (lf 1206980094371930116) (lf 7379535384781250838556) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 102816351084699) (lf 860285396503117862) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 891803990382575654) (lf 1925315) (lf 1925315)) (lf 3195205)) (node (node (lf 1261056276323049494) (lf 9298023803242437673012) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 98531217785703672605851654) (lf 990900776048754758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676941) (lf 9002983986652628320312) (lf 15906676941) (lf 15906676941)) (lf 3244397)) (node (node (lf 303139) (lf 7896134310629814681664) (lf 303139) (lf 303139)) (node (lf 1062970472097415308) (lf 972867689398337572) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577781943) (lf 107215269298240))) (node (node (node (lf 7158066364012550996100) (lf 1080962874132037656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325524332597) (lf 1098955282677751820) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407855771) (lf 7748398213060121411620) (lf 138003407855771) (lf 138003407855771)) (lf 3490073)) (node (node (lf 13892722831) (lf 9298059818845317169180) (lf 13892722831) (lf 13892722831)) (node (lf 68723839311925) (lf 882810541734133802) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676901) (lf 828755796904312874) (lf 15906676901) (lf 15906676901)) (lf 3342667)) (node (node (lf 8043618171440365453450) (lf 8043708256622689763380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933166964805) (lf 134148203995216) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856946257) (lf 6979977276) (lf 62129856946257) (lf 62129856946257)) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 963882483865796680) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513254010252492816) (lf 97866467475506) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 16980599027) (lf 963883580894396494))) (node (node (node (lf 1171591) (lf 1080969471201902616) (lf 1171591) (lf 1171591)) (node (lf 1098979476296319124) (lf 12819005544) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353243) (lf 909817289648865316) (lf 16980353243) (lf 16980353243)) (lf 3326245)) (node (node (lf 1319057) (lf 810743596075876398) (lf 1319057) (lf 1319057)) (node (lf 11806208975238779568160) (lf 1062950674377728056) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282160193960349040712) (lf 8117540267814424346674) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342675)) (node (node (lf 990879889489035404) (lf 864791189650931766) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663051) (lf 81373256187916) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 1098986069003206724) (lf 16577896691) (lf 16577896691)) (lf 109964249595928)) (node (node (lf 1400973) (lf 1135020369486250062) (lf 1400973) (lf 1400973)) (node (lf 1089988771729391762) (lf 1098979474081218616) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 139105067245805) (lf 6641530507245635469328))) (node (node (node (lf 2885787659) (lf 783712102706954268) (lf 2885787659) (lf 2885787659)) (node (lf 3825655861) (lf 909817291058266148) (lf 3825655861) (lf 3825655861)) (node (lf 1769632) (lf 1062939679261327396) (lf 1769632) (lf 1769632)) (lf 3375413)) (node (node (lf 810733704834072708) (lf 7084369478396991160372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1613893) (lf 909834883244310596) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 891813886658396216) (lf 68727060930661) (lf 68727060930661)) (lf 3178845)) (node (node (lf 1564827) (lf 1080976073238118458) (lf 1564827) (lf 1564827)) (node (lf 8634058123378647646346) (lf 76972793757708) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980549875) (lf 972892974139195472) (lf 16980549875) (lf 16980549875)) (lf 927837191689322542)) (node (node (lf 16040452239) (lf 9298122896727891165262) (lf 16040452239) (lf 16040452239)) (node (lf 65426780905495) (lf 1098986071150985284) (lf 65426780905495) (lf 65426780905495)) (lf 115457138689183988937637950) (lf 7084387473004291375120)))) (node (node (node (node (lf 1138821) (lf 85767544340504) (lf 1138821) (lf 1138821)) (node (lf 8929061901273753084066) (lf 882810539720867852) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1777865) (lf 134150351650920) (lf 1777865) (lf 1777865)) (lf 3293453)) (node (node (lf 112710479126669) (lf 9297996768450533867548) (lf 112710479126669) (lf 112710479126669)) (node (lf 855786745484361882) (lf 882796792805621798) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315726437) (lf 1098969576328626214) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 1261056277933719577) (lf 7896107282434980642868) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 127007486189767) (lf 111057050402890) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584210991) (lf 9003074058645175894072) (lf 7584210991) (lf 7584210991)) (lf 3285391)) (node (node (lf 1368227) (lf 963875879145603136) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929432590) (lf 828753600833847334) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577667257) (lf 1080971125838446656))) (node (node (node (lf 4630814725) (lf 112162400288792) (lf 4630814725) (lf 4630814725)) (node (lf 101716973740197) (lf 105014770171946) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126020867820241050) (lf 828752495416639524) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3490077)) (node (node (lf 13892706439) (lf 1080976071224852508) (lf 13892706439) (lf 13892706439)) (node (lf 1564735) (lf 93465468461098) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 990885382684377130) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539279)) (node (node (lf 10478020867438799962124) (lf 981883680853753908) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 57730333745223) (lf 1062964968028889170) (lf 57730333745223) (lf 57730333745223)) (node (lf 13577312605488510992464) (lf 1098997064119550012) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539325)) (node (node (lf 7046897701) (lf 7896134315027861192776) (lf 7046897701) (lf 7046897701)) (node (lf 50033618231379) (lf 97866467835954) (lf 50033618231379) (lf 50033618231379)) (lf 16846315739) (lf 783705503086870544))) (node (node (node (lf 13355835527) (lf 1135017065582231576) (lf 13355835527) (lf 13355835527)) (node (lf 31339772796967) (lf 134153237594228) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353229) (lf 1098968476816998436) (lf 16980353229) (lf 16980353229)) (lf 3244331)) (node (node (lf 5570453523) (lf 7379562416274619760686) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705568800) (lf 108858027065404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 101160438956088) (lf 7181262891) (lf 7181262891)) (lf 3473751)) (node (node (lf 221207) (lf 1080963973643927606) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 972858892768444428) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880275) (lf 8707836088069808390212) (lf 16577880275) (lf 16577880275)) (lf 117660831105048)) (node (node (lf 1351821) (lf 138552156323924) (lf 1351821) (lf 1351821)) (node (lf 48933972369477) (lf 115458653700156) (lf 48933972369477) (lf 48933972369477)) (lf 1139548161054703836) (lf 702640712344371216))) (node (node (node (lf 10403029131) (lf 7379508363183486566428) (lf 10403029131) (lf 10403029131)) (node (lf 3825655833) (lf 945846088077295652) (lf 3825655833) (lf 3825655833)) (node (lf 942187) (lf 6789167522324991524902) (lf 942187) (lf 942187)) (lf 3359035)) (node (node (lf 810733704834072708) (lf 7084387492795500675124) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11953940565910645915652) (lf 990899676537126980) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441399517284) (lf 9002902921859335503928) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342685)) (node (node (lf 855771900466610318) (lf 9298239979323086733370) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 112713566560397) (lf 972854491232206860) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980549813) (lf 1099008059235991632) (lf 16980549813) (lf 16980549813)) (lf 1080959579020197934)) (node (node (lf 1974447) (lf 1080981565829988436) (lf 1974447) (lf 1974447)) (node (lf 119311441649815) (lf 1098987170662613062) (lf 119311441649815) (lf 119311441649815)) (lf 2023663) (lf 8043645186436697161744)))) (node (node (node (node (lf 1138823) (lf 819754091852234776) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 76972189941772) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 7231871364596804927524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440913)) (node (node (lf 7526974222789667537028) (lf 864776895999770652) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9224227823600260169882) (lf 91265841102886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 891803992664358950) (lf 7852630117) (lf 7852630117)) (lf 3260743)) (node (node (lf 6107389979) (lf 927853685504589876) (lf 6107389979) (lf 6107389979)) (node (lf 118211393151111) (lf 111057654505546) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194319) (lf 972885277557686332) (lf 16175194319) (lf 16175194319)) (lf 3539313)) (node (node (lf 10773348927598900822020) (lf 8043744292016778559552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 113813011087502) (lf 945847191145693222) (lf 113813011087502) (lf 113813011087502)) (lf 135256306548920) (lf 963880284506996808))) (node (node (node (lf 1613957) (lf 102260219002904) (lf 1613957) (lf 1613957)) (node (lf 134702322573477) (lf 107762072412228) (lf 134702322573477) (lf 134702322573477)) (node (lf 68725718605909) (lf 828752496758816804) (lf 68725718605909) (lf 68725718605909)) (lf 3440927)) (node (node (lf 44531361898509) (lf 8855364982673246896156) (lf 44531361898509) (lf 44531361898509)) (node (lf 516143) (lf 97862910869554) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 93465468338218) (lf 16040911047) (lf 16040911047)) (lf 3260753)) (node (node (lf 86322065875085) (lf 9298122882434240004148) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333810761) (lf 1098997064119607384) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194349) (lf 891820483728162884) (lf 16175194349) (lf 16175194349)) (lf 3506559)) (node (node (lf 10994736881380318601250) (lf 1135017065582329928) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438020456222141603906) (lf 891813891221798968) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2072701) (lf 900799095143333904))) (node (node (node (lf 109960827551876) (lf 119860458373144) (lf 109960827551876) (lf 109960827551876)) (node (lf 135802102669479) (lf 860285396368900132) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135028616763637916) (lf 7969876235535350530084) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3359023)) (node (node (lf 14161191059) (lf 900815588623450158) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 115455096930364) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 7305793459875714990136) (lf 15906726059) (lf 15906726059)) (lf 3277145)) (node (node (lf 778255) (lf 864793388674187322) (lf 778255) (lf 778255)) (node (lf 129206509478091) (lf 7969732107153134878732) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 972886377069412422) (lf 16309182643) (lf 16309182643)) (lf 112161126055964)) (node (node (lf 1433647) (lf 1135026966556016730) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 134150351650876) (lf 64327135158341) (lf 64327135158341)) (lf 139104597410012) (lf 918833289694183440))) (node (node (node (lf 13624369291) (lf 7896017197248293535772) (lf 13624369291) (lf 13624369291)) (node (lf 4362543129) (lf 990882084351082532) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 7231952430489609371686) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 5838675991) (lf 9297996781644673400884) (lf 5838675991) (lf 5838675991)) (node (lf 918844288368394372) (lf 1062957271447494724) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16980484331) (lf 9002920936257845018680) (lf 16980484331) (lf 16980484331)) (lf 3309923)) (node (node (lf 2214797329) (lf 9298059838636526469184) (lf 2214797329) (lf 2214797329)) (node (lf 130306960629957) (lf 9002983962463372509196) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986667575) (lf 1099008059235991656) (lf 7986667575) (lf 7986667575)) (lf 963877534721294388)) (node (node (lf 131954281660560) (lf 8855419057754612645974) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108004270019068054) (lf 9932963920) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8658067569) (lf 927853683088670736))))) (node (node (node (node (node (lf 286725) (lf 1080943082922999824) (lf 286725) (lf 286725)) (node (lf 92487031301390908245950482) (lf 105013293711372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106603545) (lf 1062964970713350226) (lf 48934106603545) (lf 48934106603545)) (lf 3219847)) (node (node (lf 1206973497100812292) (lf 918834390011133980) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1531963) (lf 1098983323445657636) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 828753597881057318) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 14429905047) (lf 7896071253637961613364) (lf 14429905047) (lf 14429905047)) (node (lf 47834058006599) (lf 945864786217418822) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177933) (lf 8117540271112959230008) (lf 16175177933) (lf 16175177933)) (lf 3342697)) (node (node (lf 1319069) (lf 1080976073640771648) (lf 1319069) (lf 1319069)) (node (lf 1062962225558880396) (lf 882795696850763812) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577880279) (lf 112163072270400))) (node (node (node (lf 1335435) (lf 98961684070424) (lf 1335435) (lf 1335435)) (node (lf 64325524299827) (lf 76972794044428) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733373595) (lf 765702100633337892) (lf 121510733373595) (lf 121510733373595)) (lf 3408153)) (node (node (lf 5301985295) (lf 918844285615931420) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860085) (lf 1062940778773078054) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778560549) (lf 7231952432688632627242) (lf 6778560549) (lf 6778560549)) (lf 3244363)) (node (node (lf 12550627475) (lf 1135019268364009524) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 12818645072) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 972888576092618812) (lf 16040714415) (lf 16040714415)) (lf 3342709)) (node (node (lf 819750800901554310) (lf 9298239982621621616704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843434513) (lf 93468420964394) (lf 62127843434513) (lf 62127843434513)) (lf 8389615707) (lf 119860459233370))) (node (node (node (lf 13221798021) (lf 105558753935384) (lf 13221798021) (lf 13221798021)) (node (lf 134702322458773) (lf 115458653806674) (lf 134702322458773) (lf 134702322458773)) (node (lf 1567303803656110108) (lf 9002839860469435924516) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3227941)) (node (node (lf 1187983) (lf 6862999539014284247086) (lf 1187983) (lf 1187983)) (node (lf 1581121) (lf 945860937456959544) (lf 1581121) (lf 1581121)) (node (lf 1108016365720617126) (lf 97863514685490) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227987)) (node (node (lf 720662262378037388) (lf 9297996782744185028662) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14564270279) (lf 134148204068959) (lf 14564270279) (lf 14564270279)) (node (lf 7986896947) (lf 972885277557784644) (lf 7986896947) (lf 7986896947)) (lf 112161125957648)) (node (node (lf 15772115115) (lf 963883583645859918) (lf 15772115115) (lf 15772115115)) (node (lf 133605361377491) (lf 990893083024130104) (lf 133605361377491) (lf 133605361377491)) (lf 114852675792889672658419772) (lf 981863889643962384))) (node (node (node (lf 1138699) (lf 138546787287064) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 891817740586237988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1802456) (lf 7969903257133114802212) (lf 1802456) (lf 1802456)) (lf 3277107)) (node (node (lf 14161436819) (lf 1080959575597416494) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 129749620613180) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 882806689014251576) (lf 15772246187) (lf 15772246187)) (lf 3473755)) (node (node (lf 1564833) (lf 9298059835337991585850) (lf 1564833) (lf 1564833)) (node (lf 8634058124478226456770) (lf 7969822179145682452492) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724904574675183108148) (lf 111057654382666) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 864786796906020910)) (node (node (lf 11745452199) (lf 1135020364117213262) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262711230546) (lf 990899680093896772) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1007711) (lf 8855247882485865283600)))) (node (node (node (node (lf 286739) (lf 837755296490422296) (lf 286739) (lf 286739)) (node (lf 133603213615283) (lf 860278797688422412) (lf 133603213615283) (lf 133603213615283)) (node (lf 14564384969) (lf 1062968269248233560) (lf 14564384969) (lf 14564384969)) (lf 3318163)) (node (node (lf 10537246859) (lf 918836589034422300) (lf 10537246859) (lf 10537246859)) (node (lf 138001260109995) (lf 860288695038050342) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 91264834306086) (lf 1990851) (lf 1990851)) (lf 3227973)) (node (node (lf 10330573028833030774806) (lf 918844287226544180) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 98531217821732469624815622) (lf 108858631249990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484301) (lf 9003002001051137835064) (lf 16980484301) (lf 16980484301)) (lf 3260781)) (node (node (lf 352291) (lf 8043708263219759530048) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 990882087907852324) (lf 1695823) (lf 1695823)) (lf 16577650871) (lf 963875884313002048))) (node (node (node (lf 1089541) (lf 1135006070465789976) (lf 1089541) (lf 1089541)) (node (lf 64325255864357) (lf 105014367518756) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407790235) (lf 7969759141945038684196) (lf 138003407790235) (lf 138003407790235)) (lf 3522841)) (node (node (lf 11745222795) (lf 927853683893977116) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311901) (lf 882798991828877354) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 882798990016872490) (lf 16443547845) (lf 16443547845)) (lf 3359055)) (node (node (lf 1286173) (lf 8855364995867386429492) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 972892974609006674) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722695761) (lf 115455700910140) (lf 62129722695761) (lf 62129722695761)) (lf 3219847)) (node (node (lf 3825524773) (lf 981896882375311432) (lf 3825524773) (lf 3825524773)) (node (lf 1513271052884099088) (lf 882803393432158258) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16980599019) (lf 963883583041880142))) (node (node (node (lf 1237127) (lf 1135012667535654936) (lf 1237127) (lf 1237127)) (node (lf 1098977826827436180) (lf 9932963935) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853149) (lf 90165322678308) (lf 14832853149) (lf 14832853149)) (lf 3375401)) (node (node (lf 1204243) (lf 6863008546213539004462) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705601592) (lf 1098983324787834936) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 882806686598266936) (lf 1925227) (lf 1925227)) (lf 3424597)) (node (node (lf 270359) (lf 8855301946572114755638) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 882786900220870668) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 7969939303522319876164) (lf 16846332147) (lf 16846332147)) (lf 13691543576)) (node (node (lf 1941675) (lf 117661435084884) (lf 1941675) (lf 1941675)) (node (lf 1089990970752647314) (lf 107762072191036) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 139105067245789) (lf 6862891436130552741904))) (node (node (node (lf 5033271307) (lf 6715425576528734748700) (lf 5033271307) (lf 5033271307)) (node (lf 31339772813337) (lf 105014366961700) (lf 31339772813337) (lf 31339772813337)) (node (lf 876645) (lf 8117513238520078680100) (lf 876645) (lf 876645)) (lf 3424565)) (node (node (lf 85771907383428) (lf 918834391621746740) (lf 85771907383428) (lf 85771907383428)) (node (lf 11953940565910847266882) (lf 107758515519556) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13429788193594314408036) (lf 7969885253729721565240) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244381)) (node (node (lf 1237135) (lf 1135019268766662714) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 882782498147827724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662517) (lf 118754235842640) (lf 16443662517) (lf 16443662517)) (lf 95663149137955)) (node (node (lf 8781505959233624260750) (lf 9298140911126400680014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 108861583917126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056439) (lf 918839886764048400)))) (node (node (node (node (lf 1204357) (lf 1134992876326060056) (lf 1204357) (lf 1204357)) (node (lf 8929043885775664726162) (lf 882782499154460684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 1099008061383540844) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 13758505101) (lf 7379562406379015110684) (lf 13758505101) (lf 13758505101)) (node (lf 1126004372998078634) (lf 891817740720455718) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852597349) (lf 882796791798988838) (lf 7852597349) (lf 7852597349)) (lf 3162439)) (node (node (lf 1269787) (lf 8043681235024925491252) (lf 1269787) (lf 1269787)) (node (lf 113812943986823) (lf 945866978798223434) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449731119) (lf 891820483057057852) (lf 7449731119) (lf 7449731119)) (lf 3375473)) (node (node (lf 1400995) (lf 981890277923520576) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 91269397708838) (lf 131405532717255) (lf 131405532717255)) (lf 16443449529) (lf 1135014321366990912))) (node (node (node (lf 1155205) (lf 100061195714584) (lf 1155205) (lf 1155205)) (node (lf 101716973740181) (lf 105015307042866) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126020867820175514) (lf 7231952429390097743908) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3522845)) (node (node (lf 13892968591) (lf 1135019266753396764) (lf 13892968591) (lf 13892968591)) (node (lf 532543) (lf 1098971775352168490) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 1098971775351881770) (lf 7047274567) (lf 7047274567)) (lf 3178833)) (node (node (lf 10478164982626875817996) (lf 1080962874132299828) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48933703852101) (lf 990910671653404760) (lf 48933703852101) (lf 48933703852101)) (node (lf 13577380161132323242064) (lf 120953259130940) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3359103)) (node (node (lf 162734700691494) (lf 963880277192114248) (lf 162734700691494) (lf 162734700691494)) (node (lf 63228026216531) (lf 1098976175546335282) (lf 63228026216531) (lf 63228026216531)) (lf 16846250203) (lf 810727101253746704))) (node (node (node (lf 13355901063) (lf 113263388508184) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407757334) (lf 134150351650911) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832738461) (lf 7305793448880598712356) (lf 14832738461) (lf 14832738461)) (lf 3260715)) (node (node (lf 10134659219) (lf 918839888777314350) (lf 10134659219) (lf 10134659219)) (node (lf 12953526433) (lf 111057050353724) (lf 12953526433) (lf 12953526433)) (node (lf 16040960235) (lf 972878680487854136) (lf 16040960235) (lf 16040960235)) (lf 3178841)) (node (node (lf 778267) (lf 1135007169977679926) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 1098959682335047692) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880243) (lf 9002983993249698086980) (lf 16577880243) (lf 16577880243)) (lf 783715955829489692)) (node (node (lf 1941669) (lf 981902380201885782) (lf 1941669) (lf 1941669)) (node (lf 64327403610195) (lf 118757188632636) (lf 64327403610195) (lf 64327403610195)) (lf 139105000128748) (lf 783705505637187600))) (node (node (node (lf 11476770955) (lf 918833290499489820) (lf 11476770955) (lf 11476770955)) (node (lf 4362543157) (lf 972882533879054372) (lf 4362543157) (lf 4362543157)) (node (lf 942147) (lf 6789203551122010554406) (lf 942147) (lf 942147)) (lf 3506491)) (node (node (lf 98966516703364) (lf 7379535397975390371892) (lf 98966516703364) (lf 98966516703364)) (node (lf 125907840344261) (lf 107764958167108) (lf 125907840344261) (lf 125907840344261)) (node (lf 1639378441600868452) (lf 7969903268128231079992) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3318163)) (node (node (lf 2214830105) (lf 918844288031850560) (lf 2214830105) (lf 2214830105)) (node (lf 130306960629963) (lf 76972793921548) (lf 130306960629963) (lf 130306960629963)) (node (lf 16443547829) (lf 972892975212986450) (lf 16443547829) (lf 16443547829)) (lf 1135002774548742190)) (node (node (lf 1581201) (lf 1080983764853276756) (lf 1581201) (lf 1581201)) (node (lf 135804116164807) (lf 972888580119265354) (lf 135804116164807) (lf 135804116164807)) (lf 2023615) (lf 8855301925681393827856)))) (node (node (node (node (lf 1204359) (lf 864790088797028376) (lf 1204359) (lf 1204359)) (node (lf 33538930286643) (lf 945832893937762316) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439179) (lf 747687703466000420) (lf 121510733439179) (lf 121510733439179)) (lf 3457297)) (node (node (lf 1171471) (lf 7896071240443822080028) (lf 1171471) (lf 1171471)) (node (lf 35738222026805) (lf 945860936248999974) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693637) (lf 91266445082662) (lf 7315693637) (lf 7315693637)) (lf 3342663)) (node (node (lf 10537361555) (lf 112162266316852) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489772093634) (lf 1062960569982378058) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943823) (lf 107759119401020) (lf 16040943823) (lf 16040943823)) (lf 3178869)) (node (node (lf 15369412773) (lf 8855401031261475225664) (lf 15369412773) (lf 15369412773)) (node (lf 130855776895118) (lf 972868788909965350) (lf 130855776895118) (lf 130855776895118)) (lf 16510550200) (lf 113263389466702))) (node (node (node (lf 10000375941) (lf 1135009369000722456) (lf 10000375941) (lf 10000375941)) (node (lf 134702322573461) (lf 108861584040006) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398294557) (lf 7748461263454904713252) (lf 51133398294557) (lf 51133398294557)) (lf 3473695)) (node (node (lf 1224996691971784716) (lf 1080949679992766492) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581247) (lf 97863514972210) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 7231952437086679138354) (lf 16040911015) (lf 16040911015)) (lf 3293521)) (node (node (lf 121506572230805) (lf 8855419039062914973748) (lf 121506572230805) (lf 121506572230805)) (node (lf 12101532535098123534404) (lf 120953259155548) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16175186156) (lf 7969885260326791331908) (lf 16175186156) (lf 16175186156)) (lf 79167186206736)) (node (node (lf 10994736874783047434250) (lf 8043744296414825070664) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 909828289731313720) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 68727329366109) (lf 112159849906192))) (node (node (node (lf 109960827551876) (lf 131955086458904) (lf 109960827551876) (lf 109960827551876)) (node (lf 7010591510958326464662) (lf 860288694903832612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 882795693897973796) (lf 778331) (lf 778331)) (lf 3440943)) (node (node (lf 12013723795) (lf 112161863663662) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 118753631862844) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 7453367412465659838520) (lf 16040943819) (lf 16040943819)) (lf 3293529)) (node (node (lf 86441664369572614215221262) (lf 7896071256936496496698) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813212455051) (lf 6789149493632830849036) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224480056519836713138) (lf 108858631127110) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112163273539612)) (node (node (lf 25841409253391) (lf 1135039061183922288) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076869) (lf 891820488291565636) (lf 51133264076869) (lf 51133264076869)) (lf 1056887) (lf 7600869285471334072336))) (node (node (node (lf 13624500363) (lf 8043591149838238384156) (lf 13624500363) (lf 13624500363)) (node (lf 12416639157) (lf 105014367158308) (lf 12416639157) (lf 12416639157)) (node (lf 1990885) (lf 7305739406784581795878) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 5838921751) (lf 7379562419573154644020) (lf 5838921751) (lf 5838921751)) (node (lf 8412634141899923931268) (lf 1098986074036666436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726093) (lf 972878680488017976) (lf 15906726093) (lf 15906726093)) (lf 3178857)) (node (node (lf 4362346521) (lf 927853686309896256) (lf 4362346521) (lf 4362346521)) (node (lf 121509793800333) (lf 747687708029403172) (lf 121509793800333) (lf 121509793800333)) (lf 2023667) (lf 981891933230809140)) (node (node (lf 1466419) (lf 9298140915524447191126) (lf 1466419) (lf 1466419)) (node (lf 1108004270018969750) (lf 134150351650896) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8658067521) (lf 112159850397712))))))
set_option maxRecDepth 524288 in
private def p21383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x139c248429985820a62705c03b1c13014402d465b8cf6196a181c3710605381e02383029c0b03741e74e038036008c02d4e019bf237ea6ffc03901de37f600f805a9bf701440d54df9898612fc2fd42078322081a6fbc2eb01ba0f325c7cb8b07b22e3a6fac2eb079920ce4198271108137ce01c806083cb028c0f2429b85820a6a6f8c2c10b660a6a6f7c123029137b62928521092137ae0c7806d0381366617084d51b3237926f4c0331bc5379e160854f0aa60a5a6f2c18f00e207026f1c49f05e91a4e37b86929baf12cc02381a09ba3121424385ba9b9f11f423f85ba959313145644dcb815a0e7a16cc2bf03160b626e4c515057a028c0f14dc38bfe0b426d4c193048e36a26e0c2dd093e0bc26ddc49d0b8213d26daccef0bf506fe03881be8cc71cb43314db3832609046d4c0430341361e0c5846c9aeb361c6a584a31ae9361e24e849f1a993436248856d0a2101561738055016e0c9a1b4c07906d1341e092812106d1340e33e865d8e721972319c7330c6533be2d785ad092106a60ca81a8959306546c3470d857e0b62364c5150a711a8e28a81a503c9194e05b8da88c1f01e41b6460b8b56047414546058a3217ea0a6c2c10b7217ea0a5c14b02c2053223bc27d04ea252a187c4bb00960c3a003c0071a110e3e2d985fa83d3374c323419d8da21ce431240078d923434003819d19c612cc2558c411a1607a4003819d19c612ac68586c91a1a0e3c2a18d0308ee11d403380250926120423f83cf19fe105c29783571b2a13c20cec6c91a1a0e3c2a18d0308ee11d40038067004a124c240847f0c1e341c1f28dc105de1a2c30286a3033a2d9c03c8ac919ed06761c784770d9234343078d0707ca124c6e082ef0d1e182c386819d0ca5183e3648d0d071e11dc23a8007004a124c6778cf700f2183c5b38cff067206741778d0b0d1e14bc305870d09e1368e34b868a99df001c3648d0d071e150c681847708ea019c0128493090211fc6e08db30d1618143518ac986ae105c1e746538d9234341c784751a16124c6eb84f48c1f120423f83dd1b850e3e3298d0b0956338c16e84ad188206340038067004a00743648d0d0926120423d8dc11b661a2c30286a30df606745b3807900ee33dc65584d508f20d5c1aa84b9082e0e3c64284b719de0c9c241848108fe11ec0d583cf01ed067624986c91a1a001c2558ce31b8236cc349860f0c961a3c3058613095a31046e8818d00ce009400a808b033a04bc6d18bc48ca7001c3648d0d0926194c62084b319c637046d9868f0c162b243868cf700fe32ac2698dba959313440038653188212cc67186c91a1a124c67f83390a5e13c416e8067004a124c240847f0e121c34302860b0d461a3c1ab82ef082e0f746da465389d2001c3648493031a066c25a865305c21344564834519fe33bc29784b709e236de23c87090e5a1bea564c4d11b6d194e36480071a1a07a667b807916ce00c40d88c8503d2194c30286451b9107a60038cf700fe32ac269818d00ce0074241847b037e07740d44007978a001c6208dcf090611ec56481b1190a06a40f48dca9bc30634018819c9bbf14bc6eec4d109e136e60c681d184620672003cdcf0d9234342418481095a00ec685802d1b7212cc67184ad1a16124c6ef8b6703a2335c65585c109a613bc384870d0c0a182c331868f1bba2f1400380db1981377e0198ddd0d1e182c3868dd709e5377616e82f5178a0f7406e8d029bb7134c2784dd98b8213ca6e8c4ad0956310401a8ce29b9f373c0288c85036231042598ce3006607545b34dcf80a232146e88ce31b9e31040298cef065e0b7c24984ad1a160bc4347860b0e1a1b246868cd70b8236e42794dd78b82335a6eac68f1ba71ca43864dd1896606c46204dcf80a206c46424dcd846217042b446c98d9212c4620848308f62b240d88c8500a206a40f48bc51b97120c2408039005a035c066805a8d9312c462084af19c600d416e84930d92370417846c9896231042548d0b00ce00740c6848308f61a2c3028653036232140d481e703ba1b246554dc9831a124c0ce823119ad371e2c7810704c537160c6819c9b87340c20f83ce9b8333fc6dfc3391a1136f6351872d0d1536ee2788db98a5e33fa6dbc4ab1a163424249847b00ce0b8467f852f1b6e13c46ca83549b6f00a400e838f07220c8c6774db5879e340a6d9c2dd178a009400a82ef05e20f940198d0716ce36c60a280ee9b57123c23f837f060503de2c7810707f903c62d8843480cb03dc00b80f080c70194009806289ef0ba46d544f389ee11bc2794daf81ae03b26d6c4d109e936ae273807f06d5035e06c80d702e936a6293839e85fb0b9417e4d85833208fc6c24da78e5a1a8a6cec2e506051a5e3028696800f001c00282271b39364e1728d929b4b1cb43294da3843a03d26d0c6990d491b2626981be8c1b18343644d9f896e0c32380c37d0605181e30387009b3b0a242a282088ccf183433346998c0e1a626cdc2e5060136661aa86ab0cb1365e27a8d958d461cb43844d93895e0c0a6c8c0db01e91aae30786aa9b1f199432ac7290ca9363606e80f48c3f1c6c30f4d8b820a04040164d898146030a6c3c05903550b4e15b82d29b0b036c2a982169b070484092836c9b03048c09080db005a123c10c4d7f808235fa601c3d507be300a6bfc3750605) (ReplayFast.packedGroup 6 0x3840ba4ecb82fe0ab42ff827905a13b26160812302e9398e091829a9a07149c05b83a083c7340c0f145ab8b56398a763c11b087e04e2762c1c3053518e631c8ec38c52042a760c17702713afe33b81389d7b036c1094ebb820e0ffa219c2eb05d210ca6e6cdcd018519de31a86769d1705ac21b4393872a0e4c25b8e8b06ad3ae601982f1010e3ade30b86949bdf026c6f74eb580a637ca759c03901e53ac673882d49d5f00e437d802c9d5b00e4755c6fb00b53aa601e82fc9d4f18a434082d49d4b141429f4ea3884e05d2750c03901ae03ca74fc125089e052274ec45508d53a6e0be80c282770b4c09d8e998c6a1a1274bce7705e53a5607d81129d2715446fb4d8989963622748c5ef0bb516be30b87128243026c287814b1bde05242ed85dd024216bc6d481c903b5161e2c385fa9d1f145c1c945578aae17ea746c51703c53a2e35586409d13014c02e4e878b6211342ed4e8582320a8409d4e5b855e396a741c5ff1d030b4c2e58e7f8e2a19fa73ec6070e1539ee02082fc9cf3115471d4e778c9a1a5273ac65d0c3139ce1688e718c5a044a737cd8b04c939b62dc84389cd714042484e698afa03fc1f84e678a2a393438e85369ccb18dc39a4e63823a1072730c0510351397e25582fa9cbb03f40894e5b8bfe0b4a72cce390219395e26283249cab046c22085a70839394e71981e909e939461ad86529c9f061c22b846a8c5f0c4c1d085f507fd14ee086862f0dd514d629d85e10a6939360bd8e4b8c020b4a724c44f08d5391e31086849c8b11647154e4380760682720c67f05a538fe38c85389c7b144c18383948e3b1a1c38e4e3b831211aa71cc6330c4d38de13e82cc9c57061c235462d8c5a1a12700c11b0b4e378e1da841a9b9b1abc30c4dc383ee018a6c4c0c31b1214e26dcc60d0d21367e2d3841a9b33061c23646fb809a013c0ba415f82be1bea6c4c6230e39360628e83a09a1b128c715473d8a3a14fa39dc31307fd1ce605280c28e6f039c2ae82188e67004c00f80f48e63172424e85ca8e5f12a4686472d832a3802395ce2117d91ca62528dcc8e4706646c046058b5e181238dc0711b310c0e174830283cb0af40f246f9856e370a37bc2dd1bc506fe26a81be8dd30b7c6cf4203894a36e20c8c19104050b5615b82d483c70af40f141bd831e06f20e0c18f03810d6617083588d1306046c4430985be0c2212bc2bb04ad0d5617083548377063c0dd420983220822102c19104090b4615b82d0859f0adc16742cd856e0b32178c2dd05e10bbe16e82ee85eb0b7417a43c185c60f02185c2df06150c3616f830c86230b7c18843bd85c60ef21e2c2e307890efe17183be883b117c20e439388c60e4a31ec6890c791a1e34486868c5f1a2431746238d12188a0afc6f902bd18d637c86348d671be4359467b8df21ba2310c6f90c4118b637c862c8c9b19ec32646178cf6185a335c67b0cd51bce37b86f28dbf1bdc36f46bf8dee1afa30ac6f70c291b2e37b86ca8e331c6c38c46b18e361ac2350c71b0d41198638d86608d9f1cac367466f8e5619ba369c72b0da51c5639987308dc71ccc37146438e72190a304c7390c111b8639c86e08da31ce436846af8e721aba33ac7390ce919c639c86708dfb1c5439146f18e2a1bc236ec7150db919e638a86788ddf1ca437746bb8e521aea353c7290d4d184e39486128db31cbc36c46b98e5e1ae223cc72d08f1180e39686028d871cb436145ed8e7617b237dc73d0bd9190e39b85ec88f31bec23c46418dfa11e20afc64102bd18fe31f815e8c7b190c0af46398c7a057a304c63902bd004630480108c07180c00841d1831a12740e84e35808a3672145c2b90515106e22f841a87df11841f743f188c20fc21cac46307290d4e170835286af0b841ab435185c20d421e1c2e307851c0617287009c330b0470c430185ca0c026fdc1951bf5381e1728e069c1b065c7064e0585d638126f2c4d51bc9341e1748d0686d30ba41b4460f85d2183a719c4a11bc1182e15c860a861f0b7c1874dab808236aa0f7c2c503dd06860c981a09aff0ba46bf42ff85ca0bfa17dc2e505f50dbe174836e86cf0ba41b3426185860982132c2c304c9099e161826687930bac1e4429d85820a7214bc2c1052d0a561608294835706540d541ad832a06b2109c1990425085e0cc821687a30bac1e843cb85d60f2a0d3c195034d0c96173832484bf0b0c12f42638586098a10dc199043508560cc82148433066410c41c9832e0722193c2e7064d0c8e1738322863f0b9c18f432185ce0c821b5c2e906d50db6174836c879f0bac1e74d8385d2360a713c2e71c4d36a62588da89baf064c6eb4dc78586371a718c0451b2518a639586289c5f14bc61e463b8c76057a328c72b0ca119ce39586729c5b048c0a34e2b8ace0bcc34987249c3f387c5d1464f8cba193a714c4c30b351c0625587009c4f01642628326816706642d985ad043502be05980af00590bce16e82f29c4b122401181a89c47385c29f4e219c420f5c1f18be29c4330041ee8be49067388413e88329c43210413a8948879b0bac1e64e1f973a0f745cc4e1d82f60a8470dc119027118de34486369c3316cc14b4b8f971e2e1a180c03d0601385e28d8519092138560288e138072016a1e6c55d0799384628285d69c1f162c18c83fe879b039c1e64e0d85d2)) (q (ReplayFast.packedGroup 6 0x36ec27a8ef914a90f0e112822105820b0c16283c286f70dec51743c38512231c0d288ea86f7281c5318a0b128e0dec5308a5f14ba0b0c15f83c3044e2a1c2cb8a770caa1994100829f129919965318a61044e2a1c2cb8a770caa29842f982c1057e257415582ad112225cc0a281d90bb5195601f83d507be29cc53d80dd028a03d21e1c2c114c2281c52e8a631416251c1bd81cd14b60a2416188eb04420b140d288c686f7298452f8a5d043a28bc1228a87094615141e1837b14b63c0403b8a83099e1c821bdca5f048a2a1c1e184a3007e087453085f305820a241bd80cf0caa03bc0a285d912e5195616082bf0b8629ec0a28891055e25721bdc2890a8a082433486650cc61b2c32a871f06f50f0e01f83dd07ca29cc53d80dd1b610dee2b485c10b862a0c53d8de514d60dec20b841f078629ca55cc3791e31251e5058ab914ba088412a826905820b0c5308f0b0492073452d8289128e22140a28a7b03b217145414ab994ba09a45308ab91e17087c110825505820b0c4758289039a296a55cc5750495221616082c3057e25144a382af110928ae134824a940f2ae45038f2514562a1c11f8a2e952f0aa44ae4a2b9572281c5158a0b1e4a298c7858a97145d3c2e78f848b00ee296c2698f0b14e60f742a1821d14c21c862e085690e42374c6dd4f2585820b0c75e8a2e9e3f076454145658e3e1592503ca9303aa281a549c2c1058608ec75e4a2b957228ac2518a6303aa2852515cab915263c7c54381d514553c7e24c82c10586154c10a823d14fd2a4e0ff8a63152608f457f4ab983362a6c55c8f1f14992b2e0d78aca9e4700dc7914eef802e009404e4ab984420b041618ebd046e2ae4563c1af15852ae616182c11d7a087401a8eef157101de16082c500ed2ae611081af05860b0475e8237043a2a5c2a081ff1572159c16182c11d7a08dc78581ff15720f745634f1f83620882521c3dd0acd183e19c8a4286f70dec3074f0f806e032c02e4f0185820b1426e80769b430b1415f81fc8e231c4430a8a909b0b36841aa4af78c0e1332567c5511be92ae61618acf1b0a2ae2552c28915592a8e2a884909543122c0e44a9f80da01bc5568a8f15d52a6e54d849b0932298a54dcaf7094e29fa54cc4850a21088676f8220952f0b0416180db04352a4e16082c315fe3c0455d407780ee0722548c06d010d2a3e16082c51517139c03f81c894b3005c6ce4a338c1a1a72507c013034d1eae26280590359183e26d860e844328cc78f8a93044201146ce8a331e3e2a4c1108e3115361eac2f985f909562a8c29f8aa50baa14bc79289de84433c7c5498a8f14b208840188a0f07022a942508a8b1e4a365c78f8a93151e29641108031141e0e045528a8b02da1eac2f98375086e2a640018a9b154228cc1aa83570722106454b8a9f068a381423f830084433c7c54987ab15420884552838106e6283c54c806f1e1e192c30a808b02662a42787ca8f1e1e2962793c3450601088678f8a93151e2964110821d1e4e283c1ba8a991e4a12846e281e91b593c963d58f2515413c9e5458a8f14b212843d58aa10442087471986471ba613d4792c5c515213c8e02e8f1d803a0272554c2f51dda1a523d5ca33151e2964110821d15361eac78e8a92951b014c03047ab953628cc0228701154a3c8c551852f151638c45548a8d0bf214fc17e8e3509262a3c52c818d0f5613c43848479096e0d1454b4f23953628cc5478a590442087478f8a93008a1c041b8837f154a2a6450784a1151600c4719806f1e43191432586471b4e18546e98355010e0e9c2784f1f953628cc5478a590442087478ec4a7006a3714325869305e20ca41958eb5152d3c6e25b83089e33107c3074f1787e63c5602983249e2701bc0454f1185420abc4b94f0f9e1e126c5514f0f951e2964110821d1b893c362fb859a9df70e046ce4a8d8a8a3bec5464f0b85820b0c784c0e70aba086a783c4db0a213bee16082c30a82150c10d80e7153d2a2e2698efb15153c163258615010d3c0e20f845c8c7f198431f4a8f946608842f982c105860afc123824104762aa45478a8d1522075c0e58aa50bae2a2c2e08289128e09c44b24f018aa6085247ec2a111f93bfe2d7808a9dfb01b40454efb85820b1426784d1039201fc54c4ef98b7a15ea77bc2891107134c6f546138c26191a438c87310e20a8c4414ef589560df417d4ef3895e0c026fbc3f31bed0f062a580d507813ba601c8ee381ba03ca770c4af11e70d24180422185820b0c1108ee1151921be37e864884433ba452c82c3057e08847718a9105860afc47682c111d617cc14482a305422a2c479886f039e176c22d88ee9dd33ba47734ee385860afc1428ee29de3159c777c7271ddb19346e24ee39dc60afc547827104ea207a775c2c3057e0a12773c2c30bee0afc142859a9dc73b8c54682c3057e3bac52c822184423b9a775cee3151a0b0c15f8ee91552088c7734ee99b5228ca773c285151d3b9601d84b103413b8e16082c31dc33af45194edf85860b14321c051034d0ae615c85a90c8523de43a891b055223da2abc55b0aad3b7628a83a90a713a3e0b484388157029c74740a9815202ac0164e479c8e0b5276dc1190b520a2a76bc4551dad3b660c5846a9daf143c2ed4ed5830e11a2769c18908d93b4625382f29d9f041c2004ecd81ca) (q (ReplayFast.packedGroup 6 0x176422c8e791fda11347d483c9031206a40638fa11add3fb62918f151f611c0601e87009f4300e47d04feb86560ce4692486f90de15aa7f4c4ab06013f9e089862d8c5a0b327f2c4bd072e3dd20d4c05103513f8e22286ef0d1d3f7e46988d9054221b262ac3dd18aa34ee0d88c04992b2e4c62ac3dd17152f5662a8e1f192a0f745ea4c959fbe2e1a62acd3b192a06c462a4fe1991631247efc1b11a3d2e665c38b99192f06c45f44c3198b6325c0d88d48985b15d42eb4c29986230a41ee8c2c9d2f231c25380351d2d39de5dd8bcd07ba2f0a25fc8c71cee3b9a0d4c4bf03513f7625f81eb035100fe01f8fb69fb715e42b88e169fb325dc13e88509faf15d42cc4d6f92a226ac6b788da81cf15740734fd58be2176a71fc6011c7e393266ecced06720ccc66e4fd39d9a0f2a7e8c60105a93f3e0bf810c9f9b17d47e5c5750b351c7638e8e4a9d8f025c1c3441b8b4e046c220841a8cef11fc10c460b854a182c33b8ec69f930a9c4ad47ed888604e23e7c7cf0fa20aa43f64e0f9c1e12427e3c2a5054e22923e7c2a3055e1f3a7e2c17f02ee1f427e1c4d70a21039e07383ce9f0b3e142364fc1806e01727dfc16108d53c760098f1c9f7b03a40a34fbb806a2f927dcc2a3111d3ede06e80ee911b0a8c4464fb5897a0c9a7d9c5f10b2e175a7d8c0ad07393ebe27081c89f5b12f418f407588f601d24b1c9a711460aa44b14895853e0aac156889480eb11f4294407380ea01cc0ba4fab804a03ba2eac5030ba93e461558ec6945f28bc1a54d439a863e427d4c487091614a276bc17f055e110c37c86810d0a18a431a8ed69f4f058c1fe4fa584c6098408281a89ab3110c6ac4f81882a3b4a7adc1950332098276bcf81021d17b62308e010b4e1b8c2f64ebf9dae0aa408c8ebe9c7b029c71e4c078a463d6a5f5cc0707aa2faa7d1c4571c753e862fc80d701dd39ce13c817f055639ca732c2eb05ce0fe2108c2110abd35be0d28e1e82070ffc08183f89abb35bc6a3832f1ab935862d3811b1ab31724732813899db3404676832f19c1350e6b08d590666350a05cc025003e02e26e3c20b1b8d3e7e08382669d3b062c74e4f958bea3e527cec2810b353e6e1958c5e9f330ed41f74f9798c231aa7cac4150b313e4e2078eba8207040c1e74f919ac23532630cc6118b53e3e22684368ce719cc12b4f8d81c605d27c5c12b024e0f3a7c4c10704c93e1e208859e925f1f9c1d2892e9f0b058c1ff4f8382f6053e15786f8822b1b8c33f4111822a053c0884f8182aa04e21fac0590351015e02b83f5064917562f884550ba93dfe00a801d00c13df62cb84b49ef701440278266811b0c1c1f84089811a000c0444f7981be085a7bbc183028d3dd602983229ebb0ea47ae4ddf8942377a7a1c06d1e853dce0be8e949ccf1804733472d9dbe1cb21c7c2c1071d3dc601982f49b5b127c6d64f6f892a377a71ec3a31c79380621f8e009c6f05f471b46a3857a1a8a773c4a71edd3b6e1208ee69daf0aa476d4e9f8b663b5a724c1871c91396e0bd8e5a9bd3061c74f42dd85ba37a20dfc18f037d3dbe01a82f09edb0ccc19c8c569ed7107c1b64f69807212bc1a28d9a9ecf014c1a38df29d77163c75d4f6583863a026b9c0570641359626f836e97672ecc1128b8c98c30cbc19c8c609ac33584197832b1ae535866b283391ac12b2e11081b115953b9e6d48ee69ec7155c10c4755815a05d23a9c7530eaa12427b0c17b030205fc3d94f5f8dde1b1a7aec0a50d0a18840614f5b8a3e12427acc44b06b611ac0b08165086e17c41cf4f57814a0e9c28983949eab062c2344f5380fa109c1b64f51830a1c32742c17b1d0929661e5847f14b1381e2598e069e9700dc7a54f4f8652366a7a6c32900c1090e1218ee49e9701447a34f49807a3cb27a3c0cb00b51bfe37f84cc9e8b036c11d821908fe06827a1c13301153d0634a861715213cfe09780ec83d313cc0f48e329e7b08740324f3b84623caa79cc4b311e53cde1c8830c9d6f3adc0454f3587221c246d38a369e6700e46fe80f28c07154c11f86ca8777180c1dd84789e6318940894f2f80723cb602880609e57126c6f04f298aa6036c11f82189e4b08fc759430d809612ec1864efb808212ac77d401180223c863538a369e3f036c02180f289cf0df42558e3487a3122c1e8407f80fe139c1b74f198aa60862746c0a71d193c2e283853e9e031b643464ef99c7e0b52167c601059d38fe71f86829cff39fc2e44ecf80a60c82740c5b902560a6a41cc2af055220e272bc5ff0b4e3a026d8c0591cad2aa61048d8f110529ee03784d11e4129de2cc8a738bea14fa530c41508d910c62d8843094bb136c1b54a5583ce06a2528c06f010d28de03784d106a928d62c78ece945f014c1934a0780de13446cb835492e715444a3c41f1c0923ae01a84a705e9231e25380351b891c8672d86090cf919561a3805c827705ec09d407786f601dc32a46cb8ba619a6254857a8cab08840d88ae080ef0dec1108077037b06c4512407786f6281c51d8077146e00d4253821d1b8a19143318da5037a073451a41bd851219540de81bb08ea199600682088cab0a240ec8a5109a619540e0800d032119560d28220899f129c01a8aa880ef01dc51b43c389a613d203bc2250786129c01a8a351e0201dc52884cf08fa122c6e286471ba6) (ReplayFast.packedGroup 6 0x14bc1d586b70d721a5c3468a2d05de0f8c1ee8a088c3701240788073033612d4791843b202e1434249803505e21a5432684e90bce054c0ae85e308c2142c46380bf0462186c30f87150d06172c16989891366276c2078d869e47124c039803505e60bc434586950d2e369c3268a2d1e7627c456b837708c6117c2308add15aa107c4d789c90626275a4f8c46308be27c278dca411572291a504ca1f141228646fb8a2081af15141148204809303c4039847f0926035c02484e9140612d401d8f1b07ca0f7459f8a4f166638147db842302863aaa78dc2ef0d161a446d386c30de20d447078b01163a2ccc59f841f08c6117c23089b913c627cc189840f06953c3e1f183e5166e2cbc4a38b189603117c58040499e1e3b9c345869708c611845278f1b0092014c1858b0e9e37124c01a82f3166600e477386910de21a2c6d3845f1e362cfc1f28447025e3eda78dc483090211fc231845f00720374702802d083e019c1a98b1c85e70f741794f0f968a12b45404db99bee29e206bc0bb0926118c06b901b05e10bce1798db91c1d3ba65a08a29163e2ae459a4e0f88be11842a183bc81af00cc0658a2680e7120c240849308f6117c23083291c1e0ce419b832b14062ce45878f7500ae014c78a83f316660f742a183bd0c1a1a4477480ad05ea00bc0198a4f144e01cc06b4ee980ba00bc17a4e0f95f20ccc574833d16932bcc5a3cf6714792d0e0658f229643117c230854307b62c847af83bc967b357c0774b2188be16fc1ed84449627014c7874aab80f200b2064cdf3147901ce03980c91f811bde22f846107ba150c55586f6947f08747748a3e960316fc2224ab787ca2c3401f8a3e81af00b406480d6955736e41de4a898d2e0c2a52bc6dd0d390d46231845f09a20d4252ac34500c128b623184611e35281634886dd081927c60378352925f00ec03040f181e2295a1d7c4630d7a0ebc05d805e917b369c37640f1968e2cf458080f1164227c435b8463140a2d2429788bd125e0eaa502cb3d160203c4590846308be11842558efb125e28b403783530d4a3c9c34c8f1b162527c6231845f1b4e0d441a984d100de2d2477d8a2c925f2cf458080451e9d22f60788b21167a2c04231845f09562d24268835109cf369c3848f6e81e32cf4580804508c603c4273837116920c0c7c78e0708f6124c194901915122d1c385852f07561adc34b8ddb03622adc555901f14a903c659e8b0101e23e3c1a4846681e34074497835b01e110d617282f71c1d03c65a48b43167a2c040228b470a5e118c7278fb701de036421a80f10be214fc45e89e5088627c2497c467167a2c041ba804508c6117c2308a0513d2103c7278fab125d281680e8b49168e14bc22f846106be281439e89fc940b40745a48b3d16022d1c297804505ca28142078d9b0906408c1cc831d005a017406680d6a047117c58984c50666270a810c9b10e7a26a280cc32908c6406280ecb3d1602011425583731b39405e231901c967b2cf401c90171512118c773868b0d1a1a5c35c83ad0176016c80fc46308c20124029830b16254076773901ba0120eb2807c463201d405e80b901b167b0cdc1958b3d1ece2c4a80dc03308c6075c5a48dc10d1a406635c83ab0a5e2d1a80bc1d51459081e2a58206a02b116c7d444ef8b82127427750139c8611ec73050118ada15cc6034e6b858616142fd432389f239aa02cc0590645131628e846b02ca0e82191c4c506453bc62528ef08aab15642aa85fa98df0f941ee8c6ea01f3b9c80483aaa01b0804305500b82ee05e43df50098d761a3a2a7c54f0a9a17ea803c181074a030a075c0e901d602ba28bc51707df06940f2419d833a0fba802c139200718cc33f82cca00316042bf84909ee706041398ea71ee53ffe1418f508a6f144c1d385369ffb1614208810719420ff4133827f0e6d3fee2c183130e7605bc1d04e478302391c0614ff982fa044a7fbc5df05a916b62d885ad0bde104c2cc857302060c646774027804e0db27fac56d0b310ffe2c183fe9fe710542334ff18a2a028c6384fad863e3eb47f7c4c10bf524be497836f08fa136c6cd838c925f0e241c284ab1b3524662598d9a8fbf246448887db07461f7a488c3a9074e244248cc92f12313fb622b8ed49faf06041694f5d830218047ae82d297df2fbc5fe4fcd8aa20f227e2c55304353ef602f804d00a60e827d4c50f0bb902a60b2816b01263ddc7de80eb01513e3e02282fc9a0317c429f4ced8aea17725f7cbe1065e2fba66ec2e71a01231615188c48a6b132c29a414599da3374673832b19e100fe0a2803e9f1305f47e24d898b623e3a650c58f1f110fd626283f487770b8c1dd4c7187523622090c45b0241116622c8fcc984331c40da81b3184131c663881af19413e8664c81af18b9340625e84909907340464181b118793d067a082f088b307ec22c4d5f802e007c03044598be211646164d3d9f5e076a328c1b70ca21a02604cc091a7a0cd46a44c0986760cb46af472b80320084030470183623052324c32d06760cdc6af445988b217d47eb456b8e5638841ea8c0888b315d40eb84d7082a3dfc73c85f10bb211341b6845903121c040f981a90b7a087413f84111fda3ea476783c91fde350c0638fa11fe23e5c2528c31118e192437e856b18aa387a7f8cb9906560ce45f94fef8be2)))) (q (q (ReplayFast.packedGroup 6 0x12b44ec89cb1f2a3fea17bc4ab06120ef429782f70e0a118c1d584ad0d6e0d1434b870b945a2c2a382c46306ea0eac58c86b71b4e0d4217bc3bd0a5e0c2423d84630e0a0bdc1bf837507561adc34b8da7145a0d445818b1b1e2a2c841f98b168e0b01041a482fc8dff033c1e246f3945a1a6c35dc6bb07551bb60298a54877b12ac18483bd16761bcc37f43bd80821bb436b8697145a2c4406583bc8dff12ac1a48a530082032c7e0801f803e03ba379c4ab06121bcc59d80cb0692018a379c12f0dda1b5c36d86970dde28b458886c116820dfc1a28e7a8d83117c36046ed8c360f841eb8b41166a1afe01f8a528c3711842064309895612cc23f84930612186c2978a850d7e117c3768457089e26ba376ca29025e2d04376845f0c8a192c34b86f3145a111c58883e107b6294c59d8df716691bb60da8de1159a08741148a531582036c10b825903622a9a35fc61b0a5e12ac51484b3150a0d145888a2d0d3e193435f46c187c2111a30dc4ab0926118c30d83ab0d6e1a5c5168399068a2c4235fcf3b15cd186e30d84ab0959186e184812f095612cc249846308be0eac22b86c10d7a1934378861b073228a45a08449088e158c6f0461b88be2a1453e85bf08910c2625584b308fe118c1848a85141a14bc1d586b70d7a1a5c6d386f1145a27c45348a6d068a12b41b88a7d16422c0453a83e11b7228c2256c46320410c26255849308f60c2401e8a290a5e118c22f84ad05fa0eac35b86971b4e28b41a88a1914363dd47f2835b0a7e270a256c345143211ce25b8a2d0d2e1bfa184c4ab09260e6423183090c8a192c34b86bf145a0eb458880bb007a0ef61a28e888613124c1cc84ab0926378410e822914a60c24560439988c614bc0e8c3ab0d721afc385870500cf13c402bc4710999002e02480f100ae289c033800b167e12ac2598a8103a22d141cc8045149d0e665908b330b7e117c17e83990c961bcc22283e106922ce21ccce33043a3634527400b895612cc54081d1168a002c719821d0452293c55f8309808a3642005c4b3150200c42558b45092619143238a7b0d2e1b0c6e98b1d007a0bf42558b450926118c22f8461068a2c3c184830b08e211cc00584f5078a16f47818b3283a300c45a2846308c204bc0e886450c961a5c30a808b00120c2c01e8b0f068a0bf20e8c03103a22b8a033c4b31502289c01884ab168a124c231845f08c20bdc17c8067025e115c59f85bf08921bb437a86970c2e022c044800901760c2c7448b0e80cf289c0188b4500ce0dc458e8a7b1c6608740328a4e80cf2d1459f8b2116663edc5274057809212ac5a2849301e2015c1bf8375167e2c742df861a80af01242558b45092603c402b812f0732019c59f439988be391457185c1089e2772033c45f0b7e1124378870f039a13d42698ab480af012402084ab168a03c4231845f00ae019c03c8b1d09a20d64039cda70e1236ec571405781960272024c3bd009203c46ec901715a612b45328af9140201cc23f847b08c6117c79d86450c961a5c6d386df145a27c45748aed06ee251c5798347135226bc02b839908ca3a8a80cc52f15f137660248afd01e201cc2318af90a5e0eac35c870b1bb22b4a7d5c34713623f9429f494788c210341eb8a3d128e2bc26cbc01500b51b1e50385631c650ef602483bd15f1186e1a884d11b2d0ef602480f115ea01cc22f8461077a2bcc1f0840d1f561b6a1decaf508be118430d8af10a860f6c1de86c71f571bbc22285c315a52ae65748a2d0d3e193455c461b88fe01cc57a861b15fa3eac51e501783b2285a7d5c07308fe37dc57484ad14ca28b434f864d03b2285c55ccf3b15a5186e231852f16420eac57886b70d7a1a5c3788a2d16022ba41f08a3d1bee2bca024c0f100e611fc24980490c362ae47d583e5140a0bbc3458f8f0d86383a7d5c47f09262d045258f0f140a1adc35c8b370d2e1a3451682ef161a0f746fb8b309f1f1a2c34686970d7228b47878b41166a2c441f28b3b07e60f24791c46308c23d7c1c1835b13c13c3e231852f07552ae62568073092631bc3458697145a2ae2637cee705de0f9453e4ab9895a01cc22f8ab914d22c3477383e50d221bc422285c315a92ae62498073140a12b47918f8f157231bc01a82f303b2287a637cc6f1e1e29d27c7c1d914413d7e23089ce9e47124c0398a05095a00cc17982f10d2a193456f8ab91e3729d479d8adc95bf29e479d8ade95730fcc23f847b1bea007c1a383248c370124078807308fe124c231861b157200cc50282f305e21a2c34686971b4e1ae451689f1075614bc79184ad14ea29a45368f1b14f13c8e59a8b11163e2cec78dc41f07e60f2255cc0f100e6124c55c83dd1e1f383c306869105dd2ae607880730092186c791847f08fa124c231845f1e1e12b453a8ab914da281453c8f1b14d228b47a7c69b0d2e1a9c345835300060bc278dcdf714613c3e07880730092186c791843b09263d3c5168f0f140b11841f18a0505dd3c3e23f849308c63c3c177868d0d723c6a7a7c47d0926118c22f869b0d2e1aec353868b07560bc4297800306a63ba2787c47f08c63c3c78dc3ab0a5e2cd45298b3b1bee2c42787c47f08fa124c231845f0d6e1ae46d3868d05e2000c1a98f1b1e1e3d3c58b8df716053d3e23e8ab91ece2c22791c47f0926118c50684ad1452) (ReplayFast.packedGroup 6 0x3c40018049001607a419988f315d107a60788003092e0e620e8c0f100060124297800b08c607440f482f705f20b8c3798ae9160600f418142f983d214bc23183ab0d6e1af434b86f105f22c041f08b0a85c7125c2398b0c83d30ccc19e8b0a83a303c4001852f092e118c0f4833d03a107a6078800300922bcc039c00b1e4d012629784e9092e0ce4787900f05ee281435b86b90d2e1a3417c82ef1b820f941ee802f00660d6417182e900f2012453c8b0b149207a4597404985de0f741f2804900e62cc41bc8faa80e701e417482ef07ca0fcc0398c6f149607a60c980dd00a600b2039c45f08c20de420f89d680930f7455b8b08800703c424b807303d2000c57e8339140a2cec18883e507ba2d045298b3506fa0fcc5888a2d0d2e01243458b1f05e200cc1a9437d81ba0f2c20f803f070d0c4624b8afd0672281459d82ef0d161a5c36182f91c1e2c4459a83f30622112c791431188be11844f9400383b2000a024c46308be3d3a001c31103d201241be80f10672000c0788339075d0df650b8aed13e21a9434c838105f30ccc5164049862207a403980f1092e117c1bb804906fa0ce4177868b0d221a5c3788a2d05f22c3450c844702662b5217cc0f10672125c177868b0d86383c1bb83ad05f22cc21d6c33901e2125c17786910de2117c22285c30672125c177868b0d86383c17c8adc86fb03c403981e9062201241bb8a1715ea0df41c0cb4715d10df622f8333145a1a74378837d088d0be61a3845f08c20fcc767835b13e501261bb838115ea0f6c51e8af100920ccc17c404986ee0e0457a83db15e2012450b42f995d237dc24382f88093075c5328ab9068e01221c0c49708c60ce41f28a23149600cc178868b0d1a1a5c35c8a2d075a2c3401c805301761952188c1e900e603c40ec831106ee0e042568af307ca2cda256c497067a28141f08af48623125c1c28311067a281450b8aed13e21aa436e861b07ae28f4578803908ae3eda1c0c1e901e2125c1c08af314420ce417786950c9a075c56f438180e60ddc0f480f1092e0cf4502861b142e2bd436d86ef0d820df60998ad286232bcc5108b190672120a0f4c073001607a41be838106e60c445108b1913e21a9434c83011e4e0ca4385437d83d22cec188c00b11e507a6039800b01e20cf40f4837d07c22d041bf837114522c7c4f886a50d320c421bec07303d20cf4005861b0dae1a5c188ca2d1e4e2c420f4c38106fa0dcc19e800b01e207a41f08a23163627c43528699145a3c9c58641e9867a002c30d86d70d2e369c51681e913e23c9c58141e983d2286a039c073001604a601e8d9c80e701cc078849708be11840948311099200cc502848305e60bc459d8b1f166a1a2c2568697168228b420f8b1107e6275a264c07302520c44078849714521324179803503aa2a12264ca29166a12b435f8b40895b125c502845f08760f941778f5f1f1e0f1c4e84353869a2cd45a08ee9083e122c7028a5286230c4401a803303ae0764506431181e2125c5028003075e136c005846305e60bc434586950d1a1a5c32686b9145a0eac295851103b2075c1a98a21143e0c4450c435386a62b7c78d831187e60c421a9ca691e762b52188c45f08c2275c2d8841f0bb1000e0ec849709062814231845f095a0bc4177800307ba0d4c50f86a506221a6451644ad8d16369c0f4c1e9039e2842241c03313e236f417843af83b20ebc50d4471a0120bc21d7c49700660bc434a81d70c9a29b479d8ad686cf14f42fd4359943e0c465048a19090e288417cc3471e2d0b8e50d8b1b162e00fc520412980e62bf409481d9142e03c41718ae9145a1a7c32681d714ca2b4c101c03104050b8e0ec8a1701e20d1c57981d7039e29945698aaf1e7628f4322864b1b4e1b7c0f4861b15da0f841eb84db15ea2bc406e841f07960c4c1b341e988c6117c03884d506b104a657e81d714ca28f40d88f2f152901ce005832906720ccc19e82fb16922ba2024c05314023c5c1f984871d9e0f246fa8129002e038402e81890ea9003e01d8a8c801703c402484ab0016003c5a283331622014c01e8f4c801f003c0f482e300e60dc423341e9865207a475442e386523aa20f4c4b3001e2a0423f849308c6118417c807306ea0dc45138b3f00622c842df8b3303d2191432586470d2e18546e984f509e611c41d48a4f010e37dc0048311161d07a67198a4f043a3b8a039cb1d09a201cc1a8400f8652124c199833d03d20ebc0078b0316323d9c520400f8a860b8c22f846109a20d4435486ab0c1a0f1400784c90c810ebe259847b075e120c25683511b4e1c246ef44ad96323c5c5814483962e139c1a8430986a222f458041e9867a0ccc194830909063aa423d84b3075e11fc17c837103d10ebe5348a791e2e29d20f4c52f03d23dd41ad83ae83d328645868b090b7e28fc0f443af9e2a12b41d78b2f1c0a29221d7c5bf00a614bc22f83f3143e13cc1d787130de219342248e33025e3cf452344ad96620fcc59b44838a5e0ccc1948483090211ec22f84610a8600f459084ad06e22c340298f75075e0d7c30686ff005912b619482fc86130ca41ba8e7a85ef118c1a883ab0d721a92005c049095603c400582f70612100c53b43bd8b061662184c00b01e2100c0248309077a0dfc23343bd801603c42018049077a14bc255846308c2)) (q (ReplayFast.packedGroup 6 0x27bc4f1837d08ae0c6c45d437d80060df21b2c00308c6117c1d5431d889e3b5217dc2fb089a119a17dc5e302a6055c23185e70002000c2368d870ac2119c22582fb12fe273418d89c485f7061c0018463115d0bce01b8aaa82e312a42884003863a1044236816302ca18bc0b8800308be26e47ac89aa82e3000419481711eb2083c273417186ca11b419481630176000c000845f05e614740b882fa86cb000c22f84111da620147ac87fe863b000c22f846113e6000c1fd42d384d20b620a6c12b0b720a62024c7350d0e0b4a013c041062a366a001c02708be118400184151b0e119c6cc8049075a0fdc4ff4049804e3d6422684ad004e00042f3815702a6178c23088b30ac2356415882af05521e44483878f12be15dc2b78e81180e071c800814c8007009c0248f5906ca000c013846110b5000e01380011eb2083c18e8e4902063c542918381000216441cb814d080611844ed800312d50e5e2d8844d0bf6059c23543659eb211844d6431d9c9200042b085e702ae054c2f184611b0e119c22684e712f622ac4e0831b855e3562024c02708be11844df886908160124188cd991da637fc524404988be009c23080010ac2179c0ab81530bc6165c188880b13ae393c73c88c313fe356415780488623009c22f84610752275c4fe851d1e150bee17d858307fa0f3c00b851d1f790bee2c184130e7504a6094834a804f009c0b282f7882211b2013c411004d083e25782fa83d3148c18d83a082070c4419c833315d103be09f80ee804f00040f480270bea040c2a88472820717d4732851f0002040c189831d072e083c2578d9b00323372107c51d0002117c1b28c07096212a417b84e7092640644e1402783d200041cf83a102e20c4c18d820f004e13a429f83f909cf139c579833d15f10fe622f89c30a5e293c7028496841f0ba42578d9b05f60064107402785d2000423382f70952136c1bb802685ef2bf459d83d514a6381459a41e983d20bdc1cf41718a9e15442a6817107f90d9600c8ed300b90bde233841f092d07a61b281e905ee107c23341e980020d942a885f51cca147c29181e909210bde00084af09620fe42498aed15e62be419e852f05ed124e273849306a22c74536852f201d139e19c83371671124e6d3868b0d4a1ae47878ee715010fe600084a9095e124c58f8afd16762d1419c83df0906294c5a0803f14510d962fa83f906c907a6232851d0bea1cec7ac81e88993032c1c241e98f521e6476983a90e8d000600083bd03d20004233844b08c2273c00081e908ce112c6cc8d870992055c0a98461130622cc1578e5b1d321fb2264c00103d2119c226844b095b11844ed43fb9eb23d7a1fcc5f1072e3a3c1fe436587f60fe40b785f5074107a6000845f08c207a41b283ad13fd125e23685831f4d0d962c1800106ca11ce1fe846582c611b2222ce9905a1009e013849083d300041b2846708da11540b181e9075f160c1fe43658002117c2308365075e27fc23383f788aa275a1d7c00106ca0eb66c3846108be26746cc88c3055e0eb4319867f1cb50eb622f846102ae054c3f689f286cb00041b28d8708c6117c0ab815307320c4c1fb898f075a27bc236859d030e119c13488bb08760abc80243ad88be118c1b2800107320c4c23383ab88aa27221ccc46d02c60ffa1bec46308be27221b2c00106b33b4c031435380723eda179c3531371083e1ae849081e30e6c1ce85f11d15000e2218002801704ac736400382ae054c0ad82a91cb204e2000c00108c61184208820f0016000c4f08f59139d002e1ac846308c227b47ac89da80071054001800b01e20d9423282f286cb083c208846108d6112c42d8411041e3924235844b070203c42b1846106fa0d94490438188c222ca1bec20f08961044201846106fa0abc4c1437d82ae054c0ad8e590fd9083e20880f108be055c0a985e308c227cc4eb820f08ae119422a88c313fe158c49d8365133a0abc3f686331c810d96141870c86b311347df8d8886a720141d489f6867f1ffc1d489d285f316d42db84908003104417c8f5f082a0004001800b05e603c217cc00100062cfc230846305f20d6c2088001082a38ec4f08e49136a200c45c83a9088627ac4f685d505c50c46587832b15f10c2e05683a085f30004208820e85e72cfc1f28af9149e01146cd42e38a0614fa107c403000603c4231845f02a6056c23089e9041e27f4262851d060a11ac0b38869082a26fc4f9810d0c561a8419f83dd07ca2cc42aa83c8841f117c23084151c7626fc1d4880a8003100c00180f10bd6117c0ab815302b6178c230843b082200041bb844b08ae115446189ff10d2083c4fe810d0c4e18ac319871902721704299420f88be1184231873d13d1012616c899c800301240788003041e107c1a3832908c611845878b3306922be425183dd05e6383c0008a330615083e20881e988be11844eb40498822117c23089d7084a107c02484110876002c078844d089e0ba42318461138e1e8c4e789db11660d942b18921200207a460383a102e617ea0f4c15308c2157c0ff820f1d7e25aa024c41108be11844eb84250822000c02483971e2a130450185fa8093280c7d6400381e2000c24b8049073107460f383f480e70d1c007404980e607440788049000503260f983f4809301240298329019101ce03981d183a2) (q (ReplayFast.packedGroup 6 0x185c6d3869505e211bc037813686af06fc0e68c2e84730b9462e8033039a2d720dfc2e918ce012c247802b037e19646f28287043230cc1448c50837f0ba463384d500e20b9c63186ab026f0d541c88c688097012c10e84bf05ce318c1748c6718d20e440258e03017604dc3cf809716ba00cc03780870c22185c6d386950b6e0d52025c2e518ba08740258645037e37140188b710196380a0dfc2e5037e3172025c2e518ba012c0dfc49b1aa5012e17282e91a8a18c462e818d05d6353c1738d3f05b6012c7128c991f4212ec67184790a86152c6ab82391995012e6d38da50c6206340ee81bf1976079c0e68c9916e2012c25d803100de0eec1ab463189a213546aa81cf197515ae1c88d468533082c130825f0bde0a62228c02b003603ca218c2e505d20bac6a283dd1ad10fee0bf827d1fa10fb617282eb1c423042131c451086104de17382e91f6100a601481370f2e39e43c4402987f607f409b87970046006c015802904c6115409b87970046006c015802904c6140c1f64433880615aa09bc1370eb60b94174878908ae0e1604d838487db0b941748382826f1e241fd876905ce0ba409b87950e161e443c684330f260fb470087450dce3e0435887851f6238f43c54433889610ca1f6c11b08be05e41fd8769014614542fe82bd05ce0ba41758e01076a17b437386e30f1e18ec33086b105520fb46e48f570e36356a09bc78907f61da415e82e505ce0ba417586ef0f161d2c23180a702ee1d1c21d844b0a0e1e4c1c3878d0236020409b86310dc2182470080fb0f051bbe17382e90ddd0fee0f98e0287f30fec1fc425d84ba06aa3d1c28305b110c617482eb08611e3e37586370fd91e1e2c18e648f071e0c51a87908e8f0b94174850707051cee2b18d588e27105430a470b8b061044732470586521bfe011801b00c110ce7df84328de7049421946ef8a3a0e6a36fc20b00ed1b762ac83c88db70abc1cb46d7872e225447e46c18d8208c41fc46c19726089c5c045d18ba217ea35fc377073d1af62bb85a08d7313042c18f148d6f0b9c18c8aa3075d135e26b84d90bf51a7e25485510af5199e28684ff092112d62bb84b48ccb258c3328893055e25d2332c2a1118919562fa859e8c8f15b42b984908c7b0ac44b2415f82be2de41ee8b7c8c5f12c4123857a8c3700cc1784327864e12141b7461588aa119a2f3cc511a6a091c5eb411f823e211a2eac2890cca07022e1c69305dd16de23782f08b6b174c0b8454d9f02016a2a4c51d1f6914ce2f785988a57104476944f58b1e3e7a277c41f01cd139e271842506d912b62aa83ce892712bc2bd44738aa211c620f83ce87f708a41188bac87f32f741128bb687ef3b0c34043b1854239321d6c47d091615ea1d5c2731d290e5e43888951f8e222a1c0c3e51ee10d965b9832b16e103162ab821a818303040a880c486370aec07d863c853305a414c42ff8bfe046c220813a829302946e68f56823f047c0a442a7882a361a08fc2a7023e20540fb87c302f207c440d82d905020b2c41b42a783ee1f0c1d48d87082a214a100c4031b0d05260fc8864824311ec243857a823f216422b8f51050220dc7ff88270242219c0c281f1013637bc40d8149029620f40d2811f1d7a0a9c10080f3141e31e2090c18503e2048442c42cb834a028c28a81e51cea030a164c5850b3d0ad621083c884df0d2475442638f121e1c0164255822205fc753420781aa081a122c5f50352099211bc4db06d90816421894b04de24020f0cd1f1a360ccc68b41df832e064c0ed41bb894e126c6734191893e12642518d7c82bf0f541f18b7a810b00c46e286130109034e29780d1806611c41d840778b0a098a006c04709660bfa002cad101a608740688a6304420b041628005155a2a2c0e781cd15d62bec50a84d1094238cc54f80311ca6192c2de85c10c2a2bfc0458a3b025e0aa4122823f110a0c6c561400581a200141448abb14c6034c1108a3b046e2b1a002c0d3000a2aec0068237147500360688a63158e0882002c0d114c60884563800d01a6034453182c5057e0014384815f0062285403b81d90196091457d81fd15fe134c29584ee82bf034c10e80d114c62a6c6e2400581a608740688a630cc6057c23784751b8a0014104400d81a608740688a63044219146d28663035e2b0c0af84750412081400681a50375057e3318da501a608740688deb038201dc006824506ca0822069c0d114c608847758ac681a30e0455d83971402088416082b505860afc1d68ac304aa075450a81d703960eac5688afb155a251410f8ef705920b2c0f081df0cae199c0c8820501a603442a4854702bd0e5e1cb83ad9db628ea1cbc39707022aec1d5c1cb154a2b421cbcac305820b0c16282bf119e09c44684381952628ea1bec2a912b50d962a28afe8637095455d42fb97d6303a107c5af1df9056e023891882af00746cb4103976e0f745d8409d86ea010404e40038306024c0a4400188c60004001845f05f6118420889e880030bec20a82fb0822040c2258ed905f6100c00180010ac2179c231815702a6056c2f184610f5e1eb44da89e1131a38ec7278863100622e41d48e73063627ac49589ed1fb60b8a081c2fb000600042318461082a083c20889b51d9e040a17dcd87000600042b085e708c6117c0ab81530bc60bec4c7846706ca) (ReplayFast.packedGroup 6 0x5b42fd42398a2a08e20c6c49f0319002e163800a815b02b435f4693814a401a2acc27f0dbd0ad62ac82b48703128c1c0409d80f2027224bc411092d1a1e2bf8ff480030004522466180022bba32cc0011651193e0008b248c97000454e464180022b1231dc00114e118c60008a1c8c23000459545cb80022c522e3c0011645170e0008b2c8b73000458240af8006077400d80ae8b6f0e9c39c456b888235822b3c1770fd914e67b68c608a6f0a7c7e344c982f63e42229c38d08a60dba010c1810c32187c32e868303ca178416a40198a72008400c84bb9f020182247c001156112260008abc89031104760447980022b6a21ec0a3017d0b9e0198efc859f05ec74141b7834a1a8c32781b6853b32246888199836231120cbcc850362342200dc01b03e614e20a7c1811fa104d6225836e812f09f4723401b8036008400c81fb00b5006e09a87570036025c80a876a826b025c2448765003612ec3b387750c0206640c9817b029e0a8412582690269053e04b84890eca12ec3b38761055605ec3ba8601032e04d616886850c6a387421d80970036159c2ee40978eea1ddc04b8757029e1d842b586850d0618d438c82cf0ee60a7409a8764859f12ec3b3811b0882057c3a4414f8eee12ec3b380970eae0abc0bd8775059e053c34286830c6a1c6409a8765053a1dcc0efc441010d04d625d8767055e05ec30081191c3a04d422080810ed61dcc0ef8f5909d21db429b84810e850b3e00d8199032628aa04bc01b0332064c04b8269091e065e25d876704f21d2204bc777032e1d942d484bb0ece0a8c3ba860109921d243b8817f0df219fc38a85cb087a1dac3b9809b1bd1006e25d8767012e1ddc00d82af05461d5c0cb876480371dd404b87770ac212ec3b3860105ce1d5c0cb8765099216a42e387350d0e0b3c25d876703320654134874904e6006c3b142e7812e1ddc2b084bb0ece0b9c3b985b90b6d0b9e25d87670eea025c3bb85610c020a743b285a908f20b9a2dcc7350d0e396a2dbc441009515ae25d87671d961d220cbc199032e022a04bc193032e16dc04b856a8b6f12ec0fe456b83b6159e287876a8a73008400c805a8993064c0cb84e903b6026c3b544bb804200640fb805a891f092c3b0448d82fa042a14ec12b053912260cc81971c31120673c877708f3110c3b84097812e07cc3b5446f8a4207ba1cac5990b421614142408d860e1abc36883950bd2023222dc0031c4511462c885fa886717d42cc44318b02131a202ce210866304202fc03d00bd0fb615688b687770aa4486429d8332065c2dc829c876f0edc15682ab11810ede49c82af10f50e167b082cc86cb180477c4357814a391a1a7cc3918760e4461e40038006105437f430d856e046c39042ff8b0a099217dc5b31c210bae2f785d885d305fc7e842e79cfe396a105c20b04910b961548e1a840f058414d4003840e000a16dc3d317c50a5615782fe84c717fc7234261867a350211ec1b903b508e63008538840f08e4103823d0e9a10143a8423d880e10243cd423988061e1c3d8848f09021234244875308161e74103cf811c05057e1578ec11d323b2a09bc5850b39021e0bd811b0271012e2d385ff0b91008e2518545040e19ac3938a4280371614130400385d60b940118d4f05d2351400184810036068410e804b047a3474665854b010e072c65d404b80060b940118d5703ae008c17282e91a8a0b9c69f804b1aaa04dc0af856b140d008e17480231a4e0ba40118003047235ac6d48bf68473008c02580330862128c17a84a3004610c417582e91ad2150c00184810d221bf45fb8db319ee08b42b340238006075c01141bf978a08ec660408781aa0a241048d8f1bc9008e011849f093235ea011c04b0006008c0438329125d021e037803305e21a5430b80870176380a0c6c32b0722186c6de8a368097000c0ea804a82bf35542e08d1c826f128c24e8d548117048c14a404b8006012c6d48b548097012c17382e506ca2dd2025c2e516e22df425182eb02be000c240801b03422de4025821d0ace170c392404b8a86152c5be823d16c100ae6ae832b0672358a014c46108be0f12001c7050005002e36d86d68007012c001802b003603cc5eb40038116012c001800b005208c4112818d1dce1a3c6e981370462123c0158481003603d42bd8c10826f00ac00d82e90b7a03d46088bf70ba636b4607402980560b9400d82eb0ef200a4131850f0efe1dec07a8fbb05f612843c38dc50efa192c1da86931dce353a014c7590f020abc6c380288017000c02581370ef21d640df8781055e002a0dfc2e505d2143c1c14137800604dc17282e90992380a0c6c2e50036332c6c88be4826f1d7c155800b9eaa00a2001c04b0056006c174800b000603cc5fb400b8056006c17580f31801000e045804b091e00ac240801b0006002c3bc845b0ef615ec07983ec80170634247802b05b60b9417382e905d608ac118813708a22f945d98bc517e2129c7738219042e1a2c349800b146a096434b87a70f4a2e7c1db84bb061a0d3c3204137891e00ac240801b08b615ec0798c1080070b9417486f3000610641c287a68007008c172801b1aa23b9c34a864d118e08946668c0b0e46000c701408b809606fc617823905ce318c1748c6705ca3174015801b06ae2d74037813701163cfc5c641378c22))))) (q (q (q (ReplayFast.packedGroup 6 0x1e946e2432786c60d6c19349ed9ba2191a4f5c5271f6927a618a835d0921230e0b488c293c70e74185851f1ea50b4613482ff05a119de2c2826704fe19dc72149dd8bee166212ec25d1cc206a46e885fa81bf037c7c649d985f217ea433c47d03911eb62e688670df1140e16284a912ca140c1d644ad8f5a2762238cf6b091611c2216c42d09592766411827d12010db626f836c90631ffc4e98981138a18041ab456b9f1215aa136c27b04ee09b441846cb890e1b2a4ebc44b1c752736482827d104d1eb613d82771085137e26f87ac93931aac6b28e6a938f0dc46c949c383520c2a271c4df09c61e9a4dfc41f07950c9e1a58327145e109432349b7830638b2405cbe906562fca3adc75b101623fa429c9bd12f226dc4898853055a1b5a4dccecf1e2a148c6e543ad875a05c2281c6870e36140a37fc0190dfd26d61e58404935f16cc0e4497b9ef60a124bac6290919138627284e10f5125ae7ca85a10a6639ac142496784ee09ec08f49658586161426b496388f62a624afcd991bfd2566285879e8f4b00d43d2445988b23f0a4a6c4590ba10a361468aa10435252642f827d130d1e06242847d09161e024a3cf7f1e5a1c924a2c74d10091e960188b4e8f2b116426387a4816702cc61644318f4e10c4185879480ff0e1c03f838c925704d41c642d185a2253413a811e92330abc4ac47b18032016c3d8849091fb224446082a3113923d639083a091ab00cc7a048d18896374443348cf8b1a1c92463c0e7047d231600b8dfc9187058c0a34765892a1d92186c17b061922f619584d49177010c7a248b9806a3b4214dc55b05350f3e20f837108fa0db4012847f079d219e0d1886687ef05f41fb46b78d6e0ffa167c2af059d0c3622f830c8e770ac439d48ab91ae06944a5486384622f3209ac135070d0dbe1b78386906f0ccc19c8bde88ef11dc41b48219ef6218a405c27d10411cde4cd82b1113915762ae8f8b0e6d1c967ad87248ea709f43a9880a907f333c66a832b19a120de421827110690b4613e8271106d078e0f182d0901709f4405883e912b2ecc5eb43bb877623d231ec3b7120914de29b863c91271d5c157888d8542259a445c8d5034a2522256cecd0959202e150880a8b0f161c2fd45038e4e200c2e685fa85c70b8c2818fd4910b03f475847b180a210c2046c0fd01190a461488f62811b044c04686248e231c446ed478d8f1a30d460d81b318a51e363c681b5035e3242334c54f0cd1146628c851b0f6106660cc8c8890e300e459e48698a32146c3a6873490cf08846fc44f594ee15cc22d423f847e13d2397c17f0e5d1e3663d81b119b109862c9826085370a44071821a824f0a6c093878d052d218e16186ef005a05d407182668f171ae42cd4649849e38b410d426189ae1d32084c6fb021100ae3c58261005634fc1998d5284c319241988260901f203c46d46ed807a1bb2423c3371b7d210663e8c370362339a41ec1b3036a307241cc6b116b11b5e07e86d68007006400185d6902f17e429f4815869216621b7c36f084e0e3226ac4d500e20e446c28f36901f06944a8480b8ea6205a2abc54f0aae093a402c5f50b39200e3938598835b38a42cd858503591fb629c8f971f3631921afc35f073d1ec621986550e9a0a122c5c58504fe3f2a2c3c5870b16124203fc41f00fd15562aa8ecd1be91ebe5a78b5707ba2d4a2c6c58d0b1212423d6c4e30bf51eae09581748f53164c2fd47a78b2a17ea3d2c0190de630b20f0c1e11fd634b41978d208f3f1c9c2cd45ef985a17bc7e544c38b0a166a12ec4c304b91e762f7859a821304240ba479b84b21eaa3cbc59f0b4212a4393479585f21aaa3c9c03114a11e4652b840c8f1f0a340ed478d8aae085a217c42f0d57138c1b7442d885a1aaa21bc2f9086d1d8603787608f1730246ae478984e2069401047879d02039a1fcc3f917091e160be827d029f39c40a7478386163ef23c0ce0d09ba0e1a3bfc31906951df605781ee8ef705ac6838d830a3e0e823bcc0cd02e91dde65083cc8eeb00e46d747738b0a3e723b8c17b04f2042a3b6c0a50a2631c2222c17b0542111470e44c982f60aac80184c88ed700dc7a34769827a36ba3b3c41107791d962978dda8ec73c1479547619c6600c4782475f9e6e0e44790869a87d7079c0ed43c187d615a451983c08eb709ec13b884081db00e407643d187a20dba2b4c3eb061d11d62b484751b751d5e3ab88ac8eb3113471d46bf95961afa3abc88d112d1d4e41c880f054620423a8c0371d551d362bb856f092108fe1fa8eba81e7036c11f80f28e973a0410d47318e6228dc6ca8ddc8903046c24047499816300c5f3474588821d121b2c51506c902d605a802c812302447bb4747812a3dda3a2c11b1b3e04547c147438b62175a39ac5f50b351cbe13c840701fa3f9a323c4bd1fdd000e00186468ccf000c33342f380060bca17cc00305f102a600180a88b5b000c2d6472780064002075c00301d51c960018e6e8e47000c808432380060c8a390c003180d1c6e0018dec8e17000c75747058006385a37fc0031b691be6001872e8de7000c67746ef8006362a016c003005912460018490810b01b404246139b8a184c54846e39cfa133236fc3390c351b6e5e481b117051b5e0bf8fe688a7114c1c346bf844229fc0d98a5e8d632d7c0d88b688d57) (ReplayFast.packedGroup 6 0xbc0118f7d050a015403181f3019a031c0658d5f1efe1cac71d809108ba01ac22e81db029a3ebc0e48485064d01ae12d87ab00d5024602a80631c760a140f980cb1abe3dfc4db844f00d63dec030825d04ce05a4048406b9a7a3d8a017c063019a031c0658d5f1efe1cac01e8301005a3cb4410847f0df61e3c10c402380aa018c769805500c639e4208805500c601d476384e31efa100c06581f301660a14081838d087616146af8f7f04d226fc2258135069a094c03181f3018e032c0fd80bb0e56076c545812b00a60c940308647005e168c14783670252008c43d8939104e241449982af0dad008e01182110f5e071403587630709008e60a8bb517d2008c60242118222132c41641c58c4a18a43708681083a21fc4848f83128104a6094885282570c2c47a85f10421040e76389b71516076a059c05506b201d402a8d5f0256040c059824e8257018c0668d5f1efe1cac3858871027e38ea081c055020609fc03a806303e603340658d5f1efe071402a812b046f38ec031412b80aa018c0f98075019a031c0658d5f1efe11742088109085204ac69e87a6838b26dc69e81c4820709fc03a805500c6033406380cb1abe040c02986ed1d8e0e347f287a7084a104419281091ba20a4c0ed41c58aae1922081c07500aa018c0f980cd018e032c0fd8d5f1efe1cac081803d060200b423d847d0df608dc29481c50f4e21c4217813f071108de1ce81ff86e238ea0e2c27f0a521e9c14d824e8207165402a806303e609fc32180751efe1cac25a8ec709c610c42f8806301960e3476384b5019a031c6af8f7f0e56040c1ad872108223e8c08489bf025a1e3c2af410380c6032c1c68f7f026901d603a805500c6035e2cb8ed280eb01540318ed300aa01d40318f7f00a638ec20889b9064a0ddc2738646815f0a443d3407580aa3fa402a8359015e09fc2c281cf00aa018c0f980cd018e032c7bf80f71c763a8403a85bd1cf21d642e882371fa606a406b81e11a861fb411884a506c607fc43740d7838a26aa03ac05500c6032c06381f3015e09fc0668e3b1d4201d407b89650806073c0fd8d5f04d2035c4eb8e810a22258c23f8e61043237d41b3810303c21fb400581ff1209040e42988f717a9035e02a8063019a031c7508403039e07cc0658fd308ba0ddc16781e11a861fb411880d703fe18f206bc231094a1e946e286450cc6094c730825911a20a1c06b8baf0206133a167c26910a604a41b38259038904a648b891b11fe245443a83b50e8901d671d896503f63ddc4db8e451c9e37a44f1851100ea373c73540f78b0a041c51a81750aba10b40d48266815f01540318ed30822165414281cf00aa018c0f980cd018e357c7bf81091c76253405780f7049e04fc43840af80c638ec06680c7043a07cc32181cf1f46275c1bb88711fa602bc09487ed059e133c5cc42cf83fe1fb2094c1c512f226f415788a881ef07ec14d87a708b211fc03a874b046e0e72057c1e101ed015605782cf00aa07ec00c85970b260d2c01e84af00b604a429f845b0a32154c7bd41298a0e04a21ffcd3307fe34c2057cf81015d0ffe2978d2a815f0b3c02a80af03f90e564b689870546277a057c5970b260d2c01e84af00b602bc2b7855312f502be02d8051118a02bc00c871b0f5207bc27287b0859f0b3c20a839484c3231413043f9806e3d2c3be43ed9e2223f21dec1ff070b32545c341ff9c3e07fc5cc432793b21172167cf8104fe105419382cf03f90c9e00c859914ee0c8e2bf858106450c663f783a712fd0b3e20a846d02c223147ca85331d8a03144af824e816709fc0594261807a0d2402d80af086601440f7423f8072050c09f8eaa8467104c1ff421b93b6216c4c185ff04a9071670f81c5192e07fe62a8700838b30a464a8c5b18ae135462c4129869612ac09440f781ee098462740f781ee12fc68b8d191916135465740f79896309c6248c1b117a313203fcb9b17fa06c45c44055868e36640298f8100b600dc70988c50436164c02a83470dda01fc07b828503b6079c0e18f1908ca099a07bc0530dda0d1c02a821b1f02384c02d803700fe231400c832904d2087413f84b50aea15bc564845b0e361ea40ed81c5038616ec2488319062a2b3c07b83bd106103de1c38327071901fe00c8561065209a40fe83f503b6340429f873d0372138432380030a3215243a680f7047e01fc0ff816f059e08cc336866f0cba1a041c288d71d1a25fa167c261170905be0b7890110ee0abc493421b84360d1c4b5421b80aa014c13f8f811c260d1c53b805300b600dc01781fd118a0874376832903b6093c0e18f09043610142a082cf097e3bc45f642cf970e34345c940559f020152130c4bf1fc1015600c834700a60154142826103fa0b3c4b584670d96143c333869f0a9e03dc4f543678d820fe2167c2850032140c4b5426180aa0d1c29e85050cd20e520b7c16f13120ac444c416f85560fb202ac1cf00a6384c4628019068e1bb413f8ac904c207f402a85770ade1c6c0f7816508d9015612784330a6607bc0b5816f1d8a3c2410d83af090e0152130c27f1592087400c84e90652141c28284f90a020984393880306ce2b3c16783bd877a2e62167c5a308ce366421d898111620b3c4ea43bd897e2e341ea8b9d1a762e2a130c77f04c20ef2418c831138a1ffc1d389d286c7)) (q (ReplayFast.packedGroup 6 0x1f421583d080f705d406f807a815f02bc076417189320bba075cf61102101ce1208072818b0c1c30d40a9836631aa039c0a909fe01cc254801906b102a600c80a9082a05ca054c1cf03b2075c1918073015203140758575058a0c840b8896308d20b240b28dfb08dd03ae2ba82c5064205c4254824912c600640f182c9079a37ec237816b028e03aa062c2490aea05c426c84a91f8607f415f88c5018902a619180a91ffe37fa054c32300e615d471881fd058a0c8417c4073803206f40e7832303ae09446ff824b04a2036c03981fd0e6a00640548e1503dd01ce39a879d1e1a1dcc039870c86470064191850d09fe0d6639384150b3d0c9e20a859c8647105419184a9003205cc1d684fd0e4e167a18ac31511e90c8e20a85a0864305c42c884d6852313f44ac428d82da0c82077cf1d0521036606c80ee81af100c06b407b80f60a32049c093136d0236204808c864305843b440b588261ada016c02d062e02d2108ce77042206cc70f4215977204cc5a54207840e2fea071c217042a038c6f8431f890e16247d24319924e240415188f8845f0c641178b85045a2e4a18ccbb910c62e0a183c0331d6d0be61a580531c2508be115822f17b903ae075845c85e710546cc42e3905e101c49e42db8632261a167c60105aa025c340815912e90b2e18a85230735017e028805e85531c841cf4207840e2f4a05ac0b5074100b601680b506bd0a5e25e8f148527005c01c89b48523006477782f2840f04cc5a84099840e007a047c08f013200b212cc25906cd0a3e482895d054a22720a3c16b02ca051a129c75704a6246414382a90ead002e1478397001614da147c00b07760e5a05ac0b1016909c64808899054a256a136c9770556229a133c17d0595081e0a1813f02e903ae4b18f07040d02a605480eb03f909962ad8e6284c316c436e425d874e264a12dc41508220c82129c88d12f9093e0f781fc848300146c38415046b370c00240238506008a10dcd03159202da10cc7871e1106360c684f08423305460283dd17d1081e17c843883c7160c7c341c588aa0b8a0dec3230b35067e00c88690a7d06466ed818d9baa0bc20b9c4f90f2d059e6528cd318f6335426a8cd0829b0aac0f141358942376a069c5fd0ed9016602c80d2825736c414c41298caa14fa07bc58d04c9034e650831f1ae6130413240b78a4e02dc0f7407980f21aaa00fc013003d031626e870d12ca01ce10380c480d7126424f8d1080ab09b402a881f04e2207202ac27d04ea23b2002c023048601544ee802300aa0b0c14281d70be630b40b38edb03aa05b40a3824300e601ac06980bb082a003400240d3858a205c0fe406b80aa008c03982c3050a075c2f98c2d02ce3b6c0ea816d028e17e41628243025602ec20a815b000b00140c8806b14262b645728ae103c2034a035c00504420b0416182c5026a224c445405580d6033402a846c81db3f244c440af853e0ab44b7405580463ce42ca802300e6100c03581f3019a031c0e582430076075c0c9826902e60a1407b9013029a3dfc6af892f0dde208437d8677015e3a047648fb300aa214c0f083b70e6e241202acd5f01da04a402a81e117ba158c42a897d0e5e270202ac18d00aa25f415888968253357c0768129031b2fbc41b880a82e71654011807300d607cc06681fb03aa072c12181d704fe09040cf86430f2a05346af892f0df605cc2088e3b037a117474084231ade07840c68664837b07ec4db844f079635bc0f08395031b2fbc265880a82e701ac0668023029a24bc37d8d5f1efe075c0f9827f0c8601cc0cf823503aa072c0c98387071a10c421385f1052e3e8c096414d9f0201ae01180630396090c0eb806b0692098453b81fc80d7008c01d805b00a601ac1a5806280d710540314023804601ac2cb816708d904d63078a4c80d7008c1618285043a17cc0358173019604d40ed8c2d13ba008c161828505820b14134814d007a07120a6c4030bf22a3c6e580cb03f6087411082c105860b1400288ab031a0ca40a68f7f1abe0e540e48601090a122c7ba84111a861fb46fa84cf07ba086c12a8b07060e215a0c6c00504420b0c16281bd101e12fc1a38a6f14ce2a0c0c68a6a826b008c1618285043a01ac0b985f7039e04d440a8e5e826b032c05d802305860a1410e8005153604d41088339144a29fc55980330c2508461108a6f03622c9a0dec221037a282a0b9c5f902e617dc162815700c607f41948599068e0d246c0853f000a29740e78221097e29bc52d8a6709aa29aa035c023058217e42fb82c50256032c03581db151e3b1c01e8599038b0d247bf88671b3501ae01182c50bf204ac0e7850d0a1e01ac4ee4135800a12fc09a84a3150d01ae01182c3050a087447980bb1dbe0b040028a9b026a0ca46af814d0822275c7d1887100d60f2c1de414d95b20ce45704135800a12fc1bd88d514b504ae78581fc820715d42998c2c81af300c16d874881672f9460083d9181502461c68387084a1aaa03ac96f13120a8445b406b87da23f454b899a80ab0ab415588ac8047015403180d7004500be4f68324804701d402a806303e6033406380cb1abe3dfc39580b3050a161401180390eea3cbc3778ec91042086455081da804701d402a806303e6032c7bf802303b6175c27289ae804701540318ed300aa01d405982850b0a) (q (ReplayFast.packedGroup 6 0x1ea225ac06b1d5511460358450894b01ac26b44a380d6153a245c06b0ea91216035870a88ff01ac756447580d61bea21cc06b0c0907ae03585fa835307ac0d4442780d615521d5c9f713f6266414a88be86d30a9402f42e781c63862170c17f07550afe2908944855307ec1de4291854e3e04075417b82f6210a139c5710af21242135c82304d620d212fc2730409090e1d483a30ff908964f482a8844308946f040678506390a02fcbd900ce2f3c01e805f170a08840d88e09172d08ae6c9819080bf2f6402f8bdb092a08ac1948067179e0d145e981cb17a214bc12f8ba68457019c0ad8bce80cf017c5ed8bd317b208ac5a680d10d1e374c34686070a5e0ce424f806684572f6402f8bdb17a614bc19c849f03aa2e14773868f1ba6376c0e68ba6844308845c2832117b206d45dc422197b208845e780bb00be2f6c0e580cb17a62e9c5a6852f006610e2110cbd9007a3e040fb8f2d000a2e5c0d98bb880bf08845e781d7170a2f640da81b117722e5c190807300bd08865e98bd903ae2e1424d81d9169a073c5d3806d06723ae405d83bc833308ac10f8b80829f20bc157880c829b396c3428635010d01be0be814e80230b84037801081d70da47c480ea802f0dc400b40d9893e0b9c6ed40d189321b7a035c06b01a236a41218a4d147206cc11040d1857e001435f406b9e1a0afc0024069819602ec4208c83107200cc034833905e21a5430b806b039e0a440d8842680d70ce424c80bb03320342034c0cb10721afc7c08d5f1efe1cac06680bb00d6073c034838d08ea00e406c406b988606ec6418841195a01b423f8eb880d3310c6418841019620e40198f8103f602ec14e848505e221444d8806b097e1a54296853100d201b40fb81f30c2e25dc46d808902fe0532242cc83108211fe0a288471ece11d2178cee705e2126462144758db62e521fac3f5138511c60288f2f1f02384a237c2831bad1196232856486470a24038832283df07f40e581ee86df23d41b744698b82127423a4459892a116220ec5450839003e01d80530a9a003a141c28300090f0e2e0849d09a60f0c38484659b4a198c2a285d488b70af431f86a2887f1bec49740d981b21c2a21bc6730cbd0f3e13f82fe82db124437984d70bb5005e1e78d9d002a005c238416189423bb4366414382da0582009c14300250d9e0bf8366872b10fc1ca442d8a1e05ca160c2b10ad5063624f818c824f0b04093416182c210b206bc2c70ea502ce06b80b28633115446840af815e0c621dbc4551f510e7e0228d8c86d305dc0bc817b0f75085610a8bc682e710c40b9435b895a162c23b417384821e6428584fd0f3e09041ad82cb0aea39140b9435b83ae14143cc850b09fa0e7c3c642cb84820b62162c5090de6161a12cc17f055618b43b8405d807a0d2402e423f80e61cf206fc0df18bd04960928c6b0932316a092c49b094e3522078c5231b960b2c0314027824a0d6c1c184370712009c078419197fe0b1460b83b717da08fc24f8191182a2e4c01a8359097e06c40da84d317462f345d4805103ce09640d342c588620b1218ec31d06d1097e12f8dda88b314bc12f8f6e876f30540c88b93007a06c45d18051076e018221cc49f0e2110ce0fc8004876f06c45d18f81007a38221cec4b715ed0b160c88b93182a06d411a8bcc847f0ce460a4191982a075c60b81910a5e2ffa0c8cc1503ae305c24a81cb175208fc194819117da0d145ff82c517e908fe60a81d7182e12541ce8191047d0e7601d806100a62fd460a832f047d0b163b2825f896e1b8a11fc15b17d906460e581d517520edc0c841c9820a097a0a1c143019636820a1c1d9102d04fe6ff8143019604fa0a1c1431b52018c03981db028204f421987508287073409fce2b003236a409f814303920e747c08d5f1efe1afc38541c9803236a40fd806302ae08fc16282c100e6076c0e4847d0916116a219c8171b4110c67c08072885f08ec78f442b9bba01bc77f4429907a2102213ca9118490a4660c8c7500da321c24d8290883b134c6db8dda882738bc621437d99f232040d88c3a863f14bc673406b80d63ae2148ceb9108106662978198841b083418f4137850204da03ac24100e909c60bf8601099619441b3407586fa01d413885ef06fa01d4138857500320a42138c2710826223c14f887688270a8415588f8880b03f40bb843f0a760e521bec37d1f7222621bec2af06f90fb600c84f9046a1e5a1e8c9b312ee0ab425f43cb895623ca1dec07300c501de13f8076819f033c07a428d846a0c8403940138e660134009828d02821bea1ddc0c70ef10ace77b82890cae19e415943b780662d5a1d6c1fb13a50e7e3d6879e849f0734127439d9b4208fa1cbc181017d0b9e2d782e686b314bc19c818c86270c4c1ac421b8386086a1cac11b1bc50e160fd806286f701945fc436784fa0b52161c0fd08123fe2017ce6b05863e046e58e3b061610946d88299005d0d8e07e840902250d7e2088d8686b3103c7fd4313862617d42078f84864b0a04002432389a60702190c1f7000908e638e823884e709cc13c88ee84331ddc10c430793621fec1d389a881db2ddc63580ed1ae10be62d985d684db191c19241bd8b22135c37c83210a46173422841758ba60a420b9c26d121d03b63b08d6681cb05140d787ec81bf06bc64d407d81ca) (ReplayFast.packedGroup 6 0x5c01f8f690cc100fe2dc80170cc238c432c8a2d0d3a1a6c37886a7051627c430885cb06e2193c23c845f0266171422440298a96035401440278d4e0d4200bc001002e18c402080270b86017401f85c680bb0f741eb866106220dfc1374041804e005c31880ed0c22170c02e86610082171c70786c30e3e150c1bf8e070c761ca423c404180ba198401380170c62118c23080410ece2782020cdab06fe010417e8313011a37d4054842301c20624245405d804e170c0768611093a005c318845f00ba18ec01a80ef0b8e0bd43458da706a2172c1bc82ea81df00d47078161046211e204ac0cb01dd017600b81d50c61009e2e180ed0c22005c318864f004e01743308b010de21a4447580c280bb193c01380ed0c22170c00b86310082017417e8659012a09bc1884095852e0d142dc405d86ea0c242e540278b86005c31883db07ca0f842e38661062200041a9826f012a04f40a0847500b9005e07685c30c22005c32785bf03061984092863b0966009c1f088f30621009e2e180ed0c22005c32785bf0306198400081250c7612cc71a819308c6117c23c85dd0266279c4fc80271181049600082f70b8e16fc09240178b8603b430882f70b8e05c418882fb0c76005c330800101ba05d42e584ef137e12241f982290b72096c25f4175893a118c1618174802f0bdc2e3801705d2172a17dc5c301da184417b85c7093a118c23c85c1140e172c2778489044e0f0c0e5848e82e30bec33083e302e2196217dc2f70b8e118c00b85cb09a228dc6d387091b7611e2174c463146e1ab4326861705ee171c0188e331e260ba400042f785ee198417d85cb1642193c19a831107ae383c366864d06e2381c31d820308f10cd61b8826e85f70bdc3308463146e1aa4352860d0d32383c1eb82c3062218ec0ad865906520d0c51685b885ef00cc37b42eb883e2742174c21d025e0e7a161ca370d5a193424e86c6824b037422f83531d6604bc10e8449024a38ca14bc461066a1e44516414d829a3702145c37313e2172a12dc32f0cb105c6230833b081a3c040b8418388be0e041f28fe282eb27c46de8f70829b368c51641258c9a1bd2076c1d7048218ec32081b50cb1030e0ea863a81830cbc51640898bd6117c0a9815d0bc6171409984490dea1bc430b86910e1e02247738c7109e502a61e48df5089e3bba042c43703c900be0fb80c11f4600bc7c080cb03f609a41ad858512c6251c0f980391cc2030a017c0c11f023dfc134802f010a00f42c28724810b00bc0608f8104d20214497804f05fd021613480c1005e3e8c7c080cb0152037c7ec832b066e0ce417f80e5184205a47b38f76805f3e8c0608f810196060c05d812f04d211c40288f2d1fba24bc01e84ad06b63f6410e8e2d010a03641d180ed04fa00bc4bf40ed90ae00be295802e81b307ec4a44085810a06d429c84cb18da2d6c62d81d101b230aa042c0ed010a079c5454085824a2ddc65e808518d5030e46182fe81833e8c23b40a182ea15d41758fca811b29641e4408385b207f2008c81b0022020c1698010810709f446c40118186236400882a70106206c0de87d702fa029446e808d06be238a041c1bd0fae0e9415388dc8023030c46c818b103606f43eb88e1054e237446f8e9d1eb223a42368e4f11ca104443688e30586189431586e10c3e1c6420d8e55077200441d482968023206c0de87d70ede3a6c06080a1010607e4008853511cd030e0de87d7103605f416380c3059a1a0434286290c4219ec12d88dd0586238c208814d0e72238446f84111fda18547ac886d092e23a447283b3083505360de87d7074a237c4708615029a23a212dc1bd0fae206c0be80c3059a1a1412d843b1fe5096e12d886d082a18d446f84670896021c472425b9c9e237a0c3c06500bd030e06188cd05560ab412d886c81870ba434286210d0218a40de87d7103605f40c388e7051623741d480c302b2042a145c1bd00e610546cc886d055e040c474418785d21a0431482c7037a1f5c40d828b05f623a4157886d030e298446e82c305ee238a17dc57505f50ba616381bd0fae206c0be82e905aa239c2ff88e91c8a0a2c43685b30556141461688cc85331a1c27a429783f2239a145c8d911a63f7c151825b9c8a23a20a6c8d91c9e3d6443688e5088205320dec1fb037a07cc40d88e702fe09f417486810c523e0446e83630a56238a129c17f01fa0d8c20486250c521b443408ff707e106f60fb81f311b105b61db87131de503de74884c702d902b608c828a80b33e047bf81d704820bb403481bd003207dc28684ff0a1e1e3402c88330eb603dc467829902d200e43a3825280b3075c12081bd03ee0bb40348f8109be006419c832b01ca096c02a8ca100b20a5c056425b9ece13fc2868241049209442a98cdd00a6096c056c0ad1c7506f617681d7003209041de81fb1f0201a4054842906720cac0728f6703ee11dc2568251037a016226fc0a9190503960728c9c88530b2c7ec40df908210a406f40a9815206bc0da8c9e815302a460f44dd89ba06bc0da8ca289bb31cc0d98c2289b305a425a42c58fa622bc1d388b480d701ac162443f80d610fa0b6c06b02d90eee03583ba84db01ac13641bd80d606f203dc06b00f50266035809886db01ac1b644d780d61382267c06b09bd130603586fe821301ac08444bd80d6)))) (q (q (ReplayFast.packedGroup 6 0x210c0f88819014604dc41d8575104601cc032805f0556210c0f888190ae615b40c5885f0e9e10c4743885d02360b64140883505ce000426b80f901fe02d442d4137886206343a1885d00e63e048058415026e040c411413790b201cc10e860b201a01940c88835044604dc2648842831b01cc2ba882300ca0da20c5c1f9070a060e218841514e600142cf414b822a396a026c14b009905d60c0817d1099056e102825f04d504ae23b8585064d03ce6e3812a81cf2424486841b10e5016e073849680930604024404d840e01ca025c3070486272c1d28800809317fc024804a8047056c011805b02ea060c02f802301e60d141a48329007a07540c58b6d031a331c0ae8d391a5a3494648875f1a520c0c026418d8476390a026cd37192234940c6804d1a5d06361e983c0809b01342d0418b8046062c66d81b302ba324a0c5c0f3068a008c0c6818b0a5e33540d9815d191d063625b84b902ba32320c5c495007a017c07983291b52072c26687031ba637746ed84f3196e32c42df83031969060e02f802301e60d141a4803d1a4634c41ff8d3305be12dc24a818b0306066c0d081cb0bce08ec6598cc5031e10720c5c02300b712cc02d4183800e34c40da8c5082eb016c011c0f308de008c7c08f3300bd05ce1ba877a82e3014403041619b0e00120adc43101e5016e0798f81007a016c028878c81e700f40ad8f2d046a1e3206ec04100c1011602280f2809b03742a8804c80c31534030415d8076382c02884ba82a717340f5414d85fe015207ac0f508590496032803281eb0ca42e9859b1dea1ae40a24007800e3e0407a812500c1001e0038c41024a38240cb4125807200ca07ac007188201440cb4007800e00ec67f8d0903ae07540e58d0b16ce06846558cd7092a14bc6ed87091b4a3bdc0df40ed8e6637ca068c4e9047903162088fec80af084c1328216806b083c6ed4033978200cc5dd80c517962f242978495006a2e0c0e586ed174a2ef43b284b706661b8a01acbc9018a2f2c0198bbb007a1bb45de833303622e54028806101ea03b41b88459177d00ce01980c5179500ce019852f179100ce01a8ba5006607345a5403580ae2e0c01a84a700662d2c0ec8bcb09a60d645e44057806607545a54033979200cc24c833901a21a3430380c51796015c0c640f597960ca401e80ed1f020d241a280f5178a2ef41ba8e09178e2d2c2978495172a06c45c181cb1bae2ee410a8ba5043a17141598ddb17561c2410c86970ad22f0a07acbcb177e0e0c07a8345177903d629784d1065212541c880098d761a6c374800906aa0e7435240c5886203140778bba818b07645a581cf174a01b40eb8b8300622f2424d8bb9024a03d406282f1097e085434582a506ee36946f28bbe81eb03d45e441259782397c5dd8bc90672397c5dd82cb02e6075c5c183d1177103d619c8bc081df10c47f440ed86922f1401e822b0ac2100c2d040e5802e3cc2070c1a503ca17a412b40db81fa3e6206ac5cf03d50306221885880e703041c28a610316226420a881303f61f4c0be875d04fa030c45781f510d601cc45b85ff05aa19f432e8517110e0014164407383f601cc14c40c383f608fa060c813116a0b2c44c860102fe09f41b386810c52030c06a88a701b60c4c45980c11cb9036e3e988b50c0222bc162835681ab1f4c45a889904fa05fc1d482ce81870b2c44c860110260d9c340862904fa05fc7c088a706c614ac45940c1880e22c2054cf351edd023663b81b1198502263f680df09be06d419580e480bb01cc0ed404d8086091c3178e4501e90106026804f013100fe00c87048037077400d871a8003000422d402980020c6a013c0010c71009600082b8802f1824000c01700a61dac00040178b72005c330825b004a1a5c3458026804b005c0128660804f005c33080011dce030a00bc0271de6005a013c001002e12bc1948659145a3bec6bf869b0c22009c2e5402581821962000c0170002009424480db1e4900960448631004a184401485cb00820d44356865b039611e4191848e8053009430880170002017401f863112e6171c014860d0d220b741ea83110cb202347b385b8811300fc0128611093e017400086310066005c6e084830d16172c36180a9091200a404440a98cb20094308808d0b7218c401f80331b821a2c6d28001002e10bc794863b050e06c444181b50c96123c32081e70f3502264b985c6804b118401285c708be02a400b800100ba180c24480d5077e1b1436c86cd0cd6152c23c803f01120c44206832d06523ad42dc402580ba009432c40a980ba11e400b80010c06122401f845f08c203542a583d5078a0c44366866b0113005c2cb86590c82087c10481b5051202a202ec47900ba0224308864f007e18c4019845f0266111c37a86f10c2e1a447a188eb0153123c0e9863a80bb11e43278631026600fc1ec85c707be0c4400080170aa237dc2dc80890c22096c02e803f0c62118c23084a71dce0314345800915110226327803f000218c400b8da90c76022423c408d8c6200fc019832f0299009601f8499002e18c401285cb09060ca419d832f062216e402983f3056a09b2012c37709b63dac012847280bb075c31d403f802e00fc1948ef30cc101062e5863b08c628dc6d387090d5a185c2f5815302ba178c250879318e2377201fc0010c62) (q (ReplayFast.packedGroup 6 0x2664432827d0122100c4cc85ff13ae27dc432817f05aa1a1431a809f1fda22fa04fc17f02360abc2208138812326642ff886502fe024416a86810c52044443240979cf227ea042c06500dd01ae4328021800609f472788bf004201ac05b861f0d063e0a035c08104fa201c0c08003016e17fc1578f830d0a19fc33d871500d6025c4f28f5913ee045422085a70e62021204bc27d1f060fdc07c80fb01fa25544fa858f016101ae157818109d210c404289bb13ee1a4c7ac89e4804309f440381810042187c3418e5b059a27ec15082ab12e224dc2ba85b305f20a3407a4021900e09f40978181058e006421e83970022027c0ac80a5025627946818653126e149c18280211376094c00189f5012e0d740f4845504e601ac2ee4021900e060421e8011072e02944f28d0302b204ac49b809f0032047418b8ff3082a10ec2368163004225c41508e851d3238da010c5590356008205bc00313f6143c040845502da0e32058c0190d2626ec20783fd07661d144fb844b078e0e241c683610869025e4cc83ab072e3d640744091933209f44324085822a106c20c8e568017002c011406f8562017a010c1c3016d000e05d89ab012201bc201800301b23b4c3ff81fd074a0fb439e89c4800702444c08001000600440de81f50ffe06244e94003817626ac03780010812273c2c18091130209f40bf810713a607ec3ff80a30d12098c3c4802113aa254c0d1850500063ff2037c0b1010a02444c0800104fa07d40f989d30ffe18040378159012d02c604280bb01222604000827d02fe26ac00880b106c6040c4e7410789960d92081c52b0176018a058c62b0c52187c3408689028a0eb43ff4085817602444c0800104fa26ac06c801102061ffc0fe83a5138a14740428953020e273c12983051cd613146c0839b0162139a083c0bb135602444c0800101b2004408187ff010a254c0fe83a5138a14742c781eb020e05a420883af0842231a042c27d01f63dcc0d285df0bc20212081c0d9002202ec0488981000209f40bf89ab03f6274c1fd818f0d02068c0d2862912a60d8c4e780051941036605d89ab03ea07cc19f4091800207dc3ff81f1002202ec4d581f913a60ea4133809112a502ee05d896700020a9c4c08f810ffe03644e987a1082a10c41798ff3053201cc21d89d51f060fdc0aa815e81b305fc1fd86850c4216dc4e28313139e03f409580d88177247c3d180bb1f021ffa05dc9810862247c3d080bb020607f40b5c415033e14fc13f8518820700040bf891f03ea274c1fd86850c6a10540818ff305e605aa081c431020505ae21d807313aa11747b282e512d105a62088466828b0fec00040d985e601ca060c16b02ca12d2048c28105b1022608d804880fb0ca40158062805f11c426f402b835a0ca41908145034e033406380cb0056357c7bf802f03c621c4060838713ae02444e4872d021201f404440c186520c840a2802f10e2069c000827d03ee03644bf83a301820ca406680c7087e24bc0b48e3b01322fba03ec16903c60574065838703ee275c048807d05a235942288210835b016401541a786521cac185851f0a4606a40a287350e9a3b9404441a189563e04180419b844a23d20cbc44b08cd03d62eb80f50bb105062d38122822b396c08a8e5481b70e542f280da800710e42d9838f0a36000a09ec0cb027a050423f418984fa06220cac2b10901036e20380da8323058c26c418f84fa09c208ec47b0239050e0b5814282f705dc0bd4167907e059a0c6c12f058101ae27d806a831305fc1674151867a116209bc4dd053904ae13c82588247101c202411d890e0c5207fc03d052503a605289e481832e240da8bfc816b00cc05a81b503662dfa05acb91035e2e8202cc3cb0862018c0f981d7046a02d402c8051035901060208df2816b3b8405a828d0862018c0eb805980b2037a05ac4310352128c25481950b22129424880b50ba615ec2cb805108e2057403181fb03e616d40d3820b063102d621882368143304c5f483d91809024e2098c448093396c1578e990acd003623a806080030284169800110c2024c03988431cb619fc38a867d0cba0abc07487bf01820284134800d10a2062c42f85fd0256158402485c910ba16a405a40e9801a3e0442840c18002218404980c100e5028642c800110c2024c03980a11086396c3428635055e110c074808710b902d605a883a81d30004430809300e6110c05088431cb619f432e800d10a23e043df818b10be17f405a8445107502d60c5885f1d023d9405a40a1801a0a9c4284093801a0bcc428400d8142210c194800110c21d3c07f8189001a0ab415182af104620ec0398123012603a47bf8484801b03fc050800d000a008c3c680c903c10036194800d001e078207fc32900c502860c5885f000221842fe82d903ee1efc1d481f1014220640a884cb0d921c5c32e86a3050220d2050c18b10be000443085fd03e23fc440c40018002028425680ff1c8a049207fc001000902862ba80a10e86217461685b310760474676843b0316217c00088431c8a01cc03a817b07621a1431a813881431d3c12080a0816b06e46e488188003062c42f80b50996000442840b585b209a40c5885f050207dc41a87bf03e2206405181b6800339147c081371076000421882f8800301cc80587bf0aea208c032805f0556) (ReplayFast.packedGroup 6 0x2482045c201010315b42b9807f007e04fa03dc0e3042e3de405c807a80ff01fc2e784bd05b101fe2b985cf0aea01fc722845500e90046008805f8aea39140c3401180be0044722808b113a02040ae408b802215d402f8e4505560204147405f802215d4722887b120a017c15088fb01033a7c001407f9cd607ac09381c70229017e2ba801100be24d403f80030e263d640a2405f80be01fe0e2800280bf15d4722887b0022241401086011c9a1a1433d805f0006143c74f845500fe23ea02fc05f002215d421d8ff3028a044c045405f802215d472285b300be21ec47d89050542061a03fc2a1023204ec2d5800301020d340b6838a80bf16cc00885751c8a019403f815d00bd00460fc801080ff019403f415d853e0aac448409d82e602720acc2a90e79042e0bb810a82af09f412a414d81ba0ea448541459226008407289291eba24120a1c431003d00662928018827f006c08140a1971e00cc0da80a081ef3f5407b407f851e017a00cc019057d003e007807e827b003c09f412d801e1f7a008c00f002102e600780b88107003c041408f8032023a02ec00f00b903de00c80f681d7003c075404b801e012a095c00f049d00b600c802c8253003c16d4121801e063208ec00f11890276007809c822f00642d6411580321c9a089c0190e45044600787ce821300643904107801e3cca081c00f03f903ee00787c281eb003c3e440f3801e1d02074c00f0e7d039600787e081c3003c3f440dd801e1f6206cc00f0fb5035600787e281a3003c3db40cf801e1ee2066c00f0f81032e00787ca8193003c3de40c7801e1fc2060c00f0fed02ee00787e6816f003c3da40b5801e1f72058c00f0f99026e00787c48133003c3f54097801e1f4203ec00f0f6501e600787ba80d3003c3f94063801e1fba02cc00f0ff1015600787e480a3003c3e3404f801e1fd2020ccf90a5e33ea01dc56f005700640cd401f801e018a00ac38300f20e32007cf81001e0c8400a801f0f1600aa00fc00f0642015401d80511fba007a01dc055009e3e0400783211b86010400a81f3019a01a4650843f00763b4c4d6800112ee236c08b89a9080603f40bf82b7014e039202ac04f1f02003c190801503e6033406386430e6a168423584110122109c6b7404f9f020c8400a800f1b8601040f980c701960154321806903ae24bc1c6804f013200ca02ac321001e1cd4190800f003d01062618832803f1e747354015808207fc02080cd001a3e0419081a1007a01847a4800b1abe00546e180cb001e0e2422b844b003e04b43c781c9049a015409240419f023aa2007c0cb01623e046e180b70082003c03e8fd8801f3b4c19080c9001e3d9c05a40419f023b4c02c809b01763f9400780b1071a01046af80cd018e0c842c8845101aa133c25184250b76104478a812101e6025a05dced301623e046e18059013602dc395801503e6031c190807d10661d6c2c8820d0aee133c47a892a816f3b4c05883210b2202ec0008f811b8607cc20181fb016e01f44d8897707f605fc34086291cba0b8408989ad12a203e451a83bb048a050a05dced30b2200547c0805903e602c4190809b099e02dc05d806907ea24aa05dced30b223e0402c809b099e1cac00a80cd018e02c4772843f096215bc1b740b78192003c03440b19f023bca04dcef3070d025e084824905361144128403b9f0200ec00789470bea0c2a03fc375013a09bc18e405780ae01be154812880af0aa439e81fb070a0aa40ab88c503ea39140fc8a73068e0d2404b806f0076404c0ea81cb1c860644392805708fa0534229836b00fe059a037c1fb070a0aa40ab83490162026c037805c816307ec0fc8097095a3ccc01940af801e002c1a54037806e2c4c3c1409f8866027c15484df035214fa04fc2a9086629cc04f8ee50b35027e21980978552067a048c03901b9022e2288466810b017c0cc803280ff02bc045816e80df1e04229406b9c9e243a006c03d001900be0358043005e0a0c01782351f023cca017c00b005d01ae021800b00fe011e01e81708087010c62d8047197235240da8c3119c2079c1928642808f011c6a5828d00d5011e0238be1027a007a035cce11a92010c0da8c5a808f0344021cbe11b52353402181d71a96072c65c84d31a3607545b7804719c20a0c0358cc911760a1c4418da50e1236ea035c5c1044e0a242a282b3155204bc067404783ae352c68d8da91a9a17046ba81cb1972134c023806b19921514232406b9b5209a402181cb047622ec3ce8e631b21011e1168d4d1b522f82005c4b300ce002c47985a08017072c0ae84b3008e366c2188f811dc2019c0c98d870016030432a816b03dd002e703816d1dc23fb46c384b30016379c2bd402792ce273200fc039003e018200ece93079a092a00ac01d002a0182008c0970f460b64032809f058e047c0108269004e03ec0358809091a07c431280110cba14541f7406b80be03ec035848d0c4a197433880e1016101ae3ea82b10fc1009e140888912ae01bc4784021804e008449b809712ce049414680851d0e27ea013c097117e27dc08d806b004224dc048880702f221944b381250502255407d82bb004e028c0584085804224dc04b8085117d02c60f88010813f3a7400140218122219401087a3133101ae0358998812f393c001406b80d6024600181f7012e))) (q (ReplayFast.packedGroup 6 0x20bc00f8415002e0044406814f1cb61a1400086351fe6065c21d808710550076165801b01a2007413e80b51c9e049200ec01d00660bcc058403381ca1054165801b01a2004407080890072015200ec26901ca004407082cb0036034406c840b1dae02c40bf80470bfa221406a80c50169000e00e82cb0006006a00ec0e5003a0044070401d803a00cc02a84150073065c05a4033803a0b2c179801b01a20224058401d80de034400882cb016a0384727801b1eb202c4072808900a9000e02983a70022007c00e8001124e247403983131cb6248434080fd0c5200cc001401d80a6004400e8039104e21ec49c8935052a02f40244039803a007c0298181074e004401c882f029e2034412882b1c960c4c2d38685105219ec1ca4039803e18041d38011007224c418982e302ad00e600e803900a70ea4179806a80930e9c1d4803910f6244c49a8929061a0c4c07e893280730e9c1d48039011221e443a831310fa03f42038784807321fc48b892d1cb60124189868102aa24ec3148033880e3f3a00ecf5908963fcc4884013857615f42f6400980f6007a003c03300fe1054003800900f60ca401c8013093e11c403080530102306461c82ef0d161a4434786970dfa374c2b4830f003a30fc1f48e93188e11a461a4081803a0ca403f8e970011007610e8106802704f4194807f00121054218807b188a22e434a864d0d161a5c01c80071a2a11c40308c8900a633cc0098569061e34141f4801c802700e40308cdb0026080c5b5407f80121054003803307c60f7c03f80911a1d01fe09e803280f7105405740678482019a03ac03104ba0162037c18b025900860c5802080db062c0ba40678316020a032c18b0255018e0c580f480bf062c440405783162642026c18b0181011e0c580ba808b062c45140438316253a020c18b134500fe0c58942807b062c42640378316267a01ac18b124900c60c589a68047062c49f400f8316040a006c2830b41002e03c82750b0a0262004c0090016007c0078431186e010c06f8f4b037633a4673852f16c600c40118073199e04cc0068ce480472d8c0d4812f085600d466f8ca709ee07441d08471028d003e21880df1e960e34006c0910065002e004804303ae33a40ea8b63001a0c7c005400d892a339a005c1cb199e329c269806d1bb61c246d281c11dee0a1c65f88bb00650026005803f005e001c01b80ef00121bb4006800f008230ec67c8ceb16ca128419e84b706fa133438387030c9a374c7958ddb09e6087465485bd03ce008c7308203090e124c67e400f807a0112006c6ed008e02741ba809500ae003c0068d03030a040a023c6ed001230ec0038cf9067a1284077804119d612dc26687031ba6073409a8ca8808b16844e384668013001c07784d1008a024c62184950dda0cf41a6834f001230e2022c05f0942008c02386b1006229ec1108203011a0134022803280bf1bb4003805f02a206c47a58c7e80bf07343768cf1195a0cc426a8f4b190d013668980a90dda33d201fc349003d00de0778047026d00560008015002f0bcc00f4015803e00541348477082a0b2200ac07300c600544bf80a5007e260c07e817d006e16dc05f898703ea235c15e805f0c4a189c32e80170c663a3408d8131009a06e4740898480bf00fc4c180fd021500de031803f130603f44ba861c802b007c0618037003e1054236816507420c140018063007e260c00f841508da058c1798ff3087603f40be8015080e043431286270da218cc734804d0ab2252a026c07302f6256c03a8e1a807f00140f140378a4e040a00ac431082a019400080151306101c6078183130e30342978bf8802b105400a80371f26056c1428124806f0c4c094898712fe018c03981790095006e01b80dd0036242c01f83051eae1ad431183a7014a013201fc03f0806241440f84070732241a026ce9b103d00fe0268415007e00dc06e801b12160e9c1bd404d8036242c47f803701ba00fc43981790022034c486404b860a052201fce4f120100de00d8037120624047ac8909029a23fc189890705e61c4c40f8873121a05044824037920600dc189841505e6241c40f890500ca101c5fc403791fe006c48584cb01ba23fc40f801b1216004448685fd006e1a8438c8edd1192340c182890508160d0201bc0110daa1b9c4808f591c9e24240738873120a0ecc06d8497120d006e06e818311fe027c1d2815912050056002806e8023007c00884310bae09043ce401180be3a9401f805f08a23b842cb801b002215d47228015022e098477280650141005601f805f08a216c42c881531dc2006c2ba8e4501da00dc00a804b1686013201bc03f00be11442d885730b2213040a98ee1003603c47bf836d006e0e3202fc01b02863f5201fc14300363f540a1801b0ada15cc01f86ed008e03da01fce450aea00fc03284bd003e006c008811704c202ca01fc01b0b3e050c748401b80be00fc051808b0aea3914032807f010215b42b9801b021215d413d80330b2e0a0416b807b00ce225201fc03f01471154000403f9c8a00fc22a8072807f15d401f8455016900fe045856d0ae601fc084857508aa24742ba85730ada01fc00d845500221134465803f124a028c15e85f5087615841d389231d36046c0bb861d0c321b4c36786af0dc2005c1f38f5701b603e41d983050802) (q (ReplayFast.packedGroup 5 0x241208007002a10c412084150b42001c0088001000604f408e81cd001e005c00980050016035a001c00d0005004e00980668017002c001401783ce019a007c1c300cd003608e84150012003c02e83f91e9607b4006401584ee0002005c00b079d004e1f5878c801b09a4007801900c90016002801680170404082808f118500167e2801a8003007c0008021002200c400280410b4e013400a806d007a1054727846d008a058c08d8123006e0c4c24b805b00ae0ecc052841b0dd618dc0148195008601dc0014005808e0052000c00d002a004c7ac8313004a17f40028069009e00042d3840701fa1054727846d0522025c0b28395003a1b94314810f04d2002c1934005804a004c18980151eb200342fe80231096169c20a8e4f08da0a44408816502361cec0018005004e1af401d40238056009400980151eb200340be802d082a393c7f988a10876008c313863305ca2584002800f0592086a016c00d080e004c00a83b51eb20c4c20a8431004e3f346bc8d6d0a5e35da015c02500260c4c00a8f59001a17f4424899d082a393c236889f02ca0074013c005023a03fc402802c801b005408f80131eb20c4c01285fd082a393c236889d132a265c0b280fd003a00340018027032a38e4085401d8ac20484001856f0aee00aa009c4150066009400a8013131a262c7f6889b032e21140a0898e8027007401980151fda00942fe8513074e025c03480c70886065c027846d0b4e046c1ca801301d6058c39d86eb0132000c31b8559022204e200ec02f05da00cc1a58e2702c20072019c16103c5009600a801100b2213c0be84151c9e11b40cb88a51336058c4d280251342101c07e812300460ed42f2819c804b004402c83130466264c03a804a804703f4203810c803b002426f401b849202140014017845e09440014001803a004406582cb00f2005c00d800100a201f408d814b1b3d007607d800100a20ecc1da84970135006e0008051002e01f4220801a80030074000806308963d647f980cd0746032200ec0630022032c2fe801d016e145420b801700fa03a407982cb00f203ac1578e5b1cce08e4342867d09da13ac359865d0cea00047ac80cd014e3a3405581b900e23a041c980cf0b4a00942a380ac803b006c000844b1fe6018c0008f59019a144c00e801700fa03241658079055e132c71f401d80c6007406483a300023944066401d808e000200dc0110195005e72780008007000c165801a8007005c00e8003031200ca00bc017004600d200bc011007e005c02f82af0bfe3f5c00e4023803e005c02f8011007e00e4011804788963fca01cc6850c6a0abc0ef40338022) (ReplayFast.packedGroup 0 0x1f054e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21383 : (runProg 6 (evenMask 217) (s21383,get4 s21383 0) p21383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h38 h48 h68 h76 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u112 Z3296 112) 124) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s21383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4873 u38 38),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1236,Z5915,Z1236,Z1236⟩,⟨(R Z2241 u111 111),(R Z7158 u10 10),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3273 63)⟩,⟨⟨Z247,Z5112,Z247,Z247⟩,⟨(R u124 Z1427 124),(R Z6223 u116 116),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2528 113),Z7335,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3616⟩,⟨⟨(R u79 Z550 79),(R Z5533 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1762 u106 106),Z6567,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u86 Z2792 86),(R (R Z7670 u104 104) u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3794⟩,⟨⟨(R u15 Z766 15),(R (R Z5718 u38 38) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1969,(R Z7040 u10 10),Z1969,Z1969⟩,(R u127 (R u124 Z3049 124) 127),Z4420⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4969 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1290,Z6083,Z1290,Z1290⟩,⟨Z2327,Z7183,Z2327,Z2327⟩,Z3397⟩,⟨⟨(R u15 Z305 15),Z5143,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1503,Z6278,Z1503,Z1503⟩,⟨(R u49 Z2548 49),(R Z7389 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3656⟩,⟨⟨(R u79 Z646 79),(R Z5553 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1813,Z6627,Z1813,Z1813⟩,⟨(R u127 Z2847 127),(R (R Z7698 u94 94) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3845⟩,⟨⟨(R Z914 u84 84),Z5742,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7065 u10 10) u116 116),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R (R u124 (R Z3123 u116 116) 124) u128 128),(R (R Z4594 u38 38) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5002 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1328,(R Z6139 u10 10),Z1328,Z1328⟩,⟨Z2358,Z7233,Z2358,Z2358⟩,Z3465⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z5177 u106 106),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6443,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z7573,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3696⟩,⟨⟨Z708,Z5580,Z708,Z708⟩,⟨(R Z1843 u4 4),Z6695,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2912,(R Z7738 u116 116),Z2912,Z2912⟩,(R Z3975 u76 76)⟩,⟨⟨(R Z1048 u22 22),Z5778,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2107,(R (R Z7111 u10 10) u104 104),Z2107,Z2107⟩,Z3195,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),(R (R Z5028 u38 38) u76 76),(R (R (R u68 Z191 68) u76 76) u84 84),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨Z1389,(R Z6190 u94 94),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7258 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3540⟩,⟨⟨(R u65 Z447 65),(R Z5481 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6522 u94 94) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7645 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733⟩,⟨⟨(R u79 Z742 79),Z5658,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1905,Z6966,Z1905,Z1905⟩,⟨Z2965,(R Z7781 u104 104),Z2965,Z2965⟩,Z4314⟩,⟨⟨Z1142,(R Z5817 u106 106),Z1142,Z1142⟩,⟨Z2148,(R (R Z7130 u10 10) u104 104),Z2148,Z2148⟩,(R u63 Z3234 63),(R Z4819 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4888 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1260,(R Z6031 u10 10),Z1260,Z1260⟩,⟨Z2251,(R Z7162 u10 10),Z2251,Z2251⟩,Z3321⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5120 u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1452,Z6231,Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z7341,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3620⟩,⟨⟨(R Z562 u76 76),Z5537,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1786,Z6579,Z1786,Z1786⟩,⟨Z2796,(R Z7679 u116 116),Z2796,Z2796⟩,Z3810⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5724 u38 38),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1974 u104 104),(R (R Z7046 u10 10) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u127 Z3057 127),(R Z4520 u38 38)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4973 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1297,Z6095,Z1297,Z1297⟩,⟨Z2331,Z7192,Z2331,Z2331⟩,Z3434⟩,⟨⟨(R u79 Z328 79),(R Z5150 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1510,Z6290,Z1510,Z1510⟩,⟨(R u113 Z2572 113),Z7426,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3666⟩,⟨⟨(R u79 Z657 79),(R Z5559 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1818,(R (R Z6643 u104 104) u116 116),Z1818,Z1818⟩,⟨Z2855,(R (R Z7709 u94 94) u116 116),Z2855,Z2855⟩,Z3854⟩,⟨⟨(R Z966 u84 84),(R Z5753 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2049,(R Z7081 u10 10),Z2049,Z2049⟩,(R u63 Z3128 63),(R Z4610 u38 38)⟩⟩,⟨⟨⟨Z88,(R Z5006 u76 76),Z88,Z88⟩,⟨(R Z1335 u94 94),(R Z6151 u10 10),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z7238 u94 94),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3493⟩,⟨⟨(R u68 Z390 68),Z5420,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1618,Z6474,Z1618,Z1618⟩,⟨(R u20 Z2657 20),(R Z7590 u104 104),(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3703⟩,⟨⟨(R Z721 u94 94),Z5598,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u68 Z1859 68),Z6711,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2930 49),(R (R Z7751 u104 104) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4062 u76 76)⟩,⟨⟨Z1075,(R Z5791 u38 38),Z1075,Z1075⟩,⟨(R Z2130 u106 106),(R (R Z7115 u10 10) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3200,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5042 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1394,Z6199,Z1394,Z1394⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R Z7273 u104 104),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3560⟩,⟨⟨Z491,(R Z5493 u106 106),Z491,Z491⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6535,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z7650,Z2753,Z2753⟩,Z3739⟩,⟨⟨(R u79 Z747 79),(R (R Z5673 u38 38) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1919,(R Z6979 u116 116),Z1919,Z1919⟩,⟨Z2990,Z7803,Z2990,Z2990⟩,Z4328⟩,⟨⟨(R u88 Z1161 88),Z5823,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,(R (R Z7134 u10 10) u116 116),Z2189,Z2189⟩,(R u63 Z3241 63),Z4825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4910 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1274,Z6043,Z1274,Z1274⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z7166 u10 10),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3372⟩,⟨⟨Z284,(R Z5131 u106 106),Z284,Z284⟩,⟨Z1492,(R Z6250 u94 94),Z1492,Z1492⟩,⟨(R u113 Z2540 113),(R (R Z7350 u94 94) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3637⟩,⟨⟨(R (R Z589 u4 4) u10 10),Z5543,(R (R Z589 u4 4) u10 10),(R (R Z589 u4 4) u10 10)⟩,⟨Z1791,Z6595,Z1791,Z1791⟩,⟨Z2800,(R Z7685 u116 116),Z2800,Z2800⟩,Z3816⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5729,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,(R (R Z7050 u10 10) u116 116),Z1978,Z1978⟩,(R u124 Z3100 124),Z4532⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4980 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1306,(R Z6103 u10 10),Z1306,Z1306⟩,⟨(R Z2342 u111 111),Z7201,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3451⟩,⟨⟨(R u79 Z341 79),(R (R Z5158 u38 38) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1519,(R Z6323 u104 104),Z1519,Z1519⟩,⟨(R u113 Z2576 113),(R Z7436 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3684⟩,⟨⟨Z680,Z5565,Z680,Z680⟩,⟨Z1823,Z6659,Z1823,Z1823⟩,⟨Z2873,(R (R Z7724 u94 94) u116 116),Z2873,Z2873⟩,Z3874⟩,⟨⟨(R u20 Z974 20),(R Z5758 u38 38),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z7101 u10 10),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u127 Z3153 127),(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5012 u38 38) u76 76),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1340 u94 94),(R Z6162 u10 10),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2382,(R Z7243 u94 94),Z2382,Z2382⟩,Z3510⟩,⟨⟨(R u1 Z420 1),Z5443,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1629,(R Z6494 u94 94),Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R Z7634 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3716⟩,⟨⟨(R u15 Z728 15),(R Z5608 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),(R (R Z6894 u10 10) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2946 113),Z7759,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u86 Z1108 86),(R (R Z5797 u38 38) u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2135,(R (R Z7119 u10 10) u94 94),Z2135,Z2135⟩,Z3211,Z4757⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5103,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z1399 20),(R Z6207 u104 104),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2514 49),(R Z7284 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3572⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5514 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1735 u38 38),Z6547,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7657 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3746⟩,⟨⟨(R u79 Z752 79),(R Z5690 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1955,Z6996,Z1955,Z1955⟩,⟨Z2998,(R (R Z7830 u104 104) u116 116),Z2998,Z2998⟩,(R Z4342 u106 106)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5836,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2214,(R Z7140 u10 10),Z2214,Z2214⟩,(R u127 Z3254 127),(R Z4852 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4957 u38 38) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1286,Z6067,Z1286,Z1286⟩,⟨Z2300,Z7176,Z2300,Z2300⟩,Z3392⟩,⟨⟨(R u86 Z290 86),(R Z5139 u38 38),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1496 u94 94),Z6262,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2544 49),Z7357,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3644⟩,⟨⟨(R u15 Z621 15),Z5548,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1799,Z6611,Z1799,Z1799⟩,⟨(R u127 Z2834 127),(R Z7689 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5735 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,(R Z7058 u10 10),Z2016,Z2016⟩,(R (R u124 (R Z3118 u116 116) 124) u128 128),(R Z4554 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4991 u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1318,(R Z6122 u10 10),Z1318,Z1318⟩,⟨(R Z2347 u111 111),Z7229,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3460⟩,⟨⟨Z349,Z5166,Z349,Z349⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6402,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R Z7446 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3690⟩,⟨⟨(R Z694 u10 10),(R Z5571 u106 106),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1830,(R Z6679 u116 116),Z1830,Z1830⟩,⟨(R Z2884 u24 24),(R (R Z7730 u94 94) u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3881⟩,⟨⟨Z1023,(R Z5769 u106 106),Z1023,Z1023⟩,⟨Z2096,(R (R Z7107 u10 10) u94 94),Z2096,Z2096⟩,(R u127 Z3166 127),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,Z6170,Z1369,Z1369⟩,⟨(R u112 Z2390 112),Z7249,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3524⟩,⟨⟨(R u65 Z437 65),(R Z5457 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6506 u94 94) u104 104),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u113 Z2731 113),(R (R Z7640 u94 94) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3726⟩,⟨⟨(R u15 Z735 15),Z5653,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,Z6905,Z1897,Z1897⟩,⟨(R u113 Z2955 113),(R Z7767 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4136⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z5804 u38 38),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2141,(R (R (R Z7125 u10 10) u94 94) u116 116),Z2141,Z2141⟩,(R (R Z3226 u94 94) u128 128),Z4815⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5107,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1406,Z6215,Z1406,Z1406⟩,⟨(R u49 Z2524 49),(R Z7321 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3602⟩,⟨⟨Z512,(R Z5523 u38 38),Z512,Z512⟩,⟨Z1757,(R Z6559 u116 116),Z1757,Z1757⟩,⟨(R u86 Z2783 86),(R Z7664 u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3763⟩,⟨⟨(R u15 Z760 15),(R Z5710 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1959,Z7022,Z1959,Z1959⟩,⟨Z3009,Z7835,Z3009,Z3009⟩,(R Z4388 u38 38)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z5846 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2236 u111 111),(R (R Z7153 u10 10) u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 Z3261 127),Z4858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1256,(R Z5943 u116 116),Z1256,Z1256⟩,⟨Z2242,(R Z7159 u10 10),Z2242,Z2242⟩,Z3317⟩,⟨⟨Z258,Z5114,Z258,Z258⟩,⟨(R u124 Z1433 124),Z6226,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2529 113),(R Z7336 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3617⟩,⟨⟨(R u79 Z551 79),Z5534,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1763 u106 106),Z6571,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2793,Z7673,Z2793,Z2793⟩,Z3795⟩,⟨⟨(R u79 Z786 79),(R Z5719 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1971 u104 104),(R Z7041 u10 10),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u127 (R u124 Z3050 124) 127),Z4428⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4970 u38 38) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1292,Z6087,Z1292,Z1292⟩,⟨Z2328,Z7186,Z2328,Z2328⟩,Z3399⟩,⟨⟨(R u15 Z308 15),Z5145,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1504,(R Z6282 u116 116),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R Z7395 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3661⟩,⟨⟨(R u79 Z647 79),(R Z5554 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1814,(R Z6631 u104 104),Z1814,Z1814⟩,⟨(R u127 Z2849 127),(R Z7700 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3847⟩,⟨⟨Z917,Z5744,Z917,Z917⟩,⟨Z2036,(R Z7067 u10 10),Z2036,Z2036⟩,Z3124,(R Z4598 u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5003 u38 38) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1329,(R (R Z6142 u10 10) u104 104),Z1329,Z1329⟩,⟨Z2367,(R Z7235 u116 116),Z2367,Z2367⟩,Z3467⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z5178,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6454,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z7575 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3697⟩,⟨⟨Z710,Z5585,Z710,Z710⟩,⟨Z1846,Z6699,Z1846,Z1846⟩,⟨(R u49 Z2920 49),Z7740,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3990⟩,⟨⟨(R u86 Z1051 86),Z5780,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2108,(R Z7112 u10 10),Z2108,Z2108⟩,Z3196,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),(R Z5030 u76 76),(R (R (R u68 Z192 68) u76 76) u84 84),(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨Z1390,Z6194,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7260,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3553⟩,⟨⟨(R u65 Z449 65),(R Z5488 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6523 u94 94) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z7647,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3735⟩,⟨⟨(R u79 Z743 79),Z5660,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1906,Z6972,Z1906,Z1906⟩,⟨Z2984,(R Z7788 u116 116),Z2984,Z2984⟩,Z4318⟩,⟨⟨(R Z1153 u24 24),(R Z5818 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2150,(R Z7131 u10 10),Z2150,Z2150⟩,(R u63 Z3235 63),Z4820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4889,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1262,Z6034,Z1262,Z1262⟩,⟨Z2257,(R Z7163 u10 10),Z2257,Z2257⟩,Z3322⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5127,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1470,Z6234,Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z7343 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3632⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z5539,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨Z1787,Z6583,Z1787,Z1787⟩,⟨(R u86 Z2797 86),Z7680,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3811⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5725 u106 106),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1975,(R Z7047 u10 10),Z1975,Z1975⟩,(R u127 Z3061 127),Z4524⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4974 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1299,Z6098,Z1299,Z1299⟩,⟨Z2339,(R Z7195 u104 104),Z2339,Z2339⟩,Z3436⟩,⟨⟨(R u79 Z331 79),Z5151,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1512,Z6291,Z1512,Z1512⟩,⟨(R u113 Z2573 113),Z7429,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3668⟩,⟨⟨(R u79 Z660 79),Z5560,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1819,(R Z6647 u104 104),Z1819,Z1819⟩,⟨Z2859,(R (R Z7713 u94 94) u104 104),Z2859,Z2859⟩,Z3861⟩,⟨⟨(R Z967 u84 84),(R (R Z5754 u38 38) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z7095 u10 10),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,(R u63 Z3140 63),(R Z4611 u38 38)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5007 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1336 u94 94),(R Z6155 u10 10),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u112 Z2376 112),(R Z7239 u94 94),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3495⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z5422 u38 38),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1619,(R Z6482 u116 116),Z1619,Z1619⟩,⟨(R u20 Z2666 20),Z7592,(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3704⟩,⟨⟨(R Z722 u94 94),(R Z5599 u38 38),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6889 u10 10),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2932 49),(R Z7752 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4080 u76 76)⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),(R Z5793 u38 38),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2131 u106 106),(R Z7116 u10 10),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3201,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5093 u38 38),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1395,Z6202,Z1395,Z1395⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R Z7275 u104 104) u116 116),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,Z3561⟩,⟨⟨Z502,Z5509,Z502,Z502⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6538,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,Z7652,Z2755,Z2755⟩,Z3741⟩,⟨⟨(R u79 Z748 79),(R Z5674 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1920,Z6980,Z1920,Z1920⟩,⟨(R Z2991 u60 60),Z7811,(R Z2991 u60 60),(R Z2991 u60 60)⟩,(R Z4334 u38 38)⟩,⟨⟨(R u88 Z1162 88),Z5825,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2191,(R Z7135 u10 10),Z2191,Z2191⟩,(R u63 Z3244 63),Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4912 u38 38) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1282,(R Z6058 u94 94),Z1282,Z1282⟩,⟨(R u124 Z2276 124),(R (R Z7167 u10 10) u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3375⟩,⟨⟨(R u86 Z287 86),Z5135,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1493,Z6254,Z1493,Z1493⟩,⟨Z2541,(R Z7351 u94 94),Z2541,Z2541⟩,Z3639⟩,⟨⟨(R Z590 u4 4),(R Z5544 u106 106),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1796,Z6599,Z1796,Z1796⟩,⟨(R u63 Z2814 63),(R Z7686 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3817⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5731,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2001,(R Z7052 u10 10),Z2001,Z2001⟩,(R u124 Z3101 124),Z4536⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4981 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1311 u10 10),(R Z6106 u10 10),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2343 u111 111),Z7222,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3452⟩,⟨⟨(R u79 Z343 79),(R Z5159 u38 38),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1525 u22 22),(R Z6338 u116 116),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2577 113),(R Z7439 u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3686⟩,⟨⟨Z691,(R Z5566 u106 106),Z691,Z691⟩,⟨Z1824,(R Z6663 u116 116),Z1824,Z1824⟩,⟨(R Z2881 u24 24),(R Z7725 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3875⟩,⟨⟨(R u20 Z979 20),(R Z5760 u38 38),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2083,(R Z7102 u10 10),Z2083,Z2083⟩,(R u127 Z3154 127),(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5014 u76 76) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1341,(R Z6163 u10 10),Z1341,Z1341⟩,⟨Z2383,(R (R Z7245 u94 94) u116 116),Z2383,Z2383⟩,Z3517⟩,⟨⟨(R u1 Z423 1),(R Z5447 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1630 u24 24),(R Z6495 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R Z7635 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3719⟩,⟨⟨(R u15 Z730 15),(R (R Z5618 u38 38) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),(R Z6895 u10 10),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2947 113),(R Z7760 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u86 Z1109 86),(R (R Z5799 u38 38) u106 106),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2137,(R (R (R Z7121 u10 10) u94 94) u104 104),Z2137,Z2137⟩,Z3220,(R Z4759 u38 38)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5104,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1400,Z6210,Z1400,Z1400⟩,⟨(R u49 Z2515 49),(R Z7290 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3575⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5520,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1736,Z6551,Z1736,Z1736⟩,⟨(R (R Z2777 u22 22) u38 38),Z7658,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3747⟩,⟨⟨(R u79 Z754 79),(R Z5692 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1956,Z7004,Z1956,Z1956⟩,⟨(R u124 Z3002 124),(R (R Z7831 u104 104) u116 116),(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z4350⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5838 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2217,(R (R Z7142 u10 10) u116 116),Z2217,Z2217⟩,(R u127 Z3256 127),Z4853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4959 u76 76) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1287,Z6071,Z1287,Z1287⟩,⟨Z2318,(R Z7177 u94 94),Z2318,Z2318⟩,Z3393⟩,⟨⟨(R u86 Z293 86),Z5140,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1497 u94 94),(R Z6266 u104 104),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2545 49),(R Z7359 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3645⟩,⟨⟨(R u15 Z622 15),Z5550,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,Z6615,Z1808,Z1808⟩,⟨(R u127 Z2837 127),(R (R Z7690 u94 94) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3830⟩,⟨⟨Z864,(R Z5737 u106 106),Z864,Z864⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7061 u10 10) u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R (R u124 (R Z3119 u116 116) 124) u128 128),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4993 u38 38) u76 76),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1322,(R Z6130 u10 10),Z1322,Z1322⟩,⟨Z2348,Z7230,Z2348,Z2348⟩,Z3462⟩,⟨⟨Z353,Z5167,Z353,Z353⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6410,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z7448,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3691⟩,⟨⟨Z695,Z5572,Z695,Z695⟩,⟨Z1832,Z6683,Z1832,Z1832⟩,⟨(R Z2885 u24 24),(R (R Z7731 u94 94) u116 116),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3882⟩,⟨⟨(R Z1044 u22 22),(R Z5771 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2102,(R Z7108 u10 10),Z2102,Z2102⟩,Z3175,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),(R (R Z5023 u38 38) u76 76),(R (R (R u68 Z188 68) u76 76) u84 84),(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨Z1370,Z6174,Z1370,Z1370⟩,⟨Z2394,(R Z7250 u104 104),Z2394,Z2394⟩,Z3525⟩,⟨⟨(R u65 Z440 65),(R Z5464 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1659,(R (R Z6507 u94 94) u104 104),Z1659,Z1659⟩,⟨(R u113 Z2732 113),(R Z7641 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3727⟩,⟨⟨(R u15 Z737 15),(R Z5654 u38 38),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1899,(R Z6910 u104 104),Z1899,Z1899⟩,⟨(R u113 Z2956 113),Z7770,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4148⟩,⟨⟨(R (R u86 Z1127 86) u94 94),(R Z5806 u38 38),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2142,(R (R Z7126 u10 10) u94 94),Z2142,Z2142⟩,(R (R Z3227 u94 94) u128 128),Z4816⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5108 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u20 Z1408 20),Z6218,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2525 113),(R Z7332 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3613⟩,⟨⟨(R u15 Z518 15),(R Z5525 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1759 u106 106),Z6562,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2787,Z7665,Z2787,Z2787⟩,Z3765⟩,⟨⟨(R u15 Z761 15),Z5711,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1960,Z7026,Z1960,Z1960⟩,⟨(R Z3016 u106 106),(R Z7846 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4396 u106 106)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z5851 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2237 u111 111),(R (R Z7154 u10 10) u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z4859 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4884 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1257,Z5951,Z1257,Z1257⟩,⟨Z2244,(R (R Z7160 u10 10) u116 116),Z2244,Z2244⟩,Z3318⟩,⟨⟨(R Z268 u22 22),Z5115,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6227,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2530 113),Z7338,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3618⟩,⟨⟨(R u79 Z555 79),(R Z5535 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R Z6575 u104 104),Z1765,Z1765⟩,⟨(R u86 Z2794 86),Z7676,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3799⟩,⟨⟨(R u79 Z787 79),(R Z5720 u38 38),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1972 u104 104),(R (R Z7042 u10 10) u94 94),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u127 (R u124 Z3051 124) 127),Z4516⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4971 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1293,(R Z6090 u116 116),Z1293,Z1293⟩,⟨Z2329,Z7190,Z2329,Z2329⟩,Z3432⟩,⟨⟨(R u15 Z309 15),Z5147,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1506,Z6286,Z1506,Z1506⟩,⟨(R u49 Z2550 49),(R Z7423 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3663⟩,⟨⟨(R u79 Z648 79),(R Z5556 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1815,(R Z6639 u104 104),Z1815,Z1815⟩,⟨(R u127 Z2850 127),(R (R Z7702 u94 94) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3848⟩,⟨⟨(R u20 Z922 20),Z5746,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2037,(R Z7070 u10 10),Z2037,Z2037⟩,(R u63 Z3125 63),(R Z4600 u38 38)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5004 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1330,(R (R Z6143 u10 10) u104 104),Z1330,Z1330⟩,⟨(R (R Z2369 u38 38) u48 48),Z7236,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3488⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z5191,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6467 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R Z7583 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3699⟩,⟨⟨Z715,Z5587,Z715,Z715⟩,⟨(R u68 Z1848 68),(R Z6703 u116 116),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2921 49),Z7743,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4008⟩,⟨⟨(R u86 Z1053 86),(R (R Z5789 u38 38) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2109,(R Z7113 u10 10),Z2109,Z2109⟩,Z3197,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R Z5039 u76 76) u106 106),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1392,Z6195,Z1392,Z1392⟩,⟨(R u112 Z2493 112),(R Z7262 u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3557⟩,⟨⟨(R u65 Z450 65),(R Z5489 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6526 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z7648,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3737⟩,⟨⟨(R u79 Z744 79),Z5662,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,Z6974,Z1911,Z1911⟩,⟨(R Z2987 u60 60),(R Z7795 u116 116),(R Z2987 u60 60),(R Z2987 u60 60)⟩,Z4322⟩,⟨⟨(R Z1154 u24 24),(R Z5820 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,(R Z7132 u10 10),Z2153,Z2153⟩,(R u63 Z3237 63),Z4821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4907 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1265,Z6035,Z1265,Z1265⟩,⟨(R (R Z2263 u48 48) u60 60),(R (R Z7164 u10 10) u116 116),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,Z3324⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5128,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1490,Z6242,Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R Z7344 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3633⟩,⟨⟨(R (R Z587 u4 4) u10 10),Z5541,(R (R Z587 u4 4) u10 10),(R (R Z587 u4 4) u10 10)⟩,⟨Z1788,Z6587,Z1788,Z1788⟩,⟨(R u86 Z2798 86),Z7681,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5726,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1976 u104 104),(R Z7048 u10 10),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u127 Z3062 127),(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4976 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1301,Z6099,Z1301,Z1301⟩,⟨Z2340,Z7196,Z2340,Z2340⟩,Z3437⟩,⟨⟨(R u79 Z335 79),Z5156,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1513,Z6310,Z1513,Z1513⟩,⟨(R u113 Z2574 113),(R Z7431 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3670⟩,⟨⟨Z669,Z5561,Z669,Z669⟩,⟨Z1820,(R Z6651 u104 104),Z1820,Z1820⟩,⟨Z2862,(R (R (R Z7715 u94 94) u104 104) u116 116),Z2862,Z2862⟩,Z3866⟩,⟨⟨Z969,(R Z5755 u38 38),Z969,Z969⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z7096 u10 10) u94 94),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u127 Z3151 127),Z4626⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5009 u76 76),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1337 u94 94),(R (R Z6158 u10 10) u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 Z2377 112),(R Z7240 u94 94),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3496⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z5424 u106 106),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨(R Z1627 u24 24),Z6487,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2668 u60 60),Z7623,(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3706⟩,⟨⟨(R Z723 u94 94),(R Z5601 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1871,(R (R Z6890 u10 10) u94 94),Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R Z7753 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4084 u76 76)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z5795 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2133 u106 106),(R Z7117 u10 10),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3208,Z4754⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5095 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1396 20),Z6203,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R Z7276 u104 104),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,Z3563⟩,⟨⟨(R Z506 u76 76),Z5510,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1712,Z6539,Z1712,Z1712⟩,⟨Z2764,(R Z7653 u104 104),Z2764,Z2764⟩,Z3742⟩,⟨⟨(R u79 Z749 79),(R Z5677 u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1922,(R (R Z6989 u94 94) u116 116),Z1922,Z1922⟩,⟨(R u124 Z2992 124),(R Z7818 u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z4338⟩,⟨⟨(R u88 Z1165 88),Z5827,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2209,(R Z7136 u10 10),Z2209,Z2209⟩,(R u63 Z3247 63),Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4914 u76 76) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1283,Z6062,Z1283,Z1283⟩,⟨(R u124 (R u112 Z2285 112) 124),(R (R Z7171 u10 10) u116 116),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3378⟩,⟨⟨Z288,Z5137,Z288,Z288⟩,⟨(R Z1494 u94 94),Z6255,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2542 49),(R Z7352 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3641⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5545,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨Z1797,(R Z6603 u104 104),Z1797,Z1797⟩,⟨(R u63 Z2815 63),Z7687,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5732 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2002,(R Z7056 u10 10),Z2002,Z2002⟩,(R u124 Z3107 124),Z4544⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4982 u38 38) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1316,(R Z6110 u10 10),Z1316,Z1316⟩,⟨(R Z2344 u111 111),(R Z7227 u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3456⟩,⟨⟨(R u79 Z344 79),(R Z5162 u38 38),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1553,(R Z6339 u116 116),Z1553,Z1553⟩,⟨(R Z2593 u116 116),(R Z7440 u94 94),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3688⟩,⟨⟨(R Z692 u10 10),(R Z5567 u106 106),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1826,Z6667,Z1826,Z1826⟩,⟨(R Z2882 u24 24),(R Z7726 u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3879⟩,⟨⟨(R u20 Z985 20),Z5762,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2084,(R (R Z7104 u10 10) u116 116),Z2084,Z2084⟩,(R u127 Z3162 127),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5020 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,(R Z6166 u10 10),Z1343,Z1343⟩,⟨(R u112 Z2388 112),(R Z7247 u94 94),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3521⟩,⟨⟨(R u1 Z426 1),Z5454,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1631 u24 24),(R Z6499 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),(R (R Z7636 u94 94) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3721⟩,⟨⟨(R u15 Z731 15),(R Z5635 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),(R Z6896 u10 10),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2952 113),Z7761,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),(R (R Z5801 u38 38) u106 106),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2138,(R (R Z7122 u10 10) u94 94),Z2138,Z2138⟩,(R Z3224 u128 128),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5105,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z1402 20),Z6211,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2518 49),Z7295,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3589⟩,⟨⟨(R Z510 u106 106),Z5521,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1737 u38 38),Z6555,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7659,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3749⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5706,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1957,(R Z7017 u104 104),Z1957,Z1957⟩,⟨(R u124 Z3004 124),(R Z7832 u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩,Z4358⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5840 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2224,(R Z7144 u10 10),Z2224,Z2224⟩,(R u127 Z3257 127),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4966 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1288,(R Z6075 u104 104),Z1288,Z1288⟩,⟨Z2319,Z7178,Z2319,Z2319⟩,Z3394⟩,⟨⟨Z295,(R Z5141 u106 106),Z295,Z295⟩,⟨Z1499,(R Z6267 u104 104),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R Z7367 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3647⟩,⟨⟨(R u15 Z634 15),(R Z5551 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1809,(R Z6619 u116 116),Z1809,Z1809⟩,⟨(R u127 Z2840 127),(R Z7692 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3832⟩,⟨⟨(R Z889 u22 22),Z5738,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7062 u10 10),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R (R u124 Z3120 124) u128 128),Z4568⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4995 u76 76) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1323,(R Z6131 u10 10),Z1323,Z1323⟩,⟨Z2354,(R Z7231 u104 104),Z2354,Z2354⟩,Z3463⟩,⟨⟨Z357,Z5169,Z357,Z357⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6423 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z7471 u104 104) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3692⟩,⟨⟨Z702,Z5576,Z702,Z702⟩,⟨Z1835,Z6687,Z1835,Z1835⟩,⟨(R u88 Z2889 88),(R Z7734 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3885⟩,⟨⟨(R Z1045 u22 22),(R Z5773 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2104,(R Z7109 u10 10),Z2104,Z2104⟩,Z3177,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R (R Z5024 u38 38) u76 76),(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨Z1376,Z6182,Z1376,Z1376⟩,⟨(R Z2399 u106 106),Z7252,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3536⟩,⟨⟨(R u65 Z441 65),(R Z5466 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6511 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),Z7643,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3729⟩,⟨⟨(R u15 Z739 15),(R Z5656 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1900,Z6912,Z1900,Z1900⟩,⟨(R u113 Z2958 113),(R Z7777 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4154 u38 38)⟩,⟨⟨Z1129,(R Z5810 u38 38),Z1129,Z1129⟩,⟨Z2144,(R (R Z7127 u10 10) u94 94),Z2144,Z2144⟩,(R (R Z3229 u94 94) u128 128),(R Z4817 u38 38)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5109,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u20 Z1411 20),Z6219,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2526 113),Z7333,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3614⟩,⟨⟨(R u15 Z519 15),Z5531,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1760 u106 106),Z6563,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u86 Z2788 86),Z7666,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3773⟩,⟨⟨(R u15 Z763 15),Z5716,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1967,Z7030,Z1967,Z1967⟩,⟨(R u63 Z3037 63),(R Z7852 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4400⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5854,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2238 u111 111),(R (R (R Z7155 u10 10) u104 104) u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u63 Z3266 63),(R Z4868 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4886 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1259,(R Z6030 u10 10),Z1259,Z1259⟩,⟨Z2246,(R Z7161 u10 10),Z2246,Z2246⟩,Z3320⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5118 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1447,Z6230,Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R Z7340 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3619⟩,⟨⟨(R u79 Z557 79),Z5536,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1770,Z6578,Z1770,Z1770⟩,⟨(R u86 Z2795 86),Z7678,(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3800⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5722 u38 38),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1973 u104 104),(R Z7043 u10 10),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u127 Z3056 127),(R Z4518 u38 38)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4972 u76 76) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1295,(R Z6091 u116 116),Z1295,Z1295⟩,⟨Z2330,(R Z7191 u94 94),Z2330,Z2330⟩,Z3433⟩,⟨⟨(R u15 Z320 15),(R Z5148 u38 38),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1507,Z6287,Z1507,Z1507⟩,⟨(R u49 Z2551 49),Z7424,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3665⟩,⟨⟨(R u79 Z656 79),(R Z5558 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1817,(R (R Z6642 u104 104) u116 116),Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R Z7707 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3849⟩,⟨⟨(R Z964 u84 84),Z5751,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2040,(R (R Z7071 u10 10) u94 94),Z2040,Z2040⟩,(R u63 Z3127 63),(R Z4604 u38 38)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5005 u76 76) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1334,(R Z6147 u10 10),Z1334,Z1334⟩,⟨(R (R Z2370 u38 38) u48 48),Z7237,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3491⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z5419,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1606,Z6470,Z1606,Z1606⟩,⟨(R Z2645 u116 116),(R (R Z7585 u94 94) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3701⟩,⟨⟨(R Z718 u94 94),Z5597,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u68 Z1853 68),(R Z6707 u116 116),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2927 49),(R Z7749 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4014 u38 38)⟩,⟨⟨(R u86 Z1058 86),(R Z5790 u38 38),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2121,(R Z7114 u10 10),Z2121,Z2121⟩,Z3199,(R Z4746 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5041 u76 76) u106 106),Z194,Z194⟩,⟨Z1393,Z6198,Z1393,Z1393⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z7267,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,Z3559⟩,⟨⟨(R u65 Z452 65),(R Z5491 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6527 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7649 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3738⟩,⟨⟨(R u79 Z745 79),Z5671,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1918,Z6977,Z1918,Z1918⟩,⟨(R Z2989 u60 60),(R (R Z7800 u104 104) u116 116),(R Z2989 u60 60),(R Z2989 u60 60)⟩,Z4326⟩,⟨⟨(R u88 Z1156 88),(R Z5822 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2159 u10 10),(R Z7133 u10 10),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u63 Z3239 63),Z4823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4909 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1268,Z6038,Z1268,Z1268⟩,⟨(R u112 Z2273 112),(R Z7165 u10 10),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3326⟩,⟨⟨(R u86 Z281 86),(R Z5129 u38 38),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1491,Z6246,Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R (R Z7346 u94 94) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3635⟩,⟨⟨(R Z588 u10 10),(R Z5542 u38 38),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1789,(R Z6591 u116 116),Z1789,Z1789⟩,⟨(R u86 Z2799 86),Z7684,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3814⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5727,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R Z7049 u10 10),Z1977,Z1977⟩,(R u127 Z3063 127),Z4530⟩⟩,⟨⟨⟨Z35,(R Z4978 u76 76),Z35,Z35⟩,⟨Z1303,(R Z6102 u10 10),Z1303,Z1303⟩,⟨Z2341,Z7197,Z2341,Z2341⟩,Z3439⟩,⟨⟨(R u79 Z340 79),(R Z5157 u38 38),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1516,Z6311,Z1516,Z1516⟩,⟨(R u113 Z2575 113),(R Z7434 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3680⟩,⟨⟨Z671,Z5563,Z671,Z671⟩,⟨Z1821,Z6655,Z1821,Z1821⟩,⟨Z2871,(R (R Z7720 u94 94) u116 116),Z2871,Z2871⟩,Z3868⟩,⟨⟨(R u20 Z972 20),(R Z5756 u38 38),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z7097 u10 10),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u127 Z3152 127),Z4628⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5011 u76 76),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1339 u94 94),(R (R Z6159 u10 10) u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2378 112),(R (R Z7241 u94 94) u104 104),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3508⟩,⟨⟨Z406,Z5431,Z406,Z406⟩,⟨(R Z1628 u24 24),Z6490,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,(R Z7633 u94 94),Z2700,Z2700⟩,Z3710⟩,⟨⟨(R u15 Z727 15),Z5605,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,(R Z6891 u10 10),Z1885,Z1885⟩,⟨(R u113 Z2943 113),Z7754,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4086 u38 38) u76 76)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5796 u38 38) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2134 u106 106),(R (R Z7118 u10 10) u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3209,Z4756⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5102,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1397,(R Z6206 u104 104),Z1397,Z1397⟩,⟨(R u49 Z2510 49),Z7279,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3566⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5512 u38 38),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1733 u38 38),(R Z6543 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2775 u22 22),Z7655,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3745⟩,⟨⟨(R u79 Z751 79),(R Z5679 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R Z6994 u104 104),Z1923,Z1923⟩,⟨(R u124 Z2995 124),(R (R Z7824 u104 104) u116 116),(R u124 Z2995 124),(R u124 Z2995 124)⟩,(R Z4341 u106 106)⟩,⟨⟨Z1181,Z5831,Z1181,Z1181⟩,⟨Z2212,(R (R Z7138 u10 10) u104 104),Z2212,Z2212⟩,(R u127 Z3253 127),(R Z4850 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4920 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1285,Z6063,Z1285,Z1285⟩,⟨Z2295,(R Z7172 u10 10),Z2295,Z2295⟩,Z3380⟩,⟨⟨(R u86 Z289 86),Z5138,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R Z1495 u94 94),Z6258,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2543 49),(R Z7355 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3642⟩,⟨⟨Z618,Z5546,Z618,Z618⟩,⟨Z1798,Z6607,Z1798,Z1798⟩,⟨(R u63 Z2826 63),(R Z7688 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5733 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,(R (R Z7057 u10 10) u94 94),Z2015,Z2015⟩,(R u124 Z3113 124),Z4552⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4984 u76 76) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1317,(R Z6118 u10 10),Z1317,Z1317⟩,⟨(R Z2345 u111 111),Z7228,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3458⟩,⟨⟨(R u79 Z346 79),(R Z5164 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6347,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7443 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3689⟩,⟨⟨(R Z693 u10 10),(R Z5569 u106 106),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1829,Z6675,Z1829,Z1829⟩,⟨(R Z2883 u24 24),(R (R Z7727 u94 94) u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3880⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u24 24),(R Z5768 u106 106),(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z2095,(R Z7106 u10 10),Z2095,Z2095⟩,(R u127 Z3164 127),(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5021 u38 38) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1366,(R Z6167 u10 10),Z1366,Z1366⟩,⟨(R u112 Z2389 112),Z7248,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3522⟩,⟨⟨(R u65 Z434 65),(R Z5455 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1649 88),(R Z6503 u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2727 113),(R Z7638 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3725⟩,⟨⟨(R u15 Z734 15),(R Z5637 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),(R Z6900 u10 10),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2953 113),Z7762,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4130⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),(R Z5802 u38 38),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2139,(R (R Z7123 u10 10) u94 94),Z2139,Z2139⟩,(R (R Z3225 u94 94) u128 128),(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5106 u38 38),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1405 20),Z6214,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2521 49),Z7320,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3595⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5522,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1750,(R Z6558 u116 116),Z1750,Z1750⟩,⟨(R (R Z2779 u22 22) u38 38),Z7662,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3756⟩,⟨⟨(R u15 Z759 15),(R Z5708 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1958,(R (R Z7019 u104 104) u116 116),Z1958,Z1958⟩,⟨(R u124 Z3006 124),(R Z7834 u116 116),(R u124 Z3006 124),(R u124 Z3006 124)⟩,Z4366⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5844 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2229,(R Z7147 u10 10),Z2229,Z2229⟩,(R u127 Z3259 127),Z4856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4968 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1289,Z6079,Z1289,Z1289⟩,⟨Z2326,(R Z7181 u104 104),Z2326,Z2326⟩,Z3395⟩,⟨⟨Z300,Z5142,Z300,Z300⟩,⟨Z1501,Z6270,Z1501,Z1501⟩,⟨(R u49 Z2547 49),(R (R Z7380 u104 104) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3651⟩,⟨⟨(R u79 Z645 79),(R (R Z5552 u38 38) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1812,Z6623,Z1812,Z1812⟩,⟨(R u127 Z2846 127),(R (R Z7694 u94 94) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3842⟩,⟨⟨(R u86 Z908 86),Z5740,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7063 u10 10),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R (R u124 (R Z3122 u116 116) 124) u128 128),(R Z4592 u38 38)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5001 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1324,(R Z6135 u10 10),Z1324,Z1324⟩,⟨Z2355,Z7232,Z2355,Z2355⟩,Z3464⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z5175 u106 106),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6439 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z7568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3694⟩,⟨⟨Z704,Z5578,Z704,Z704⟩,⟨(R Z1842 u4 4),(R Z6691 u116 116),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z7736,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,(R Z3973 u76 76)⟩,⟨⟨(R Z1046 u22 22),Z5774,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2105,(R Z7110 u10 10),Z2105,Z2105⟩,Z3194,(R (R Z4742 u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),(R (R Z5026 u38 38) u76 76),(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨Z1388,Z6186,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7254 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3539⟩,⟨⟨(R u65 Z446 65),(R (R Z5474 u38 38) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6515 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),Z7644,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3730⟩,⟨⟨(R u15 Z741 15),Z5657,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1901,Z6920,Z1901,Z1901⟩,⟨Z2961,(R (R Z7779 u104 104) u116 116),Z2961,Z2961⟩,(R Z4156 u38 38)⟩,⟨⟨Z1141,(R Z5815 u38 38),Z1141,Z1141⟩,⟨Z2147,(R Z7128 u10 10),Z2147,Z2147⟩,(R u63 Z3233 63),Z4818⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5110,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u124 Z1424 124),(R Z6222 u116 116),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2527 113),Z7334,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3615⟩,⟨⟨(R u15 Z531 15),Z5532,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1761,Z6566,Z1761,Z1761⟩,⟨(R u86 Z2789 86),(R Z7668 u104 104),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3793⟩,⟨⟨(R u15 Z764 15),(R Z5717 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1968,(R Z7037 u10 10),Z1968,Z1968⟩,(R u127 (R u124 Z3045 124) 127),Z4404⟩,⟨⟨Z1235,Z5856,Z1235,Z1235⟩,⟨(R Z2240 u111 111),(R (R Z7157 u10 10) u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u63 Z3268 63),(R (R Z4869 u38 38) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21383 ok21383)
