import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s33611 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490125) (lf 1098989367538040900) (lf 90119)) (node (lf 819750800901554310) (lf 100065222246416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998051014) (lf 1080962874132299828) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 13288128524) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812045835) (lf 3416479) (lf 9003002018643323879512) (lf 1812045835)) (node (lf 33538661834773) (lf 963875879145439256) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348809) (lf 9298167939321234718810) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880279) (lf 9002956945263654748180) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371454885892) (lf 1008913529384468508) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 85769960718364) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 945864786217418822) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 765703200681836582) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230805) (lf 864793393975787578) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 123158724870216) (lf 118211393167559) (lf 118211393167559)) (node (lf 134156258181349) (lf 118756383326216) (lf 134156258181349) (lf 134156258181349)) (node (lf 3490073) (lf 8117477220718175928376) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3473751) (lf 1044956066809086020) (lf 1335443)) (node (lf 1433647) (lf 819734305072136208) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 981886979388637242) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200706664) (lf 1098997064119549964) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154255887) (lf 819744752043212816) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025331) (lf 1080987063388209176) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622509769) (lf 1062954524547579912) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643749955258445950943288) (lf 972875381952888868) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 13423108168) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 119858445107246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695256) (lf 16375513183) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023615) (lf 101166478721066) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 113262784577614) (lf 1319063) (lf 1319063)) (node (lf 48933166964745) (lf 119861129461846) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642343) (lf 945837291111350284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 9003074058645175894072) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3539297) (lf 120959835799626) (lf 1105927)) (node (lf 1581231) (lf 12080021528) (lf 1581231) (lf 1581231)) (node (lf 64327403610181) (lf 963875881427320896) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 828743699860488212) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224988445433233416) (lf 1335320) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 138548935098396) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 11140849702) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 127550328635428) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 16107044931) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 532543) (lf 138550545711156) (lf 532543) (lf 532543)) (node (lf 942183) (lf 74771354386440) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 990889780730888242) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214797329) (lf 138551552344148) (lf 2214797329) (lf 2214797329)) (node (lf 127557845983368) (lf 810743596075876398) (lf 127557845983368) (lf 127557845983368)) (node (lf 1925227) (lf 11408850956) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 1062960569982206012) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3506545) (lf 127557845188696) (lf 1122313)) (node (lf 133602945179827) (lf 819754091852234776) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748119) (lf 8855446071655795523656) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676557187077582389300) (lf 1044916484390289428) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161191059) (lf 10940022812) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 8264979100320919928860) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369947) (lf 12348809272) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672121417788) (lf 14093533220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 927848737702264884) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 131953878499386) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990819) (lf 1098953083654209544) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 1062950674377441336) (lf 3326217) (lf 3326217))) (node (node (lf 417827) (lf 131954482544752) (lf 417827) (lf 417827)) (node (lf 7315628107) (lf 7379562419573154644020) (lf 7315628107) (lf 7315628107)) (node (lf 8389533805) (lf 491532) (lf 8389533805) (lf 8389533805)) (node (lf 3440961) (lf 1098999263142838332) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 15570108484) (lf 1106053)) (node (lf 8486322024707295297670) (lf 9664364560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 8855419039062914973748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1062960569982205964) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 3359103) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 109956800512024) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106505241) (lf 860280996443275272) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577650871) (lf 9003001981259928535060) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 11678277678) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 9298140883638609985564) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520860) (lf 1098987173548294214) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007727) (lf 91264028999718) (lf 1007727) (lf 1007727))) (node (node (lf 120957017759898) (lf 1008908582051905594) (lf 120957017759898) (lf 120957017759898)) (node (lf 118210990497927) (lf 13825114190) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 134149546344456) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 120958627840056) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3391835) (lf 1099005860212703300) (lf 872488965)) (node (lf 11142328850567594852390) (lf 900799098364952592) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 9298167921729048674362) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177961) (lf 81368424153108) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956871) (lf 864780748316999696) (lf 9731956871) (lf 9731956871)) (node (lf 134152768102578) (lf 98966515908636) (lf 134152768102578) (lf 134152768102578)) (node (lf 14564376776) (lf 127556167467020) (lf 14564376776) (lf 14564376776)) (node (lf 113643749955257345633878072) (lf 101159633616932) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429642887) (lf 1335380) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 138550143057966) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450662432) (lf 74769206706184) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105473) (lf 1044928579018194986) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 1080977173353726030) (lf 1269903) (lf 1269903)) (node (lf 57729259970569) (lf 138552827412566) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 101158828146700) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227943) (lf 115454224400444) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 7969939306820854759498) (lf 2617368583)) (node (lf 16174817455) (lf 13422362648) (lf 16174817455) (lf 16174817455)) (node (lf 51132995510293) (lf 9298239982621621616704) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 9002839851673342902292) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956873) (lf 105564055535640) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 7084360458003596869660) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191345281055680184474) (lf 860288695843356722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 557092) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 983107) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 12214501430) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 93467615510536) (lf 1925349) (lf 1925349)) (node (lf 1157563658807279808) (lf 111062620389426) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 6509830161) (lf 1080981571400237142) (lf 6509830161) (lf 6509830161)) (node (lf 5302214667) (lf 819750795330633774) (lf 5302214667) (lf 5302214667)) (node (lf 8255266859) (lf 101159096745996) (lf 8255266859) (lf 8255266859)) (node (lf 3359031) (lf 14764703804) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852274697) (lf 3342709) (lf 129757136912476) (lf 40133852274697)) (node (lf 102816619585683) (lf 98961684070424) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 1135020364117213262) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 111060607123476) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161240211) (lf 819744752848519196) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 864776895999770652) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057749) (lf 127556167467068) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245789) (lf 15838576676) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537051025429) (lf 1080971125033140276) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 113262583201856) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 972852292208853000) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 12348588088) (lf 3408145) (lf 3408145))) (node (node (lf 1315079680977813508) (lf 810727101253746704) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 6241689613) (lf 8855301945472603127860) (lf 6241689613) (lf 6241689613)) (node (lf 16980484331) (lf 127550328635404) (lf 16980484331) (lf 16980484331)) (node (lf 3547567) (lf 945864778902454340) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 990907372917112900) (lf 1597573)) (node (lf 12550791339) (lf 131951059927056) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222141603906) (lf 864791192066850870) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 14764703756) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 3473791) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864357) (lf 113257751363608) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332377) (lf 891817738707189768) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528440295481) (lf 93463052107812) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 98966516703364) (lf 12215148598) (lf 98966516703364) (lf 98966516703364)) (node (lf 102816351084699) (lf 98967723868206) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 14093639762) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 1098969576328691750) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 1135014320964337722) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 13825409102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 8707908112678497615880) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 7969939296925250109496) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 127556637229126) (lf 1409392645)) (node (lf 11745452175) (lf 810733698323546136) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045651) (lf 8855337980866691924032) (lf 64327672045651) (lf 64327672045651)) (node (lf 1990771) (lf 1098959680723779604) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 981891930814890000) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 109961632350236) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 105015306240036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332443) (lf 990893079265738788) (lf 8255332443) (lf 8255332443))) (node (node (lf 31337759301641) (lf 14362001475) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311925) (lf 109963242962996) (lf 68723839311925) (lf 68723839311925)) (node (lf 1013431976714764448) (lf 9126903816) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067521) (lf 134151828045866) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 117660831105108) (lf 1564823) (lf 1564823)) (node (lf 119310502125705) (lf 138553095848026) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404873) (lf 294924) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195179) (lf 129749620391996) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 8707854105766852788298) (lf 11208302727)) (node (lf 16174817425) (lf 14630469656) (lf 16174817425) (lf 16174817425)) (node (lf 102762974726248130400518164) (lf 1008916274136907848) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 990873288056471572) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 117658683621400) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8264952078723155656732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 945860937054306354) (lf 1810525) (lf 1810525)) (node (lf 68727732019261) (lf 127550328700964) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107389979) (lf 878301994572759086) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 7969822176946659196936) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 8117540267814424346674) (lf 3227907) (lf 3227907))) (node (node (lf 15100813469) (lf 1080983770423492698) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173398212802) (lf 819754093865517108) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726091) (lf 945857082320945164) (lf 15906726091) (lf 15906726091)) (node (lf 3277113) (lf 990907372917112892) (lf 3277113) (lf 3277113)))) (node (node (node (lf 110510650499205) (lf 3424633) (lf 134156257230956) (lf 110510650499205)) (node (lf 8929061900174174208146) (lf 98964099989528) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571222) (lf 1008926169741606996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138554908754100) (lf 120956211920916) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 29139004497941) (lf 927831143905607708) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308769138242404404) (lf 900805693018800156) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 68725987057693) (lf 778308) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 1098993765584617508) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237020685) (lf 927848737836482614) (lf 51129237020685) (lf 51129237020685)) (node (lf 5704851525) (lf 123158187999296) (lf 5704851525) (lf 5704851525)) (node (lf 7315693637) (lf 1098953083654275080) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 1044936275599589432) (lf 3522833) (lf 3522833))) (node (node (lf 10773348927598900822020) (lf 1008885487810838544) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1495254456089526284) (lf 900818887158333492) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1135039063399416036) (lf 111055641018380) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293509) (lf 1062958370958917700) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 990910671452045380) (lf 1597575)) (node (lf 15772115115) (lf 7379508356586416799760) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222074355730) (lf 864793391090106426) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323242088) (lf 990907372917112844) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946296333) (lf 878287698908119056) (lf 1946296333) (lf 1946296333)) (node (lf 64325524299797) (lf 8053751832) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769417) (lf 945860934235734024) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077753) (lf 828760191729549348) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 12885426211) (lf 3691192343) (lf 3691192343)) (node (lf 855786745484361882) (lf 109962840309806) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827035) (lf 15570821224) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 120957419880486) (lf 2105535) (lf 2105535))) (node (node (lf 516123) (lf 105564055994432) (lf 516123) (lf 516123)) (node (lf 48933166964805) (lf 15033172052) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 81367887151116) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 8707836081472738623544) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 8707908146763358076998) (lf 4630683653)) (node (lf 16040452239) (lf 85767544340504) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158293) (lf 981890277923520576) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 6789203541226405904404) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842263877932630150) (lf 1080971122617221136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93694038668630720082395158) (lf 119857237147676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439131) (lf 1564708) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 4563894308) (lf 16980599027) (lf 16980599027))) (node (node (lf 84626873552489231146975240) (lf 15033172035) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11658900736126696767540) (lf 119858847760436) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 843877) (lf 81372987424776) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 9002839868166017318962) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830105) (lf 123158389325908) (lf 2214830105) (lf 2214830105)) (node (lf 118760746303624) (lf 16107110512) (lf 118760746303624) (lf 118760746303624)) (node (lf 1080992019110461640) (lf 91263491948556) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440943) (lf 1044943972181000252) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 127557442535506) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 16912449560) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 8265105225299742343240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867061) (lf 9932668948) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570453523) (lf 123158389325848) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 819740902141902876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 1098983324385181746) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 1044943972181000228) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 981891932828155950) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 109963645616186) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 9127297032) (lf 1990891) (lf 1990891)) (node (lf 3482023) (lf 12348522552) (lf 3482023) (lf 3482023))) (node (node (lf 1008911880453062800) (lf 1080987068958376032) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8634058124478159274122) (lf 7379535397975390371892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 1062950674377408524) (lf 16846250155) (lf 16846250155)) (node (lf 3277117) (lf 1044953867785797692) (lf 3277117) (lf 3277117)))) (node (node (node (lf 109960357789828) (lf 3187075) (lf 8560280157574954451026) (lf 109960357789828)) (node (lf 31339638579237) (lf 864793387331960856) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348821) (lf 1135030259721961556) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 7969939277134040809492) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532897460) (lf 963856087936303132) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369885) (lf 134153237332036) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975708) (lf 1098999263142838308) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 1008913531129298998) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 113263120072776) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8707754990291166740488) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 7969885253729721565240) (lf 3326229) (lf 3326229))) (node (node (lf 10847144907794593103878) (lf 7084252365015470014480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532717255) (lf 9298059832039456702516) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 120952453627916) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 972888576092618820) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 14093533252) (lf 155655)) (node (lf 1035927981531652258) (lf 102264245534736) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 999912930287337614) (lf 1135006070466052148) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 1044943972181000204) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 3441021) (lf 8707908156658962727000) (lf 2885787659)) (node (lf 64325524299827) (lf 1008911876090232856) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526963769431) (lf 1080987063925211232) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 8117540251321749930004) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626131) (lf 1080971123422527516) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064487979) (lf 1134992876326518812) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553499295962) (lf 990900782491205702) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056887) (lf 801731997700866086) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682645) (lf 927848738104918074) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007486189767) (lf 131954818023496) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 120955406614536) (lf 1892455) (lf 1892455)) (node (lf 3522841) (lf 8707773031077955321912) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3490135) (lf 1062970465587003460) (lf 1597587)) (node (lf 25841409253391) (lf 8265006115321614434320) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970752647314) (lf 1008908577555513402) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 132507192107241) (lf 1062970465587003404) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301739535) (lf 878301992559493136) (lf 5301739535) (lf 5301739535)) (node (lf 134702322573461) (lf 123153356161048) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159866687688) (lf 1098983321566609416) (lf 123159866687688) (lf 123159866687688)) (node (lf 113643749955258445950812216) (lf 990889780730806308) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159251) (lf 13423370312) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 123156980039726) (lf 35738222026805) (lf 35738222026805)) (node (lf 12986944728738600517664) (lf 990907379560972370) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1958111) (lf 93463052255274) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 963883583041880142) (lf 1319055) (lf 1319055)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 972858889278226444) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 108856349327420) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 127556905664586) (lf 1006706695)) (node (lf 1433745) (lf 12214255640) (lf 1433745) (lf 1433745)) (node (lf 48933972254741) (lf 8855446067257749012544) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 101165002326036) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784716) (lf 107214463729688) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669491) (lf 6641611578635998052380) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 891817740988891178) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 134148203708452) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107194376) (lf 16107724912) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516155) (lf 102266795671606) (lf 516155) (lf 516155)) (node (lf 942187) (lf 891787497707962376) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 1098976173398392882) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346521) (lf 981902377450422358) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 8043591159733843034158) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 828760191729549324) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 1098989367538040892) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 129756868477016) (lf 13745036271623)) (node (lf 102816485367955) (lf 837768490630152216) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415303) (lf 1008916275747618888) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434528969722038816768052) (lf 1062930883168206868) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 10469531676) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 837755300651417628) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869853) (lf 12818350140) (lf 6241869853) (lf 6241869853)) (node (lf 114852565098911132447113276) (lf 14496235556) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698373275) (lf 981891933230809140) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 12483231802) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 891787497708224520) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 1098979471933276216) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 1135039060579942512) (lf 1368227) (lf 1368227)) (node (lf 6241738765) (lf 864790090139303988) (lf 6241738765) (lf 6241738765)) (node (lf 13429788193594314408036) (lf 115454224334860) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 1099005860212703292) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 15838576708) (lf 1138821)) (node (lf 1400875) (lf 117657408552976) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 8855446060660679245876) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1098989367538040844) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 963880277192015896) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426882073) (lf 860285394489851912) (lf 66526426882073) (lf 66526426882073)) (node (lf 1112522164304265398) (lf 9003056024455457079316) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 98966516703378) (lf 12080930868) (lf 98966516703378) (lf 98966516703378)) (node (lf 67623924949035) (lf 1008892086491807772) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297944732) (lf 13556596799) (lf 138553297944732) (lf 138553297944732)) (node (lf 974959) (lf 11140562982) (lf 974959) (lf 974959))) (node (node (lf 120956816408724) (lf 1008913531397734458) (lf 120956816408724) (lf 120956816408724)) (node (lf 118211393151111) (lf 117661569302606) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040927463) (lf 9002956938666584981512) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 127555697705016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1099008059235991620) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 1008885487811330064) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 1135009369001230394) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248952557) (lf 9932406804) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745239183) (lf 927831143100301328) (lf 11745239183) (lf 11745239183)) (node (lf 1098979476296319124) (lf 100066027552796) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123159866687688) (lf 105013293121556) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056315) (lf 12348489764) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 1597524) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860085) (lf 100067638165556) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474265) (lf 74770817318920) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067577) (lf 115460130095146) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 113262784872526) (lf 1564827) (lf 1564827)) (node (lf 57730333745161) (lf 123159932829786) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196222757368004680) (lf 4026826764) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309863) (lf 118753161936956) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 8117513259410799607882) (lf 4765048839)) (node (lf 1581201) (lf 13825064984) (lf 1581201) (lf 1581201)) (node (lf 64327672045589) (lf 1135012667536113728) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 81368424349716) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715081) (lf 107215269134360) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 7600869292068403839004) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 105015306387506) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 115454224400420) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644179) (lf 1597560) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 117659958689846) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 828737102790721544) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 8117477217419641045042) (lf 3187075) (lf 3187075))) (node (node (lf 6510092321) (lf 117660831383638) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 864786794020339758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 101159633616908) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 15570108476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 134155183489116) (lf 9740205138888510980100)) (node (lf 6863008549520194945170) (lf 981883680853491736) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 1008923970718318676) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 8707773011286746021908) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161436819) (lf 878301993364799516) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 8265006121918684200988) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555767837) (lf 108864469516356) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 16375513124) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537051025421) (lf 837769597188259894) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630403) (lf 12885590080) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 990866690986770440) (lf 7047258181) (lf 7047258181)) (node (lf 3440913) (lf 945857082321043512) (lf 3440913) (lf 3440913))) (node (node (lf 1315106070263537698) (lf 819734300642705424) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 7315431437) (lf 864790092555223092) (lf 7315431437) (lf 7315431437)) (node (lf 16175177957) (lf 129749620326412) (lf 16175177957) (lf 16175177957)) (node (lf 3178821) (lf 972886377069330500) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 1044950569250865220) (lf 1138823)) (node (lf 11745452171) (lf 9664659472) (lf 11745452171) (lf 11745452171)) (node (lf 102157552558725185994768402) (lf 7379562422871689527354) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946281) (lf 15570108428) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 117653516222488) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426865737) (lf 909832137216704520) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926621122665) (lf 11408850980) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 100067235512366) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 14496292952) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 108862791794726) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 963875884313002048) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 138552290541646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 9003056017858387312648) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 9002956965054864048184) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 129755660517446) (lf 2483134469)) (node (lf 16040452267) (lf 819740897712504856) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 900825486644019264) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986913395) (lf 747678906567671828) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 1008895936393117712) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 113260167282716) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 105015708942372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332411) (lf 1044936275599491108) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759285257) (lf 14631067738) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311901) (lf 113261777895476) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 1044909887320064008) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034801) (lf 8117540263416377835562) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 119857706909780) (lf 1564815) (lf 1564815)) (node (lf 128106595147913) (lf 131956428636256) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 127550328438796) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244331) (lf 134148203774012) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 9003074068540780544074) (lf 13355786375)) (node (lf 131954281660560) (lf 15033171992) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 1080973869248577608) (lf 1761367) (lf 1761367)) (node (lf 68727597867123) (lf 1044916484390223892) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 117660831105048) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 8855247889082935050268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817045) (lf 990896933328093234) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 129749620391972) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 927848737299611694) (lf 10537361555) (lf 10537361555)) (node (lf 70922862567481) (lf 12214796342) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 9002983983354093436978) (lf 3285391) (lf 3285391))) (node (node (lf 12953329809) (lf 119859854639194) (lf 12953329809) (lf 12953329809)) (node (lf 981897982089117834) (lf 8043600170231632674868) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 972878680487821324) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 1044950569250865212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 8117540285406610391122) (lf 79174032212100)) (node (lf 8929061901273685835922) (lf 1135006070465789976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 1135026961187029076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134706416615604) (lf 127553281785876) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46731190542357) (lf 927848736091652124) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719541) (lf 8265042150715703230492) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 115461539381316) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 990910671452045348) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569877) (lf 107214598209590) (lf 51131384569877) (lf 51131384569877)) (node (lf 6778691653) (lf 131954281152576) (lf 6778691653) (lf 6778691653)) (node (lf 7315693605) (lf 108860778528776) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 1062950674377506872) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 79172890460176) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8043681235024925491252) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 557068) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 1098987168514752580) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1044953867785797700) (lf 1204363)) (node (lf 8633913991695749628042) (lf 810727103401459728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 900822185693216826) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657386792662171752) (lf 1098993765584617484) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887580933094851559428) (lf 10939924496) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64324987297813) (lf 138546787287064) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287234073) (lf 990896930509520904) (lf 53332287234073) (lf 53332287234073)) (node (lf 66528305946681) (lf 97860561813540) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838675991) (lf 12886237248) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078634) (lf 113261375242286) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827031) (lf 15570108511) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 127554489745446) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 107215269593152) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 16107044948) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 81368424022028) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 9002983986652628320312) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 9003056051943247773766) (lf 4630814725)) (node (lf 131403384971431) (lf 1008892084880637976) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076869) (lf 1008911876090396736) (lf 51133264076869) (lf 51133264076869)) (node (lf 7718199347) (lf 801722101559345172) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 107212048367632) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 123155772080156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 778276) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 491556) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054144109948558278664) (lf 15033983072) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11658900734477227950108) (lf 123157382692916) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 876645) (lf 7748299118475156291592) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 97861098766386) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 131954482479188) (lf 2214830097) (lf 2214830097)) (node (lf 127556839325832) (lf 138554572243056) (lf 127556839325832) (lf 127556839325832)) (node (lf 128108541542600) (lf 11140382732) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457327) (lf 13556596796) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 129756465823826) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 810743593928343576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215052822) (lf 963880279473832008) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306045013) (lf 945837291111743508) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10134659219) (lf 131952334995480) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 7084387479601361141788) (lf 1515577) (lf 1515577)) (node (lf 6241869909) (lf 105015708975160) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658419804) (lf 13556596772) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 1008913530592428078) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 12482936890) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925315) (lf 972852292208787464) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 972878680487854136) (lf 3383707) (lf 3383707))) (node (node (lf 303139) (lf 123156242038880) (lf 303139) (lf 303139)) (node (lf 6241738821) (lf 837768492375031860) (lf 6241738821) (lf 6241738821)) (node (lf 15772246187) (lf 1098979471933243404) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 1098997064119550012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109960827576454) (lf 3219847) (lf 9003002015344788996178) (lf 109960827576454)) (node (lf 31339638579221) (lf 1135009369000722456) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106603593) (lf 131949449314388) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147447) (lf 8117513229723985657876) (lf 8121147447) (lf 8121147447))) (node (node (lf 83417800140907063963435012) (lf 981874339434151964) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416630964) (lf 981870486714220572) (lf 12416630964) (lf 12416630964)) (node (lf 139103322218715) (lf 909835989198389318) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606910172) (lf 1062977062656868388) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 13422461000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709733) (lf 9002902895471056437256) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 8560181064089500958776) (lf 3375385) (lf 3375385))) (node (node (lf 10847144912192639614982) (lf 702640712344371216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813078204559) (lf 927840484922605620) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 127550328700940) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 990902974870536260) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 155659) (lf 3408207) (lf 14496235588) (lf 155659)) (node (lf 1035923583015338118) (lf 105562780467216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998050958) (lf 8855401024664405458996) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 13556596748) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 3506557) (lf 9003056061838852423768) (lf 5033271307)) (node (lf 29140480991253) (lf 105561169854488) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348761) (lf 1135039055815180400) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 8707836061681529323540) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 107212853674012) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064422427) (lf 8265105201110486532124) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160135155868) (lf 1044943978019749958) (lf 123160135155868) (lf 123160135155868)) (node (lf 1056879) (lf 101166210285606) (lf 1056879) (lf 1056879))) (node (node (lf 87971467575444) (lf 963877535123947578) (lf 87971467575444) (lf 87971467575444)) (node (lf 113812943986823) (lf 13422755912) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 127552476479496) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 115461069619256) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 1098999263142838340) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 864770301345923088) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 102262635135034) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194349) (lf 1099008059235991564) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025301) (lf 131949449314328) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866687688) (lf 108864469516300) (lf 123159866687688) (lf 123159866687688)) (node (lf 113643491687329514818043960) (lf 1098976173398310948) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642899) (lf 13825761358) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 131953073193006) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537184) (lf 1062977068226936936) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 11408998442) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 981897981551394894) (lf 1564833) (lf 1564833)) (node (lf 57730333745221) (lf 131955757547606) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 1062930883167813644) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 111055641018428) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 129755928952906) (lf 2617319431)) (node (lf 1974447) (lf 12482723864) (lf 1974447) (lf 1974447)) (node (lf 64327403610133) (lf 1008911877701107776) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 7748461254658811691028) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784712) (lf 107214597963800) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107859607) (lf 783712102706954268) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 11409285162) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250203) (lf 108856349327396) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 983075) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 105565330604086) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 9127100424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 11945934898) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830169) (lf 981902379597906006) (lf 6509830169) (lf 6509830169)) (node (lf 6107553867) (lf 8264952088618760306734) (lf 6107553867) (lf 6107553867)) (node (lf 7315742763) (lf 97861098684428) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 14093533244) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40133315338247) (lf 3277173) (lf 134154915053656) (lf 40133315338247)) (node (lf 133603213615283) (lf 864790088797028376) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441649815) (lf 1080973869785677896) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676543674628493180980) (lf 1098959680724041748) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 9297996768450533867548) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 108864469516348) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 14764703780) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618171440365453450) (lf 1008905283517022260) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 138550948364346) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 9127362568) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 891813885987291192) (lf 3326221) (lf 3326221))) (node (node (lf 1400995) (lf 702640708586242064) (lf 1400995) (lf 1400995)) (node (lf 7315480589) (lf 8043645206227906461748) (lf 7315480589) (lf 7315480589)) (node (lf 139104396091627) (lf 118753161871372) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506497) (lf 909835981346619460) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 16375513156) (lf 1204357)) (node (lf 10994736874783047434250) (lf 119856431841296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618231379) (lf 9298167918430513791028) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 14093533196) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 64325524332597) (lf 1008916274136809496) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332287332425) (lf 860288693024784392) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440393833) (lf 91263491948580) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 98966046916740) (lf 12080144436) (lf 98966046916740) (lf 98966046916740)) (node (lf 67623924883483) (lf 9298167905236374257692) (lf 67623924883483) (lf 67623924883483)) (node (lf 138553499295900) (lf 13556768842) (lf 138553499295900) (lf 138553499295900)) (node (lf 909375) (lf 11140628518) (lf 909375) (lf 909375))) (node (node (lf 120957017759892) (lf 1080966176089964602) (lf 120957017759892) (lf 120957017759892)) (node (lf 8486466157489772093634) (lf 123159127523406) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577798375) (lf 8560262102494514708488) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 129754720993336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 118760544075846) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 1134986279256752144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 900825484228100160) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248952553) (lf 945837291111481364) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892722831) (lf 107212048072720) (lf 13892722831) (lf 13892722831)) (node (lf 134152566751380) (lf 102265050841116) (lf 134152566751380) (lf 134152566751380)) (node (lf 15034163400) (lf 891817739512496148) (lf 15034163400) (lf 15034163400)) (node (lf 8389615707) (lf 945857082320945188) (lf 8389615707) (lf 8389615707))) (node (node (lf 963870385950048390) (lf 14362001443) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860061) (lf 102266661453876) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961569) (lf 74771354189832) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067569) (lf 120957688315946) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 1135020368882270286) (lf 1826971) (lf 1826971)) (node (lf 12101532535098123534344) (lf 131956025983066) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13282196226605860044872) (lf 4563697676) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326247) (lf 120952453627964) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9002956974950468698186) (lf 9597689991)) (node (lf 1974465) (lf 688152) (lf 1974465) (lf 1974465)) (node (lf 64327135043605) (lf 9298086864632337252424) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 9932603412) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662170760) (lf 113262784528408) (lf 87970662170760) (lf 87970662170760)) (node (lf 135801968418983) (lf 810733700471226396) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 891817741525762098) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 118753161936932) (lf 2072701) (lf 2072701))) (node (node (lf 6107127827) (lf 16912769148) (lf 6107127827) (lf 6107127827)) (node (lf 1564855) (lf 119858981978166) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 7305739390291907379208) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 134152364916786) (lf 3195139) (lf 3195139))) (node (node (lf 10805813393) (lf 1008926174237950042) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 9298059828740921819182) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 909828284765110284) (lf 16040960235) (lf 16040960235)) (node (lf 3473719) (lf 15838576700) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9740205143286557491204) (lf 3375481) (lf 129757942218856) (lf 9740205143286557491204)) (node (lf 8929061901273753084066) (lf 1008905279020367896) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571270) (lf 117655797940308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138554908754148) (lf 115458653700116) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1220629) (lf 878304192388087836) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 864776898415689756) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389402717) (lf 557119) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 972892974139195428) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537319477261) (lf 864791194952532022) (lf 33537319477261) (lf 33537319477261)) (node (lf 1663171) (lf 117660629778496) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1044909887320522760) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 972878680487919672) (lf 3457297) (lf 3457297))) (node (node (lf 1315106069256880132) (lf 864770297587499024) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7315628045) (lf 9298023803242437673012) (lf 7315628045) (lf 7315628045)) (node (lf 16980517101) (lf 134148203708428) (lf 16980517101) (lf 16980517101)) (node (lf 3195205) (lf 990900775847247940) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 1062964968028782660) (lf 1204359)) (node (lf 15772016811) (lf 138548129792016) (lf 15772016811) (lf 15772016811)) (node (lf 102158438002440724053245970) (lf 864793388674187322) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186217) (lf 15838576652) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 909820593553129611) (lf 3539327) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 33538661720085) (lf 123151745450008) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972287513) (lf 12818907144) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926621122617) (lf 945849385739436068) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1677910035) (lf 12483584058) (lf 1677910035) (lf 1677910035)) (node (lf 138001260109979) (lf 102266258800686) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 14967046232) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 111061815083046) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 1008911880586788928) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 14362001492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 81366276538380) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 8117540271112959230008) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 134153707094086) (lf 4630618117)) (node (lf 11745419407) (lf 864776894657298456) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 9298059838636526469184) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 7748380189865518874644) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 1008913528579162128) (lf 13892706439) (lf 13892706439)) (node (lf 30239992635415) (lf 10469670940) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 12818284580) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266907) (lf 1062950674377408548) (lf 8255266907) (lf 8255266907))) (node (node (lf 48929945329673) (lf 14631329882) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570810909) (lf 12080283700) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 666607514057605128) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 828760191998033970) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 119859854393428) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128107668906121) (lf 15033368672) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 129749620129804) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309867) (lf 13288128572) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 118761349382226) (lf 11208351879)) (node (lf 1466419) (lf 16107044888) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 109959216529480) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306159701) (lf 1098959680723976212) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570207763) (lf 119859854393368) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 9297969746852769595420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 1044940128856637490) (lf 6510321755) (lf 6510321755)) (node (lf 68727329366077) (lf 134148203773988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 107214061338670) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 138550679928886) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 74771354583048) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 9003001997752602951730) (lf 3293443) (lf 3293443))) (node (node (lf 15100813457) (lf 1135026965952036954) (lf 15100813457) (lf 15100813457)) (node (lf 1053955576127045770) (lf 8264961099116549947444) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 990893079265738764) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 1098993765584617532) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900799099506311300) (lf 3506553) (lf 8707836095766389784658) (lf 900799099506311300)) (node (lf 1482805) (lf 864791188308672536) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1080987063388209236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138554908639412) (lf 129752305074196) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 46730922074117) (lf 89620667334684) (lf 46730922074117) (lf 46730922074117)) (node (lf 105565532897460) (lf 900805695434719260) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820701) (lf 120959097602116) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 1044953867785797668) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 981891933365026870) (lf 51131384569869) (lf 51131384569869)) (node (lf 5704818693) (lf 12885884992) (lf 5704818693) (lf 5704818693)) (node (lf 7852564549) (lf 7969885227341442498568) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 1098979471933341752) (lf 3195157) (lf 3195157))) (node (node (lf 10846928735012479320070) (lf 85771570872336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12322920488879339945998) (lf 8265042163909842763828) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 115454224400396) (lf 7584211051) (lf 7584211051)) (node (lf 3162439) (lf 13556596804) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1062968266563715140) (lf 1335435)) (node (lf 1941675) (lf 7896017190651223769104) (lf 1941675) (lf 1941675)) (node (lf 1089990970954113218) (lf 900822188109135930) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657395039200723052) (lf 990910671452045324) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1171471) (lf 13087408144) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1008923970718318616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769369) (lf 1044940126038065160) (lf 66526963769369) (lf 66526963769369)) (node (lf 66527500640313) (lf 97861098684452) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3691175955) (lf 12885450816) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998078618) (lf 11677630510) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827023) (lf 15839256684) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 129753513033766) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 1135012670153392192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 40136939708425) (lf 983124) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 909808493555515404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 8707854095871248138296) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 115462277578826) (lf 10000343173)) (node (lf 131403384938639) (lf 85769960259608) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672078421) (lf 105561170018368) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577896691) (lf 97866467393556) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 1135014318145765392) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 131951865233436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 127556167467044) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 118753161871396) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210772) (lf 16107044899) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11658900736126696718364) (lf 131953475846196) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 942181) (lf 9002677715489687502856) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 11945869362) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 10939727956) (lf 4362346525) (lf 4362346525)) (node (lf 1044953874296258696) (lf 16912449656) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131957033582792) (lf 828755793682972684) (lf 131957033582792) (lf 131957033582792)) (node (lf 3506479) (lf 972888576092618812) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 134154512400466) (lf 13356032135)) (node (lf 102816619602099) (lf 819750793317302296) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 9298122893429356281928) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305913909) (lf 972858889278619668) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 131954482479128) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 7379535384781250838556) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 105015709040696) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 990902974870536228) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 1080971124630487086) (lf 14698111123) (lf 14698111123)) (node (lf 12953526433) (lf 117660227125306) (lf 12953526433) (lf 12953526433)) (node (lf 1925283) (lf 990866690986704904) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 990893079265771576) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 123158389522528) (lf 319523) (lf 319523)) (node (lf 7315480645) (lf 8264979113515059462196) (lf 7315480645) (lf 7315480645)) (node (lf 1941613) (lf 4563894284) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 1044956066809086012) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109960827576452) (lf 3375485) (lf 9003056058540317540434) (lf 109960827576452)) (node (lf 64325255864371) (lf 900825483422728216) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882133) (lf 138546787582036) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986896951) (lf 8560235087493820203028) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980732527781374738436) (lf 981891931620196380) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12886417590) (lf 1008892084881096732) (lf 12886417590) (lf 12886417590)) (node (lf 123709890977949) (lf 13289119814) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139548161054703836) (lf 1099005860212703268) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663780156267462668) (lf 1080971125167358006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217785703672605851654) (lf 117661166649416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 111059801817096) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 111063023042616) (lf 3408153) (lf 3408153))) (node (node (lf 100617059360903) (lf 95667175669776) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717199) (lf 963869282075836468) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 129749620391948) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 1044946171204288580) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 14764703812) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 109960827043856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998018190) (lf 9298122882434240004148) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 990902974870536204) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885902347) (lf 3539325) (lf 9003056064037875679324) (lf 2885902347)) (node (lf 64324987412517) (lf 1135012667535654936) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882121) (lf 108864469721158) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781943) (lf 9002983966861419020308) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 1135014318951071772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 67624059232299) (lf 8265123215508996046876) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135030266232520860) (lf 1044943972181205062) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 7969822193439333613606) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084564) (lf 981891933633462330) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023060679) (lf 138551887888456) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 129751499767816) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 118759604551736) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1062977062656868420) (lf 1089541)) (node (lf 11142112669538808283150) (lf 900799095949033488) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133264076883) (lf 1135009369000935482) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194345) (lf 828743699055018004) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956875) (lf 878304191582781456) (lf 9731956875) (lf 9731956875)) (node (lf 101167217918100) (lf 95667980976156) (lf 101167217918100) (lf 101167217918100)) (node (lf 15034163414) (lf 778252) (lf 15034163414) (lf 15034163414)) (node (lf 113643749955258445145505848) (lf 101159096746020) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159239) (lf 688163) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 11677925422) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695200) (lf 666607512983797768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 11409063978) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 1008919579315667022) (lf 1269911) (lf 1269911)) (node (lf 48933166948361) (lf 14362280022) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860044900) (lf 1098959680723648524) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211559) (lf 557116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 134153975529546) (lf 4764803079)) (node (lf 12953444497) (lf 12885426200) (lf 12953444497) (lf 12953444497)) (node (lf 64327672045637) (lf 9298167925027583557696) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 7969822183543728963604) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971768328) (lf 107214866432024) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669479) (lf 6862999529118679597084) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1044940128319766570) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 111055641018404) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 1335416) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 109963377180726) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1044909887320260616) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 990889780730953778) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346513) (lf 1008923977362178134) (lf 4362346513) (lf 4362346513)) (node (lf 7181295691) (lf 7084369475098456277038) (lf 7181295691) (lf 7181295691)) (node (lf 7449960491) (lf 11945787404) (lf 7449960491) (lf 7449960491)) (node (lf 3424565) (lf 14496235580) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13745036271621) (lf 3309941) (lf 127558113624156) (lf 13745036271621)) (node (lf 133602810945683) (lf 900818886352863256) (lf 133602810945683) (lf 133602810945683)) (node (lf 135804250415255) (lf 1135017065582624840) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434676557187076642734132) (lf 108861583835156) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013756563) (lf 878297595318222876) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 7379562406379015110684) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321749) (lf 778300) (lf 6510321749) (lf 6510321749)) (node (lf 139105067245805) (lf 15570108452) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 1080962877555081268) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 109964048269376) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 945830694041976840) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 909828284765208632) (lf 3375377) (lf 3375377))) (node (node (lf 1466531) (lf 9663873040) (lf 1466531) (lf 1466531)) (node (lf 7315628101) (lf 8265006135112823734324) (lf 7315628101) (lf 7315628101)) (node (lf 16175177963) (lf 120952453562380) (lf 16175177963) (lf 16175177963)) (node (lf 3522881) (lf 13288128580) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 972892974139195460) (lf 1335429)) (node (lf 10994736881380117200906) (lf 123154966773776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 47834460741651) (lf 9298239976024551850036) (lf 47834460741651) (lf 47834460741651)) (node (lf 8855513644349823500462) (lf 14496235532) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 109959216431128) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 105012487815176) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393785) (lf 11140382756) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 810733704834072708) (lf 12214255651) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558541550665754) (lf 1134992876326813724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1044946177043005514) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 945847186716393510) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 1080971125435793466) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 131955220676686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257863) (lf 9002983960264349253640) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 134152767569976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 120959567364166) (lf 4630585349)) (node (lf 11745452199) (lf 10469212184) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 8265042170506912530496) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837160) (lf 972858889278357524) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222795) (lf 963877532305375248) (lf 11745222795) (lf 11745222795)) (node (lf 134152768102548) (lf 105563585773596) (lf 134152768102548) (lf 134152768102548)) (node (lf 104575551798932480008470554) (lf 9932890132) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 972878680487821348) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759301653) (lf 14362632278) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738221977629) (lf 105565196386356) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564942040) (lf 891787497707765768) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067553) (lf 127554758180906) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 117658683621460) (lf 1237135) (lf 1237135)) (node (lf 128107668906183) (lf 14630715482) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196226605860028488) (lf 111055640756236) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162411) (lf 127550328700988) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 9002983996548232970314) (lf 10134560903)) (node (lf 1974417) (lf 14362001432) (lf 1974417) (lf 1974417)) (node (lf 102762974726248130400632852) (lf 963880277192114248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 972858889278554132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 13086916632) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 7896017197248293535772) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956382669815962) (lf 11946156082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084797) (lf 120952453627940) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107127819) (lf 16913031292) (lf 6107127819) (lf 6107127819)) (node (lf 1564847) (lf 123157516910646) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 101164197019656) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 8117513246216660074546) (lf 3219847) (lf 3219847))) (node (node (lf 12953329821) (lf 1008926176385433690) (lf 12953329821) (lf 12953329821)) (node (lf 120410416439435) (lf 7084369478396991160372) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 12348489740) (lf 16846266603) (lf 16846266603)) (node (lf 3522871) (lf 16375513148) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 134155988795496) (lf 110510650499207)) (node (lf 8929043885775664726162) (lf 1080962874132037656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 1135024762163740756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 118757188632596) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46730922074131) (lf 864780749122306076) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023577) (lf 9298023790048298139676) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321693) (lf 1564740) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719069) (lf 990907372917112868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 878307492667850806) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 119859653066816) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1062924286098440200) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 990893079265837112) (lf 3490065) (lf 3490065))) (node (node (lf 10773348927598900822020) (lf 79170474541072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1495254456089526340) (lf 7600959377255090946100) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16980484325) (lf 108856349327372) (lf 16980484325) (lf 16980484325)) (node (lf 3260741) (lf 1044943972181000260) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1098993765584617540) (lf 1335431)) (node (lf 12550758539) (lf 7084360451406527102992) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020455122562727954) (lf 8265006138411358617658) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 16375513100) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140957189) (lf 734172510832263184) (lf 1140957189) (lf 1140957189)) (node (lf 64325524299813) (lf 131948912214040) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426865689) (lf 9127583752) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528306077785) (lf 1098971775351734308) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677910023) (lf 13087752250) (lf 1677910023) (lf 1677910023)) (node (lf 138001260044443) (lf 105564793733166) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 14764728412) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 118758396592166) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 1080969474624847936) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 14630469716) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 828743699054886924) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 8560262128882793775160) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 8560262136579375169606) (lf 2483200005)) (node (lf 16040452263) (lf 900805692213133336) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 963875879145603136) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 9002758786880050085908) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 1080953530431176720) (lf 13892968591) (lf 13892968591)) (node (lf 65424633258023) (lf 117658213859356) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 12818350116) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 1098979471933243428) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846089) (lf 15033720928) (lf 48932092846089) (lf 48932092846089)) (node (lf 11658630518499585720348) (lf 117659824472116) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1153045214564909216) (lf 666607516205088776) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034753) (lf 101167015591986) (lf 8658034753) (lf 8658034753))) (node (node (lf 1318945) (lf 123156241842260) (lf 1318945) (lf 1318945)) (node (lf 127557845983430) (lf 138553498501216) (lf 127557845983430) (lf 127557845983430)) (node (lf 131957033582820) (lf 134148203511820) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359023) (lf 945864778902454332) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 120960372670546) (lf 13355835527)) (node (lf 92487031319406406334308386) (lf 983064) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038939215151174) (lf 1135017065582329928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727597867093) (lf 909808493555908628) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422740499) (lf 123156241842200) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 7084369465202851627036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 1062954527366152242) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 13288128548) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 963877534318641198) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 105565599039546) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 891787497708158984) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 101159633649720) (lf 3350935) (lf 3350935))) (node (node (lf 15101075617) (lf 1080987066810892384) (lf 15101075617) (lf 15101075617)) (node (lf 1053962173196812426) (lf 819754096281436212) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 1044936275599491084) (lf 16846250187) (lf 16846250187)) (node (lf 3244349) (lf 990910671452045372) (lf 3244349) (lf 3244349)))) (node (node (node (lf 900799099506311300) (lf 3539321) (lf 9002984000946279481426) (lf 900799099506311300)) (node (lf 33538930286643) (lf 100063611633688) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777753) (lf 123153356161108) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 134150351650836) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 107212853379100) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532897460) (lf 9298059818845317169180) (lf 105565532897460) (lf 105565532897460)) (node (lf 68725718556701) (lf 127556167467076) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975724) (lf 1098997064119549988) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127537679366701088780) (lf 1008906383028650038) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115941660810297348) (lf 138551351017536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 8560181037701221892104) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 108863999754296) (lf 3277077) (lf 3277077))) (node (node (lf 10847144912193109418018) (lf 6641530507245635469328) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12322920488879339913230) (lf 8855337974269622157364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 118753161936908) (lf 7584211047) (lf 7584211047)) (node (lf 3211591) (lf 945866977925742660) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 1098997064119550020) (lf 1597579)) (node (lf 1933482) (lf 7084369458605781860368) (lf 1933482) (lf 1933482)) (node (lf 981902380672499858) (lf 9298059835337991585850) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657395039200723048) (lf 1062968266563715084) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973579) (lf 878300893047848976) (lf 1140973579) (lf 1140973579)) (node (lf 101716973740181) (lf 117655797940248) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426767385) (lf 1044909887320743944) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950943320) (lf 11945787428) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5838659603) (lf 13087801408) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998013082) (lf 117659421818926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 15838576735) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 9002956955159259398182) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 1080973874818842696) (lf 1319067) (lf 1319067)) (node (lf 57730333745223) (lf 16912449620) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 9932275724) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 9003002001051137835064) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9933226117) (lf 3514795) (lf 118760812511306) (lf 9933226117)) (node (lf 8781505959233624260750) (lf 11677319192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076821) (lf 1135012667535818816) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846332147) (lf 828743699323617300) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 107212852920344) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 10469965852) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 12819152934) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 120952453562404) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252196339615170568) (lf 16107462768) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564735) (lf 12080578612) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 74770817515528) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 972875381952970802) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830173) (lf 13087211604) (lf 6509830173) (lf 6509830173)) (node (lf 1044953874296258696) (lf 7084360467899201519662) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131957033566408) (lf 93463052107788) (lf 131957033566408) (lf 131957033566408)) (node (lf 3522863) (lf 990902974870536252) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 120960775323736) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 864786790262095896) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415315) (lf 9298140907827865796680) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 990873288056537108) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 13087211544) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 837755298235498524) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294557) (lf 12819300408) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 1062960569982205988) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 878301994975412276) (lf 12550627467) (lf 12550627467)) (node (lf 17248559289) (lf 123157785346106) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 1044909887320457224) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 1044936275599523896) (lf 3293449) (lf 3293449))) (node (node (lf 352291) (lf 131952335061104) (lf 352291) (lf 352291)) (node (lf 5033730061) (lf 9297996781644673400884) (lf 5033730061) (lf 5033730061)) (node (lf 7584194667) (lf 111055640952844) (lf 7584194667) (lf 7584194667)) (node (lf 3408193) (lf 1062970465587003452) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3391869) (lf 8707854113463434182744) (lf 1138699)) (node (lf 33538661834789) (lf 105558753935384) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106603545) (lf 1008923972329013334) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 8707809040083765051412) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 1008895937198424092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12886417588) (lf 1080949679992766492) (lf 12886417588) (lf 12886417588)) (node (lf 139103053766813) (lf 13288333382) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204256988) (lf 1099008059235991588) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663781805736230924) (lf 107214598504502) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217821732469624815622) (lf 119860189937736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 115457848393736) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 7969903268128231079992) (lf 3424537) (lf 3424537))) (node (node (lf 127005875364007) (lf 98965710602256) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 1008905279020630068) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 134148203773964) (lf 16175194347) (lf 16175194347)) (node (lf 3391821) (lf 1062960569982206020) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p33611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18042ff8562a2a720e4438c87310e12d1628781bf09d6149248bc917148e0b94521491785de0b9c5a248e591ca247c49d9153122d45565b58b6d081a2dba8a9c325228545462c885b6a29f01448a6c03d00e5382e1ee83eb1c15452e732901f085a405a8a4ce89204a10dc83d44218c9a108289fd13f14ad451e0aa81849e3f1cfc2f686f69e23146c342838708e538de71b8f1f086e3c427eace551faa10dc7d9442181d610828a2c4f509ce2c2a6cccde31b3210dc6ee51438a1e1cf429290cd06b145061b685db0ac50c761a5831ca27f2dd41718b52a27b0384211513b802200640395133a26244ca89cc03d021244de00a8072a26b146c28b84a6a267014410351318b321654393512f84220c6a12cc1e104b144b61b780e1084144ae35f831c86c31d0c1b0512986de1082427c84f0ebf20cc3af5127807a01e2892c2d7024e01e23fec1e30b22080a3dbc7fd0f6d40de050822c863f0d2c18f4feb86961afc18f4e2382ae0622704c72b0cb21b7a703c56b0b5537f630586070ac52fae0ef8083041d14de3a2853697af2f5c80d83a31fd52f5e1d4839d206d2f3e24f8c5894e3122c242848918c50f8653883e11bf20f7471143e194e20f841ed8dfc94eb0ea42b5837687c30f84538ce091c0e0f9c6f84a6194ea29845388bcf05de2f5a538c2e305ce2faa530ca7514e229841728a64a0470f8c1ef9022a247077c044820e8fe320cc3f851218c5a189c39347798fe61f6c3bc511f8aa2154c365511d8a92152c365475b8b361d6a423c0f902f11ed62478524880b145c05684048f670d243a381d706c11ea63a385348edb1d0c37d411d83921ce428785fb068e028418088351076222c42f878f0f6e22243b6885d223608b406180c50c3a187c1058587008a020c01485c50ace083c3da87b3106621ac3aa88470f52001c2a281fb023a19f40ce870f028a1aac18f511b8bf60d1c050822aa2331cc41ab51178a1e1ce429351158ade00b485f51138f5e1e62888c7c10ee5442e3a3910aa21f08fc04680b707a94436044820c8f8321e43e0510b8a2e075c29b5109815a0332883d1070aee15cc81551079da615bc76a5105a20a402c2ba9070a20b15bc2b8900ca20703ac21242bb868a0aea865c341219544061b58057016e0e52102c1e300ba08dc10250ff857e1d6a54dc479090a2a6a87ed00507d6383a87dc15902aa0f4a87cc51b211e00940a981b4a1ef222c3db41b3834a06cc06650f58a1e149c0bb90f3906e1e1e4408786a1e31ff440150ef8d761ae42b150ed8ba6183a875c1e304091d6e0f1875aa1d3411480590dd1fe9411682283df07ba3852822d04507d63812873c34906c143962be85b6a1c7065c06150e18d7a13fc37d50df829212ca86ec3e507ba37ca86dc5fb0c3d427628e80b72139436627f86fca1af359486acd8707d634c2869d0d320160fa470a50d387ce0fb46f950d19c2241a41f59006a19f143c0e590cb0a4e43363f2883d907e20f2865c1cb06b5432635b8151061d063631e86728317062c0cf818c83df15b40f750c78b12012c1bf50c5811e155c2aa85510436056c01250c383da21ee035875d8f3621ec3ae50c19036222c3bd41eb83b607aa0f8c1db006607c285fc1db217b0a5c0f8485390d6214a85dc2970daa199285cc68902560b5285bc1db03e101de009800b00ed42d621c80d5020142ce2bb829b03e142c6344812b08e142be0df819d0a4a1e3c4458834a15b0404855c79f0eef21543bb50a98d4e429e3c0883f10e904461da807a82171af4265407d82220034085407b80fa002403d50a58a2e14da850c36d2141428e2c882c500b2081a083c0db020d42862ed809307a9427e2b1860f0c7e1c9a06dc0dd01b606d2408c5ab0f4b20443d2509d8c1a101237fc51d0c1a102237ec6fd0e221bfa7c1c1e705463e0a3d6c51d08091d5e3ab87ac8ff320cc3fc509b8e1e187c44487fd9116215a3fac8790ff91d2e3a587f49097037c086481190f2212a3d7c8790f5d1d4e3a98810909b16141be474f8e9e21323fbc74f0fed1e9e43d87a6a133037c08747b18f4e21ec3d850978e661a8a84ac8790f491f163e2886b0f65424e41d909190be1db2847c12502520092846c12702460092845c6bd02b2132a608c0a101891d6e02e820686b30d041ac47598bf61ce428880a10392149c41a883b0eb61d64413876d10ba12cc06183e50c3929de0458231043519d614f80df04dd19c633a854b0ce129d653b8c1105da0b8453a4c1194ee304416f8a8494ef0bac16e82e914ed3f7e248848f08f22a7a7c1c0df0c8609ba7c0c1a1034e06227b3cf671ede0f7c7c04f6787c60fa47b34ec382aa05641eb4eb19d623e0c1f58f669d630f941ef8f729d4b0fac7d247178e321c5c0c0818303693a660d181a90311379e7cf82971d6136566ca8deb07d23f7a6cac3eb07ce379a6bac39b07520e946ba41ed83b607b269acd951d3234d2693cd271d4a09dc1458e9e9d4b3cf413c8eba9d333a6476182791e853a6e38c8711042e0c7a6cacd95051a09dc1458ea49d3309f41488e9a9a6b34d46cacd9505060a5c74c4d959d6e09fc79c4d359d4e3cd41438f629a4f3cdc755827f1eb100ae0158d27005200b46ca4d27805634d40198d26805700ac01880371a5141fe8458e1f07d241fa845c3eb07ce3872844c1cb06ad) (ReplayFast.packedGroup 6 0x12ca8eec59123b70144875518da31a149a871d0e302f547662c890eaa3af046c0a051d58e620d628e9c159099947462fc83f4a39f10e480151cd8b360e4a8e5c1a90199472635684b28e0b03cc0bc46218e3e11ca30dc6210e0a186a8e3c1bf0a4d47160de91c38e760d628e0c4fd0a6946fe3b787e4a34b14048d251bd8e7a0d628ddc83d0f7946e639e8359236f433429351b581460fd28d9d091018946c62be85baa35f217430f50f382f643cc29351ad8fce218a8d5c1d50a6946a63c3877ca34f467429451a583a214d28d1c7810fc9468620684b0a33f149c8cec83d10c1449689280c4a337200c3b35199849601ea8cbc5fd045946568488788a3271ab4258519187be3b228c7c839103e11628c6c6e122fb219441b5179a31645d684980c4a2c7074485251618eaa20d28aec04d009e06d28a5c0070f2944fe2bd85b6a2670674424512f81861874892c77110c544663018406a21f15d48bc510d8af6454287ac6030c5d437e1c08472a1a303ac3268270821f002400a810ea19f2194372411d8696047211ec34f047942be28790ae8eb313543ac50c38cf2458285fc34d224942f60f19132a17706fc87a50b386da443a844c02d218540de0f19174a04739e48a547b58e6a1ed253ac5772175245e1a090ce912b434c8684893869645f2448c51922c5223e288915c91170f948114881805e29d243fc347206d21e61a7912e90e7245c89f47a98a2e1ea2435c3412231217e2e5910c909b144486f483f86ca2132419c03721650f2e2bb90be83df076c0f741e983b607a21adc34106b508ae1a3822a841f077c107420d83be08321b3c367079520be0e38c108a4f143c293437f86ca0dfa15ec345057907ee0ee81fa83ef07740fb41f983ba07e20fac1dd03e908b61a3822c844f0d1c11342b9868a0ae2114c3470451096e0f0825a84af078412b47e9868242221abc34106ad0d561a08354882b0da420a437b86ca0dea1bec36506f910461b4841088330da420c441386d2104a257c511095d12ce28884b287eb14541fa47938fd21e4a3f3c7e90fcd1f3e3f487ce8f7f1fa43df47838fd21e0a3b8c7e90ee1067641f819c8f1720fc3c54801907e2002405c83f10151f6e41f882e8edf20fc3b74781907e1e023d1c7db0f451d963ed87648ec31f6c3b040079066001a409c8331025217642f885c9013217c40447bb90be1eea40cc87310311f1e43987c6903f21cc40f47fb90e61fea432c88110fd20a64408828902f220440b47ff91021ffa3eac8810fa9210e44588428eab222c3aa48279116209a40dc88b1035200e44588028fa7222c3e947c991161f2242ac85510c91f6642a87d88fa321543e847d790d61f5a3b1c86b0ec51e5e43c8796901f21e4407470f91221c3a446c8950e1d2226446870e9093224c3874845911e1c3a421c8890e1d151642285448f2f210c2a24795909215120cec79503391e4e3cb819c8f1f1e4c0ce47558f1e0672003c755000d1d463a880068e9b1d34003456f83b615bc85e430f86860c3a258c5110961115e289845688b3144c22c445b8a26116a1fbc51507ed105e1b484168a4b143c29245218a1e1482291c50f0a4545ce28c9172a2df072c8b7515b8696456a085c519021514de28b853686c30d241b0514183ca4502895c34b225544f61b7913ca1ff166c87f518b8392445a865c73d2195448e2e59122a1f70db487d51038c9a440a864c3432191431e1b290c6a11713fc845423f869e08fa204c51d0811131e28c84c687b30db41ec43d386da0f4a1e8c36d07a119d60f386748807147420144018a3a1002203c51d080d0b4e1a682d285af0d3416b42d9869a0b6220ec36f08390c861a5832086370d2c18d431986960c62103c1e3040d080e0f182028413078c1044a7783ca29da135c1e704d509be0f3826e884b0dbc212441f86de107a100c1e304010e4e1b5839288eb146c23a44738a3611ca238c51b08e10b461a682d085ab0d3416a427383ce09ca136c1e704d909c60f382708437079410d439586d60e521c8c36b07210e361b5838c871f0dac1c743d586da0f521ebc36d07ad108e1b7842288db146c236446f8a3611ba299c5170a65133e28c84ce8997146426544c98a321322266c51909993b0e1b68ec28a63145c298452f8a2e14ba29ac5170a6942c628d90b0a1730d3485c50a383c6428a8c4c13d230f20e43bfc8730efd08162cd8204a30b12e40da47918f2206728c1c03906ed4606080877906ed45fe2a9866e904720fc41147cb90e61f2a8bec211063145ee0ab8184a2f3198c71bc3770fe2219a719ce331c6d45de0c281590a0545d602a80b321d545ce0b0810a847b1c9c11e81b4a2e3079c35f86b904e502ce05980af00490dde1b18376a2df143c39e85249d37057c74d516d8e7a124427580f3168a43cc8b34e799cf210ac22284411cb539e673c8439086a397273cce79089a403a8b5cb6714920b8c5a34e358d7a13fc37c442186de1082719ce331c6a11347874e33887210d4719516989d6450a8b3c1bd064a051c0bc516588724042809c44d0872404a8b1c161014e06d28b0c7350a26457420688271052222c4408835103a1ed40c88458a2bf15ec2dd478d8fd21e328a1c1cb228545760a886b7081a12c28adc6bf063514a62878528a2b316442dd5157892e123c23e8a9c8bff)) (q (ReplayFast.packedGroup 6 0x322e98a834d069e332c6668cb119ae080401d80512652322a650c34b069a0d3c136826b0aa600541044c9986960d3466692ff1a1132266448ceb19270e8c41f4c89a62a0e6c1d48cee83c3078467b8d2507d632a20f0ccb903c220fe9788c8e83c307849788ca083c30f74649932703c2171464441e187ba324c0f0863b107d324e9788c92907f0d341a7820104064bc4009855119320f5c25a83e7193507861ee836319fa07842a287f7262a0d341a7820104064bc402080130aa2324464983d507360fcc41f4cfda62a0d341a785830b0a08240288c9099df4bc46484c89a5e2322265cccb9262a33f265cccef1971347601783eb07ba466a677ccef005a3474994c3eb07ba07b48cdc5850746011c3cc87a10f361d2c3af874f107e01b403585a90382028c309919aa64f0d2c1a793258bb6024c10d5323a43a16a2990c34d069221ca98fc55107a907be2b6921f03dd1d763ae81eca63b1454052819ca6371fdc3a649eb93d60b944f6531990261e8298bc0070f414c561a6834f0b3601741045313869a0d3c3fe4137826e01b2988c3a5261f492c85b530d88ba4c2e0298392984f0c941998c26a6131e7c42a8660978f0d341a78349178e0b9c52f53078c8219b2982c34d06920bf2981c34b069a4c06075864d04e5214e2e885f08bc7214c2f147bf8f7e223297fc64304d92f7e1928bde95ab17145f547638ec61e72564c6f30ce12b1e5648ac7064e2b5297ec3a30b0a011c1bf40ff806e03fa97dc39b0b0a381a97cc45d22591dde22e83af0b1e0e4a07fc0ff0eee1e7c85b52f78cc621a643487a3216d4bd6320913ca31f112421b918f22dd4bce1a6834905e94bc61a6834f25df014410052ed8bf61872964c48b25914bae198886aa5d30d0c357884297b34ba45f0832717b14ba6195833118254b9e3e487dca3cb1cec0e391e4a3f347e40f652e5881a0f1426d904aa44b192c91252e38d5e1b82970ce431f1e0a6c75552df83aa14da913c0a5244d4a260e480a3251214a296ec02d0aee0a4496dc06d0eba42da940c72f250148ce0e2806924654b6605380a9004946fe8df835aa5af051c357830e8f53075c3d452d58d0e0b62969c4d525a30f1482052cf83a214ca966c1d5214949360e4924ca597072429452c9823619e422c52c784aa4b1632882aca58715e41bb517da2fa1b9295bd08d004a097c16a426384c60c72957c2e7256d2f3e17381190cf60af254ec48b092e31aa538ca7115462a342438a9c94e329c45e78c7e891b4abc54c848d151d4aee24092baa583126c24c8a3ca57f16945de44818936120295ec12b08e94aee95d8c5b093a2a2a95dc483090a2a3a240c49909022a7a95cc6790d454ade08c91fca56b054c0c2505187c2222c7fd83eb20a1039607480e503694ace27684ef09aa2c2283fd07f20314ac624d849118a94abe24c848f15114ab627684ef09ce2c0a8fec735038a12748fe52ab83860cc439882e906ad4aa639886ad09c2481a953c34b02ae06d2952c157063d49060349240a547183405b84068cff048433f528584ea4a1469a47d58faa1f7a8dec1cb23794a8635b91dea53f055c89552498c8619ca91bc1bb0e5a026492445bf908648da2dec5bd0a8e16fa871c1bb0ede1e2c8715211813206ec908929da126030a94dc211063d458628784850236458429452998efe04e294bc57f0cdd4a5602281faa52706bc16c529180d20502947c1bf24214a3635686e0a5171c6c3418689225a132a03ac03d00e94a261fa9287901220ea942c0df04d54a0e0958472a50314948be86dea31b1cbc8c6527f86de0db4264467f8cfe0aea93ec27105a949ee3bf878ea4f301142c3914a89630524258527583163a640c49275019949de0e8920ca4eb00f40379242a4e700f408646c78d8e086418f5271807a4574012526f9fb6393c2268faaa4db00f4935d15d00e549a68be8524a4cf1dfc3f0835aa4cb165c1c951a9a35205da931c03d01b60432930c15909fa062292fc5490ab219ca92ec3df1f7509a610b8268a337466c1fa525b8942107292cc57d0ce5495e0798176a4ab20a441b52538fb612ca928c23505ad05ee1ac817b249f1e2c3f2524d8146030a925d1f906ed49262f0912ea34b1d048d2524781323782922c81b106a14a2134c2690049490e0a981550049490608c8140a47f05640c44e359c6a061c91ec641225948ee0da82cb047d48e60f982d6900b20a4402523790ae187291ac1571fd548ce294918702851d660a886b70eb148c6389871b0df548be10d821ea45b1d0435f86faa4571a043935229878a489e2fe83f4a44b191c39352238bfa08aa910c1cf1c45487e2d5921d8e9e1e6a90dc7e5107a14a22ecc5d90435486635e84fb0df544be05085fb225d475619991d4a337466c06152178142030a90ac1fd05ae484e38f823ea42313c43978526a3df0ccc8f7520f8416446a906c7450a69482e1b88ff4a4131cc4903c359240b1b84901c8650fbd480603480c4a3ff072c8dc51a7a34e18728fec529230e05028f1c73b23c547ee0cb91e4a3f31e8c3f951f7a12614a28fad0f70ecd47ce35b83c5096547c684682d6a3df06f427891b8a3db1b2426751eb81e604f28f4c5eb0ac5479e33f812108b546d62fc91b4a3cb0d648df80c2a3c747148f0d1ad0c391e463c38790910f1e3444351df82a2) (q (ReplayFast.packedGroup 6 0x444c42f5343805a4cda988c03b26211d763ae806ca61f00ec98752db808a4b6a9a0d14f07754cfe09e91a306ad198e31a8662a67b0114844533b807a44dc08653398b0e01140fc53378ada07b20f0c3a903c1325632182a319294cd63218c94a4f7072c39e835b219a45ba8c6c1c9231904ee93d813aa6670de41dd5331807a4cbe0288078a65b037c138532ba33a18720f8c56d03e14c5632180df054609c2982c87110894c0e025858906f92a7624e8a9ca5ff046c0e284850e5e462429252fb8e6a42ba979c0930bb60f62911d2030db91de6052922281fb1de407e52cf8e7617e40e391afa35e0d6a95ec73923164a5e8ce861ea43b1cec1aa51afa35e1f8a903c0e1083d440e1b79102a3f717441e851cd80a60e3a8e5c7410a024b3a0bdc4f9013206ec396833323f605ea8cdcb0309ae2bea888c6c902c60c7a703c7310d5a481a692c05d2399348e28784e90cae1ed468cd1530d45343e888825a9a130e942b58d058d3a16aa681c19f2395340602581f895ab096c3e28ad48ee7163c1c844178202105c407877299fb1c7c3174cfb8d7a131a67cc29502de42b485b4cf78ba20f5267ac1db106533ce2ed83d699df48740f64ceb845e43aa674c50302b21432672c159099d338e1438e3c99bb16141d1804706f9336e15f820699b31afc37b47a78b0e4a523a6c7a70e99335e38d871319ab19ac37b4ccd8d124af2663c01307a9330e1c6839500a60f0265fd0b706761f5c3ce4cbd806600b46964cb7842e057c18c4c9b81b209fc12d8c9b216d32d61519248996315e401d81ec995b1e9c3cd4cab8c82329625a913c9617127c5854ca38af200ec85b4ca199261a8a64ec5770c6e42dc12c8c9b8f821e6264cc1bd02f532563799296800b001412d4c938fce21da648c7370d4621dc647c7e706b5323639b835a991712d41e94c898a92156433647578eae1fca60ac32d1829321e84a81f89793154c2a585ba958b0e5c03d488da6424c1466f47ed88b60de42034761869e1a4e1a48252879316142d443c7869e0dfe1a481b304a50cfe320912881af32fc98980d684ef0a4485b42098ff21e520f0c02f0fe61fb43b0874f00da0b9c70340d781ae07842b6856b196d078667b85791979035e65f81e104ee328406b92f104110bd63e5878e84134c546828cf7193a0e74023803b069a0d3c10082031916004c2a8858319aa0d2c1a7821b198e42dc674879906061ebc3a5912306fa343c1f983d4823f15442f840d7997e32840ed82f503c209dc08f820906c600ec85b87990f421e6c3a587c10ebe1fc43a783c9075222042268435158a2f2470385a90d1a1a4c32a87970bea035c0238ca506fa0dfc03583c701464b241fa88091041035e16d8cbf262a0cfc6438c99195a330c14f85c9199a339444683030f9e096c12b80d705792f261a6834f0b06080a562c651262a2b142c28d0126060aa2562c3a91c0e1a6466f43c983c209dc65092f10ca24c541a68349192232a417e8c8c841332fc10483c9216d08263cd874f197e4c5467585850412324c2d5483f855e335c1544209869a0d2434c82fd19b9047e65f9315191232fc65081e104ee047c42887a303d5047e65f8ca1262a047c67585850b5616a441f8c8f005a082241fd2f1197d082665f8ca103c209dc17a81eb0f421d7c3cc874b0e664c5467585850bba0d341a78047194a01ac1be837f038217e42458cb9107e03b41048ccb05ce2f2241fccf90c222f1c3798cf519c606940d5834f1956061c0b9883f15892f1e2bf8a5d8cda15642f8483f81da0d341a4843319e64c0c17e82a6841332fc65081e104ee08241e4c02d107d082665f931519d616142ee90b70f321e843a5875f178e20fa08fccbf19420bd40f08277262a00ec85b87a10f3e1fc43ec8377023e342464c8cc3041232b41518cb5199a3394681830309ea13cc19d42098afe10dc2248d011a061904658411f997e328401d81e104ee42dc3d087f106ee1e643a5836303b60d341a78585195216a43088c9501da10dc224844314ba0b6c978811f0082011c1048ca31936151c2a886f30be1047e399837d06fe17e433c92b910ea208c40584590336047c1fa83c9000d29763998611197e0bd40f085dd069a0d3c66c820900820df41bf85f90cf2187442d8857103e43dc22c92c9033604841168a5c99b3151c2a885f1055e0a9c37993031a45325665f81e104ee32846548585007642dc3d087f106ee1d7c3cc874b0bba2f1c9788c9499af0d2c1a68cd181be09ca5e3c733008e3294035837d06fe11fc0e085f91972332c1778bc69997046c95c8cc9a14e04f265cd2ed0f6e21fa65ac57f069a0d3c3798cb90cd932ce2bf8cb18de619b2650c34d069221cc17e8cb285eb0d341a482f5194132a601d8ca9216d3296023806c99430d341a48a6119bd32366518699191932669938ca507be33ea337c5590cdd09de13a8ca104ee32dc665827f19c509de64c8275194232c413b92f3196509de13b8cb4993309d46648c9904fe09e46684cd3801200540864cd1a5e6336a64ccca1262a336464c8cd5007607b41cd857f0f421fc41bb86730ce219043798cd1085e334a664c27519420a1c14892f3199132a63cd874f25f5322e1a5834d069e335c10041e186960d341a781e11a32322c6548cd7802a09cc65cc553040532a61a6834f0401) (ReplayFast.packedGroup 6 0x2222a10c58b0b6d507e39287230302041496c81b4a83b162c2da541b805a21ec9a1534f8c124d3aa0ac72b0cae1a8a7e0c12b282a33326f5cfc11bd63ec273fce7f0852398aa0cc7250e46036c084533f85d2070c99f541781ee197466454158c9a0b6299fc0f1065e4cfaa09c47108da04a41c8541186de0dac236540f83ce0dbc3268562a81b098416a540b85323bda8c4c491038a03cc8c48b44a48b124408d9245257210e49c74ed99db20e74768414381ee19740a14703a11e11ca354c6410ce51a9635487030d4950163979404a8130c9c35786570dbd346639a865d09ce3462a03c05d07751fa60e5832f0fd150162768520a807197432c8b9ea8030fb46fb412588e6049423653ff98ce315c32e8bf8a7cf0714273844d27cd4ff68309005073640b2402d1f3100a48a29fdc4cf034e11d29fcc0f715694fde0e2811927cd4fd632b865914d1221e4438178a7e7197c59f53f18cb2195c59a533380c24cca934d26925c54fbe0958890a19f1cac95583310cb2433a9f6cf8b1eee0e6c7b44d199a3214820bec0f302f9474e27f91d2a7d721bc3514cc999921a8a9f4c4a10a6d4f9e8c48522a7cb097485c53e39e5e0ea479353e182560b628bec7350cb245f2947c12108b145f6278928f066a45f257fd3e115fe2b4a9f0c0f101e6300257fc0f715fd4f7e0e281c1141d4f7639a8bb899c7338c7758e2b05123a7a9edce130d32385a9eccd311c260ea46f953d780a6100a9eac7f919a94f4e39784e90a494f4612e82aca183103422c4141a18205029e7c4f106664e229e6c3c520794f2e25092828c2f1ccc30b4125824a108a9e4c37109ea37e29e3c25d22554df612e912b034e0b629b6c11926d946de2d281cb26f91fa627791b70fd14f1633c845a90df219443753c38e7214a29e0c11902794efe39c85209ad313ec26642bd8f960af25ebcbd71ad13b161d483a31d894ef66a28ec907523b9a9bec49926f94eee2c281ee9a0334046c353b981b604b29dbc67b05ce1a9a9bec73926fa14a29dac3810c1d4ece07381b4a19f433c3ef4eb19d6237646e583dd1b991b6636c86d51f3d4ec60b1815b08454ebe2118470a14f00b49a183a3008e21ea81cc141214e1a8a795c12b05ad321e64387989b2310d4795479d9b22409c1ce90388bc7178c3ce4d01a0160e748194cd58b1234023c0c1a108e5063e0d090a482fb05f40c7817e83231c7438a8cd482871aa443a8781027f050c0c8813ea75b06540bc53ab8f964db29c1d38320d94ea602c8206a74f29545b982e316a12a4e243849315253b7e86882d89b6b3b4c6da83df1dbd31ee0278474954b10349224a97952e2a9463d8491190531165428c45092230f29d2c05d21d542a633d90a924811e963d285a8a747197407b84971d0d2a5e9d18aa1091e2a5a9d1c49d092e31d26bac67b1a4535a66c68d751ad135ee6bd8d93073635c29d0c05b08ca0e4a246d2b109194e7e0e2849d0cf6046439a939ea70f2ecc9c38b72a73f14a441c877f0f9621c49b6813d05121a8a9cec72b0cb21a8a9cdc00b002601e29ccc11922654e5e028804f05b14e5639a81c5093a14a23d8c7b103f11fe63d587f9218d4e4e1f283f4a723122c8eb538fa31214a29c6c0f702794e2e06f826e9fe30e8c1d48ff0a71345bc86687e8a70f1cf490d87e880d7213c0355385828e42ba9c1cf8d0d3241c23b9c3b300a61dca9c0c15706394c1698286a68c2f185c353937f90e2216a9bec83b10ba185a829c23b0c1d377e6ef83dd1bb940ae8158ec707ca36b2815c3eb07ba36ba6f5c3df1bd53896815905307be38929bdc1cd03094dde029839099b7152c2a382bf19b6005413952538e62494a64dc63b1935463e23c918e9997122c6655161838a4582988c56b262132761438c9c99f300cc67c4d238e56348a68ec5711a3948ce24d9232997317ec65c4ca98ad632a2920c1c12481430e24190c2a17b4bc485e50b3869e42ca9b0c44126ed4d662c59360a2af039c9ac4c7fa2ae31fa9a6c1c9269949162419244a6f300cc0f651838ad6460a684c5871a114c761a3931ca56312749585229814a48a28f9c15123e5485e0e39216a37307248dc47b58a1e1ed265ec03b19794b5e19692d6a38307448e051d5837a4752930c1d124c122061b1888090bf077c42f47e98e7a1fa2845c51921154dde2ba83a706ed4dd625a83d6a4eb073493a537380a60ec489352838d124a0a9b8c58b0b1a1c9a9b7c643054219ca675c59119d5348e2478d22a6db19ec15d536b842244429b4c4fd24ed4d9e0e88530a6cb1c7c38e864f0bfd4d8e02d838ea6c317342bd8562a6bf164c1c8535d80ae06d29add35f26b64d741d19008a6b74d6c6b2535fa6be4d6c6b1535fa6ba3f9a671cce3050a0a6c7a64ce399c639da9aec3a9073a40c29adcd85073635ca9acc1ad03564d5e91282708a3b147405681b4a6ab070c09e48d383c60dac2cd90ee91a323444698562a6a706f40e381c313c931fe7ef8aa31fbe11fc63f53518bb6024c27f83d6a69f18142b1534d81424a748c549178e7a245a9a5c0a30bf20fda9a4c6430cd94aa604884bd07ad4a3635f825d063a069c168525389c21ab494692a9110a063c9295347839e439a9a2c63704b1491639a81c5248a4b228c1c39b2305466e8cd8afca3f347e41bb5113903621b2419c1db1066)))) (q (q (ReplayFast.packedGroup 6 0xb04a3954d9864a5362630cb7115760c945af4c319862245c63054f39ed2353c1d48f8aa34f2e145b38b8317021cdc0e591a6a9e3127452454eda9da53be24c849b14ad53b6529849f1769513e5c28b831702292439a944ea9d72e145bd848f17014f8e9f18d48a9d335647e583a91f4d26be63f89aea1db159c2b8901a94ff29fc63b487b805a21ec85b49bd87f243b24d7c9bd136e120c4d7549583ce5252a73c6350cc1539623a94e38c9a2892789c76303d12b6602380451e251226172891688f711ec2444a9395b22a4aa70c71d0e2a1bdc0c894dca9bf1c7438a86faa9bb19a49a754db8e724a5aa6cc1471931507e081941e947b0b9c664499b933628f2a34c739289f07148d34c4583860bbc54e48cb988a513c4654a93952651a28c2c7250e4604ac8c28ccca9771cdca5d835aa9af1c9439180e5083d266e177899aa9ab4f0c2d292969513169430f448989122a2462a847f18b550960e581c315194ac60e588d78386235a4bfc8c512fd39ee73d84351cbd2a8e38e871f28492a5624692b1151a2a542498aa2953b1cec1ad4a7f953a2a52465ca7f1505231646282ef11955346a6884a6a9a71cec30e519da77e467430d54d1a7f61412a67c0df0211380e1ce8e02a99b16542b14a7f891e29faa65d2b1091a2a0aa64c739234d531e0dc9256a98b1be4a61c2a5031553060e5873d0a5243348de54b18e761862a42c3bb07824a04253547382ca06d2988c1a1035e0332614c44126212bce1dd94730781115e33c8456946f2bcc24e8a3695c30dac1dc4ad99526070c0de8a3a910f221c193833315c1221e614832516191b863578147110e1b8251ecad905c628f29dac273055930ae3058c2b0cd2526a133c71d0e3e0094a4d866904ce0ab4070864e98571c7438a86f7032219a46fe4b0f88ee52c24bfc97f11bd2b8e587832706662b8a587cb0f064a30aa7bec3df1ef94a062c993b4a1e713b42934ce599ca140a828c7250e46175410d9485011606d27ffc1c921e5222e32b848f09d24a021f0c3e120a2222c1f683e91ffd52fe32c94bb255543ce04c84ef21e552f623d8bd6a977324c35254b9a1a23332a5bc04b03f51c1627b8704a96b178497154b38cd20ab2577c32906562bbaa58c70314e105fe078817ea95f13e427184f518e552b626d9422a957324c95c54a988ea12a2a53c2951ced27e60e181b913f152967c586971f1d528e7c394a1a0ca1a64830549f8b9a17c279ace3f1e6a0a14753549d839614a2a4dc5cd293317bc2b1549790ca1b6aa4ad3b30049113e07b865f089d1fa639e87e8a8d71c74a3585ed032217fa512c0eb084527cea4a89f3144a0bb44f649f385d20bac4f95495967e285c17789e8a8af403481a839d1b11288638e871f143f0974a2b831c8f031e0485249eb944227ac17782e7143d288651289f305c62882a49c19f0a69427e2ea909ea9230e2c02f548f8e3a1c5437b52b1891a4ac424f849718a152360818184a7f71c7438f93fa94670e6c1e4499b946a0b9451948c591960b94462497f93360b8c4bf526989e249a2a45c25d196d5226334826105514ece392872301c64ecaa43c217012952160479470a90700ec01b8e5ca903155c2ae860ea8ff1cdc1ab4c6d86d631b260bcaeb182e0cb4623547d9f9e51ee7a6827f1dd551e675d8f3d050e3f3a7dec0e1021137966f28fbd07be3eaa15cc11905712b761938adca8ef11741dd54758b260e52a39c381094d398e1ef8e62a11342543d34d5b8c8609ba636c36d285e310e0568402953f1cd439b8c429533011c8444a93839606fc0e28a34951f2a3c1d283ab1aa92a3e7d783a71abd2a2e7ec8fab0752356a544c4970916313a244ca89151611f4547447b88f6122424f849518d911ee5498a9908f62a7aa38c5d5043536066c09005073a40b2a37cd81200a0ea4830546da50629c2a30c59307194aee2a394609e730a0479c42899ec638fc1448f3494e34aec538546b8cd23c7a381d4110e052b96191832f06622b92a34ca8303722baaa33c01304355196a2f8eb0a88340fc80283db20bd05fe1979441249e05faa31c57b283951862a4860ea85f1554a17545f8ba60f52a2ec057072134662478d18a8b71584211545984ba44aca2bc1a705a94ac69588c77092a318aa2ac12b281e0b62a29c01b02115146a0782aca89f127424b8c3aa88f0b9ca23544d85de12742779388a8970bbca2552eba5d61deaa25c497286d4dfe9bf86a4a893208c3f25417823619e424b82ed282d511e39581b9092e03cc32b8cc8a70303cc59a426584ca4e02a12c6690c9d25be27594249197232c173896ea88b1c7c0959445199a0dac6fe81e303ce0b62a22c6070c161c7c1b7940f1bfa078c16c544399860edaa20c1bd065e0d5aa1fc41b0c9d50f68888504a87706f4199886b19265052975c1490ea938262a985590c1d32860e18737092e4bac279833119421f7c38388651c1150e6078832f2759508e28a91f30d6e508a9d6c1b9275a0d5aa1bc0f303860ccc27b886b275b1f843f2877f0f164eb2664c1190cf63322a1ac2e9167d50ce16a82d3024e43aa9d5d3ab0f1d328617792ab0cb23282a18c0f306e23962a17c55b0c1d211e0a38329108d50b62c983baa857055ca14c25d0639509e0f181e705a550960dc8525107220dc3bf8787275b4eb409e54239052) (ReplayFast.packedGroup 6 0x2a8a133c267213e467c4ca4267932e49ec4eb40eb8156173482983f90b260dac038806f0e2a4b3437985ef0b9a1c7407594510a0a058413350538b26414aa12c5ef0a3a1c54966871d0df219a417e9421285e0edc2f785cd06d6164ca12949b070226baa17c71d0e2a1be42f7942105fa19a428e942f076e0fe4a20542f8bde17341db94258b26330ca22860ea75f408c73c844308523a02392c43d0876403228ec7150a3a1c9437992b1a35612b2392c24b0a3a4ac438e87150df213ec28081d504861c92995c6092616310a392c0ab1f4a4e6c39287230e3e12a417e812b26fa53e412f80c928e54ac628e84aca35b384c1ef9042a2ab00f4a0c507d8b260fe49bb4fa580a250b2265c71d0e3e11d40d384ca9e470f6c7024ef189c613bc6384e8b8986059228ec24b0a392a366f184351bd924ee21c8df48a3b0b6c0558071076224ec0ea87150942469429a84fb0de601bc6c5871f05fa4df41218725151a02b4201941929ea024415682c10a392a362ee85f31c1210740649419151938c683e84371d15323e7918fa51066392a49dc0ab00de1c7c49d82fd10f60efe1df942c927702ac06580c9076201c4037871d0e2a090c37c8c6d285a546c14f9495228e24ec20183cf0a0924ee38e80ab0486032c03780c90e2a1be4a1683b11c1224ea618c15f063d30be6178ef11c6130be21a844d1c59199e2ba8039089a38dc33343bf8cd619a4a2284a68157093c1df8c8f185e0efc1218d3d22aa092c38f8e09290250bc61884a91e5621cc1df81d51a7a30bc06680ab014e5192618c595293630c28aac3bf03aa090c69e92bb0942508406680a928ea0eea647c715259930be1df82431a7a520470492bb04961c7438a8c8f0dee087c2ea8c2e9a7b07548844c8f991e02ae2e682430c1e164ca3185dd04961c742f98d0301564d6c10e831f15622d9c5ac832529fd323e1df81d5048631b48848d3c951b323c5238aaf22aa2a345b54c8f991e06f4a0e8a55173653ec0798e4c991f2af46478a2ea13f1ce499593be98631c7438a86f70cd20644121942d230a016484f4c2f8e3e4c4463691ac94fb29f461892b1185e5094a0e52b1838a28928d6d4cd29ed467e4eb92b1283946162ca8202a13f1c9439187150e3e509c16b934f0b2a427c10f50538486183a547d1ad1539289639c919f0c3924ee17e871f2a0e54642539185144921ee1509506877f2a3c49d83bf095a2a5443d4d3396ce2e141778a4890f7064438e87150dee5084121821f0baa0794334824b04ea02ec38f931118da53842b190530b260b5c43d4a8f9276087c0f2871d0e2a1bdc33485d50322090c63685630b2650841dd487b90e621ea49dc5f3049634cc2ee9463127617345478669095a2a54a27824317ae164c307949b2622340c055800f275d2a3e1df8d330bde17342ee82a9043a079c2f9824b12761c7438f93111a0602ac18f8a8f10e60b5ca0694cca8d32a5c465941daa2e2a7243dcf971d5e354443d8f789a67090c2f794210b9a52121dfc24b0e3a1c5416d83bf1a66064437b86fb043e19a42688243298a17540f2941d18da158c2c9935aa36f46dc5b88bb314a6323ea69873b0386323c43151b7922e291ca348b729277248c4a58943123e46dc49d54eb84ba456a699c71d043a340c18f80ab077e177416d824b151f17cc5498a8f29da34cca788c6109de532455e43bf8e3a1c541df858b21ca44fc37b43bf8e3a1c54a7581910dee087c33482a103ca17541218c6d29c2158c8298593077e092ca8dc71f2a0d31fe63f8a4d173a12745cc551985fa545666684a6aa0f0bf49f084a6a9d7090c636821d0bde1734125871d2622340c055831f29d6545430795070b260efaa8ad3110e3e182417e82d904c2079c2b155078e3e541ca7bc2a129ed541e23b85dd05b61c7438a85f30df2134454994f19a663184a64927b16e553ae2f79506a0a7165482951a7970a2e04a7891a6a98b2d9c48b8b8090f715b41d1804710f552c607993aca83f1c7438a94c4815707349888d03019a44249bd8189015650bca40941e951f2e045c18a4929d651a2545ca8f151546b68d694b0a387545c8e1538797722dcc1778a549a6754549c34d2f9a5e0e6c699503b87520e7481d4a7f919631fc48b8a7eaa2f46b4a694e97801e514274ac30319353a4674b8e91086a3a528b9d17319ed5456a8a94c915755456a6491e316e1544e09584a683a7074c1b0524b994615e401d924aaa13542417e55118aea3bf2a83c5950b6e541aa87ce411c9210d472248e591ca24ec0e5891eaa1b0abca6782a8aa170abca84c2bf0559541e10283ba9df715c42b58efaa04f15b42b98579204d50b62ca90ea9b17165411b90ea9acf161c0f74d3d8b9a3824307948126b250b269dcd3b089a10dc7c94d3b9eea10e47b54d379ace34dc69d84351a79359e6b3844d086e362a6b3cd710872359a778c4371de1541623a84a6aa0718d433255019d9638a421c8ed4951b03cc7364a7d951a245c53e54ff96ce2e0c8f18ab0a9fb15ec2dc54fb96c20c9455e4c5988fa3162a7cc2a929ef0b6417e54518042079c08482aca75f18242f785cd0e3a1c5438f83f901d61be42668669293612b400b8021275e0e4a075c6f30a0a03ac267810928a103ae3798505099e038407582aca9eb1c943919419055a0abc9d982fd04ba)) (q (ReplayFast.packedGroup 6 0x43d212cc63b04b1489e3d1934283c3161c02287eb03c2425494a40d1814a489a067c0d1019e034c9d5552389f61ea28f4c5e723d142a624f90a899e7024c6794ed980ba548a762c7450c0614d40d184069a87350c7628ed8aa4b27fc0348a40aa47166c1c84d439a8e35041cd8d42aa431a14239551f8aa215242dd53ffa7fe4fcc5f8865918a94bde2bb92f6a7e7195c9f9551d8c921914393551b8d021c9c32484749ddf10d4777463f8b22081a31ec63f0c7a1c9aa55c1c70e6e52ac1ad55198d5a137436d5517820604140595197814a465a90dc73d0396486c1ad550786b6066c3f0877f252153fe0e382e324ce4902a4cc5e9293153ee2fc861ca37f071c8df54f99f223e6c21a8f6ca9ef19e424586a6a1bf0e0486f81af080d46fe8df80c4a9eb046c33c873706b61f843bf881f10e24d5496484390d454f1608d848b27894a460e09290a347468c54e52cb8e724b2aa78c3812545538639992cb107220ec438885d0d3e537e385861ea9bb0bbc86554db803a0f5aa09c5470a96504c0928423002a0e421ecc5d107b1518ea318b7aa9ab0e34a3094cf8b2e1c9aa66d3710b69455e8ab8d34a807500ca66536d97b24db2a66cb3f173a197c5de549b8b4a2cf2a4ac1e3047d4dfe2d2937f1511484e90982d8a90b1124743548180ae0e3aa39c5fb151151b60e38358a6db30d41918c1e8f6f17ec30e87b704592a263998a88a44f17f4913936d04591efe28a83470bfa1efc11650aba37e030a07dc037216e42ac07d4e319c6240a2a32c5f923c1518e5ce85a5173551560d181a926f6523408292d8a8a3175c1e8541f8e3a1c4431754198e665352a06c12b250642c41df8edea74b1cdc0e590cb0932486a9b6c80b0f79478639d91e106a94d862bc843701aa03fa2dcc58f076616e2995c57b0aa216da98bc1db008a4c5c0f4523b832e0fd28e9c3271559469e674937b0a1930c61b58c30a1872d64558832516cd098e049932504c6009260bcaaf16ee0cb45ab4887910e305a11dc23b1f49312639c872f189142fe226924aa17b3da41d28f8a9f83134c8614efb8af23bea4fcc1c113f12a7e3998a9e9ad31af46b44f2b8d06503263dc2e726d931b63448fc098b700bc9b046c38ae64de2132c6c304c9288635e91d289071a2479543bf8b364e92075c34f247502ae07583bf090602ac9cd81d30486087ca388a21161f21cc62c4483815603ac0e983bf18b6120c2f685ef0e2a4b342ee935f27361c7c06480cb04863e946368c7b055e0aa401e9495217e014c4398b0f1f0d31ee9af85f30cd24d3c54a919f27fa469a62dc71d0e2a162c7bf932b0ded120e05583bf03224d7c9cd871d0e2a1c7c24186f70df619a425684fb0952108c43d807900225384a2f90e890f7014c63d4483877e03ac0558715217a12b223cc48310f6318c23c8c5aa65719ac2dd51b7a9b64f0a85ed1ab234a1bcc74b82a9007a533a7bfc62328c53a5e37982ae9863164c2b143bf877e03ac0e9871f1d2e21cca2c821f186243a274bc3bf01d631667c68dcf07d63da2627c7350a4930c61219324877f03ac0e987150e3e17342f685ef2842313c33483bf259a090c1db8c6d2502164c661949b07f2509c4d7887318b10efe38f80ab189e01bc38a86f323560efc07584a71e560ec433485ed0b9a01c406480cb048608746368c31054e506493a818929023b0c6214c318e3a4ecca4a8c3104e5313e2f680ab01d617bca1085cd00e201bc38e87150df203240658243043a0aa41578c6d292a313c1db85930c1e0fe404a818122a931667bf8dd307be3db2627c71d0bda02ac06580c900e201bc07582a90e2a1be415793b31b1613442ee81d30be61c7c23b81090a02129c7958873236d2a8e21a930e94fb0fa46e740eb849e03aa0c8c00d002a01e2075c71d0e2a03ac37b82a104960644055871f27360bf49cb8d8b26fa090ca38821e90f7120c2478c588907314462a8483189d064607581910c1a31b4a70872383ca087a0c8c0ab00de03ac38e87150e3e1c8c12581911b161bdca7b942105fa04aca3a83b68e4702ac03780eb29be1c7438a871f04961bdc6c5887b09f61c8c87449219392274420689ba8e47174c1e843bf8e3a1c8c38a83bf2179147621b924a81d72484a0f84ff0a3a29f42f780eb0156092c2e6860d1f4a182438f939b05fa0f5ca27932a924302ac53e860d1f4a1c5428e92cd0c1217bc075824b0e3e173449082fd289e29c2490c92114fa17bc125851d01d6518c2e682fd0156182438f860d1f4a513c98593fc924303ac53e860d049602ac7d2851d0c1217bc38f85cd27360bf4636944f2656248437993751d2e2a8a490c71d0e2a2482a27d455216129f628e8715259a29f2a17d42f1fce0e7c804542f874a0e648184a7d94fa147407580ab233e092ca3682fc94fb02ac075919f0a3a518c9fe851d0e2a4b34075851d0496177416d85f314fa509680283e91c1d4d7e007801700f1248637c892129b9467e029935e81d7092c07550539c1e40fc1ef9004951f162c30740eb8bde5084075426783862a3a075d4250a3a0b6c17e826701d529fe1c0928284cf1c5496685cd04ce0edc268838114fd099e2688715259a414c9418a7e81d7147417e942505b60edc26885ef0e2a4b342e685dd0be60dac82980ad070203ac0e684ff29ae099c551d34f04c2) (q (ReplayFast.packedGroup 6 0x36ce95d949e98bf40341f59070989b36cc8044aa38ba20f5a3b2c1c329e91c669dc81b48e2f373c2b8cf7d1ed111cea7192f505511016ac281d1214a1c4c6268aa30e32145c2029599282211c4239805318be03a4a2d9242880b1014ac2936703a242943898c4d15461c6488585170302457438b84710ae2158489e4717835e04ac931827500f20bf443983971b96374c6d4924b085211046e892f51bb515c6a088471036a038496c440583a2429438c8517080a09d438b857103a242943898aa3189a1c6428b87649beb0fac75a4765a822087c9bd914703ca03240d387031bea11c238bc0c924c515c68d281d12b0a42943898c4d1546504438c871525be564c38b80530ae247ec92180c9043a025487c471788e6552c38181a7035e47ec10e80948ae32a8c62681d1214a437c03c4405ab0a0744852871315461c5496f91a50ae21c5c5e387650aca15e42bb856d10a617c481484050ab21dcc0924765a34a4b7c38b95930ae207448528713189a2a8ca0887190176059c28b876300fe37da38bc5712b0a07448528713189a2a8ca0887190e2a4b7c8d280bb02ce1c5c3b1807f21d20f4c1eb80c9080e0e2c2ae90f88e2f15942bc90271dd2441a2b8c7650aca4b7c8d287171d9215c42ba8efb1dfe3ba633685530b6d1c5e2b2958503a242943898aa30e2a4b7c8d28bc710a617c42028559024a1dcc66187171d99330e2b595108ecb0744852871315465044626871925be469428b876500fe330cac98df7a11e1c0c23880c91be91d963b28cc29beb014c9218469036936ce1f5906c99873b24612c3eb1dd11d9677192df0e2e1d941cb83a507323b9c76b8bcd8b1e53f238bc1d1214a2a8c8d292df26ce2f1c388910b2b0a3b54064821d2b564a947688df70d2e538c59f82a9055a0bf409587168ecb4b7c8d28bc70176059c01a809b0eca1fcc1bb84411dd52a8e0e890a50e321c54388910b25be56148d280bb02ce145c5e6839700de569c5e395ab076e330c2a385650a92152c1ca841d015a101467983d7254a01fc8a3926304ea2a8c6fa8c25006a1d8c7738ee11dd610a431a8697221d3096acf930f1b6636dc6d586971849567e21484411c3537d66fb87631bf637d4acf8dfea0371a5c5ce4df79da23b547658eb90d2e10ac612cc7d187a0c9c612476380661d8c85b4aa38176059c551901b1bee3b3401981f10ec71d8c04d4aa3a0aa41945518ee299874b7c42985f1080a154466155ab8af6565c2f855a99eda3e4421b8e46ab4f5614ad2d0e92b4733cc10f55a187a243a2acfc69708562e72aced063207e0f947075253878a494aacbc5510a9216daacac5570a9e16da62fc0c903692f369b38c4d03a2429438a872909a2442c96f9585234a145c1218c5f292a564c0c8807925b2013c02992a72a962f32ac9c55d0a9e17c2a4ac55b0a9a17c2a09ccf321d1317e0e890a50e2a56148748c5f0aa24e6c1eb4c5fa1d24c2caa5939b07a531760f29494989b090c0e8800b214a1c54ac28c4d080a0f5c67985d1043d31360e891a52b0a4b7c8528713001601c401e8c4d18ba0f4ca0993770aa2565262ed59908e5313696f81d100e2002c00490a50e2a1c44389872926ce13448859585234a11ecac9954b07a63134acb88731f0d313603882ff05fa50ac5e6c47b0b7a4ff47e38b670682566c6338bcd18be313460f8c5d0cf217f4a11559b864e2d62acbc03d0012565c875959905ad565e2a89596ab33069c0c255978a8e56562f890e8ab270e3c1c984050aa20f5aac8d283077e120aac7c25f05a154c692181848e9b1d340fc50758b0e16a280ac34b069a0a7c1354e7f9cfe3a1480e843720e939fe73f8443085a40524f8c1c3038e27c2a81d4990ded21a600995308f6315dc43495028a77563c29d85390f620832ac7c1ed190e1e6429f87af0419321e64381ec95ff2bfc52a558d877e02dc76c50cda596433454e558b82b2074427e8186ab13137444744b189be12c2975d2eb0279182e1a7860b0e4d561e0e68188ab0b13f49b355838e8213ec297415d82c20572ac0c73f0cd955fe0ea8530aafb1b7c901947eaab35564203557b8afe17c2abcc8832aef21c4a0a543b85ca50eaabac2f30f6555ceab4866caadf058c8f684212add55c60b1956f8d920c72ab6c7e706b105fe174817eaad7163c98555698afe15f4317556783420612ab2c54f0ac219b2ab1c57d0cd955860c0810890cf0db42bf8866a1bf1c5438990de82bb0574012555f88de11b40d7871f080d42a617390a8a40b48141ab555da49e0d5aa6dd4db0ac5326604c8c98aab71004201871f2ab306bc23a55578352133aaaac6bd099d554e22e84a4a3db058c8f654938e8213eca498d688d831b043628562aaa3180c3d6554f8aee10c436b82972a05553635e86f8aa9702b4203554981220f5aaa3c71f07f211d2010c3970959003e00780210211514e0059452aa8b50842035543a62211d2aa0c45d096a4dd42ac841caa7f08bc1df530d84860efa433c5d10ac5204e409886687970ec4986436780660f2a044c5150a2202242e58366aa7b1d04966553b8e8214baa9cc015021154de1fd945caa6b0ec403a5533853e01f2a98c00b00e554be31b828704ad104628885130c6a1042a96c191021154ae00a91288827144428980d5082554a60708024aa4f1d1429753ab8e8a) (ReplayFast.packedGroup 6 0x416aa0cc5dd24114e3e04c8e10a5cb0db41b792e4a30f07149c74c4fa30e313aa08c0a3014223ccaf888e6a2eb07248ba523b84ba0a9a8e4c5fb2831436e89290daa07f0dac1b786790cf657fa75ac80b0fb60f1491d91c8918f0db41b788c693bb09342f849c586da093475a497186d60dbc4b88ccd1345228e1b5836f114526c633d8c7b207e1a8a4a8c36b06de2544666895693570dac1b786790cf657da46fc3190636067c38890e69177271466689748a67525c41b418f831e26ac46f818f88ee0dac1b789b108de06840c794110e2614cc46c88bb13b926fe2fc91c2936326fc4d84f93ab8a11042148f9284b718ec12d48df8922237aaf4c5f308013f0e39891be93a717e42fd89a72be2256a0c7c18f137f586caf448bb892e26fa0c7c9b1031e274c23b836b06de11bc0d3836d28221c6c26788ba831f11dc0c789b09177140c45d88d911bf123c46f49bf937e12744dc49cb87be3f0a4d8c9b10abe15342ad85552c32272ab0dc48b08fa233ab0cc49711a157a64df847f11bd4b9e97382ba93a726e44d5d5e9119d241604c934c831f5044389836b06de063c23748bb86d611dc1b7846f035e0db4a08871f0812069c38d84cf0e26008c00884970922274c4d589dd23964b340848905117603cc04c83c51b394b5e0de814902f11f163ea92d6835b06b4393425b81b20c0c12d87c52245585e0ab8318ac2b0a2c65154b7abd617c2710c36d1c42407a743c297052a3a1a572c24d123d2b1e5638ae4a5ff442c283420fa00a0db4107492386d636044914ae184ba0b4c168871b2b31248e570892289af135c97f5049852210d49254e219c420f7c8274ff986da0dbc7fc8435209116262c494b6ac270dbc73c901f2c233a1c21b9076ac1f1c6c37b560d8abe15342ad855506d60dbc089812f08ea2342b05c4d5100958261b5836d188555561b6836f2aa94ebe23b93aeac0f0284b02c1c901854a760e4929d0a4d580e2fd8a24ac03072451255eb86d60db4af5525789f633ea46ac2c7040d231e46a91ed118d1e460dd89a7131623644dc851501460d0c0a396010f22495ab00c36b06de046408d95ff92f233344e355fd86da43a2457c36d1d69228e4518ccd115d57ee0cf90e693c357ec4ee873913c157ee399873513b157e60e494c892c3073c1b0495f8482247a461c95f12c2230c051959eabef23ac66688f899f70db41b78cfaabeb17e4a6455f384ba0aa2a7dc6572a313f767e98fdd085e3eba8e8c4fd24fd43c605183df07d6474487894faa8331264a0c55f18c1a0dac1b680b7081157be1b5836d0c061022839d073203210d484055ed89ce136c4e7527f82b249fa7f6c4f309b627526b5d0211ad60e8c7f655eb8c061002af2c36b06da028405195e4abd312744df55e786d60dbc08c811b12e51bfe05b86fe92e725cc66689b0abcb268437f89549d430a5c7504cc98cae125c664502b8cf20bbc96491130d4536d62f08a2497bf40ac6da4ac786662b1a572cac715ca2f7a445c3271115578e7c78eeb05163f3a260c727098256caaf0c6f10dd61c9a533ca67093e12645364a6797ea127453355df84ba0bfaa43c15f290d57768029065089a39baaedce77086e4172763c32725c512ce1ef84b29be3135427784e715f536be6f88daf006a3b1a6f8c033007637c2aecc4ed09ce2e7a8cfc603233d173e2e685cf0e4d575e1768b2ea3f315e48fc55d5870e513e344944eaba70a441458fdaaba32dd45b183271779573e59d848f16693bb62478eecab9b3f24ae5cfa707d23782776ca4d093a2e72766cecd1dda10dc71755c9851e110c925526f8c82108a769d0271df63b4c2b38ed0a3f300ec8fc4ef59dea1a6477b4a8797720bb459e4a79950e0cac53c4e4ba4de572472584411ca9572622184451f65571e34482fa99b31d0c66c55c59ed610ac7ba4e5f9cca10f472f55c38e9e41d2ae0cc4d1c2538de71b8664ab7f1c4c16c55bda6920a9a053c0ad014e0f5281fc63704b53ade75986971d6d083e81f83df1c1d00161818005041d56ee379957a8283122c08d8141278956e60df84d90a4d4f8634493e09a0b12d4a7147958702552a2a2c5871a0904de0228136881f011c2c283690052159c0ef80830b8a15143ca87f7000e103c97e55b78bae12ec1eb55b5863a4c92ad9d51d084556c625d9450ab5f12f40c08504ab5b1904ad3c4b50845500e13a9402aa533f842268fac85eb046417a8c7aa25f06ec04c912ea9730cd432c86e4a4ab0c948e24aef85c6507256dd4b9217119be2a4866e958f2b1c5728aef15b548ae05d825299f3146c9154847a44a09ca416c4f5108d20262a585f083270f1435b815123e64954416819310120fd229ec23521d5105e06a8cf9052a14f420b40c7807a54a2060c0c10326031aa6fc7330fc21f8c438885d29be1a9aacfc34502321e4aaccc1a70639205e2928451102e20daa88c0a323c9543e26a83c524a953f634182d705b2098417f52558a4e495425954b589a21ea2a2dc6bf0ed94ee639694b490c71f3c431530fa1e248a296fc15909fe062294bc2f30905095e31b830304ad499e24d8528a32317ec8aec739252e4b2a887c4b7083934ee69d950ea20f4fc45a04c5f98be385a87cd4e319993df614f82fe9dff04fc774c1c324cd3ad6a4a90e884b3036412c4df78ada07aa6e8d1911db5))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc2fe81d70d66247c2af86570a9a0064336855a8d671acc81f88048ab70db42ad8790900b1cac0c786b3281225e444182e52aed1e467128e0b20020f946ff455b8a9a156c4ee41d7929600640eb84b10bfa1e448e8855f0a9a19b44168805138a247a416c6570cf219ec416480589e61cac0c783512812220c43888c528291e46279872b031e26ac47589c5123e0b94abc94088bfb20c43c8836b06de333425884f312961cac35781d7068621248e888f90a26201442185f306d60db420088a311e6240c2fe824511cd21261b5836f199a12c44a586570abe153400c866d094e063c71048318f220dac1b78ccd1296075c0c789ab23a214623c8c2b10962252c32b855f0a9a006433687910cf220b645d900d06da411c2a6855b078a0f744b894b720e11e461b5836f199a12c44a5855f0a9a006433688af2bd61e4449a48058cae1cac0c7886d10fa4ae4a0482db0f66247a3c8c4f30cae1cac1a18791134647cca1185fd104e255c43e940912bd1e4627986af06da0dbc2069589202e413441383dd10fa1b6a3c6c1c114791ace35781cb1115155619391428a33129c10744b18032253a233c4d124fe3fb2128c19f0e2214d20ebc1d70d5e09420ebc01906ae075a128c01906ae075c38088af15ca0944a6c435789f213d44e041d7929600644578ae50e6e53640eb82518132093c45e41d780320db419689c5123e06f490485dd21d100660eb801919f613441b7908b24ae0c040c7824b11c9075e00c8cfb09a255540a2836f2116495c1a1894b031e075c48088990e6a07242928841282222fc287836b06de4584acf95f683af006467d84d12aaa06a492b83011296075c39a89e12bde0d5a0ebc46700460dbc00c908b002204240eb8cfb09a255540d581a9033e1af492b85190602252c0c7855f06d60db4128891f0e86439c16d82f304e644ec49194d108121c9c1ab8677168a20e443892c50d45119e011836f0032422c008810903ae33ec26895550352051492b83011296063c2af854d06d60db4339961329a2129c2048ccd06ae143c39a81bf168a20dc4208787105a230c44f4357916a02643c84251864a075c44e836f013236620ebc01919f61344aaa81a9028a495c1a1894b031e26e445695e50e6a42bcaf388ce83271ccc2d290a8803f070c54e4019926a064c3a0836b06da469400c85352356068c201801f11ee23cc26d92d0803f1ea4271801f271e22b200fc91f064a138c4a5818f0abe15342ad855504a2007c46892e51199007e39b82ef2961006635984b109a2064c8d2893506da0dbc00c95f112be0d4400f8903135209441e289212079007e122801989620db400c895d0bda43a200cc4b109a2064c8d289350032240caf5880511e5006635984b109a2007c1808023032646940b2893502a214441a1894b0032247c39b81bd064a075caf5825106ae268c8f985fd014a20c4a1187930f1a1f9c33b81792c1a51fa1abc737111e55b44184251923e0c940de894b0e6e05441b5836f199a25fc1ab87e50f161f6c0bc91f301e623320ebc91f064a1cdc0a8836b06da075c62188051351075e48f8c99117100661b6910b21d2250c3d981d70692145c2af8019003e1554af582510c4a02e4af081b50592119c34546b38962134449a89bb2bd62684122880512a912c6268893512960dac1b6873309621acc42485f30bf210044d046b392960dac1b786b290931adc28883431092210ca1187db10ae26848ef95f112aa437497644b192961ccc2688193234a24d435b851106860dac1b6836f096226ac451884928461f6c479888f2ab623e2451c36b06da17cc2fc840111e512c62af836d06de12c448f90e91966092c44e80990e1f37ccaff8e0c89630c9426889350d6e157c1b6836f21d232cc8e287e50f161f6c8b384b101da10e47ea440f9f8a3e9c21a8fce832724d40c9840f15ca13540c7916f106a209c8f995eb1296063c4d08fc10e1d064e20788a312961cdcaf589a7032617f4122895a914726e426d895f12b657ac40289a691131034947470f92e20b9493d46b38cf219ec4b944898bf217ec4b895f112a1103e4d2894b06d60db41b789530912103c4dd89d913a23f04aad89c8881f254c24495f113c20d0c4a5840f0a221adc359903f1372256c4e988b50e1e222426d80a121222174414861d23be0f9406181c111b11ace35b85112be227841a1894b031e0dac1b684d50a4220f435995e910911ace33c867b12a21d64451440f8686252c0c7836b06da0dbc4da89cf12b222ec45884e70a1e148405091910bf607249a688351076289487b884321220f941f5822b0d6603147f2840f1fed254e4f0818f12a6257ca5685f9032626d44e788b109ce072494490dd1449254e4f0818f12a6064c4da89cf13a222c4273852103964a2441d8a252122586aa56c9d913a2582c4ae49a5ac12122412189a50bf217f44ae49a58a2a27841a1894b031e064c4da89cf13a2256427393bf106a20f487b88bb1092092c48f9143060e1de245dc36b06de19e433d88ba8327269426a8192934b0d0c4a5903f295a26e24a9c7090bf227644e881cb02a2543a244c9e10686252c0c789a1134e26a44d2850f1f82134c35b89710a4219ec41e88490bf6254c244895e898f0db41b784cf19d2131ab0dc3e5249958660848e76abff10d470b55c5886a) (ReplayFast.packedGroup 6 0x23d245fc4d909d626ca45ec4df136d22c60e38a9c91574f8425448a583ce079418c831b03521c7462e401d921209141208243115a079c2a7855d03ca00742ee85f122b6469445888ab11c2026445b88a9114a17e419291e2915722ac04c88f0916317740f381e50a9e15742f8915b127e226c48d88e1122a0c9445848bb835e08fa00ec8ad0aba007445cc3d521d122d60e389be9163071c8f2809d238617cc62e48af864e51b2456c0b70c1a3172453c5f929a5228e2f6821e913f3f8475f82871e81227627791fe801f2584007432182c60c82380c1e703ca456a303c607047d1b9639b91be8a53071424885288dc71b9438086e291330bcc9a3488f8e361c4cafd831c911319ec08c877f0f9621c409e8c7b0d4603b496348498c1a517a418c45d1a4920bea7b9113278920b63a291a52ae520ae2c3856d0b55201649f85e1129903f601c80d501fa0dda359ce7920464ebcb08465b9b021acc32d83991ae51f3e31490e88f87417431d8f4c8d67359432dc3a1074e3f9a215c44108564042213c43d0876109c80b45fd89be13dc2758c8082e337847e481711c990c860f381e50d920c82264c4cf09921af4286455f8abe0cc41978b028abf300c1998acc882f05bc20b454d97322ad45b593cf173d149639d91ae8a3315ec2f844c7898e35541d18fae898f0e741cd8d5e895f340c0c244898386468c9aa44678e7653fa22cc3a31ec90dd6273891686e735341cd8d5286df0e741d48f7a86db17ec98794d286d706848734357905e47d443f420f8e3a1be20ebc635086a4bda0c7c72f0a49048628880f325d5008e35f87410a024a7c0e881570df232d40c34019881a11640ca91928023004449580190a9a0db41b78ff5207a008c1b98375086e411c7348cb51e923b6c64d8fba80470db41b78ff5086a40f2008c92b0032252c2af80230a9a00441b6836f031e04848f6925723a219b44c88657201a417421b961882430484af5892b1296157c2a681d70cda083c32b865b0911083e4ea83c51359075e09085ed2bf9063e495818f09a257b467d8356831f00641b6836f041e47b44c581d706d6260c1b7836d23da006484588ed12961cd40c7852110764244090824f08ce02644534467849e119a0ebc94b00320dbc1b6820f23da262c39a818f1256157c2a6866d098e2644355865703ae4032233d24d114d10e635f8f1e86d757ac090420f82420064af5820f119a0f14463420f92960484af584391256083c1b583c5154a25c21b5c18f06d60dbc4ba8ccd0a3110e64e783c5134d083e4a582e70cf60484308892b0032063c1b5836f0e6a1484957939f27ee20e403080ef0f9621c449189b1276e1a8c25687c30ad210e422683970e9e0f247f44121925600644a5836d06de119c4c791ed13a212bc4f089d90242248426d818f06d60db41b7955b13520f147fa852122a6083a090c46706de0db400c898f23da27441b581211392556c9e689a8841f0dac1b78ccd12fa19ec0c788dd02320b9c9f386a282430dbc801894b1256119c00c898f06de0db48f689d109b6083c25789d90d6619e40ab855f0a9a17f4339866d22564f1c9b78cb512fa2584090891f231e0b9472246b38cf20dbc1b691ed13a2063c32b865d13c625a435f929f285609544be81211112209440d87cf106a0aec8b787b505b6247c0db83608bfb0dbc82e44af841e0dbc1b6801908ce263c8f6892b1296157c2a684af1242469433689e30cae4172257c467095e1acc4d444af841e119c1b7836d0032263c8f689d11256063c2af854d078a12bc49085fd23963fe4336904e8bfb0f141b684a12416267a257c36f06da40f2107c92b08ce0dbc1b68019131e47b44e884db1296063c48181490bfa276440289a9078a083c4168921139212bc415881f25922372416c90300460044250810911ba50c44cf480588ce0dbc1b68019131e47b4b04890306de22e404c86b312423832359c36b06da0dbcaad45fd88ce0dbc1b68019131e47b44e88903029224ac26d894b031e147c39a8b450a0a20d440185fd12ba48a44d496091172201404c8df9086e42ea2fec36f06da47b44e895f125a626a2233c4670abe0db4874821d196624ac1b684891ba217f4823865b87be40322fec033125600644a5836d06de197432d90b70f321ebc2fe843507be40f22fec36d1fea448c793448986de1c3a233c36d091252541f0435786ae13cc2338906891324ac359882d043a17f426d8489100917f62a686bf22b63fac0cf8849123e48d467d892b129622ec47e84f5111e1be43898741106217f2447c92b246a33ec47e84f50a9a1afc8ad8feb033e212448f894b0abe0db4339936f29d625d4172888b9ece3752244c54d0d661afc416821d22b63fac0cf8849123e48d42ee892b1296136c20684890e8214d2424c74306c24dbc37c448986d60dbc24489d3138e240466681bd12f20b94a0e4489831e49ec84f82e5091120c60c789cf24f60b6c172945912e920b61b683e08d6733ec00c89871256136c00c855f00460dac1b78805081a1acc4c28ccd04e520161b6836f209640441ef8e188d6724ac26d801906da10344c286b31e963fec7df8edd1b5e0dcc64d46b386d60db41b783c52ab6260a2fec963139e0bac68c455b9f5a10d47e844b18e361be200cc0191255075e27683dd0a66501200cc94b0962)) (q (ReplayFast.packedGroup 6 0x23de008924291eb0044a2a48f38022545a478c01123e123be00891e891db0044a354269802209a2475c011269d23a6008936491cf004493a48e180224d6246ec01125b1236e00892b691b300446fe48d7802249c2468c011206d17fe00885fe919f004487748cd80224232464c011211d009600880248ac700442b148c189c217e42f0872d0d5a3ad444286da917b12449c644258c9212dc21248b7a7c20bf20d6c1ab035915860df85608287125c0a1442b887a10aa459c7311d8d22be1a88ac6915b071493342578506095a454c1cb2199229e2b6827691471cf4a4e48a18c92443a44ec5791985226e0e589f0912f048cac747ad8e7a3122391c0df202902ce0088221003a02ca382c1c524891b8619686e08ac31cbc934414385da050a2aec3511335153e0dc870482ff070c0bf432985da3282185c2e928710bd6398940885bb13d477842b782a652320f2c2ed273d003e185800f0bda1c8a007c561056e22bc007830b003a0d1c0f381e303ca0b742a7821f1442177448d893f122224cc2fd873b27c2144435b892f0aba251a16ec1e5043e17742b082f5003a246c49f85fb23c20b74194890a8ac3092c15b455d8cf216fa1f0c1891d860f82056c0ad0f59153e008830b001e15842a7855d0aae3b0ca6d84e589fe561a17ac2f50616079410f85dd049e092c0f3915b003a24fc48a891b0bf60c8c4858329283a070c4604329801e0c2c0f381e305b60aa437988731f020b4217ac30b03ca228c15bc8af0616003c17a8743039e4b7c1948899127e244400e85fb068e226c4a3893311820284399867b056e054435b81c127310ca649f889b001e0c2c17a81cf12c24b7c4a382fb0e66007405085fb068e079c0f193e109ca23040e08933125e054435b88a6856f14444994179893a4e5417388891071003e47082b71136093c125800f03ce0794185915b0652245448d893f037a49543f2878b028e1d048d584d1125205e407988c08653092c18581e703ca456c48a832512350ade194824d127e0adc39989468653233445043058e82486217ac01d0442094a15bc01d03ca201489742b58a6a068416c400f926e0adc44b850f11ae092c466800f056a23640f381e50616456c00e8347131a22dc18283030142277c17a88da856f1c8c44b801d0bf6177451284ef11c1003e0f381e50616456c00e834703c62344007889d049a1cfc2f6824f12da23bc47588a927c202844c988bd056e23244cc811b25f5003e46882b503ce0794185915b131223fc4bb89950652003c4b2489d91a20ad40f381e50616456c470889d131a25ec4cb832912ce003e179800e913b234444e891a91430074110922a913b0ad446c81e703ca0c2c8ad824b1222079c0f193e111361ce400e83470142245449788c1060a458215ac8ad126e0ad447488a1113a25b2450c1e703ca0c2c8ad896b11d2051c125824d114225ec39c8ffe856b079c0f2830b22b624540f18f0b11b2007449b82250446233c44b850f049a24fc39c82b4912f072c0e481bf11de092c44b48ad83ca007446e88e7132a23fc45688b3049e275c2fd821f0bba478a456c8e711ba265447f81e703ca0c2c8ad898911b200740f180991b72087c11285ed13ae22b492a48eb9302051c47748e791ba233a45ec30b09a21bec35e88bc91cb17ec8e148cf919e246a46ec1e703c64f840f2830b22b600741a3824b049a24544708937127e24bc460889b028e1ce40509160801f0c2c0f3800f054d236646b824d11ae0c2c00e88e1126e24fc12585fb0e72226c88d87bd21ee20f442b918b2b72187426889330bba1af43b648d79236234645788d1064a2382468c937119f227447048cd83ca228c18548af83ce0794185915b122922b63f1885d03ca2014a6948a78cf2046c899477190ba4bb2272c5130a22270a190c02d262d0c2e3b8891b0a9e15740f2830b0642139412781e5129a2454466889b0e6222bc3ef8865043e177476383e31bc11396190877109ca229c48d88cd129a2454456854f0aba0794127830a915b1dc400e822104a62384357873126d224cc44d946d09c21f943ed91de914f0c8445388ad119b25341938914918f124493d48ad8ee2246a453c3210ee2229c4ce8981132a13b43b8899d0d5e079410f85dd0ee22674ac9824f231a22a2453c94d0e6222b43ef8865114e13b449b48ad86b246f446b48a78e620c848ff898913b650244db44e5929a0c8448a8771123613e48ea87df10ca1cc40f288051d8d0c864a681e703ca0c640ab877109ca0c82452c0cd04a5139648d833311c10c863b881e703ca0c640ab831b0d560c8448d893311c206f42728805241120360e7923e900b177410f4771929a09344a3854f0aba24a4ab285f1100a195c838430b8be2087a184d3e1094d0ade0f381e327c226ba00ec909003a090c44d42b5868a079c0f181e51e7a3c9415a8f0a803b007448482411235007600e81c9121222b445282b723fe0c2449242b792120c2c05182b7121200744528325064e17e44a688e1118e0fd440688030ee220d442b924d23160fb445348c7878628841e28932914b091449f42b7856e2422185c8ad12490c26a8883ed137d0ade4528914803b007449b42b586120c2c15a82b72265231624793d291873a7c755827b1c5522fe0e58a24917b22fc4e688bd11fd22fe45f88fb09a6) (q (ReplayFast.packedGroup 6 0x3d26342859c9aaf1a146ab4dd19ba236c253eca7d1f113d061a581b49e4b195c5b54f0b89a62c223d2c5870f4a1e9a67ec71319f93bc616b95df05b13bb616282fc9dbb151c2a9866c9d8f120c2544eb5ab2231fa752c00f00493a265b394c1170139ee5b3921b1701377e73d8dde9d03023c01249f18a2e27c40da4e7b87ca3a9273cc505120e143218bc34d02561a240da83170e4d39ae9f08ed9250539a65208a4705d6295a732c63d13260ab2533c64b0551275e53389d7052239da731cc4905a9396e29a84aa9c6f40348e78e589c6b27d40348ab09c4b284c0348b849c43312416c4e1b932e439270ccb5f0d5e2eda353c7330d4d382e21f8e889c07163ca904dfda0c6361c1d3900a9bf70e9c7b44df99ed21a648064def81c627426ebc5cf0d9536d62ce85629857004c6154daf8a2e0e526d3c99b225111ae23583fb0369369628b83929b4326fc1004d9d8cf650ea6c0c56d01f534be62487269a5b34b469783a91c0534561a787270d1234526bcc2e316a935ce5608b7714b22ef4a268bb69a5b37bc6fd83a31a5935be22489b69abf26dc226914899f333e434285629aaf0e1c2ce4d4d838a27b268ac34f1202440267dd0710d3241b266bc6c1287d330e21b844d1c3532d607291289943366c6d384351b4132666e986971bad31f67318e6a98d7366c6d283dd1b3913c663b8c7d09e22c0262ec44d0896406221fc443088a10fc812439192020e42624c6870d06158a2ebc5d70e4d310e24b94149857006c0964ba3892e03dc09f4ba1a23a1c9a5aec9930ce911ae02d846a94432d745108fe30d363f62510c6990d3a3f6a1cdcfa71f960e6c7da479d8f3a3fc46b7839b1af1131e2638a211f452dfe9ed8dce96bb3d8c7af86971eb52b9e1dd846507812b9685090e891ab166446a4add88c22b1e264850493f727ec7d34aa5840e23dc46681b494cf275c7154a219f720ea46ab4a1f9ec60a6c71f49d593aa3f3a4fdcfc907b63eea4fbc6ed0c7927c6232838e93c723dc0da49e1809a4f5a4efc9df13c227a407c89e493c303cc07b89f693bf27bc50d80f113f527765338b3e93b702440da49d9812a00924ebc28f05263baa4eac29b1c99274e14d8fda93a3264c13741db83b6077474744c5898a06b2266c6c10999273e31485bc84f3273c14782791c79273e72182851e6d27360af815b82b60092235c46b24c927262bd8852938f50bc9fe49c591ba0332491c9232729270e88894e28d8b0f343629557081104ee1a28119027525be24880f705d21cf4197896e86d709741b546cf8e561c1c36786a0938302cc11f49bf80b201540da482f835243ec7618605080d1ec622680370aee42dc9b087b10f321cac407882f082b18d420a49bb890610824dcc01b021926de4db89b91d02111c72d49b9885e10c473249b79cf63a224dac6bf0df126ce24b91ea9363023c0da49af839e45ea4d6c29b217d26ae0da88f7020d24b62b981ea8a2f145c49649a98a2e49aa480c5171201173e28b85ce8983145c26049a78a2e56ca4d2c5172bc11c6628b8718908f145c423460b8a2e182a4d1c51724c5268628b951a933f145c9ab499d8a2e53324cdc5172a3918f628b863c9333145ca6a41078a2e041a4cbc51726e1265628b91209327145c91249918a2e4a9a072c51701c9235e28b88d6931f145c93640eb8a2e03aa11ec5170479263628b913081b7145c06d47278a2e1c9a0dac5170369262e0798497147926260de83252aba459a4c3cb7916322e045ac960b16fd261628b892d0721260e2a9864523b60b624c0c16f0ec5252e31a894a8a2f44d428b8d1492ff1e6c4bec74f079125ee1dc858f0b6d25e6117821e92ef152c2db4975805a4b6a4b9c16f155125c62c783b892db154c3394851a44e21424b5c42912d30e9c8fc406d805a01140364967806a0dda0f0c1e11101259652482e916cd258e314913e92bf169455f488f911e2bda28dc4a70771145e28b851b18fd121e2438c6a92bb20ec848960492b7108c32086b90df12566a0c862e92af13b448b495585da52fa4a9c4fb2355223e56e8ae6803322143ed8883103e00621b5c2f3111e287c16a871106d525464a88eed173a124452b495194a62ed424b8b98929f0efc941494d81be0a8c086441581aa10dc20a494b8af200ec21a8e369287444413947f98bf61fe249fc72d0bc24bb217cd3430f3242543d382b105f124de0508910926b1784a0e490589de2412499c5fb03921fe2498c5e129a516b608c811b0b5924be27691fe925b016c9ae492b8e72471a494c09921c52486396865905d61b74901921c82c7058c3649428923f24845b685011746247c52782ef174d248e42087e729b924864948ba112462482494c1cf0e86056484584ff1c69248e49481c9124524a64948735174d24a626a85270496282c1268ba51252090458f4929925a24c43ac811d16b9249605a80249247092c5054921a34a2e8a48fc4d1122d246e47f821919ae158a48ac3bf213a3b62488c1c922f1242e1229324841308241be49098aae16442c7805f0049241e35e86f692070a2c0f547f989da36d22d7c1c100d2449454445ad8ff2162229cc5af0a7216b2480c593299d098e24b840d20550046008826291ff0044a4c48fd802230aa063c011018d23ee00895028d830044360415d8022057247cc0112a61) (ReplayFast.packedGroup 6 0x31da729d0b1076233326e6cd57119d357e6ab89b7934e1b04393444b85421602219cd5f136e112c219488b8e8219c21edcf671116394c1ed8dcc9caf2cc41768a4898fb125c7234c6b98d631f41f283eb1cad487e2b6921f03d94abe2eb83d0a06b2cbc90d8b3aa05f13148774f41934a047a073c0e701c63d041364f19967e526c5984ed78bae0f5a16fc2df16a519beadd86f30cdd3a3e7648c251b611fae67b83f30ba23c647738db11dae3a3c2b5803507d24c0c772874b26ea56ec3f58c2f06ed3c6667b83f3196247e43cc874b206a3c641f484491b3d3c6678c9303205d40d667b83f30ba24dd4add8e332606399c4d69034a54f0d2402888d523b63e9408f904d8e864132947ce090c79175e2e985d6a4ff03c409f5275896a107a938d04707be385a1f1cdf307c63fd2936c1cd22f5473614182971d3d33be415856d19dd46b68d690088c134734985860901594146337957a9cd339a47e9cfd31fc70bbca1a4fd3abae2dd24d0c40308024a8c0d181af20a1047e2a3811e8c4318844d04e539ece372a6cdc03b1b3533d67298ec11fc63f4c7d78cf5263210528f5d1eb16e544ce3579132a4131c249044d2f869a34ba4ecc2b711ee2762935cfc91c2205bc7385269a5462b92092c12518fd499e055949ea4cb17a4624924ca4c73ef46664f159e2a3c3292bd0c703ee161c8184f159b760f7c78a524d81562692922c3bf076d490e58e8b9d156a28245cd912f8e6644ba11dc8d504761c9a91fc4ff0315305e60b8b76a457129c85c8d051999489e9cd932f11e148964bb95629b3700cc01b8d9aa0ef41dc992522399e655c49925077aae24bca4bbc55312ed10be2179076a43b0c9c5af5219948a0c9c52c520b839a062c0c281ab134a375a902cb5b16d60c9c5cf520396d62e7c1998ab498270ccc6094adf95be2c0c1938ae8890b2bf457c8485147147d60d28184a3e7257c55e51f1957a2eec5d9856116c147b64758406a3bf2eec8ef8b72a3d716945ba51df97362954a258bb88dc306e407984f70dc10c7612e831d0e363bc289bcc4911e13df685894e3129d20262ac88089db7003489b4defa29e37ba2ffc2bf132617fa3a6c0d30e9937be434803d00e623c47be9396931706e44c54981852a2602131c73704c5006626e801881fb10dc07e48bd838a22f2664c72b19912bbe0e18aee91f3003c47c4c5d8386477a5d1c3b31db5260e2228c5c836306c46f748fd85da2e8a326c64d13051b1600788fc8c0b181436249b58e8626d24a9c74112a547a601d92c2a3cb0eccab5498d83e62632090c1b902411d360ee874c99930b9c6644aef8bf62bba8efc47d29e9033e1a280ce8e0b1cd438248bf8bf222fa8e9d5d52505105e01b8416a2771caca5c50fd8d125032134c1e704d1239e00788e691b7509c46d45ff8bd6003c47785ff0b39406663f94409ed74ab489d8afc9cbf42e40ff940e9c8b43f48314e0b8876382a008c5db1f7e004221fce45087e397a722d019203e112c72e4e419c8a39042168f6a9c1711047054e458852110c72249d793ae4b828e8cfcf1f4e113472651cf9ed2390c2268f8ea3974e5c7f24ea3852e0a0c75151c796e22cec1748a52988f311c2798c3aa02f0b54a1388cc9cc7398c0f182d09adf410470883df200d10ce2198d6f202d47161778aaea35f0f441e98551002643aa8c7cb9d16d60bbc526518d96e22ed41778a52a2f33aac8fc8f6892cb2594598516f987e0cd457451678e5655f28b2d12d099d458616882d703ce3122478d42711e131de07381b4890f121c63b5149801e23728a1cab1170e0ccc5b34b6596ca450a6bccb5716860b945b14c179af229625b2cc1706660c945b251439582474c557513b89ea13e463c5133837a44ca89acbb714a62e645b89437157544ce3989204a26331e4611832718754496398922310d54486a12905ea2271bf44838504a21f2cec5db83351575307e1928c1e811f023c10d50fb956e0ccc5d44d5fa292357c8b289b6915f22bc60b50ef81ca269a872c72f0a66149a871d1a7031543366c190070752419a85fc5ff0e4d3b6e8ee84832ad533e667c87268ac30cb42b04e93a76609aa12dce9f1dc23b6c749825b1d751bee39f86faa15302441e9508f937e43aa846c641055941762d985629baf05646eb504f837a0d6a826c6bd0e4d26ce0dc89b2a097538c4c1842293c70734064806f00e2278a81fc103020a00926ebc1ab035a055c6eb503d9f9a40de6f083eb1f4d0d5639b83549f6b35647e383a11f6940ae01e952ca047178c85b498d81ae2632808d363202140569f083bf199940461df92d50719400625d8502929f253c9f04fff83aa03327fdc00f0312062c01e88f69ff331247784ff7834e0254466415f834e057c32582d89fe34f145b64fed820a040c4e24f4d89da3d327f4c4210d6505862bf866c82bf05840af86ca9fcb0d344668025036a039c16c4fd99bba37b46f1894b1b553f4661581b49f830ab416081b49f7f0574aa44fbb84e60a9a3dfc0a50f7d30e6156917b04e5135e61b8c3b149a30fc26b8c389f73294c5b882e3169d36be68181b3221236ba7d1c0db02113dee27784e715693d965b88bb516be2aec39b94d88ecb2ef452c8b77173e2ea417787649ebf18f43364f4d89f22aea7a5cb2d16662cec588960b167126864d095210ac5)))) (q (q (ReplayFast.packedGroup 6 0x4ae257cc8330212004457c8869076e43a45808745094d2c0631790f528bd2be64198109002217fe315862505fa003c2f385eb189237bc2ff82ac945730bca8043e39ade2c041f148338212004441995971456094c9518869117128ae41989772b2e0ed4008810904a64a8c434800f12c60874470858d0b2208fc0d18cf70a3226942989018906700440848253254620cc51590a1043d28ae8748833986e00441db810904a64a8c11082fd056209d4434800f072e087457c950b055a33dc161826104ba10845d08a2b0aca37442e68799212a310492588331e1931067198c41235920ce6e888331883161c0fb4a2b801e23642f8823f0b9e06a40d1852b030a10cc5154c3d91b208fc10a8c491b6930de00884a7076d2e862f788ff11b2167257ccedb10d2003c01e914f053e23340599212953746b46b38f14950b173c28c4a81a27228e601e8183030226a216ec2dd15f927eea43802493c7278c4fd847d091629324fdca8508fe30f24f1cc411502125c61b4425892e293a084c10905fd07be0d382d9045e43148ed410983de003c084807100de032c0648011084a0094064809308062b920f7c21f02130874038806f001e032c064810911f2036c012807f11ce23dc4f18167049e02ec0088397012a17444fd83b708ee49cc13a829f06320bf415882c902560b1492684a724ea17c4930856523f60fcc51c8ebb15f200ec3b1924b1bd237b47ec8db90b0e195c0f74a39a40a2a6c51c8ca30ec61e647008dbb0e964c0a54dc76515361d8c0f58dc51bfe36fc12bc7990f82095a54dce911daa3a74181865716c528e677084351dd527ee2e8824f0af61464272810d23f6499caa54109801e01c403780cb0192004417e82ff084a0094084812b1ca6498c44894e305590426038806f001e032406582ff084a009417e801102120ab4a8582c10586098412e81b5112202444fd80ab249a23fc2ce83b52afe40624fdc50b16ca27ea225cae5043d109606d80e305590c766eb818482bf31e454d8c6e8023057c1d88425259a1c441218071063a0bfc029800f043e00448744425863a057c21283b104a6087c10a82110896560ca09444b87620ecc17e82ff04a608bc2258053229a3b6c769827505620e5c51c82a1067e2e8474785cd0f321f046478e7f16ca311c1f58d98991f492c5b28c479e7609647d44ba183a206148b181a72b7d28e60078581055a09842b1838315c920ce8148ffd1e5220cc730431d82be10941d88053043a0c740388243080a4b34abf83bf0e261d04064800f01960bf47f2801b05fe042451c4af99f523cec7d98ddd01b200cc64e4a39801e3f9451c85d11f7e55ec7e04a39801e3fdc448850a945737449258b651f4d0c76007821d02be109417f82fd0762014c1298869229a0c742f487410bde14dc624852f11b22692303cae315d90c7611082ff04ea0bf41cb8a2b14722e8411f86070e2a2124392957b214a04ac57c819f06392e8608f822105fe09d417e81a9035e02dc880831d19ee4f841508af99ba22d94725924b191e3eca51cc1d1030a458c0d48715047d28ae5e3950a8b9b366c85b453784c252ca0afc15f0762014c2e680c9019601c412182fd001e087c29b92c28b9b10941d9815f20820bfc17e83b104a6087c10a92b908974f8422591d289e3447c480415f89e201c406580c9001e109482082ff05fa0ec4029815f0bd202ac2f78c4923a63f94926801b1ff61b9408485cc93b3492c6d883e91dc91b9637686e71a5d173600782ad18fe0b040da8fbf2881057e278824300e2032c064800f043a0ecc212904105fe0bf41d8805306f20b6c0308749023e057c38f85cd1fca406c940860f07f23fdc4ec82d911222a4c14f8fe90a1635bc16e8a3882bf047c038800f02be253ca2180ad0ba2214cabd8fbf055a06d418c80db11ae0b241e78ba082bf0b0407182c3036a00942e7815f0e4d13c6029914d084a094c10e904105fe0bf41d8839705b613c42f485ef23a61b9411f87258c1a51d2372c253047242cc77844f184a60884434821d0bba09d4029811f09e208fc30385f30c1a2124abd839502561b943928ce9036a06dca3495dc8e4b1c9457c46e59e5a3742278c74904a608844348061013a06a40d18239016e34540c28cf70e36143480d8af9255a1c942788c470dca28aa820c2ff05fa014c46a83bf057e54fc2cd8243229a087c0f1950b203652cc47f501baaf63c8e3a485ce9d0333cc84e45378582038c74081b4884b093c43482ff05fa0ecc1d88f230a6e1d140cf81a1048a0efc212831d043e51c43174f2da49640347fa8f2710663962791c053049e453443482ff05fa0ecc1d88245077e3c8c67e941f043e3cb415082d9034e56d48744f2d855a09747384f23848a0efc00786250c56179c2f58e6523a6158c1c18cf71de331fc8294e71a64a43a2580c3e91e451c9639295dc95f33b9473890411e5a20cc8354425876214dc0d087452a4e014c127914d1db621a400782ff04ea0bf41d983970c4a09142f685e70bd60efc8e98c491a5e0b6477884252b6e0a843598dd1249648146f28faf20363eca51ccaf91602050451c52c7834e559a962d5a721d14b0e4a792b998fe391295bc295194545fe2a3917e96572cfc59582e71481460687c84a6807300e48c04f6781c6009263bc8c908e20ec423a40e381c6) (ReplayFast.packedGroup 6 0x2c3a6dccb6b24f62e624f2c1c9037e27926a8c86d0d3d34ae695862908ee366a695c477077107866ee8de91b720784695485196ce2ac45bd8b8122d230f49e390c2877335441dc8851048a0efc100824d1ede52f46994d5190a209141df83b91f823e5c6a88f991eda3de401790ed26523aba7e0c851048a08047b7847a9ee709141df4851877218441e088510782093412288731a66564423d946e90a32144a798f3c9edf0ee41e04f07995a1e9a428cf971aa23e647838f6d0b0e43b41d485a910a23aba6e5cf731ede0fb46e54ae3a432291a1dccae30e8a458c1dc9453214a06942978627049a091462c88732b2243a472295b708f6265c2d98f939f82087a794cf9329f1178e5ca8a4d09162e721dcc24d048a31642f183bf077224b632d8d328bc709345718c59231e091443995910e8a42940d082d11fd22b8c1268c591cd221cc3a290a503420b5c2c68f2b048a564444b912904ea003c308857d2ac6158c36685c1231e39fc7948ecd0ae6178c4964f299e52125c23f8ba69fcb18f4ab14cd18552334415742df85be2caa7ecc05d11e13f068a0890b19e64c9c4c9957095c709341228ae310e6564495c4ae392a23e1a303cae30c0d3ea600a8e4c9f3728245ce8b9b03262d2279ecb7b1492125c5c24f2d9e5a12542498a569e5b3cb45264f3b931a423a74eced91d393cb624f8b9c9e53463c527847d14ad3c2e6928ae099eb33d464e4d638756358a778c407016a4762776c9970ac53b8662482d69d3b120c1c693630b2e0b5a748c60d016f02dc11f4e8b93ce284c1778a049cf7161c9914e7186c2067c7f54e578e4e24043454e4d802605944df4e0b801254e26f7cc4905a5375ea1987fc92e325c489f4dc592f616f26dfc0e304e536d61df83b89b370f0454a424984920efa64ccc991bb50b8614b8f5885bf0b7c52b82e114850b7e17682de9b33573c59f4d6f937e4762237d0b10eb611b4237859927510806ac88201077e080c09495209abf17eca644d159cae2e1267ad5d31d7a0a3477b4a1f943e3a9a64eceaf1eb60a5c7cd4c8f81c609c2641ca7d1ed131be20084030e3e4a4a261c5d707aa130c1fe81b498db30342864c4b91d61002623c84704e630562a5949e981b45dc0c54bdd95fa30ec1928c2297b32a741ad8a9f19052be62fe84e91e1522e65ee83271819181e3038c19065a312a43dd48b02b60c62419ce53094d1826095904b1ca5157e2af916f17c50e6e5ec8c50802300441a682fc8477382c21f401185fe0e6c15082fd002201ec121939b10f6182410f88330aa21a1c76e821b272e1d049be86bf047520ce03d91db27c212a498592cd0e2a43a4aa590a08c1301ec9af857f1066182243dc011095a2a54722839b05fe0bf4008935f00f615fc43d8833815620ca43dc39b0022182603d824f178d0e6e17f82fd002201ec06580c927364d7c16d839b007a0a7c99891cb27c21c4c9cd935f032200f4012805300f6093c2de902b095211ec8b189c71cf50e6e17f839b055915362a888b887370bfc17e801105b60b0c160807b27a2090c1cd8e71043d0e6e03d80c9019606d413093d1049e16f40c8939b07361534abf840502ca12e425e90b10d6618244e38b7a8a9b01ec54a854d249a44822a6ca9500f606449cd90e3234e311c2a6439b80f612b41cd8741249a46aa1cdc4a908a601ec06480cb036a093c2de8191273621ec0c58c4715be2dec1cd845d19ea05c48f94adf95f22b7c60a8c3e988f10cc74583e290f712a422984ad0bba01ec06480cb036a09d412785bd0a5621ecac584bf097212f439385f316ca33d46e88fa723a2492c8f591f323c2477a43dc5cf0952114c2ee807b0192032c0da8275049e16f40c8939b29c60594365847510f6482c1c885f32a8e311c67a8dd11f4e474492591eb23c22e6a623cc41240a0dc471b4c41970e566c5b344f189e20e4a61ecb8706662ac261bce6518712f6693d8c2c87b32f649b68bf883df0f641f1410995460f8a008c1ef0212004461b8c3d043a0edc2d885b30c5a189c31e914121d130f610e82ff05420bf4122824f10d2044467e941f272e30f425387450c5e08eca38959905b130f672993e10c82476c4c685472b0130de08481ef043e2c062bf85ed0c4a18ac7af41ef80222c0406480cb00e20bf408482ff054230dc121806f03de30f410e90e8987b003c83b80932a961c7c8e541ef819603241638eed03de06d261bc21f16020bf417f8109001e15fc9338833178d0a1679e82851c9930be4b19151284222ec96a4b018212004412982ff05fa4a8c5808c27843a2b92580c253001e087c4dbc9b713ab1564334957a936f15fc46c866d106717a4372410982120bfa326c297294d17fe4ea8eba82130424008883305fa04ac72985ff136e3b6c122864d084643a425a8894936f0bf494181110b021a246f78e5327963b6c0078253136e1d2429b821f2a1608c461e49b782561a2458082d9046e07fc4db4b018d120afc13094451abd17fe17e81091066004494181110bfe2c025d0c65722492c0617e810910661a246f78011250604449e582b108a609d4434800f072e094c11092a319ee542c6368ba1023e1d242e785630aca37446cd90b70f321d2c84a92571e292be66138ade906720cc57c862d0c520ed40088b01214a068c88c844a960320cc57c8629076a)) (q (ReplayFast.packedGroup 6 0x90412585dd135e2932240c809227911e624084789503254420f49af92a2191a4b3c3bf221a0eea44fd11121a1191e5cc8b1d17364f7c6af410d877e0afc6668ce301c201f4086818902b23a64004942d21dd130e323889e883f2cf459d89ff16220cfe2fd95f8827704ec19f801106ba0d7c29a81f199661bcc40440c1813203020b6d4e326d643420a0c89d12cd04ee008833f221600441208349067e1ea409d91db1f4a014446a8f4082770cfc4a184a1076a0ec4008824b027655d499d82b110d23b6c120835f06ba018416d816d167e130c59a8dd1083e35ec49d8e3303e227fc5208b370f32070484a85890281107e1a48421083e369c63795231b65130e3d485d124ea4aa455181852a46130c49d89ff131f0264554416d867e0044125813b2aea263a09dc011067e442c008835f04960d244a1833f08ee0ec41da87a905f62a0413a87a904824bbc12588691db60e5c1a8834900c208742ee82ad0fd626bc36691a52a462a8c6e892431af624ec71981f10f321e7c3a587d902762a1413991d106020ce209dc93b07e6100c981809d19fe04ec7ea8fa7086a3eda09dc339067a051c04c816f02da280409d89e6935f0d2462389af2222142a542ce091cc9275659e8b3b13fe2c444828aa8938700d46d8495ba39a51ea323cea31df209fc7aa42838c8e256c1418ea092b73d4c13f8ef68c8f3f6c79f82871d790cfe19f80108c131c6c38f872119f109be2e8954881cf039c1374487a5461d6c748433f867e0e5c8cc44818902121a19fc943067e191c3044681a8821be435e8ed68c8f0bcc008460980220cfc10e824b04823b6c304895b043a0cfc120824b1db618241af834d0c8e2b242bf867312ee18f494783b707f20f8a323c21d067e09041258edb0c124cec434835d1386191c2f785e923a631fc34046478482092c1a695ab18da30341db83e30c8e214c67b83fb0d66152c53f8cb49387092c4c7d33b0531182625386091ca604ac34492a722223b7a4add1dd2489250e8cc8010867f004419f9198886310c480747eb93864c02323cbc1159a30045ff8905143514767f48ce28987300c5e08acd180248dc50d433f8022003c1a4835d0496130c19f898f229a21a489c81a900a605641db857b12c625dc2c691ed024a33dc829433f89860d7c125833f076615ec4b194210b1a0bec13a8edb0c8e11b463f8ee3200a39bc28e90548d033b8c80295dd24950cfe261835f04960d2403082db076e0bec76d833f0fd6003c359857f178e17a437386690cdb24042b146478692191c8268a84867f003c10e864722224c04156857f0c824c1c19f838711fd130e1af824b06ba0d2400783b1076a129c76d88690986235c01e9139035206040ac866d134e108c4ad8c148cdb003c63b871f080e132e67b83e28987092c76d82fb094e0d7c1ae83490986062c0c28159034e191c23a871f0d0232cc61b44c385f6092c4348edb094e0d7c1ae8349043a132c22f84610c8e444420d9301055a15fc9838cb3209a130c1f14647a9c6423421144cb84824bbc17d824b10d2003c32382ad099619b23f5ca4d13aa04645a4464785f6092c4348edb04824bbc1af834900c2087416d82a10cda250c3238e6508ea4fec08989d50fd638da4eaca4d173a47f45cc466d954614141f144cb8afe2754659866d11fe132c7a4464d976a283c5298b4f176e17fe0e08cc8853317fc3268eeb053238aa52fcbbf17960bb452f4d7b9c62404c73e84351cc1330e6bd903b1fe60e8c81444cf8d82133a650d403220e2cfa49dcca1198624ec6ff4d91a3f60f8a6b5cf69086a3e12696caaf0132281213dc27b052609f471d427b9caa09ec7a14cfd81424842587c8cf0ded26c628b81b5130a02c4012479d96ce2e145a38b87156236745bd46019e4e3644798445989d649ea1dcc08b13610dce06f899e83c311642f583b90bce17b41b98b0f0e8a003c312824d10e639a47bc8c4905a60b5c697826103421b2c29a91c1096e32cc25d8b6503c10fb63ce8d2d07da0fac6b544598c020e5c1b983b9161e1d1487a935b1d3a1162300c3b9161e1d14317860119fa43d47d88373049a34ca7d8c37307722c3c1e084a107760e54004801311e21166126887286e70ee47d8436f88b20dbc1b943b98c520ee27c9c2611bdd0ee61268c59077221cc24184a90b6616c458787450c4e3e4c3e75041a0b610dc73a501b9c1a10dc6cf501988be13027fed1291a753e765b88331176d1b6636c8fa10dae3e72299c72f0a66063a7b7ca15140a0c9c5014ad7aae2140a094c12915ad2bb60348a4694cf299c66841e59402285450989e7141e1cac0e281e48ac3283c4fa8a150ac2280a0f2c17903c92b5e05a949083cb07944ff455d8aba2b5c51a82e715d9352e27690e488b33dc422c8d4a9a5702341eb4b0f9ede34ac1268b0f1a6621cc24184ab077218a4a374b0f961e3ec6a798fb09f8339a462c4f6f961e09341cb83c11ede3ec63088f8b1d5615b47d88cbd03d907860f0925d1f4d2a360d78ff683c307845468ddc9f631e6c3a785a90b0e3c127ccc08d036937662b08b289bab492c7554dcb9b9637541f483eb1f3937566ec83e71ba93e5e952911128a136566ca8ddd1f620fb47d64f7990e62b847344ce588be33927b7c8731c73120c2534de985060a6471c4b0f8c520ee412684a70906) (q (ReplayFast.packedGroup 6 0xc62218c4f309ea136c5844427843a444416e8477053a024421884270909057e62482d9035e4c440af448589e61d92213c4a10b7a2d947ee84f523e6109a218c2ad1b360874888813b094211742de84308903307c61a443196ca10be263842789e613d457b42dd85fa0b741568e0b04ea0a74007821d0562120421395ab08622d94180887b004e12142b690b7085e1e643e0952f1e8e10d47a744859df23bbc767442f9eaa326c83d42dd85fa0a7416e842f084d10c68439021086a41e2217c21d22222d92213c55b1fc10b761568e0b28a6047c404912d25f24f8487592a309950a7604887410df21af408494e32a6610ca084c2ff01221d0437c86bd055a514c0844257884e05960b2844708610596213842f203d024604886b882bf08fc129409182be1f1c048825702ca0a7c0c58f6b053e062c14e42bf9be20b7214ec5e90bde0b6c17e82bf091a474c54a868082cb095c0af87c70122087415681651ed6040c0828e99001e0bf43a485fd091905961568485055a057c3e3809128a60bf40b2848c84af057c3e38257053e10fc223843b2909095e156825702be139c048821d0f8e057c14e84c28bfb0d34858868925064f8402e8205004a23dc2608094898710f427385fc84af0ab43e3815f0122130c12b443d917210ec21e8fb291733f6c2238faa89870ab4242c103020a057c3e3809105fa003c2f785e918923e0416c8e99043a1214246cc7f284912162f785e918924a0c02e859b004a23dc47f809519ae0f4453f8a952849095ea2982db05fa45140b284e715d613d451d8c5d1609057e04882ff091a1f1c048813b043a0b6c13a88b902be062c14f961704ae1214898425782be08740c5829f2c2e04ec3e3848d04ea22e404882db04ae121645f82db18c1095e0af821d03160a7cb0b8f8102761f1c2468275117202445af415f82761f1c24682751172024410e815f090a095c56f4485853e0b6c2f785e904ae2f7424284c305fa135e8588c7e8987387493d8e8302de2ba2242c2db281e10843f5812b1e222a546dc425784ba0bf20afca93043a0b6c156825701da2b7c2619111119e0c6c18c871b034e11c426b927b02be0ccc24248b99fae357475f8fad074e492a261cc3b18ea2bf454e873b0fca26243c58c232222456c6388c7906664b5a246c21d0f8e10ac467894f01220b6c637848d113e130c45c88bf0922232e5318a73064e299245cc8b917cd12365d0818b043a1f1c21588cf129e02442ee8275053e123463b48bf9e6649ec7a8830316ad123616d82fd182a12342488fdf091e232c54b8a7f117e2a4260acf33210249ec7a88c150606195c60c4c77974231bc0488c769b3b2edc90e8b709b3720248964c778316087414ec5dd053931be04882ff01221f1c2158ba103161b347c0821d119e253c16d8275053e2d7c60a8c61922e232a5afc5e90bde04ec007821d05fa312416c910d1b363ccc7a8830316bd305670e8f331de6420493d8f5106ce0c0c3cf87d906712e8610e87c70856233c4a7809116ca024417f85e90bde1f1c215894f0122087412b829f1fd226d4160940f1e222a54aee4257855a514c10e82fd0562059463f8e1d1e663bcc8408f5104ae0d9a467d11129c6233a215d07308564094214907a929f3f5c7f084411f59059610e915b129e090c0b248cf86360c6432493b0910f54a472847c7910e1f1c0488e991f02062c2f485ef001e087417f82fd094e12b40818105053e312416c88e704a607f40ff802511ee23fc04a8cd7119d2b362fd941c910f1f1c5668477012208742ee82db1526221c7bd927b148e2dcc55780f30e72427c88b91890bf620dc0ca8b170f0e05dc1218d2c910f2dc455d8a53176613d4079873b110e4eb41858c6129d62cea575c4f515d52c1e26d84f5160d1f1e5668477012208742ee82db1742062c14e8c1508ee177416d8a4716e62ddc27381c50f8d311e82b906b086a401a60ac4e724f52e8656684770122177416d8a93226a3dec93d8b7316ee1f1e84f870b1a462dd214ec2db14a62edc5d98b710386007c3f087c7053a585c5af8e19064e2e845da429d81da0b6c12a829f1676197c198829c910f2d3c5298bb316e20464244430986120bf22fec887222217f4586cb0d09ba2c1a566c47701220b6c08648cfa9e20f420b2d3e10256003c2f785e918920d3412981d903fe08d447f80db036a335c0b246b981220bfa340cb991ef636e2086cb9924362daa048c00f043a0b6c1a4835d04960d7c120810d05e6305456689b5055a03b462385ef0df21c6c35c88cf0d7a024454a8c7f070e0492048c6f90e36510434080910312514a623c951188d305608682f304820d7c1258349001e087416d8477094e12b456689b5055a03b462385ef0bd21be460a871d0d72233c35e8387227a55646c84c478bba1934aec81e5039230dc5dc8bbb1aea2d4261bc1c90a4620ec42e909f0e724bb43858b271a462ca260ac71b0e3e33e24dac29f0fd610ca28ec3bf040636848c28599034e06a48178474821b17741258241021a2a02141c07d08650436120835f06ba0d2410e82fb159a043460a86f9136a1ae487e8c7f0a3a4cb41414c1590122544a0182831fb642045e584e7221d043617d84a7095a1a2408693e10b9e227c2198ccd00fa037c9408e23133d227e44f94e29797062c711932c959b) (ReplayFast.packedGroup 6 0x1ace2e68253012217bc2f486eb0de21ae22e6c13b001e0a0c048813b001e0bf4237850d023e56ac1dd84a10a5a36ba237c34d0bde4992141c1cd019b23d4066423d812a232203fc07f0b7a11bc11e80910276087417e853705061acc08f85cc8d670ab472586b327a2538cac28a9528de3102141c50d0a160a0c88887c316ca392a3e1c2fd053e514c73587c28b9b0bf41a682db0b9a060c0c0847b1b4a2f5c5be8a49170a31745b34537869a16f4007821d0bde17a437586f1189234bc92682531d22182c46c944f0a6e0984327847b071a52f490384b909fe13ec428479d855a1fac359446f812201fc0f980d7047a003c10e82fd2a160b1c162879d0f2e382ca298809023e142c87591110f9a349448a8ca508dd1f3694192a30f8711ec67b8b651bc91e5e0c187968f3b07cc06b924d134a08dc1294797830216540da4771a012416421a906e8e4b0ab42d487eb0e4908f603f85bd04ea024409d821d0ee208f434b802b055a1e5c3ce82fd095a12a416082c324c253923cbc697005616f413a87970f3b0bf425482b108ba34dc5158e331af61e9c2428cad216d1e5e34b82ad007e16f423b935b0f3a0b0416184ad095214b4295828308ea538c08f82fd09520d3412f82c1058633342e7940f097212dc0da872701664aea11ec77100fe024409d823d0b96542211ec5bd08ee08f4156950b21fe4d6c3ce423d83e6035c17e84ad0952382c09586890a5a14ac2e7823d199a56344438914847b047c28590eb097212dc11e477180fe0244340850109591c9669b8d7b075238da34bc29f0d1b22ac17e46018d2e359a2e6c29f116d01fe03f838982760da64b883c0840b1d6c1028d2e80ff04ec04887250b960ab41b4827505fa0ac4a85826104be01fc2108d37145638ccad584850b9a3c1c6bd407f827600fc0b3800f043a1284871825304422704a22856511c200ac01f83bb071211740128d37127628ac6bd88a51c6601fc3b180631171172e007821d0306060408282fd069a16540da812b058a3fdc2539261050647ea2cac8f511e6094a1b4c72503d3024427f86f10dd614042f485ef094e07a415682fd001e34bc8c08537186107a600785ef0bd21bc4375829f03060604081810505fa0d34697812b27c206d42ca88d083b709d4404811f0d160e5410e85dd111a173c0ed92a907f61c620edc25b197a2a6c0ed86550f85076e78a91ad0b0e32f454d81e90f3212141b1860103b61e5c1b485cb0d1a411a2d4c27500560ab412a87eb1a6e28ac7198d7b008a07a42428d670b0e321c3cc879b12ea42543a792950b5231ec39987710f9922fe04886f10dd60e5c13a813b001e08742ee829f28a60eec45f84a709f6481c551888d120223fc318864f0cee0da22e4cf031e123c3c74a8f0086d3076c300825b197a07a424287990f361d3c1b18f15153646b42c385a90f2e1ccc2e4436386c60da480145c98bea172c2e48d0d1a1616fa45fc46308ba0e1c32788fe914b28ac69b83970776121487f89751c651c9604886810276003c10e82fd069a21ec01f82ad2a16098412f82c10e4a15ec4e4913f284227041298d0311ba02544844725805600fc007821d077622941298221138202cc46c85650a1a12842968725196a01045158d7b1c6622e62c38c86914b003c46e8fff0a1921ee17e80910276087414f8e0b10f6094c45283bb0af630ba452c21d0a1a1284296834d023e0e548808e91213a0b142e88887a55206d243dc091027621ec2bd913f22a24c4496a487b84861434250852d077636bc98883bf25a91a0604885ef0bd21bac37886810d72094a3e3c997227d1ae600782fd1a5e312411b88d904c214dca7e864f27c2514c0d384a7240e4dd46b44681801e02ac69782fc8c97286c5f18bc11802071c56645ff888241aa2feca9528de31446168c531152289a2adc64b2549132e5f38bd5178a29b45778c0a887b300c5f18bdb064e10f218ac1b5062a323a263d4df003d121644e85770ada40a2084c71d1b990246048810926ce042404884850af64cac8d285f0890b02443d48484891b2e1c5a38a49170a17fc50344858212062c04881d1090a123414f84c390122f2a246c109031602440e881891d323e0409d800f03a20bfc17e810511ee123425493e103fa2292246c5350e26501c16c448582124694048443d97c63004a328bfa82bf2dac5cd8ab502f62822084c0910276003c10e810902be15ec8a894210f520bfc17e829f04be00fc4e0825303aa27120afc0910f52057a213cb9f156a0cd459a415f82be0bfa141cd3d1d22094a0afc1090506057c1aac25505b60bf412e8b6b173e480c55a8b9d16b61f141aa415f82120a0c048813b043a1d0437c871d0a6a46ac0d18253047e43fc1dd935b16f5042604887a90276003c10e81090af60bf48a894212b2e057a084c091043a0944084828315be0a0c09d94e92b96109a217c99b225910aea2493c4884f3afc8fc8fac850702443d4828285bb4afc5dd429d89ea13cc5604283812204ec10e829d05ba0a0c213889f04af095c2154427936a097418d4283884e227c1414427853e26d412f825d04c210cc89484a108ba16f45b2842f110d0b7616e82fe86370c6c5b2843c86372d944a742dd853a087416e842704ae0c6c21e44278856253c18dc8cf16c90b7614e82dd084e10c2128c31b04a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83e38a820e8b53038c42344b189622aea2cbd21b18162b345e245379b5647e46ee44b1941e2ecc591912f176904ee38984b0804f009c09d8bc686ff2b7c2498606827704ec1bf8369004e1bcc376852f091b2a54890437f804e0dfc5e343c78cf632421bfc0270dda1b9c379813b078e386c1bf848d05fe1ea425644bf84960bfa246c6ed0dce1bcc2bf936f001e19a447f898d095a14d43d481a125aa0bf21bfc0270dda1b9c379813b001e0eec1bf88ff0cd20bfc24683810f52129a1bfc5971202182c1bf448d869209049474479a2e647ea213c98d11fd0e6e4db8252871317ec8f043638c1211c212dc299083d07a603e803e8123272c6f6407f92b651e2013c02700fe0bea013c479004e096c03f813b043a0d8c2de847b28de009c1c4910b043a01fc013838906c6096c23d835f04960244268800f20ca4ffc2f785e90dd634bc2f981e9170a19745bd41e997ee3c6450c92bd17e9009e03f802701d3090417f402b830606040da402784b612a412d85bd069a0ac403f80910276003c10e85dd02561a24246852d0a56173c1c4824b01d200ac27e811f0be220242b2839b050644f40c08aa308ea06d44c2891507fe4f841b980df060226c401381e929d24ef49f181ed235a1e6478c87af052e448c82341e9a7fe07a21cdc8090d120d342e7818522f64ad418e81a91d8609c46d98403122a4f820f4c4fd05062a8c1cd402b8b7a01f401581e929d24d6c9de83bf08ba12140f68799212a12fc21340e98712092c344834d01221234295852d0256096c2de82b100fe04ec10e85dd0dd6140427d89a500fa17cc01580e908ea0efc0f493bd090a07b43cc9095097e29345048b9b163a2e7405085ae81d30d34467889f27c23ceca1680e91c9912fe69b8d7b0f4e38ca246c4ad04b7096c23cc241071301fc17f425b84b60e221cac89f21610d8e87e88cf21610c865f68c0718ba29ca186c9e9142e317450e4283801626e212dc34d0122003c12d857b265644fca108c491e81096e10e807f05fe092c09d85dd07760de412d8a4d17362c745048b9d135e1ccc1a385fb014207042508b950a26046c9e286791042209440f87bb0f26211488d81450d560c3418f8b5a84b704ec048807f04b60eec1bc82ff04960d7416d828309420c8414c8b3f14822c444ff8b3703820d1c050851302364f1441287830f2626cc0a2818515510c861a682db01da01f40c091a50a2e047c1ca832128060d8c16081b507f60e6e938900c86c7500ca3e4321967e2cf452089ff166e2d0439981c127e6332a141c21d05fe0d7c1258477069a1774253841f27c21a241c083870b9e183c14c89a506e64444281425b8276259a0d9c98d0c1d01fe048813b043a01fc12582f30366096c14182f30b7a134416d879d01da442c54a946f17022d1c9fb8a4884b701fc0d982f30496096c141ca4d1f362dea12dc07f036612a4141845d04820d74179835f0692147404884ad0b7a092c13a813b043a1774392829f04b64ef42428cbd27c60dc42e4900306c64f646b28f4501b2020c190425b8b7a096a141c1b30b7a04ec9ad8b7b012206cc03f84ad027609041ae82f306be0d24254851d049608742de935b04b7177412d828283cb47ec0f28cf6850716a4076848c84b7177428081e9940e2e0c5588b85225e2c620d9c13b03660da20f2d26128a506ce03f8349012206cc2bd913f2842076e2c68f40836706cc250807f048204ec1dd82f304960d741a48091001e17740f2811f1012076c92182b71872060408285170e320094058839483b7202403f824102760eec1cb835d069207a46d983ff070a32d40ed41e980fe0d7c1a4811f05e6202434585cf0be20d74048821d0e4e07a427e831d223a0a7cb0b41e98122228403f835d0692142c25f851703b701fc12083bf05e60d7c1ae8091027608742ee85a9053e076a0f2c1b300fe090412585dd234a490c03f834906be090409d83bb01221bac0d991a503ca003c48088ff09f612841df82f306ba08742ee81e90e3e0ffca6b864f053e1c920f4c00f00fe0d2409d83bb06be0244375890111fe06cc8d28241077e22fc73241e5920217a430785cc836701fc120813b07760efc23b839706be0d2404884a708c611741c083870b9e183c4d2872700fe0bcc120824b06ba09d404884d1043a177416d8c6d0be256c4076829f0aca06cc3238a4c8367096c3b8864d03ca07ac78a8c371cf501fe2e585bd012207a42e581b300fe04ec10e828305b60e6c2fe91630e222dec952920515150e6e285911115be2a2c5bd42838b9606cc129800f012207a437886eb0bd217bc09d82fd0a6e08dc69741b38b9607a403f80910276003c16d8283036611e42f786eb0de226741cd4479823e14347ff8d3d28ba196c5bd439b89a217bc2f486eb0de202aca9e8cf908f251bc1cd4681ab560f022e6c5e90bde003c4808cf911fe0e547058a848b970e240f4c5cb0b7a01fc048813b001e0b6c2e681e9023e0a0c129834f0f8614b45bd935b29d24e843cb917b240907a60f485cd8b9616f403f809109a204ec10e85dd05b61a04285911115be53a45788c2d18ae44cc60d45cb8122173435987cd04a601fc09d821d0bba0bf42e5950b27a23a445b58b9b240a2e2445a8a088f9b07a435947c388ee13446dc46b99ba247e47d346b380fe1acc43d83550559) (ReplayFast.packedGroup 6 0x2f9a146c15f0512094c0e78c0c8513009c0af91a502be08044b0840084b71c4c304420185c2578c14682911d7506de0af896104a506c64eb855f167d057e0db821d063609040af85dd004e0804404825b096206c414488df22224e2c28495912206095c58e8a091736241455a4289a65a34d44ea41b18bba0c6c120815f0962080401381b7043a11dc286833f10a2444495985cb0361096e1008809004e06dc10e831b0482057c2ee84b104b611dc14491110a1208ec5cf8b35173a45f455a428988ee275469a8eb504d9096e258833f10a2444428492b303620a244ce4201804e06dc18d82410692057c3a185e90bde0d840d083f10bba080423b825a8403003c2b0841f0213080408445618b6e380c20f43f180fa06de01385c905520c6c120815f0bba1ae438890e7036e1584286847709620cfc12e86c90f2e4acc1f883c307c51ae62e4821d063609040af85dd0d7211dc286833f063e444413783e28d7317242b0d5ab0d020aba19fc4b10ac247c419f87cc8d030edc1e080532299172618d83610342087473885ef055e0aa4120815f0b921c6c35e8a6705ae45448a783bf23020ef21f8c4b10a4620dc3ff89a307e1172618d836103420874738874304820d240af800f0b9223fc6688687131a0b5a2e4c6f909a20aa42ee8261132617cc4a885c88b9741ac1468fc883ff097c13081fe84e73fac139455fa94611f4a52455d947e2c9c1778b168637057c013831b13ae0abc200ce691b3240d218dc07d04a6057c01382a9063611dc2ee855d04ba22ec286840116ca35cc7a68f5c880346349c38e8b0f5a4ab4965883716ca47fc43284008abb057c01388730aba1434641455d82be0c6c01382a910e6087464180df22e207641a786f1130a129ca2988470aba08e44248add03691576ad7871685c3578c1708eaa88fb1a6c34e906e86370c6c03e444584224cb2207c97b07810e56753924b1ead0c6e18d839483ff17bc47f88d903fe08744e0431b82be009c154825d1176143418d85ca872b21cc01382a9004e0e5c10e87eb1e5245e2144c28d05163be476a83e91b6d06c66f38f5c82db37e4804415f88fa05b41cb815f1cd201f4013821d03623a9c7ab8e3f135a3d8a0d8c8af0abe233c69d415f82da06c4250802710120abc154912d04a60e54207825d08ee1d94144815e881f0abca29855d19a10e5615784a1101244b4154918f10e60974144cb65081d024604886b883630a24734816d072a009c0d888691db6094c222880904e215769b58aa30a160f6a222cce308890a261ca8027055d09ee13d8288872b44e40d8c68102db1574885816d0aba1d040d88253069e009c15482af01be087445d91710fd61f1c7948b9d156a282404c8c98836305b445d887282db009c2ae8741001e39a412984451a6a08742f785e902da221c304839508e2069c0d081af03623fac749488780fa287c64e89e3065e221a222cb3f166a01f4222898f13be31f44f444459bb6365c2228dd2872b0e5485c455d88fa15744a588bb804e17bc2f4800f18920874a4488ff04a623640ff88bb05ad25d652f82ef14b525ce5f482ef14dd252e734802700fa25ca2aec97504ea11f401384a10e821b341cb82af0552037ca29842122e21be427d8aa3136627ac2ae8dd10132383470b894b1be526ce27d8aa30e2d25d623e8a6100fa009c1cb8e431f1e3aac4d68f6892e7390c7ac89d712e6373a23ec0270f6504263108109250233e220fcc7f083e25d4743940b1c5d10962128ba708fe295a212c47d084926be9ef89e4934702643e18d5f157922ae27c88aa88db0e1c23649a18e12478245ac8b5047d26767288ebf05363f8204ac15501292616952943c92eb393c4e98ebc92e330245f28bd314d62bbc5e140b5a13a0efc05a41739e4617c20b8c17302e12276274881689034a94996437f86fe12020b2c16520bd1216242889d1daa15a476849678162101a4aec7331dfd02460488fa7086a3f124adc67b023240e24a7c34b04d5181e3038ee2924b18dc14381eba61207aa48ac9a3030923860d190a491bb1d048d548d19f5243aa464d3e1202122fe2738c4691730c4c1b948b79cb239cc1d48d3886432cfc9f98320861b0c3450d48b5834614d2455c4e31901229699289a09143015c05c417382e605d46cf488f91e6191a142c285052a09fc71e4887957e2ad49d18a2e90f71c2451248518482107a410c1cf11f105e60e281788f9b2c542588dd9154d1f0e04c8aa68f77257429047978f2e284a3cec7330c391e5e39a89e702f228023c1cabf0132284a3b8c29f2ae102460488fb28eaf493437886088e4b357c5f44719976e2ddc5de892314b11ace210842f0559193e0158e0a8c9b202408f857f10ce527c20444278dce1bb43348426857f37c458382be88032ddc9718b56816b100c20080b52859191e0d481a30309172e5cf8b9916d647bc55a4315a8de0c541d283ab1ac90c5680483a71b0906b616082c3062a06b40da4481911e12046098301065a223a29bc3792695050629b85cb1d823a3475c8d3f0f4e1d5c0a045cb997a12142e5432394f20c8c1988a7a85030a04715460f87f20eea0d9c1b30e4d02c605889248c0f47e480245fda0de40341d48d888b9b3b241f48db08b9707b48fc87991f5e3c248448d548b9312c484f8bb914aa2d4439a93df02f1)) (q (ReplayFast.packedGroup 6 0x2e0c2f08b8685030a1474f82811d75173665b88ae89831dfc40f91d726664f121c3c89b070e070451144bb976617845db44799422178450a4427935e4f7c5294425a3ba36d21c3c89b070e2a0a1f8c7f70ee90f6e5f1891717fd0a6e6d88e170536367a0afc15f1b550e6e0e181c713dd0e1e0e48d4c86ab253c4e8431b8b9e19b2186d35314690b7e21285e2857f10a471642b58e561b6a144ce6f0c0e401421b9054831b3e7459d415b9dba4c1c26741418c121302047c319196e056a045c21b011e022c7e840918abe080459f40238046050401180270c52024400883c08123008c0488141849a009a048c023001e024417f82fd069a2c041cd4091801e008c01385eb0bce0bf4624834d031a18a431285ed048a18ac00883bb077e02440a0829f04c2062c2b183551aae1acc219414185fa0ad418440918046009c12280110c520eec1df800f0c4a17ac31585e705fa34bc624834d031a17b416d821d072e0a24250852d0d66050414f825d04c21b2c18e84bb012105060078d2f18920ac415682d90226069c18c814081232d94048414181da003c1dd82890942134435584770bba0e5c3b282bf05be050432b8fce85bf1cac5718f6f240a070409e8657292e1df215fca5716ea284c5b181c1064e2562144c4a70a060e1c360418d85fe008a084d5bd055d008e0848629004656ac4b186e70dda163430586930f8d04260c6857f021218ac2f6824d0c4a3d7c1a6820790e6337a084c18d0afe042410e800f178e1bcc2f486ed084e19a410387b304a6236445a42078afe2f1c334800f0ac61bb43738207094e223448083b6840f003c2b1825b070e120c3058253077639c44b08edb22723eea0d8c5cd1dc9063608482af0552037c00780230bd609142f3824d0c4a1e5c34083b1229e21a401e8967226e0f5418d4109840e06c42bf800f07b619bc828830d0bd21b9c376836112c20d2412087b30f8e067c0d081090ce6063463f85530c82190ca19810b05be0afc7ca42078362081c2bf86730c86349a103c4770362177414483db0cde062c1f882410f66081a1f8c1b107b60c36734830c87b717b4338430d836215fc33790510ce6094c1a786ed0c8218f4306847907b50a262bf86a900fa0a0c5648671211625845518e6907b506c61448629061a1a040d84383870647b2046c08d23d90c361448629048a093473487ad13ae2cfc23b85ed0e4a12841f8830c8e4b0a243148245049a39a43d689d70e491eb699d879787760efc0f0420782e2081a392c47720691c865968b41064e2cba380c9bd13251ae626a84ed18e511f623e94a08d0b4a144eb423b88ee08ea325c00f111d182627788aa884f078c21345cba1423e5a06ec0dd2ac113960ac84e48b930bbc62e446d8d0a11b22cbc349209916560f18aa48ac30a6c3d8455b85ce2222104c3650411147619889208a131c0448d4501801e23ea26cce5f090511ae390846a8983466c57c8b0c89632ebc26c8bb48903275c9c58d34870b2a34770423d870a259a0d7c1a7035e08f221ec34906be090428e441f91ee06220b8c17124d5081e5688ad3040e2b0a1f8cb41166e2cbc9f894aa867f037c19f4389a172129a19fd38b0ab609aa190ca8d05a90a365da8b4f05ce294a137ce811d21081e2fd94c9038a27920ffc74109f655320afd24b1bb902de1378f991545008e01380b703fe057c14482a9055e074415b87b3001e08742ca8253069e081c2f780230e8214041078846840f0abc082811f1012334495289910e3a4ea44e041ff82be02dc14482af055204140e882b70f66003c10e859504a607fc0f285d11d86183407541ff951a025490a8024836f154c3419432816f057c05b8961051a0a24082800f043a48d415481b703fe21cc66893010aa6422c38b91fb1546183410341b7836e02da16bd17902e735ac7c740b7851a0a240af8105001e202405b934704821c4c388821d254a56ac6688173151a0b5c1df934082e7073c1a485d11d8606244d483c1094e48ac1df9296816f2024146828902be040c082821d02e6094c19080b710a50c867c08e99001e02540128321242a3342190c2a904ba0c6e4398716816f15247c08809107e0aa43a4811f02063b0c18d8cd1016e4a2c16b82370982320c8c688bf231d02de8fd911d0c1a02dc16687268637097495291111f2e1c745518207840e02da0b9c21d10120a2441f828d02be040c082800f0302140c8888cd102e615ec12980b3147200aca8983c082e7202408f885302e61b043449164851b0abc144c0270402177414487b304822a02144c21d04020c6c14682891012057c129838903a20cfc930832124c207440c4826f07b50c86ad5834f0bba28e41418aa306420f0219fd61702ae4a949c5871b0e3a0cfa1c4c2010801081e0098206867f03ac0d7925086370a34144815f06360cfc1208e68867f0874404811f1cd24d1c389871116561204a19431b82be0a24404828d1a6a4cb410e92a50e224d1c734428d93ae0a240af85dd051a090473495ab06360744ac5914722f62a8c59f855f06430c8484e843c86370a3412089d708010a360af92c713ae0a2440485dd051a07443d9917b256a09c418d864b167e0c847c3849714ca296c5378a7314c60c9c1c4432189420c847c7431b967e29844f9897305a21ccc0f98cb912e90b862cb8bbf0e4a) (q (ReplayFast.packedGroup 6 0x1f6427f86cd02ce3eac72e900f067a035448f80fb081a22ec5d742bf92a21eb47238f5b1eda3e44a4192b701aa42b201cc2e109fe538c135803f040e09d48d28167057e3b4c7138ea91d5a3acc1c280d500720e5c1d284ad1d5d0afe17084ff04d625848d288732642463ca7182af057e1bbc3748ecd094e12968c084830d120efc3628726870b389c75484371d590b860c5826b840e09ac37e82a324623e0416a896110e6372a135c20721d24d4410f42078a36081c9cd807b09ca2a8c10e9235048606442f6803f004e25842f485ef0bba003c8d282e1007a4cbc03c8385009e014c4f0826b08e61aa425289c7130d09ae530826b1a4e132a2d4c4ad2241146e10391a50bda00fc0138961152a12b47c384af862a34ca170c2070bda009c4b085e90bba46940c595bb1d2e12b454a8e6905c1081e0118207095e083e0e6807100de23e2103c023039a17b401389610bd2003c107803d00de08740648ffb11ee48d4add86f10a3602ac154846f040e16a228dc9151cd2337a107c023041e1bcc473420f8046083c37888e6841f003c01181cd1fda008c0e691090bde17a42f68027048625842ee91a5043a48d410786eb0a363664225451b801e34d4342932d1c1234ba107c21d246a090c27285ed004e4694107958722ae3d2a170ccf505c1112e73482e0881f0bfc48d4387818658141c3440991360d6a1edc7132c1d017e3b08a38807f00fc2bd857d21b215ecad2403f929600fc02f83db0ec21024207896314721bf2207c94b07b6017c10f85b70b1e258493482528813252c02f83db0ec2087c2db858f284200fc204896104a608c4109844b21b2087c679840e889750842db9597001e1fdc4b6810502063e04484440f92c2094c37f844a8813252c3b0821f2b2e258c86c8cf315ca102437f8a7719b2094a1edc94b0b6e163c2c685bd12ee00fc8d284e501b644f420780db2a86129a02fc94b0b6e16342de94210046017c0d5c88d1349017e47385bc807f146c0c584d103564b1c323923f1296003c8d285b722a250843fb858d0b1e26942dc803f00be208417f8e690402473c1ed451b831606ac9638647247e252c00791a512e20abc156873529c616f42db85b90b1a163c23a851a8b7316e4acb897723da56820d5c1ab23e925ce01185bc92e31bbc37489970b6d25b637786e90c7a3bb24b1c7f7054a062c37786e91c35256663f82888d431cdc350494f808a1d724a5c5ed0e7e438449ac21f19e61f3a490c73f0c5d246e7348c7f094e3e1a414ced903c11ffe3ff81b48ee73a74666469b8bf21dca311ceb70d3a1a6c77e442da252095a167c2cf0b5106b6082803e81cf06b407342bf885a110c15f442d9d9610b471445e58e7e15f437385e50c4627dc776420980c60822236c46d1051228e24d88a291f705248d048e1849e01ea46fc5cf116123661e291b4917f20ec0cd91b286931d1c1a4863d0f5232ccab4862f1ebe19cc2d886e90e4e55d434548bb8386122c33c82ef192120a6250838121be2384203481d8bf224d2263c2ef098d1e060e08069093e1cdc1779507237d066633c86ad081a4b2440e881f105221140cc91928ee7028c0e082ef188a1c56a0e87e50ede202c9c980c288db0e0438a871f09421e021c5c1c100d2436a1a6c34d0e724f721a6cbb30e662ed2075c49d038a313c09e40db81b60ecc4a180eb01b60ecc3b991e5071601e401e824f0b7215f45e6824b055e22ea075c0db04862e8a06dc0eb01b620fc62c40eb81b6093c2bd95ab12c65084013858d01cb320c66f89a481b722fc06d80e50af60b6c12789772b2e56ac4b19421049616341a6912081cb036c12788bf2b5654f44a840db917e032c064889521d2036c07591dd0afa0b6c12785bd12ee565caca93210b6e50848f692a907aa03942c6846d2b6206d461587271bde1bbc9a440eb8afa43a444a82db049e088412392a324d20074305959710e650848a880eb1bdd036e12188bf1c8a0b6c06d88d91d6a092c43948d9a3ba0b6c88592cd10e61c4cac882d31fd2463a06dd321112a43a412795972552565406580c901b6235c464c093043d230eaaf8c7e917f093c1da85bc9177298462c483f849600423e2c7c523a907ae2bb81ea869b093cadd89a5069a20fc53043e787ce41fa04dc0331e26026a45ac9a511b90f9e1f3940120390f9e1f483e71c3d039607295ac8ebb00b43ae48ab93761faa02dc46500b51cd62f6802680eb014c03a42c7874e0e646bb4203858e080a0bcc73502f1223e0dd809902ed222651b8af4910f12b46c645e3877e2322265c24f0bc6132c26a897085c3093c170888714da070c5f348518bf64dfa3d8c1cd0312040c08287b08b271384a578afa895f0734257412d8b2626f202dc05b0259178e12788510bc5221e0e281cb14c9214612784cb122e29945df81c52c05211e253947709591ffe2308cb483f7161c0fd406b80d616aa3fbc97724b11f3694f8ad68f63452401547ad9c8256a23cbc6bf0e821bda3bec90107251dd60078581161d12c62588abe8d4f454c3534725a1f242e2365c1e300ba0092360c24f0b791ace2a3896c8d53096c23a4693852a492a337c39d1ccd09e613c88c28cdb0dbc6a182911985182e25e90a88c0f181c3c8829717bd1826692823f1d225182303cddf1bd5178e5f489171815173e2d294de850b) (ReplayFast.packedGroup 6 0x225402f803d003e01e40298e99001e0afc326805f003e07340c48159273607ba02fc00f0302060c064805f003e0644071d39b111a235a064c24f00f621a451c834f0696008c15f821f1912086a056c01f0045023e36c8f631eba1b4c7b0407190221e9a037c4d509c22eda025c5750cc900e628384a125fd007e41f801e804b264c073401f8096007c08380250072036c12783971b9e3e2c79b8f771d563da41d880331f0e01c40378f8e80e315fc53e841b0e2d01be1438600809702b401c8f04803f02b401c8f05020e009401c806f00e201841cb804b1b52370c127824b043a003c6e48dbd011e0c0c13f8b61148a2d5c59685ad0386007c15387e101da4a62025c02500723cdc083821d00723c8401c8f590606003c012803919c201bc03882430496023c58a834700720184127839716c22c545228b57044616b40e1801f0fc21f943bf819d027205ac076820f15590096083804b0072320c12787170ba256ec1d880cb19be05742a5854700e2079c0378fbf0192038c0128243049617bc4de81231d361d2464784052a19048e038806f0192032c091804b0762429480081b5063e0b3c393415d849e1744add885304861bac37889010e021402025c0390196032403780710096048c10e8eb08247079c99380931ecd012e083839701b600e405682550bba3aac7828f771b9e3e2c790856d0066012c04181ed0a761e643cd82250e9642543a790c70b1220ac1e4867f10c61e72083c03918b102b60ae806f0196362c0648243077e476c2cc85530aa2151c977824b25e2078c01c807101b60e5c0d9821f015a023c85c8e63202e048c1db8477020e083c13d82ab1ffa0e5413088b5115d0aae2a885470dca45fa13dcf3504f61b942e642618bba112a056c1e301c602b44fd8c8e836f1014a9e8b648367032c12192ef00e201bc06492f1007206cc05687168367036c0658243077e0edc977807123b6166403788db25e2116c0ae8d8b0192101c0f1832103660aac2538edd0e82254c95741b38196090c8ed815d01b60efc1db806f1b1601c40f192ef0b320c8446d92f108b6032420384a71f46107c27e91ae82bb090c064806f043a362c1df840715c902b60f180e30596276c01240a5814a4fe455440a581e24e0201cc24b00e201bc06480cb056a003c734824f270e21cc99082db014a291c01c8a4f0d1242e409588db04aa06d4448814511ee294451786b7064a49543ea830e8073090c0528a570cf2144c12793870e66291c038806f0192032c05682b503e6003c734887305b606dc2ae91db0a8e16641c188db149609848cb803921ee28bc3ee9254814b01c403780c9019602b415a834303e6003c734824f270e21cc99082db05aa2dd43998243036e15748ed83bf0a8e15442cc838311b62da405291970f72207c22d8b6d091619e408d92c90f7e102c35586af0d6e06cc5bb8b6f00721d040ae810b155e4634268938488b74fbc39242d580e201bc06480cb015a0ad41a1800f049e4e1c43982db05de1cec2938145034e057447b8baf157e144435b832524aa1f843ee881f0fa60c3c12a90b905aa2e9c33b86870236210c8ed85f917224a8c1bc82df08b5149e0e182ef0192032c99081b50226093c9c3873b00e201bc06480cb015a0ad40f9800f1cd221cc16d8243036e15748ed854707062e448cb87bd21ee4c743ee814706b22afc19382bf17790ad615a8b6316ae0bbc52242b5801e39a44399321139a06d4a4588cc815b21cc734807105b6225c037800f004a522c05682b5177a2d8c1218b75049e4e1c3968a5703860c9c1ac87dd0fa61f9441e82db10e6120c5d38513019615742fd92e90cee0b4c12a87c521922afc5d78ffb09fa1344293918c856b01c416d88731cd2225c037800f004a02b4241824f270e032c399859d16da2ddc28986790486522c2ae8b570bf61abc974885710fa1784310861916ca1a647fd84d105691886357873325d2215c43e86190d321b722cec24f270e1ccc03882db10e639a444b806f001e0094056848305de293c289867904c32964734824f270e21cc0658243291615745718a450bf64ba43ee887d24aa28bc7fd84d1277102b60078e6910e60b6c05685590a963e4a056ce6901560b6c439848301b602b447f846f0d0e167446e83b118fe4482056c21f00e20b6c4398e69112e01bc01280ab012602b461341b784c206da20dc6f310a50d8e61583b884071c6c389898d04050d5638982c306a90c6e1218022834b1d1485281a50342458c007847b0bd617b42f3836304b61884285841b096e0c6a13bc577005a09da473c6291799226e06d83b300f52086011807a8f5b090400843a38ada4d0c1d1897e8ec315b41d186ff808e1d72083c9ab020e069c48a411181b60442362c6c51b2635c41d28d8e8d8b1b141d383a921091b1681483ab203d16e62dc833506662cba2dccaa906622aba28dccf90ef9132e4df863e894b15f44b69562857f0b8415f427b84f637a479c8e48870b0a0c8a342e180722584734426ba376446a01cc26b00720a9a15fc20718b100e613582af05c21bbc37491a5040e13fc01c8961057e087c9a88eb0857f129c4399321094900e6170826b00720abc3288207007e409c27f94e304ea25848d28167057e21cc8c790b118fe0e141b891a509fe538c43990b112b10e16a4190b70f3e)))) (q (q (ReplayFast.packedGroup 6 0x333a1bdc7f50e9610d46628d131a22022468685d126ea149c03b8cff06f6325a03ac075088233c203ac3670f421fc414b802319e2492c62d83a50732204464f80751a0d029e6538d1707d233c2035c06b194e34341ef8cf080d7174405382430496093c013850f043a02ec3608cbb1a4215dc6538cc519ce33c467082011a36020c1b389810d321e6c6578ca90e9e33fc1df8cc11a1201ac6899373192d143e287801f19c23ffc8c6437b8a2a144c023839d06f50af615e887e90571efc78648299bea3aa2408c62903b50e860e390aa873f1ecc12942c797ae0e7c1d282c6873f20441d0839f1ad920466b18fee8fff165c39247d584862c723e9c4a125991f1e59f8a41165e22ec59b446797c6286c6008a6908ce2f423e2cb7524362ed23dfcdbb07d63c72305c1a90c164aa42ac91ec8d171a2c25f47bd905e06123d8c0f124fe06e48d442c5911a0b122d6c88d0b590d8e446836283b722340ed477d911a25b228dc88d0a35129644684a48bcb22342f24765911a25c2265c88d09951d5e44687b08e9322343be4025911a0092393c88d211d02de44680b6811722340454723911a1f1a390c88d11a110be446842e8c9f2234327471f911a1d5a015c88d00550d2e446834a8e3722347f24715911a26c2380c88d1cad1b964468da68dbb223464746d9911a28e2369c88d1dad175e44685d68d57223467c46a9911a3d7a1c8c88d07211a5e44689f68b2b22342ca4517911a145a33ac88d120118f644689a68bc722344cd45a9911a18f22ccc88d133113c6446899689db22344ca44bf911a1c9a0dac88d036908de11b8fa483c7234c0f14449911a1ffa222c88d0e7e1af44cb43fd854642621ecc4490d550ee644683b904350f160e09200863b00f484c4313874a5722140c3bf285a552a0d7c1c70bf2028c38a88b080df0f140378baa82131aa425440b1849e208202dc88d0626074431590a508ee49dc127802324c2091431485ed049a01ec08480ed0302016c1c28cd3154602c405c802b13e2044c9ad8965170e2d9c52487310c3102c6127807b016a0bfc0f0405b911a0c4c93b81090302093c011807b03a218ac85292610c4a0914007824d035a040c4d3805b016206bc6d0869703c106be127807b035e333425441af90520a7c2f1405b911a0424081824f004601ec18981ad24ee074431590a524c2189410e85ed001e00ac0d791fb1546259c009805b08ca522c27841af801e06bc2544109911a093c011807b0626074431590a50bd6498431286290bda1774007824d258e191c95a917b016e55441408e6511de0c7434385991b7e1a340844281911a267c14083fd17e60f645fc8be124a62fba1fec72129d10c4e12286290bda093c011824d00f60c4c1fe8445062a53a49de88b726b611dc14a83bf03c20b6c81a444592ca10121fec313049e008c2f6824d07fa2e1c5b38b81080a24bc19382db22d648ec5ac43fd8c52093c03d84ad06290c4e12780230626060c1fe4405a98a2e1c2768b8087fb2a542d44313849e008c03d8629049a0c4c26884ad062a34cca6243138312179c76183e2862347ac5b342f783724f02119c88d053e037c1aa837305ee0b0410e8405046611144bb9597265a0c4c1888727036a2a3c1fe90e8888b223431388b91329101614f84bf0c5a0d7c4bb844504a50bde14f840506be0bda1b9c35d05fd08ce446821104660dca202c675080a189c4bb45f1872a17c235cc6690cd6158a01bc295006e32fa35bc60325463bc2355c4471ced19fe1ce8a988cdf02645584665846e4762326c507004518de0e091a32521188e3118ef51d5d01c62c380708c43183412940f9949a28bc07c8a408c333ba49aa430d91124b045858a3a84f709ec4fc830c80d70114017856b0b0e0ea403546098ba256ea300c64125f117369898d6e8b7316446eb45b58e76413a2d6c01106ba26a22cec3450cf64c122aec24f14a9149e22e85268a8b12d4679453da91e2482293d2750036550216ec2dd170d06160e78184820337cc0b78fa681a710fc4c1823b08924202018c16f0062034c31b83031a1e0402039c01f00e5141e127802689bf19bc69c40058f5e1f0431b8004858b0b146d0445b877e47641dd42bd857a1ee2116c5fb0459112e42a8a74883f410c1ee900881fb0e9c09a80fc8837562c92d44058e462d721fac56b146508f626f88fa802f005c11e43c589ce1ae20c7c4e9031d0d5638f835480ab015429e42e185b60b821d5c0db00f50e562f5802681af003c0f980d70e7e42fa1c3c71b19c90d3e16f8764840b432c5ec412588ee04920f1c1e304090d2e80c8da686470fac820432187d6406a11ec00904790c3e007841e85ab15dc49242cf906a43dc42083470f2608b40899238856b17b4182418f838a12440c742ab814605241e2888f0f0a200c41383f50e122132143c8bf23f902361eb808d07a109fe399872d18cd09ee0dc81bb037a27b2130c5b916ee2d041978ac0844b07248fb8386841f083c773856b1d91083e2b68579201104de1d58545109e04da0f7c24d0021079e023931b25f9076e2bd8f7f03b616d20e6c323119506ce6988d6507be35f20aec2a5095a01f409cd1a50ce1048e6928e9129021822083d1c5157d032652c8b5505ce2ef202fd1390192017c03d80e78046087a02fc21d00be2252064c05f049e) (ReplayFast.packedGroup 6 0x1a47e1819b0c6d04fe37285a50f661bac3b5877f05b61b9403494631e5a490409f8b5301ee0bcc78c46eb878a02841208b268dcb295452b85a514911b7e52a8a1100d22e0a2c9d525166110c621885931605153e8ea8333249e153a36ec15704ba224a2ebc04725b9133e2a885d7099d1b660d295268d57128428d463d9f0e110c721463b9e1a16247f34631823a462a310c20b1009179610f80e722bd16ce44a885307c51616a4488fe8a1f4f9478544c58b624172255c627014d11be237803b006637ca237c9c31d9100be0178cbd1a8200a46d6446194e212ac7c344158aa6152c8758e2087ff1cac9f586de8447088c0ce43cb82e22ac21bdd22710e50da62c2921e8567013403941fb8f8242541599345000607ea02bd2f90aa616cc3bb80570c9d0c361488699277501ce039807883ff1b9c28741d78076075a0e9c2410436039a05bc1d30042003c734846f0042074c439404b849e012c00f83688097012c0e98021001e17a42f784a70e3e39a2025c6f10dd6007c12781ff0e460eea010c6f10dd6012c20a8021003e02dc1dd81ff83aa1f4c00f86751b5d02de37586f100960f2c2f485ef001e105401080b7057e074c10e86f309a22614253871f0d5601f4253847703fe2b6c34284c483ff129c00f83ff250102de0078f870a360edc63f824325021aaa010c415016e54f405b8f87082a0afc0e980210096003c2f785e90de6532c538830d0e3e27741978a210fd2318a05bc415057e012c00785ef0bd20f2c37984ad03fe07542548f8b0e2e02dc38f946308c20dea20ac023082a12b401184150e2e003c2f785e907961bc437586f303fe1ecc25491fb0c421aaa20ac2bf0046008402583cb0de608742f287b3082917967c3830d0abe373c04c8a28882b3e1c26894a5145231946198af518aa1cec04c94d91e52233c60e43ff84421f544238d3a87971bac3798f1e809718a4025437b80fa34ea025c6f10dd61c8a010c6f10dd60e5c010857b06f500862f185ef0bd20e5c00786f10dd61bcc36693ed29e619d41e5930b26ee140422986ab0c620ffc01091a50a5a455469d8e431f1e3da47c292e10096204c20a45e3a17a3e1a243c26f045e121a2dfc11d259516ce1d793a08b5b1cdc3988c848b3b30045f48a6f0b9230122cad5d9176e13cc5cc41dd83ba49e228dc51b0045158e3a086f30a5d146e28d801f0781146e28d92cd0045146e31487412b55145695188a48a2729642f08a548a23367c72c83eb1ce9143e37684be80ef15cc03b403584ea19c4a01807d1ced00be01a802f007634a2217c59b00ba16520b2ca5905de2dda093c2db024e05941a5c11103c1059631682db0a1e4d1c8b1812710e6120c158827502ca0eac1d98c7f1e2e40148168ee30b1232b4651416585b60784093c62d05b64d1c1228f7323ba0d2c496862d05b6143c9a3834b22c6091443995910b2243ac09380550c4e0b842d98511005610bc354918f18fe0592288c2db055e0b84354434b8c5a0b6c287934710e6164412290eb024e00547b980550c4e18a417085110b660d2c35482db055d0d2e007802b069649dca8a45118b2243ac009951f236257cc917450f849a39a226bc11b2181133637486ef097d053e0a7819c844f082c11344c5965e49ec59d445f839257d2027cb8916d22e4452585c917150136026804f0c9d10fe0098fd881f32cc45c3833116cd029605280f888031cdc1d043739ee607821a5c34b0dca18f4266845f09890b3616684be85870b0c1268b3c858746945a082c3127e090458842c3a34a2d042f0872d10b221949308b39166a4fcca8c423995522c4459e851f120a27fc1258400830f118c3804153931a43aa006c00d057d02e623b84d6801b10fc2be866b06e60bfc321826d04e2054c00a801b001a43448459315234a073c3a190e7030e1b7416185ad0dd212fc11c80b907fe4d6c092918105110f5e1eb959c86e70afc91a843f0cd6190c1b98bcb26a243a225cd0932595112645b93bd052a53a221fc6430ce60a8415f42cf8dce1bb42f2872281f7035407d403180620b3a21bc0310b3906660188198883300c42df44178062426a209c0312b3d033e01880ce882300c442243df80621e3a0cec03103390f66018875486ef00c43c9423b8062210a0f6c6690cd623aa06cc671234a12b2069c23b087e034c1ec8e82814f15f42d4856280ef00b40f64031994e33c41ef83771a2201dc0538ce7006232bc64a8ccf19e2144428980d90c76106440a87a315920a946709615197501de6538cf100ee0f7e1f58d1e80ef01dc6888377814e33c40188ca706ee0f7c68643778ba24dd400d95ac80ef329c6788035006210dc20987530fde0fac68f857f014e1bcc1ef8d0d10a61744127800f004618a468d83771102460c6898c9719fe01dc83e80532b6e146c29584ac86f713c42dd4377874a15ac1bb4031994e00c468f83eb19e1022636c913880eb12e4224406b8bc610bc89e845f096e12fa018cca719ce348403580a7004632ec10e807500620d9c3d087f10f321fd42888cc519e232bc044844118b6105c6868c971a22174403b937480633484053802319760d9c3cc880f052e0874678837b08220f7c6628caf1a2234340188d05199d01d61b38799101e0874011807519e20dec1ef84110a2233146888d0d119e12d46828c210606)) (q (ReplayFast.packedGroup 6 0x5400b4265854a01f43388207234a129cae382ff0496003417d812b05b21d0c87092f5199a09041df422b87b6523c37e806b094e11d41d786f70b02234a111c48b098103960728c58843312841c341e786ca079a0ccc4dd0331056eab2815a83e70d7421e41bf89c60aaa0dec57d0ef905de3ab937a819b154c1c140cb84ea1202056c0ad00f6032c125824f12860444066806108ee05dc076803d26e6013403881bd06f621cc38986891cb506f69f68a49170625745b3417793ae0abc78c8e691f1501360269126819b03340588bc6819b1bcc37680ad256201ea060c73f0bda1bd2038c0c1019a2ef41268bb9049609045098b2700e2008c09fc93f10ae038e87b920f043d01c65c280a114ae03345de80c100e22ed4308872d027e0e2a066c071176a469455f8b9d03e603040388bb5234a2afc1258a13037609343c18241164e028406187690f0e1ecc5ce802709ea0c144478149175d03060608b7502ee038c13240c182ee038c06080cd00462dd431b8bb9177a1784ae88331167e094c36e82fd10e63e32066cb7500e22ed40bb80e30c6e295c0e181d1177a03045dc8947003e2e7410c8331019a2cfa071c0c116ea05dc5dc873b00e22ed43a091a5157e038c1928b63037a54f43e983c514ae2e7423b8ba701e6046c30c41bd80e22ed48d28abf16ea038c1928b630d7e0cbc59f8741018205dc5dc894714261e0c01183050f2e2ebc0de87850f121e1c40190910fbe236490b88b117222c9c0f6826f10f20b3443941bd80e22ed48d28abf01c62dd40608023060a2ebc0a48b9d064a2d8c91684d10f0606fa071cb7500e22ed48d28abf037a05dc5dc873b06b21f943c580e3142624a427a8b9c81c701c45da91a5157e295c5ce895301e613d496b8bae81832dd40bb8bb90e7601c45da80e3234a2afc0de80c106b21f943c58223173a134427d8baf03e64b5a111c0c100e22ed407191a5157e2e145ce84f506e23eb2060c071176a038c8d28abf170a03045ce82230f064f22060c0e300e22ed48d28abf09a213ec5ce8baf0292088c3c18a5701824654a634223973a01c45da80e3234a2afc5ba832516c60cbc59f81bd170a05dc5dc873b04860f1452b8b270b6a03cc24a85fb0fba088c30c90f7033608aa071cb8502ee2ee45ba8071176a251c5de863703a2295c15c95d10662055c59f85e1059213f45d78b9d092a0d5c509926d056e090c0718b271a7a0db45c842c980e22ed40e88e2285732dd40bb826594ae070c5de8bb904ca17841024265977a13cc5ce42198bc213cc102d209238503065098e25018105de0bb8abf00e22ed48d28b75040a57445de8331167e09943a281570d8e07444a391c1173a2ebc02d821927d213145d3841d275610345c885cb279908661278a57173a2e1403d8e2506e23592102c24f1426071c0388bb5234a2ef43a281d1238248345d784d1206e381a0bbc177177a13e412781670f062dd41998731142651b43f2878b173a05f452b41f381e6295a0bbcb7502ee2e441278a1302ce1e0c0388bb5048a2c9c90b8767100648a415a8bae82ef093c50981670f0617b40388bb50e8a4eac122859f164e485c3b587690ff61e1c0f98ec50a5e05dc52b837908ee2e1471283ac83e701c45da84d109f62e745d78149037f531c52b41779d8a0ebca934071837e01c40bb81f31426093c125863683e72c9c0388bbd02ee33f455f41bf80e205dc12082450c6d01c60bb8abf0a3e01c40f98b75037e4dac10884b1122e47fc1978b3f29d621ca0dfc1f3043206fc12941f3837e284c10c8bb902ee2afc1208905164d06fe1258b7514ae05dc55f81bf167e25bc5ce41bf94ae092c5ba8219177205dc55f81bf0a3e01c41e282050fca20f44518b850fba43dc3f0881f04862c9c2fd82230452159c0f982fd26fa53ac164868729fa1422111c243164e1f843e587e5078a092c5ba834114ae082c7f5915b29d6051412a8b53057204641114567815608a43bc81f317224a34aa5879516a60de45d38c7f23cd0f1612582db1cd221cc116d459044f53ac34386830a1101c60bb8abf173a13ac5b182191772089c509918b10821f9c0388b75064a46f2038c177157e06fc5ce84eb16c608645dc82271426462c41d885d212220d487b88410a3e051c1a68a5712a2090459380a1232208b49768911078a104c2b38070844f2e745b18177157e092c52b916d16e90866127873f02ee2afc28f894714ae09345ba8b9d12a245b44b78b63167e10e435f88ed0cd6072c43994eb043234ba0e5c73d168a21043f3851f081105de2df8bbd02ee2ee40e5824b0482284c4998b26839716fc5de8b7503962cfc19891ff09d22e720e5c1770396094c5098b750b7e2ef45ce84e92372245cae886dd10e5072e5ba81cb02ee2ee42df8bbd04861baa0bbc24f142607242df8bbd02ee20d487b824d16ea1bc41228957125e2c9cae8833101422cfc4398ae104ba07cc11396168b7f147c4a8851f1292251417082bf040e1f14378824b0e8609045dc8a1321c22c9c2df8baf0eb22d8a378c2db049a2dd41ba8b9c82ef1cbc879413d907220dc3bf8787027a06540bb463797722ef45ba8abf066606f431b46eb8ff22c9a31bc4f90bc248248f143578e7602ec03d806929fe2d4c31b82db1fc61bac57086dd03e62c9c2fd83568dd74694ae88d588c6f) (q (ReplayFast.packedGroup 6 0x6560858a5517360d645b9412189421b7a085c12116e629545cd8bbb02162af407980ab142201c49c38737092e072c5d981d505fa3bfc2e481950e6a1b7c5d28a7f060a2e3c0df8bac83ab29545cd8121270e01c424b8f87032b29540558b9b02422dcc5dd810b157a4e1c038849703962ecc39b80f31dfe172436f813d89422e92090ca5517362eec0858abd01e602ac50881c1006a2ecc54b84eb027a067c0ca8071069a1ed409088390efe04345a893c716c20d0c0a38241164a0284857811b174a1a24ac89297217200c41df85f30b2e46020cacbbb021601f452a8b9b157a03cc0388a870242390a09ecbbb0e86439c038812185b62eec0858abd173600d45d984eb152e295407980ab142207043da80990279042e0558a1114aa07045cd91a505c22ecc54b8121039e4b7c5d684d30a4620e441a883b0efe2064413909102162cf407b88bd03360654b0280710cba346422887070965042e0558a1114aa07048d28a9717362ecc09081cf25be2eb4269852310720d841798071069a042a090d1a517660b845cd837516e503c60558a110482581c5924035815628441208b2501420d1c3d982db00e200d459e957516a2295408c8b9b092e511c0908bbb175a1cd4182403584ea01c40558a1104822c9405083470f660b6c0b38a5515fe00d4060809917361cd424b8305175a06fc0a48121171e1ec408d86df08da2e9201acb3d01e2059c01a40ab8156092c5b9410b8ab62d42055cb9b0aba0bdc5d98071015646945dd810b06522cf2085c10b16a20bdc5d98071015646945dd865703aa1574007822716c250ac0ab825d0e221c743648319175a098c5d288f5062d089e17b8bb300e202ac8d28bbb0cae15741a8938703861abc19380c122cd042e17b8bb300e202ac8d28bbb0cae157424b8351270e070c1e340ab8aba0bdc5d98071092e1cdc1a89387157a0cbc079874101820c2c4c48b3d16c202ac35f84bf044e2d4417e810b13150bde17b8351270d0bde1b284e909d6134c17b4365918e15721acc1470a9d0c6e0508b2485ef2eec55e84e517590b760e1842b191907f6004801303fa23c216cc8ab20050b5e2fc873925110ad61cb935b00f608de9ad883f04964fb4439935b138e02b415a8397273608dcaa582430a9a476a15ac9c7072e3b1a0adcce902b6140a139c57d0eca4892136c3bf0d6d07fe025802281cb3344136404b8096039400f824f07760f040f8800f178e1bb437385e911ba19d447f8697094e0c6c940404b81ca007c326824f0096047c1dd83c103fe09cc253801f07764c34241427381ca007c1dd83c10c9a092c1cb827308ba21cc16b4273849e039400f83bb0096047c1e084a703ff007c35581d51b5d012e2f4824b0bde193402580e5003e003c1dd8c8305b221ca09dd4af0861039628382b50bd2012c2bd824f284204ec12581ff1cd203920ffc57b003e087412782b5009602ac2f4800f027607fc15782a901be25dc88693111a063b84139413b801e1c4c2c680a702750ad612795aa853b0e341c785532a5508262c6915e83571d0c38981ab04120bfc7e042098c5a16f41da874304ce4c441d787410e260824a8242678b22094c11785e4841318b44bb86ef0e2606ac13382092a15099e3a18713035618b4acb959512ee129417e82af0413329487440ff8ada03fa0b2c2e712b5043617382f68217194437b80210df103361db80ad0775030626880c1019a042c4b081cf0e6a1db435d83e08217030406691a509a2042c5b58b9909aa2e5c35e84e514120b841038165021a1bec54b4165a34a0b844a888a88217030406691a509a2139c26d8bab040e0afc86c94c305fd033606080cd0b2a099c14e820909e6296450a810b170e01ec1b880691ac9042e9b48bbb16ee01c41a7816508da042a104c29d04ce03042ca80cd09a22e7c5268b6b1412070c038918f0f024da45cd85e1035e50742fa85f726ce2dec0e18c8d0fc2207c3bf892708ee12845ca84c711764e449e285690ca6082214ed4b50b29099e1338b9f09b62ec2133c4f309c22e5a0c9c2ed00e1050e3c08a52821706bc5c940cd8b2a093c06084d10f52033408584f3173629345b5918f28c6070c40e801f1a7a2e22085c7a9049e0b749b384a1069d033603884d10f52093c06684f30faa2e6c5268b6b231e17ec2f08266819b13443d4824f173e2eec52c8b77092e131a060c0c1053a2ad427c8b9e81833dec0a184f5173213443a091ab0286138c27a8b972a46050c27a80c116d628245268b7b0f0201c2060c4e309ea13445cb8953149a003c35e87412a7611dc2508b9500e2046c0c98b890f52524c29a8b6b079a067c0d18737267e042c0668b350816108435c92c9225603044128b5b17361f9c92a41939412548c5b5918f035e0ad45cd4143956a3dec55d874109a201c40a18ab10a5e28bc2508ab70f52172455741439ef62aec55a84db157228bc55a839712a627d471a8143056a2af20a1c0710e66257c3c0819302862abc5559575155108f65b58a4716de2db411e8707056d0d5e43982fd1f0d0cbe127855d16e62af4a258bba85b34c349888ee0859b1c4c29a42c98f521a32162c21f00b6009a15cc74321c109f69f984e91a461c1c29941fb84fa07ea15bc47f09ad069e0d382c4819b151c06642ab8e7616b2006c207001909be004843e802f) (ReplayFast.packedGroup 6 0xc1420e41a585fa008c85882de834315cc811415fa2160496007857d18fe096c05386b90cd20492053c00f014d056e1269596824b163c2c58597024902e605c82fa825f15f42dd858b2a3e06f476e40a78afa3b74644812f0b6d028e05182248047008c2de802323621acc2c585572a3e154c2528591014e0a8416480230959029e01191b10b220d2a011c3af001e06940af802302b6068428685050dd21bbc25a860509e2029c35c86030fed06860af803f19123b74007812f04e5056e1d7802302be0694007857d02b6312c2018641035200fc5634023804642840d080e6834f12d4ad6801b07a5057e0d392250b62069c007815e834f003c1678894834b0694011c1a1004643a20d2c1a50942068400783b5075e11dc2be86510b3e07fc44a852b0a5a09cc30585b1048a1c9c0f082db0c4e16a438d882d09f609ec03886a5297621d455788230fb608f20d2c4a10f5209cc31383488343012c12782731129057e644812e81a717ec399861e80b310b412b80e101a500560af80150a96068402c81a504e101662bd83db12f216e200ac57b0a960684a4783db05fe164401f82410b2e47643fe8721002a01641ae927c82bf069c154815f04820bcc3fe415f834e0aa4156857b0dfa06842a481ab12f2057c009922e8357428c0d541a78a96068466d80e5034a09c4a8582cb0af6069c12682410e861ecc2de822b0849069e0d08cdb0a96069407282712a160b2c2bd86fd034e06ae2c880550486193c8ec41a7834215ec2a48267043e0914a338cea834b15ec00a8ceb043d06862bd854b0b2210e466c81a1291e1bf42de82670356090c21241a18d7e14020cec39711c106567348460811b18a4046873f120e24d20a4c52d029102361cb8627001e547c5e4873f0afa029c222858f011a1f3a0c7c44d09bd05f617191be82d713bc94e4165838a126c8db415f84a64764a168920827b1c741fc8cc7072104ee22e829c8213402478693391ac9009e013824d021104c665080a51ced042631481310e8a07fc007813b02be0e542f685e700b6091431283bf040612fc09e95cd0a5a069c28584b7021104f610e85ed027a44442858ec51b21057e2f6813b02621d140ff82450a5e458c1df81a5138e450c7e3413b82621d140ff800f02760e542f685e70a5e42948b181a503423f1c0b28b648277016c056847703fe04c428382db072a17b4312821d05fe09d409d94e9140e2d9c5248ab1170e0264a1b815e82771d1409e91110d52233c2858251053e10cc085813b1b0505967fc82fc829f34c40ba8d82826304c4013414986ba07620a0c0530e9104c62f6850702620b6c02d850d004601ec02d821d0bda0934ae6813d222205048668404827b09345b241318c52009a097c62d095504861df82b482172dec07aca0900d22932078c6d9152903ae0608e1081af245c55d40cf877e1d6c69284d9216102ae2be80d722a100d606d8869015643a41d583b3076a00d488580db04a64a8cacb83d4817f008c0ed40358156226c01a40ab81b625ca01ac0db00f60ed4722889521d2036cacb886926ea230c1ea402586ba0092018c10b14aa2e6c01a8b5100622cf40558a11038203dc6648070806b02ac0188a5517362cf407b810b0cbe1b343388e77267628440e080710e56505c5d28497017e00d47ed81211ac102fe01a810b173600c459e865f14aa1b340558a1103820cd41958331157a2d845b981d1070a055c3d9874700e219c436385f10e56505c5d295c724c21b4c3c840358562042c5cd8031167a197c52a80f7015628440e08bb3152e063c274872f1072210444e877f103221c43f3844f2556102c5b9824100e22a1c9ce941711fa03ac352923304fa19dc5d281130ad61e942ee8475077e20aa018c10b14aa2e6c01a8abd017e00c45a880710cae125c33d80f105ce2eb406086ad07fd00c605f810b1736033c5d98a9709d200c45b99387271100c61b5803116c1033e05f9575019e2d840609387021655d45b980ab142229540e08b9b10d61f7c43282f500e1033eaba8035157a02ac07a40bf806a2af408580ab017e2dcc1938b61019e03d636e8252819f00d455e80bf00e24e9c5a8810b16e61cc40558a1114aa07045cd8657092e35d4078835702ca2ecc5d686df04c604f205fc10b0156284452a81c1173601c424b80cf16c20d0c07a803116a20464173867b282a21d4120831b033900c607a810b0d5e0d0c52a8b9b006a2af403884970cae1cac0558a110382226417995750e2609045d98b25031e13a429980a1107220d441d803110e20f64848870b282a04bc098881707d602fa07ac10b0d5e29545cd8035157a01c424b86570e5602ac50881c1032e05140a88bad018203c45a895751766352c3dd83eb113a03b40c240f1821602ac5088a5503822e6c66482e71aea03b4ac58bb2819f29545cd8035157a01c424b810b0cae1cac1a88275015628440e08941127a0c04120836b066e2c945a887d7068e0284664811905ce19ec6ba80cf02ca03b407a94151766018cac588750ea2053c5d64035821602ac5088a5503822e6c0a48333065a2dcc5b0803504820dac5d98b2516a2063c050883b1082104c848816b01e105260858b9b09ee29540558a11029200d45d9818f106e1e1c04c817c829329545cd810b01562dcc0ca8b610a9e05245d6936b04a5))))) (q (q (q (ReplayFast.packedGroup 6 0x93c05d8027043a353c1008d491ab25854041879f13021d8c42a8d39029e02dc0d98809006e32946bf4037804e553c0eb8d8303b600da03bd033077e3c72025c0a90486000c00f804b072e3a3c03b8511077e26b41dd817d8026317a054c01f04864c44025889500ee116c054864e80ef012c00f807700060e5c05d8e8f21ae4cf43df416d90f643920b0c2e90fd1042628e833113410406079881681f7009c157407580ea108a049c5a500e101de88280131da501ce00682a30ce1012605988f7036901161cb8f870bc637ec1d58d4e806f361434c8d4e805b32847c740058b8a0012001c04502ea402c00a820f201205847938ec91f4e37cc36187990f3e42543ec8037044208bc016824100623c3403080fb0c2a161c0fc81f70002000c020804900e6396408089811b0217840be833c80e700f403940379f4e3b2403b828b006d01de03b80379ed20584793817521d2488c01b80df053e0d5404988952b6e2b941f9900b1d9237cc36187990e96011400a900924e6359466e8fe7025a54fc25f8f0d06be0be203bc03702c23c9c0ba90e9112a151480193250602488c8058ec91be61b0c3cf87d910aa3e9c16d80770676059c0848163854601f2084c015041e40340b694e680ef05d40228077201500de0b08f2702ea43a4992830120163b247d38045002a083c72c8101006e01de2f08030805b00540b0802d1e4d01167648015201201146b2861102c23c9c126934307461e647f390952a7e3c340f087a705620bf2022c1611e4e01dc485804480ef09347d3807701f73b2414580111ed101de0b08f27008a09340ba824f002a2b94869807719e64eac4ff8a0f140a058c4f5891680ef0c0403b81611e4e11bc764801520124cdc3cf87d9008a37cc7d3824502ea01841278ae521a6225404c92232756151419d8337200601c407d8f691f86245c15080a1178903ee00a820f1d920bbc07d80891cb101de2378ec9002a402499b879f0fb237cc7d38175283e093c805900d1e3e0a5c36a81a8808b05d4874402d844208bc0844015802a05d48058013201a05847938ec91f4e37cc14b86d50d861e7c3ec81bf0069005600a85911e1a35942c78ad90b063b2401681752016004c806857702c23c9c03b8c871f4e37cc3cf82970daa1f640df859f0b7a01c4018839703a900567648013201a35940ba900b02c23c9c7d391150f3e1f6436a82971be606fc2db8ec902c23c9c0ba900b1f4e37cc009900d052e1b5488a879f0fb206fc3cc90950aee167c01885bd00e20e5c0ea8015048208bc7868045129e07d415882e705fa3da200ac013201a3e9c36a8df31d9215dc5948015007e3c345538099267907562fd80d310ae43dc114911b267906fe009824f048a1f3c9928301087206a619d8099142905d60b0821d1e4d05867d386212016009c7b4820b1d920a2c0078161201a15dc0d486cd02ea40240b68df703d60b543cd85410c6a3d143a785ab20060ad4455889f0fd6166c2c2417583521b347648161201a188480580271ed20a2c10586290af605d459f9151055207ac31a82d882eb188480586290352009c0ba9007016e02fa0bacec902c240342bb86212016009c7b4857b0c524544481879f0fb21e6484a81a90d9a0a2c0ff88e71be618ec0ba82e5067906a66f98ec902c240342bb86212016009c7b4828b06ce1e643cf879b0f5e21543a781bf17d6448c29f85430b8e06a4804816d0cc2169c39686d70c3a218440083ee83533b240b0900d06ce1e643d781bf17d617040d486210a32402a0dfc1a900620c0c7a28307060206a47648161201a0d9c3cf87d110aa1e643d780830aee188480580271ed20a2c676880901ca0ac40df85d10a3205b417881d50bf617d410641bf9d920584806836706020c0c7a286212016009c0d4880901ca0ac4183879f0fa221543cc87af0aee3da41458ced1fea217c2fd81bf05e207560df8353064e1064319866083533b240b0900d06ce1e6c3a780330aee188480580270c2218a4804816d0352169c2c38f731e190586310900b1be607540f882250c4a18ac2d48160844b18848058ec91be607540f880271ed20a2c00990091bee1e643d78beb0b8255ea0f8cec9004e3da41458013201237dc3cf87d90d9a1bcc19d8175200d07562378ec90c42402c0138f690516004c8048df70f3e1f643cc90950afe003c18083031e8a190c98a8e590202072c0ea83e30b66219c36686ed0dce19d419e898d03520b9431d41d58c4207c480541cb849a016c2f68b64837f1a3c34a8699082d06f615a83bb140d06ae5028aed16cd06a67f39009056a0da20d2d1b5250e462a0cac55f00e1057e52c83311481056e0ad8030826301f4098415b962227fc8c88b3a825f20a46d4412d909204b2009c013025e00d2009c12f004615f46e2400b8026002c039412f8f9e093c007862d0c4e16a409784c50bb616c42f2412f801e18b405380230afa0eac2dd91590b1a163c097824d0a5e056c24182d3032a118412e8d33024e02345b28fb482b72a541ab4125947e46444f340b981825312055c6a119263232053c023014e009c72240a7814e008c05586711912057a055c0a70046442c053857d015619cc0ad81248157029c32086690172008c88540a7814e15f49b7802700460bfc17e8669034a06a494193e10d12234c05541a998fe) (ReplayFast.packedGroup 6 0x411444a80791bc2087c2a293512446383401e8d9f06420a5406a80fe807b00f41fe407980e63854002851280e715fc52e86f301d5014609e80dc803b000400e8df300464f647098d311b6215e40028761129e0144700401d803a37cc6988e0f074e00046d88579000a253c028c3bf1b7500766f98d311c1e0e9c6d88579000a1bfc70040019be636c40288d9f0002383c00e8e010732110c8fc40518002383c6f9801d1c020e646d880511c2e11040a7924a80a300047078df3003a38041cc8db10af2001402886ff1a6101461108001003a3804039803d00a201e400983b680e7383c6dd8df3073236c466a93d50f56114c22a87f11c1a47a491e84411c2d00760008e0f1be636c42bc846f00e6373c00e8d31074e57246cf808d088210ec2148e171c223834655909d0026384c1e081371db236ea046cdf31c1e36c44b48d30803b01cc6e780011c1e36c46f980351c260e941898d9f23f200f40298221003a37cc220843b0852385c7088e0d247a031c23480af00563ef2039c073002201cc02980011c1e091c6d88df3229a37846cf82950886492c1cb83a50b7a384a039c0011c1e34c40138df3074e36c48fc896b0882110c82288951c1a385c6558d9e809b0e742eb40018442013400085bd1c2600143724001806207fc1d78db1076234c470983971be615e40028e152686253c3ae87991b7600042ef87af2a7e08346e0404d9b620014700804d072e01cc01183b51c2e34c402392dd1b9e009c0bb818e80e70e5c95180cd0776007c3d68e151be611bc6d891f90162411444a81a701120c82026ce011b6200142de8e1300821d846984041806e01ea002c0711be636c42378579000a373c17690b70f421fc40468e0f00820304708804d001604440568b7f1c2a43a402b83212b5a069c29393751db6174caa54057807a0aca026cdf300e236c42bc846f000a373c17690b70f421fc40468e0f0f321f0484a82e71a6204cc6cf804d1c262dfc3d38dbb00e60eec30083bf1c1a09646e382a304823f4a026cdf300e236c42bc846f000a373c17690b70f421fc40468e0f018238440208799212a0b9c011870f01c2015c70085891b7601344bb910d2589013602b805b0d6e049c8749453191501066f980711b6215e423780051b9e0bb485b87a10fe2023470791e9072e03047088041015201346cf40419be601c46d8857908de00146e782ed216e1e843f8808d1c1e030470891e9072e34c49ec85bd008212b2046c49f092e47a2039c0231c2601c40028dcf05da37cc6d88d310266367c2bc846f216e1e643e0874b05ce12b4254845325fa38044188ed91c1a34f412c8dc700e6058a002c0271c2a36c40388df302e634c400280a71c264f649a191f91a3a125c44a90e91c02383c2938265064100160b98d31004e385470b8005072e4f6403485bd0d82023408b8a14800b385c0b98d31004e38546d88df31bc2445414b879924962254874870f1a0a15146e380051b81063e70b8db11be626b46cf41779c2e36c46f98de1052e492c44a90e908821c3c65284b51c1e149c2ac854b0c8a19241e88d2b077613b4aa24173804e36c46f98943072e007c0b98e17135a22540448d9e82e7250c00f8edb072e37840138e1500e237cc05381731c1e1a0424b86931b3d05ce013826523f2225487495ad064102a6056828f24960e5c054807a807737cc70b857500760a444538ca90f321e7c7008855076205cc418845d1b7607ec2108dc682e7385c706870f0cc5053e14b8de0822f1b546f040f18026384a067cdc91bba378c6f690491b5502c66e78e011c2636c41868e1680b7033c12785ed03fe02c4078862900b609348a18ab1248e06f2078c0b1019e18a49ad40d1800605cc6ea40cf819e02b406840dd876212fc231814081a33dcc01381e0819f07fc2f385eb004e033c12680f11f0e0d5c7e38e6915c2072a05dc115022e001a05bc44d086a39b204dc6d50341012e0c79456808717f422688b6808309340208061006e094c0f083bf0c52012c29685cd00264764004803701ba010a025c65b1a663162021c9d7055e164a020c2450b7900de127804b0b7a00dc121824b0096093c05d80030082010c70983e920cd010e1078003075200c45b38b190e7606c400183a928364cf402188950bba1eda020c20f000600dc121804b0176026c05b83a916323a3c853941b267a01043df807721ba0a040688b78816f570404dc4d1000600dc030824304964c44681804b049e1774013821d016e053c1d4811f0135053e127803114922d9c58c81c311ca30f40bb80f8813700dc030824f0062083c001824b009602ec7098ee70c363e2c7978fcb0cfe218414580830ec640c441e91ad02ce4c34a9b892b16ca09845708fff1f7101161778070806f000c01b80db0096093c237824312860114874871707c637448d680ad016e414c08f83a50d3a476c6778f14808b012c9cd89430496090c04d814f015a08745519111035201147ac81b7017106a606d81a91a6621cc11b8483261506a6127811f2a7a02dc69994ed2241053e2378e8f18b21efc44a80db2b820134288828f015229245b382ef1acd02a606d95c1049e024c018409b80a243ac140931e806f00dc6a2824f017634c486a8027043a353c6a48d590516020c04d81b30c12053a01bd0d71a6236246a285790096)) (q (ReplayFast.packedGroup 6 0x16c28d85bc805f07fc048802f00b6048c88589dd1e32056a091c02f00b60372048c027037e024469a402f83fe01040ff81bf090a009c048805b048208740178d35167e3c6431190b70f421fc459886c5058e048c85c8a611f0e3dc462d8d52837f19c401ac563006902460ff80910afe4922048c9cf012106f63d98e688123009c04841b7a2ea4b2a019c02700423e22000c001006505d60ff84ad006b016c0ff800502ea06dc0138201037a00d405f88e72242196c1f485ff13b106f60db8027032906de0ff80790de61232025d0bb032e4a7200ac04b002906ce00f803483630d1c05083768357023405782dd0199017e20f9082806f00dc02f40a3806e028a0d4c0370355056e01b815a824b00dc09241a7806e228207ac03701e9052601b8148817f00dc05f400f801e133a0d0c00f0829067601b81d2831f00dc1cf400d806e0032073c03701cd05f601b846682ef003c0f6410b806e042a0b9c00f207d058e01b840882bb00dc1cd414f806e11e209ec037084d04de01b8d2c8267003c38a4127806e3a2a090c0371db5045e00788f68223003c4794107801e1c0a07fc03727bd03c601b933a81d7003c46640dd806e094a06dc03703b1035601b8a1a819f00dc50c40cd806e282a063c03713f902de01b89fe816b00dc50040b1806e27d2057c037140902a601b8a02814f00dc503409d806e282204dc0371459025601b8a0e811b00dc4f34089806e285203dc037141901e602d8bc680ef17840b640738d121ffa037c2eb00e10196143939480bb02740cd87ec80930bfc15f4001806e07fc000807b00b6094c1df935b00ed000610e81ff006e090411a800100f60122000c05b006209040ff80371db2000401b882080030004001935b037a2d9c5bc804d8e7643c2024d2a303fe009c007805d0b361d6c692850f0256161485c868904be01942bf82af009a20c4039804929d2281c33780ce809311dc0ff81ad207e00ac0248095079e074403790cd1d1101ce5b28c4100560304866404d855e003c238804d16ca40fc04a83cf08e5019602d8853016900ce01b8027043a016c018806504a61ecc03b803313fa17ec0394033804e01dc3d9805b000200cc5918a530142016c01885fb0b5e01c2019c05b0062072403c85fb006501e602d80310bba53bca644077804e1ecc0ff805b0062177458c8a07170217ec060960080e7016c01885dd141e1ce430e8861107a22b44f34065806e087412080728067024c0198ee71e5e361478d808300ca14ea039ce9103fe016c01885dd00e62d9c5bc8a07038e17e4699941c80e73a440ff8027056a53cc74e887280db086c00d94532769014e08c867d047618e415d404d944201c201eca71051100ee05b95da806700cc0148d44803f00f4001800507d6013400f803b00b641b473a8d87075201cc02982951f99014e73a800524960c8c2219045112a149c831404d80a6013400f805b000a0fac4d68e7480a7013402982db0b3e007c01d805b000a01c41f483eb1cea361c6808dfd20d20e7482285610a4e416a026c0130099007e02d801f02fa00ec122806d03c204847b9807380e60012036c01f00760914002806d072e0c540ae85fc803f194402d8005003e01dc03883eb270501de328805b003e160401d8245001e00140368397062a0ad429e84ad194212a43a2829f08ba23a4317406d80b6184403680738af2016c308937907d61e6c836897d206501b62bc837926f20fac3cd906d2b8601da00fc03b00b6093c00f90d706e203d200fc0530af200ec02d800521ae0fac822889500da1efc4a7807123f2125c21a86270c5a007c722406d80b62254122826d040656c427640538076091402d800503c209b402983eb208a225462c91af052212d4ae2924a80a7091401d81e1077e016c00283eb1a0100ee1278ac50076004c02d803d00a6317c14b903c80a700ec088803d0006004c02d8e452496110462f404d80b6317a01ec05b1d1d00ee0ce824500b6184400280031df630941f58c4d19621e6c3a783c920ea01da00fc06b20b500760838a2e800b007c70b80f10002016c6d88df319621e6c3a78de1049e1844002859f07ea380400e8dcf051600ec029803d072e0e948cf8e0f0c5e54d43a28d9f26c2554c706403d807600746e780010c2236c46f98cb10f361d3c1fa8e010af241d429c8dbb0d3a092469983b11c1d00ee00e80010c2236c46f98cb10f361d3c1fa83731c010076000859f0c2236c46f98cb10f361d3c1fa8e010af2001400e8d3127b2253c7b98dba803f36c40a786510002016c70a86111be611bc6d88de10136007c2e185c5088e1c3c7028dc10a8a384200fc56f01361e7c2a1844a803b07bc000c01d1c2e00046f98db1000a007c698803b009a09dc70087a1077e1d7c6dd806d072e16f49ec403b8076007470b80011be636c42378dcf004e38546f0856f0daa1e7c3ec83dd1c0a00dc013825306a20ce41809325043d00ee6d8801d029e385a00fc01d1c2e36c40a7801d1c2e007c01e80db007601ca01ec07b003f00f400e8e171b6237cc1cb801f2496111c0448e10807b007470b8db11be6367c14d844d007a0e5c925403d803a385c14d803d00f601ce7078db11be6036c6148e12807b007403d80db0077250c6e78db11c262dfc01d401d803a00046d880051be600d470980731c2a) (q (ReplayFast.packedGroup 6 0xa61208029162102b62738b3a80532cec2738221017e02b45548031167e2cec24793bf1076217441a90f7108217ec1a381cf016e0724050934d126e464488d887f010600a40ef890d148202ec08e8145165a24fc3ac8189168213fc59c40ad967e2cec24780ad165e116473480ad9676059c1208228812302640b54079979e31ec26385870e9900ce6a78033008101b6013821e80b724ec01bc323000500060008036807755d43d9803b043d00de01b90e8807701b412082fc806f568c0008304806b07fc8344033800600dc1cb803323d21fcc3d180351c864adc7ac40379b52000c00480911be900d60048091025e00d41cb80332496000a01ac27501e100ce00180091f0e0794220843b0066015c7cf4033801200dc0f2400b8e86005c280400987620014056800900222254874805700161ef412081d4801702b444a80570012000c00283eb21d2434c018812105b60ed423b80610bf6427c03880310bf6000c1f5879d10b621843b7800b14a6025407f8c108017128493a8323149a02745ca81c1044500260568005000600241f58f8c801300cc1d88009017e4a8c1da8071015a001400190e907d6002c67d8017191100ce0568894801302b41da83970012225436680ad000a000c02b8c5921d20fac288801720e233ec0fa866680431d0c4b087b302b50026056889500ae1ecc2868ce9030900060ff800102ea002401a953b0042016c23e807080130004013800900b601e40ca40098002009c0ba87b30a624d9c297819f0e22087418f912106fe5732000c03b004e05d43d9800504060ad4001800107d234cc0194001801200ec13a8203056a009c0ba87b300024984254807901f60684392913d22d60342000c009040601e407d902b0001002601d802702ea1ecc004809ba54602fa01dc8e7004e00ec0168079055e4dcc000403b804e05d43d985ef0bd205d43a080ad03c6000401d800880a3026c0188c3f259e31a201ec0930061005e379823901ba12d407e88c924be0f5400b803d00a212b4aaf4051894629c4722403d807a08e400b80dd01fa12f406d912b0c8619cc2b286f30dde1ba425a81bf00262324359812d099a01443448393094629c40878315051101463218f8302e2035201ec239002e037407e84bd01b644ac37786e9096a06fc009925f063a00f40288141216205ba01ec2b5007a05be0c88d5a802f037407e84bd01b644ac37986ef0dd208e425a81bf0026232410f925f07aa005c0b783b7106604846ad416fa4be0f541c083b12571005e321860f07820eec00b817103d209a206dc6f30dde08e406e81bf01fa232410f925f07aa12f428a821b025a090426680db0702103a06dc0db08d500f666684a3007903f6334866b01ba1ba437786f3043e42848a081770cea101c95185150346488c15090e7003d03560018005207a391428883eb21ae05bc07e80d4847313ec06ec6f32b45007e00f80dc825b007c0964031803e00c211bc01f050908d600f82aa831f007c0c7422f803e1672115c01f0a2508a600f8238844f007c1a64225803e0c42107c01f0975053e00f814e841b007c4bb4209803e565a103c01f153d080e00f85bc83f7007c55041f9803e29ba0fbc01f181d07d662f8511052631620f8c01f270d07be55d8917155d050e54a80710352486c0a1809483db3cb479e41ebaade142a06bc0c103d604dc04c80d68017002c1ea41eb815e245c04a41e58c7a000a0acc2a3071103769b580dc82ab1ecc256410785e642e412f929702561a240e7810500aa06d40aa81590d96460408340cf970e2ac40bd8b6680331cac33c82b7019e0064a8c881b0c26354205dc41307b21e9c05d87aa83c345749e1870b0d4d076e385852483b30ba448b41d78e72026402541d58f86031a0e9c2ef05b902fe00f80dc80b7016c05f41cb89fa20320dfc20721c106ce10390d88043009c01041a180b6202208fc05b023d066610382b8830f1aac0ba417d82ea08aa0b8c187097d056e0ba9112827705d473c412582ea2b92091c559034103560ba905a819f1cac0cc400f8a92003a048c51b02e9013625c960480870494529402f83fe00b601681d3095a00ba016c0271cd219c4016403b80b6037410e8e90802b074c0ba4009805e02b4002800903fe024402d8015006200ec14c80cf17de048c0e98be10e7643c4001403b83fe4cd40c583ca802b00240178027002a08040118448802b002400a817103162aa200ac00901224cd414c802f03fe000c0028009009a00ec00a8042809b016c0188bfb0bf20354268802f08ee177484f8bff03a601345f1400982b60244013884b043a227c00481ff192a080409d833f00f904ee01387730275056e0ba809100fa016c8d281d1098504ee1c7805b0b7a0ad45984091805e07fc0488027027612a43d98005037e07942b8413b812200bc0be852b0a5a009c87381ff0396056c09d417d81221ea40ff81d5004e29844b28e9d056a457c104859105a504ee017847700b6009c25490b9037e473c0be8bf0802b04ec0d98014839702440ff81d303962b240eac0271905074e01387b28397222c013802f037e008c02d90510dce166415a8964837f42e4530415b804e349a048c0271a4e00bc02d84770bba0242091c02f08ee016c2ee8031019e2fd422f8bee812300c459980b708be2cea017c175005e) (ReplayFast.packedGroup 6 0x13e02780df058a0d5402c802b046202fc1af84ad2382538ca54405985820bea027c07f0051010e5c3833106562d649108034807b1bf4047836f170d00de6ed8fa107d63dd2011c02300020e5c1018037007a00c40498071008600d4027808d024e022424f81c32976195c085404f804600dc01e8397040600c404980710086013c01a80010f0229647c5804d003a0ccc7e5404f806a01c40188093072e0b6c02781ed11bd013e000808d0112127c0e194bb0cae03d2021c0310e66000412087b31f9655d416d8043011a022405a80c7093e19ec2fd84370da2185a021c0310e6601a452c8a3f14860d1ca3985fb0cf6216c20b88710d9d00f61cb8203008200f46c24037872e01040118001040600a401b803d0086356414b8d46808719c46c94037806e00a401180010062024c0388043006a013c0468a59038e196402c404f893e01a44aa8088808701c401880370052008c00082410086127c03480c701121964428404380e200c40008a59147e19647968850806f008c16d81bc80470e5c101803d0082008c01b804f00e200f41cb8031048204f454a804300d202548e480c6806f0e5c0278071007a016c8c68143072e00da02dc0350932248c9d294c105b639a4439801d06660c9438c822d148901660ed80aa80a30904594404f803600f41cb8241006e00c454a804300d2025406385fb02c900de101804100472a54443401b80e20e5c01a8207009a058c00d93a503f62a542e7401b872e080c01e804d0082050c24f8886800712840048477003609041dd837900e2000c0028001006a08d4011804f00a200dc04c801c80a3071c1ad87e1103e293ca558457086a2932027c1c700020bbc0e9835b17522e543f087e30062195c438885d0d461c2c4984023824e06aa00dc3af2546167c25080010482006c8c78051006a05748c78031103a013a00dc3af25460824106802303fe128487483d107aa006c894889509fa514c02d404d809a00dc10182db00b207c44398d33012601bc85c90b129c649840c58175152a341402f406f840611ec8304059809a00d40378029006e0b6c0208873095a12a40e8958b0906451c392958d035a10ba026c037006a01bc01482db02060414439804d095a12a40e892610d12120c095872504de166c08b8132809b00dc1018041095d00de040803500de00a401b810503fe463c439804d05b6026c7c08f2b017e25e4168894d00b1026e01a806f005200dc43980bf020a040c04d4081806a01bc0148037020a040c439804d05b6129c04080bf013702cc015808581d6084c0734081820a02fc0e8830f059a07f201bc03500de00a40ff918f10e6013416d92c71e560204253841b006e0012040c1f103fe463c170804d05b603f42108e7f0bc20d3a026c87305b6120c0c3812c8033195c00c4035806202f40268b7100022ddc060808501022dbc2f084fd0069020652380710102125c5b5408196d601345b88a4700022ddc05e80710062195c00c88c116da11b45b4404d818202040268a46810300c4057918b1072207c05e807101460f0c0d28b69148e020404d40a396ee04545b78031015e462c41d885d106a200c46c893f01462da208acb77006202bc8c5883b10ba072403885e1127e2c5c9b58b570d5e3c9487240a3a13a2c5a026c071093a028c5578031015e462c41a880303920b8402681e08147059c042c137000902061bc83811fe1013605f8031015e072405e839700e2291c17082bf093a019404080670336045408d804d16da02142fc80a2817b089410181a900823612051cb690702026a040cb6b010202bc16d8739092214a441c883b10e24244b038b1700e21c145b680af03521ce428f80a3026102060578069038a0b6c5b58491010207840384081817a018c0338919123a072416d8739092214a48c38839106a21040778871100601c438285a30b42020405f808596da02f45b38135010a0b5c098413596da24645b381e707ee04c6a788b6881031c2c38685f5212e0ddc32a8081229504be13592ca825b25e405f402586be0092090c1bb0372023208fc72b013a511c37080b506d602a203cc13500f1043e1548d35005103f615382790051005e00b850c81f7064c01440f183a2055c94d86dd04221c743258991047e4ea408f821e81bb0bac45440db9aae1dd206ac17518d50346338802728b6005c63540ad866a24a42f08885227500a60688029015a0b0c59740d1805202de0008671026102b601880d5016e2cfc068869b0159034606e802900022d02056c0d51fc62cfc018873b016e034405683970052011c06d40dd806205ec05b40d58052000453980d503f1036e567846d1595035606880b702f628c2068c0ad06a200a4068846d167e035406d93f50f8d036e01480ad01a23f8c06a8001046a2cfc23683f302ce0e5c05b8351045e011c5fe93f30f8d011e0e3835b0fc221c440f877f0916046c9c894f71176074c9648489008e019c2d0837d07e242d206ac029015a034459f846d000229cc60385c9180503465998029000203445398029000207dc05b869b167d034605b8031035e2cfc0148fe327ea23049308a6a815b2cfc0148001168200c439d80b7015a51b43f087e310e2217459885a515121c2c59a93f309261a7a056cb31016e1e04014800102bd00a659a8b3b00522cbc0568e69122d)))) (q (q (ReplayFast.packedGroup 6 0x523c0128ce2801b00349379014802306647be400780022542002c0010032004400282e112a21d0c44c819900e2000411380ff02ea00c401f82411da6004c1a385fb000e025449c8bab169e028433d855b02321dac3dc885b08220f7c15e80c3018a446c06986b50d62021c0a6809703b9001e0098031272a05e45a68913121e02d43ac811d1685001600880710002089c00c80ff0062001424e939502f220d441b883b1082209c3c390910482004c6af80c1000e02c405a836b0152051c00d94c70139006e0608071093a0004113874301fe05d41f583e5254201ec483809d0ca20402003c0c1006217ec1a390f7025e0284b03919110fe077c0418091036e025c3d388e300c61eac31880bb000e052c556400580022aec000809501320012008c011006a000400c803100e20bbc060801b006600ac04a8939157631140318067013210047b287e10fca065c050809f045a1f2c3c5888f00f22d3a015c9230069006e00c801105fa030401a807105de000405f892301ae3d9435f825d10f1004601a8001003200c4170801b00e200fc15f80b91246004404a869b15e62e3200fc2410025006600f8018804309043fc8012803300ac03880350042294c046803112a2293406e88a9003200a416d804d10e62964517822d064a2912015c0350042294c4a894c08043008400fc241003d0086000803500562b8c0af8a59006202340bd8020805702340e38a59006208ac0608204804328bc07880be803f007c0ba8013011a00c45298951025e082c10f401f811a000400980310456296403885fb0f3a48dc3968859145e21940e58a5129f6293200ecf870012390a00cc34103921cbc2478657118a13a490d94c102da538441a86910da2184c11d4013817e004c591801d154e28fc0008b29006201c401181cb16322c8458e84970cae00644608b1f08da2c6a00ec01316460004594801d09ee2c7200ec0131646007401a8071018e00045948031015a00a4aba8a3f1626511c58e401d80262c8c0008b29018e005e0bd8030802702fc58e8a3f018e00c439c8013154e13ac07981d50095004e06381c900621ce428f81cf147e2c742948013107220d4594887110060d843a1803f05c206fc038802300ca1c145908b1900c22c7c46c8b1b07020ef400b817905e62c4a00bc1bf00520e1401b95c701ee1b4c06a4013818e072401884e900e2195c03b400f805e002400782db0082007400982e100420d843a1850528a60a8c00b819f2ae213240ce806b0baa039a009c01d005e003c16d804109a211dc2869347094e1ca400980c900620a34290883710ca178484f919d00e21c2434c86da803b00bc00782db0082134423b80ed006a0074281801f005600f47dc402b805e003c16d804101da0024268801d0a1a060c67480bf022206d40828084803b0b84093801d231a075c0f8400f801e00bc0ff8c58802700bc020801300ae00240ac80210a1a211c015400f8076002414f82a5005e07fc00984a700860d74179835f027607cc12080e70f9a488c007948f01b5003e0c08241094e015c2818219094e211c573800f077100ee004829f005e07fc0098057000214b42958003094202fc10f922305e60d8c01d81eb030205cc28b83ba8087002414f802f03fe04b4184403b804e000c10f84a1007651c42ec85510ab21a2a01ecd790aaa305a015c483199a166c08340138026060c1048009005e0ebc0ff802b0076087c28a81248077000c25080bf043e55d4045402b802600ac004829f005e07fc3b894132c2d004e0158209041a00bc0ff8013001200f40008003017e142c3b8803a807b00ac004829f005e0ebc00984a7007a0c241af813a807b382c0a4820d214623542c8847500aa038403a402b805e010401e804300560ebc2538e0b0c7e1994039850c8057164402a8183030200ac253812b0995010e0178041007a02fc0ff8978807b00f4009810f041a38e4072403d802600bc0ff8009007a041410f8211017e3364286403d8026043c06f802f00ae039c10b8ea5024a04a4253402f895a008c000803104fe2e1c004847701da12a401e8b7b00e2195c01782a32172010a01ec023000200c413f8b87001211dc076803d2aea010e5bd8071014e29245a386570f1900f6004829f004e04b4346402f8f66008c6998f8e8013002401e807d09fa000401795a4801300f4004807d008600ac23284a680870a0c0ba80090086069c118821e808705d41fd90e8807b00f40ba8894807b00040178894805b008c053400980fa00f4074803d05f6010c05f828306be00b40ff821f19a6129c0958ccd00124f840918153227a1b242ec4009807a00b40ff821f0012013a021d2610085013e11983ba808700b40ff803d04ca087c6798607005100f6016803d0083000c0c7403d805a00dc03e8009005200f405f81cf0ce234d41dd820d265a032c0ab85cd1c7100f601b8671005200b401b8477048200d402081ff01da160410f8979042a084434291610226010c17481cd0079010e018921b0912294a020c013040100f601a94c1238d00de01b82bf00f900de000802d04ca01f40d982ff05f6129c1af9181025605f49f0402d80fa0104014803701b200b4013820307da1bf40218d94805b080c02082bf005a036401b80290cda345401e40378046036402782bf005a05544b293ff006d) (ReplayFast.packedGroup 5 0x1b844c580f3003a2d0c25080390ee23a1200bc071023e1eccaba82db00622d24885867b02321ccc23b80030ab628f484b8013110621dc37181690361005600280092aea00c403880010032005400b85e1003500760188733131603cc6658b4a803700c43998b5513162e7a00bc015000a1ecc004957504ea0b6c01880710e66000400c8017092e006c0448b55158207041a281190cf6072c2ad8a3d212e2ec43b587b901de21b443b80510f9206c42fd80a1223631ec029815115aa030a00dc5e10061005e00b8030802b00240028001003200c400b87b32aea00c403887330cae125c0448b550382156c3dc80512236082c0364009800a000405b81391942005400d8e770012442a00dc0290002006401880f7002f17845cf4015800a02dc3d98001194204e4013907080231ea4002400d806248dc2f0811e801700140008031005a008c5c38241002a001e09f8012800b02fc00380010112006401a807105de00140e18031153a1f7c432800b029e030445990cf015203c4014400b806a0224058944b0139001e05f800b001a001c2688071003200d40188c450fc621743ef88650fc221c417780050e7600042f088b302121874014870b01e2310c5ad400d801a00149b3800a801b00c40028019006a01c40068c450fc621740018013127e001a006c00b00e200c400c80350f0200045c38005188a1f8c42e81c30e7608dc97680c10026081462080f101f1002e018801900e200d43c08001019e00640008035000a01c40058031188a1f943b787e1103e0bbc39d800d01821a6c04c89291726485c1d0846d002643ec306848b0cf20172006c019000200d40028071002e002e018878105de070c39d8ac11562030434d85e11566433c102846d008e43ea003c071003200d40188c450fca202c3c0800500022e7c5c3834f092e12842368357172614dc9e54005803200d40e18005008a00c4060911710821f9c54e8034800b00140148019006a070c0008031041e2edc04a80c102f602fc1028abb1b3a055c36e821106323ee45a78255283a22c408c870b25cd001600c8035038600040188275018200141078bb7031a0812002c1d90069000600c8001000a00a40038049006a0ba4018873b018207bc0bf816101320252003c00112a2006400280fb00e2000411380070e8603fc03e80a502b6007432882fb1996002c095925f01f600740ba821f04820d7406883b880170014052807d0002129c55b80cd0132368a003c0050332073c003800d00220e14000817507ae56741f385510ab21aec00540118002129a006c24112c20bec0088009039e06644b08029000205d495a8647001a)) (q (ReplayFast.packedGroup 3 0xe00c8005001255d400a80030002002c0388497001a00443d982db006201c439980b1016a072c33d807b188621bca8c40118f66009c007c031000f0904003400daaea00c403887330019002eaba803100e21ccc0058657092e00360448b55158207040e5855b1762201c42d88d925da2e4c2438012801755d401880710e662ad45cf8b4903960d1433d8b970d5a10642fd85f90026121c5c44003802a002400280110016000400c8121002e003c5cf910b00e2000c0068012801f1944aba80710cae125c0798b55021a1dec3e48c7b04aa442c00782ac802f059caba87b3004e0b6c268803100e21ccc00d8017092e) (q (ReplayFast.packedGroup 1 0x840184007800a000c000809502ea003a000c001000a000c0ba8bb7018200c4044801f2316038c41a4003800a000401887b3004e000c04e8007173d) (ReplayFast.packedGroup 0 0x70002006400180ff000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33611 : (runProg 6 (evenMask 217) (s33611,get4 s33611 0) p33611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 39] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h70 h76 h82 h84 h86 h88 h94 h98 h104 h106 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33611 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R Z7747 u98 98),(R u1 Z8 1)⟩,⟨(R Z964 u84 84),(R (R Z4771 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2024 u104 104),(R Z5569 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3875,Z7845,(R u1 Z199 1)⟩,⟨Z1294,(R Z5006 u76 76),Z1294,Z1294⟩,⟨Z2247,Z5865,Z2247,Z2247⟩,⟨(R u127 Z3056 127),Z7162,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z484,Z4176,Z484,Z484⟩,⟨Z1447,(R (R Z5176 u106 106) u124 124),Z1447,Z1447⟩,⟨Z2390,Z6578,Z2390,Z2390⟩,⟨(R u63 Z3232 63),(R Z7297 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z704,Z4470,Z704,Z704⟩,⟨Z1796,(R (R Z5273 u20 20) u84 84),Z1796,Z1796⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z6864 u40 40) u104 104),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3437,Z7663,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R Z7763 u98 98),(R u65 Z31 65)⟩,⟨Z1129,(R Z4836 u124 124),Z1129,Z1129⟩,⟨(R Z2133 u106 106),(R Z5688 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7030 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3998,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1318,(R Z5051 u76 76),Z1318,Z1318⟩,⟨Z2273,Z6022,Z2273,Z2273⟩,⟨Z3093,(R Z7222 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4214 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R (R Z5217 u20 20) u84 84),Z1499,Z1499⟩,⟨(R Z2475 u40 40),(R (R Z6651 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3259 127),(R (R Z7427 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4624 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1827,(R (R Z5298 u20 20) u84 84),Z1827,Z1827⟩,⟨Z2652,(R Z6895 u70 70),Z2652,Z2652⟩,⟨Z3495,Z7687,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R (R Z7799 u40 40) u104 104),Z88⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2150,(R Z5741 u124 124),Z2150,Z2150⟩,⟨(R u113 Z2946 113),(R Z7108 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1370,(R (R Z5072 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2338,(R (R Z6267 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3162 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,(R (R Z4243 u20 20) u84 84),Z590,Z590⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5234 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z6754 u82 82) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R Z7584 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4672 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5424 u106 106),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2700,(R (R (R Z6939 u40 40) u70 70) u104 104),Z2700,Z2700⟩,⟨Z3553,(R Z7710 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R (R Z7824 u40 40) u104 104),Z141⟩,⟨Z1265,(R Z4966 u76 76),Z1265,Z1265⟩,⟨Z2219,Z5783,Z2219,Z2219⟩,⟨Z2987,(R Z7134 u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4122 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,Z5134,Z1398,Z1398⟩,⟨(R u38 Z2356 38),(R (R Z6467 u40 40) u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3201,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4392,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1655 u94 94),(R (R Z5255 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2538 113),(R Z6838 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,(R Z7641 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4724 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1932 38),Z5532,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2767 38),(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3616,(R Z7729 u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R (R (R Z7751 u40 40) u98 98) u104 104),(R u65 Z19 65)⟩,⟨Z969,(R (R (R Z4777 u20 20) u84 84) u106 106),Z969,Z969⟩,⟨Z2029,Z5578,Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R Z7014 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R (R Z5014 u76 76) u106 106),Z1298,Z1298⟩,⟨Z2251,Z5970,Z2251,Z2251⟩,⟨(R u127 Z3063 127),Z7169,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4194 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1464,Z5186,Z1464,Z1464⟩,⟨(R Z2398 u102 102),Z6598,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3238 63),(R (R Z7343 u94 94) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4498,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1800,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1800,Z1800⟩,⟨(R u49 Z2610 49),(R (R Z6868 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,(R (R Z7669 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7767 u98 98),(R u1 Z36 1)⟩,⟨(R Z1151 u24 24),(R Z4866 u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2138,Z5704,Z2138,Z2138⟩,⟨(R u88 Z2898 88),(R (R Z7043 u82 82) u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z331 79),Z4006,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5059 u20 20) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6090 u70 70),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3097,(R (R Z7228 u82 82) u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1506,(R (R Z5221 u20 20) u84 84),Z1506,Z1506⟩,⟨(R Z2479 u40 40),(R (R Z6714 u70 70) u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3264,(R Z7450 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),Z4640,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1834,(R (R Z5302 u20 20) u84 84),Z1834,Z1834⟩,⟨(R Z2670 u20 20),(R (R Z6905 u70 70) u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3501,(R (R Z7691 u94 94) u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,Z7803,(R u1 Z100 1)⟩,⟨(R u88 Z1217 88),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2154,Z5751,Z2154,Z2154⟩,⟨(R u113 Z2955 113),Z7117,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4078 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1377,Z5104,Z1377,Z1377⟩,⟨Z2343,Z6402,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R (R (R (R Z7250 u40 40) u82 82) u98 98) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4247 u20 20) u84 84) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3316 u124 124),(R (R Z7605 u40 40) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z767 15),Z4684,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1875 38),(R Z5436 u106 106),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2718 49),(R (R Z6971 u70 70) u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3572,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z159,Z3849,(R (R Z7828 u40 40) u104 104),Z159⟩,⟨Z1273,(R (R Z4972 u76 76) u106 106),Z1273,Z1273⟩,⟨Z2230,(R Z5822 u106 106),Z2230,Z2230⟩,⟨Z2998,(R (R Z7145 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z450 65),Z4138,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,(R Z5141 u106 106),Z1406,Z1406⟩,⟨Z2360,(R Z6522 u94 94),Z2360,Z2360⟩,⟨Z3209,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z677,Z4412,Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5260 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6843 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,(R (R (R Z7645 u40 40) u98 98) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z4737 u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u38 Z1942 38),Z5539,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u86 Z2788 86),(R (R Z6989 u70 70) u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3620,(R Z7735 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R Z7755 u98 98),(R u65 Z23 65)⟩,⟨(R u86 Z1051 86),(R (R Z4781 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2104,(R Z5606 u124 124),Z2104,Z2104⟩,⟨Z2859,(R (R (R Z7018 u40 40) u70 70) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z3884,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1303,(R (R Z5034 u76 76) u124 124),Z1303,Z1303⟩,⟨Z2255,Z5994,Z2255,Z2255⟩,⟨Z3080,(R (R Z7192 u82 82) u98 98),Z3080,Z3080⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4202 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1490,(R (R Z5208 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6631 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7361 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4512,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,(R (R (R Z5290 u20 20) u84 84) u124 124),Z1814,Z1814⟩,⟨(R u113 Z2624 113),Z6881,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3462,Z7673,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R (R Z7779 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u88 Z1158 88),(R Z4907 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2142,Z5714,Z2142,Z2142⟩,⟨Z2912,(R Z7052 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z4032,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R (R Z5063 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2318,(R Z6182 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3136 63),(R Z7234 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z573,(R (R Z4231 u20 20) u84 84),Z573,Z573⟩,⟨Z1513,(R (R Z5225 u20 20) u84 84),Z1513,Z1513⟩,⟨(R Z2502 u104 104),(R (R (R Z6724 u40 40) u70 70) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3268 63),(R (R Z7473 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4652 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1853,(R (R Z5306 u20 20) u84 84),Z1853,Z1853⟩,⟨Z2679,(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),Z2679,Z2679⟩,⟨Z3519,(R (R Z7695 u94 94) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,Z7813,(R u65 Z117 65)⟩,⟨(R u88 Z1228 88),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2162,(R Z5770 u106 106),Z2162,Z2162⟩,⟨Z2965,(R Z7124 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z411 1),(R Z4098 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1388,Z5111,Z1388,Z1388⟩,⟨Z2348,Z6426,Z2348,Z2348⟩,⟨Z3186,(R (R Z7254 u82 82) u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z634 15),Z4320,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,(R (R Z5244 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6824,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,Z7623,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z788 79),Z4700,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1918 u102 102),(R Z5514 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6976 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3585,(R Z7719 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z180,Z3860,(R (R Z7832 u40 40) u104 104),Z180⟩,⟨Z1286,(R (R Z4977 u76 76) u124 124),Z1286,Z1286⟩,⟨Z2238,(R Z5843 u106 106),Z2238,Z2238⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7154 u40 40) u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z471,Z4158,Z471,Z471⟩,⟨(R Z1416 u20 20),(R Z5150 u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2364,(R (R (R Z6543 u40 40) u98 98) u104 104),Z2364,Z2364⟩,⟨Z3217,(R Z7282 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z689,Z4440,Z689,Z689⟩,⟨(R u38 Z1723 38),(R (R Z5264 u20 20) u84 84),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2547 49),(R Z6847 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,(R Z7649 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R Z889 u22 22),(R Z4747 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5544 u106 106),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2800 u102 102),(R (R Z6993 u70 70) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3639,(R Z7739 u98 98),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R Z7759 u98 98),(R u65 Z27 65)⟩,⟨(R u86 Z1058 86),Z4816,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2109,(R Z5661 u124 124),Z2109,Z2109⟩,⟨(R Z2881 u24 24),(R Z7023 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u38 Z262 38),Z3980,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1307,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1307,Z1307⟩,⟨Z2259,Z6006,Z2259,Z2259⟩,⟨Z3086,(R Z7215 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4209 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1494 u94 94),(R (R Z5212 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6642 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4546 u124 124),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1820,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1820,Z1820⟩,⟨(R u113 Z2635 113),(R (R Z6890 u70 70) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,Z7680,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z7794,(R u1 Z44 1)⟩,⟨(R u88 Z1165 88),(R (R Z4914 u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2146,(R Z5733 u106 106),Z2146,Z2146⟩,⟨(R u49 Z2930 49),Z7095,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z349,Z4040,Z349,Z349⟩,⟨Z1362,(R (R Z5068 u20 20) u84 84),Z1362,Z1362⟩,⟨Z2328,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R (R (R Z7238 u82 82) u94 94) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z586,(R (R Z4239 u20 20) u84 84),Z586,Z586⟩,⟨(R Z1522 u22 22),(R (R Z5230 u20 20) u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2509 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),Z7577,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4660 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R (R Z5310 u20 20) u84 84) u124 124),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z2696 u84 84),(R (R Z6921 u70 70) u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3539,(R Z7702 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R (R Z7820 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1259,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1259,Z1259⟩,⟨Z2212,Z5775,Z2212,Z2212⟩,⟨Z2978,(R (R (R Z7130 u40 40) u98 98) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z426 1),(R Z4108 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,(R Z5125 u124 124),Z1393,Z1393⟩,⟨Z2352,Z6446,Z2352,Z2352⟩,⟨Z3197,(R Z7262 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),Z4352,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),(R (R Z5248 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3335,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z810 u76 76),Z4712,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1923,Z5522,Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6980 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3602,(R Z7724 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3866,Z7837,(R (R Z191 u76 76) u84 84)⟩,⟨Z1290,(R Z4991 u76 76),Z1290,Z1290⟩,⟨Z2243,(R Z5849 u106 106),Z2243,Z2243⟩,⟨(R u63 Z3024 63),Z7158,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z478,Z4168,Z478,Z478⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5172 u106 106),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u38 Z2368 38),(R Z6566 u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3226 u94 94),(R Z7289 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z694,Z4456,Z694,Z694⟩,⟨Z1765,(R (R Z5269 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6854,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,Z7655,Z3420,Z3420⟩⟩,⟨⟨(R Z940 u20 20),Z4757,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2015,Z5550,Z2015,Z2015⟩,⟨(R u63 Z2814 63),(R (R Z6997 u70 70) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,(R Z7743 u98 98),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R (R (R Z7748 u40 40) u98 98) u104 104),(R u1 Z9 1)⟩,⟨(R Z965 u84 84),(R (R Z4772 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2025 u104 104),(R Z5571 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),(R Z7006 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,Z7846,(R u1 Z200 1)⟩,⟨Z1295,(R Z5008 u76 76),Z1295,Z1295⟩,⟨Z2248,(R Z5869 u124 124),Z2248,Z2248⟩,⟨(R u127 Z3057 127),Z7163,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z491,Z4180,Z491,Z491⟩,⟨Z1452,(R Z5177 u106 106),Z1452,Z1452⟩,⟨(R (R Z2395 u102 102) u106 106),Z6586,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3233 63),(R Z7322 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z710,Z4484,Z710,Z710⟩,⟨Z1797,(R (R Z5274 u20 20) u84 84),Z1797,Z1797⟩,⟨Z2594,(R (R Z6865 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3439,Z7665,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7764 u98 98),(R u65 Z32 65)⟩,⟨Z1141,Z4855,Z1141,Z1141⟩,⟨(R Z2134 u106 106),(R Z5689 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2886,(R Z7032 u70 70),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z309 15),Z4000,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1324,(R (R Z5052 u76 76) u124 124),Z1324,Z1324⟩,⟨(R (R Z2289 u106 106) u124 124),Z6026,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3094,(R Z7223 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4216 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1501,(R (R Z5218 u20 20) u84 84),Z1501,Z1501⟩,⟨(R Z2476 u40 40),Z6658,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3260 127),(R (R Z7434 u94 94) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4628,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1828,(R (R Z5299 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2658,(R Z6896 u70 70),Z2658,Z2658⟩,⟨Z3496,(R (R Z7688 u94 94) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R (R Z7800 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2151,Z5747,Z2151,Z2151⟩,⟨(R u113 Z2947 113),(R (R Z7111 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4068 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1371,Z5088,Z1371,Z1371⟩,⟨Z2339,Z6314,Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z591,(R (R Z4244 u20 20) u84 84),Z591,Z591⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5235 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6755 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R Z7587 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4674,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,Z5426,Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z6959 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3555,(R Z7711 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z146,Z3832,(R (R Z7825 u40 40) u104 104),Z146⟩,⟨Z1267,(R Z4967 u76 76),Z1267,Z1267⟩,⟨Z2223,(R Z5784 u124 124),Z2223,Z2223⟩,⟨Z2989,(R Z7135 u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4123 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R Z5136 u124 124),Z1400,Z1400⟩,⟨(R u38 Z2357 38),(R (R Z6494 u94 94) u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3202,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z660 79),Z4404,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5256 u20 20) u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6839 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3375,(R Z7642 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4728,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1933 38),(R Z5535 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2775 u22 22),(R (R Z6986 u70 70) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3617,(R Z7731 u94 94),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R (R (R Z7752 u40 40) u98 98) u104 104),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4778 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2083,Z5581,Z2083,Z2083⟩,⟨(R u127 Z2850 127),(R Z7015 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1299,(R Z5015 u76 76),Z1299,Z1299⟩,⟨Z2252,Z5978,Z2252,Z2252⟩,⟨(R Z3068 u124 124),Z7171,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4198 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1465,(R Z5188 u124 124),Z1465,Z1465⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6601 u40 40) u104 104),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3241 63),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4500,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1809,(R (R Z5286 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u113 Z2621 113),Z6873,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R (R Z7670 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R Z7768 u98 98),(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),(R Z4885 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,(R Z5707 u124 124),Z2139,Z2139⟩,⟨(R u88 Z2900 88),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z334 79),Z4018,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1337 u94 94),(R (R Z5060 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6130 u98 98),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3124,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1507,(R (R Z5222 u20 20) u84 84),Z1507,Z1507⟩,⟨Z2492,(R (R Z6720 u70 70) u94 94),Z2492,Z2492⟩,⟨(R u63 Z3265 63),(R (R Z7468 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4644 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1838,(R (R Z5303 u20 20) u84 84),Z1838,Z1838⟩,⟨(R Z2671 u20 20),(R (R (R Z6906 u70 70) u82 82) u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3505,(R (R Z7692 u94 94) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,Z7804,(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2155,(R Z5752 u124 124),Z2155,Z2155⟩,⟨(R u113 Z2956 113),(R (R Z7118 u94 94) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4080 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1381,Z5107,Z1381,Z1381⟩,⟨Z2344,(R Z6410 u98 98),Z2344,Z2344⟩,⟨Z3175,(R (R Z7251 u82 82) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4248 u20 20) u84 84) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5241 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6819 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z7608,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z768 15),(R Z4688 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1897,(R Z5462 u124 124),Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R (R Z6972 u70 70) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,(R (R (R Z7715 u40 40) u94 94) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3854,(R (R Z7829 u40 40) u104 104),(R Z164 u20 20)⟩,⟨Z1282,(R Z4974 u76 76),Z1282,Z1282⟩,⟨Z2235,(R Z5839 u106 106),Z2235,Z2235⟩,⟨Z3009,Z7150,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z5144,Z1407,Z1407⟩,⟨Z2361,(R Z6534 u98 98),Z2361,Z2361⟩,⟨Z3211,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z679,Z4422,Z679,Z679⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6844 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3394,(R Z7646 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z4738 u76 76),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u38 Z1943 38),(R Z5540 u124 124),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u86 Z2792 86),(R (R Z6990 u70 70) u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3632,(R Z7736 u98 98),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,(R Z7756 u98 98),(R u65 Z24 65)⟩,⟨(R u86 Z1052 86),(R (R (R Z4782 u20 20) u84 84) u124 124),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2105,Z5653,Z2105,Z2105⟩,⟨Z2860,(R (R (R Z7019 u40 40) u70 70) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R (R Z5036 u76 76) u106 106),Z1304,Z1304⟩,⟨Z2256,Z5998,Z2256,Z2256⟩,⟨Z3082,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z512,(R (R Z4203 u20 20) u84 84),Z512,Z512⟩,⟨Z1491,(R (R Z5209 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6635 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4530,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R (R Z5291 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2632 113),Z6882,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,Z7677,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R (R Z7780 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R u88 Z1159 88),(R Z4908 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2143,(R Z5715 u124 124),Z2143,Z2143⟩,⟨(R u49 Z2914 49),(R Z7058 u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4034,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,(R (R Z5065 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2319,(R Z6186 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3137 63),(R Z7235 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z579,(R (R Z4234 u20 20) u84 84),Z579,Z579⟩,⟨Z1516,(R (R Z5227 u20 20) u84 84),Z1516,Z1516⟩,⟨Z2503,(R Z6728 u70 70),Z2503,Z2503⟩,⟨(R u63 Z3269 63),Z7479,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4654 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1854,(R (R Z5307 u20 20) u84 84),Z1854,Z1854⟩,⟨Z2685,(R (R Z6914 u70 70) u82 82),Z2685,Z2685⟩,⟨Z3521,(R (R Z7696 u94 94) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,Z7817,(R u65 Z118 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2189,(R Z5771 u106 106),Z2189,Z2189⟩,⟨Z2966,(R Z7125 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),(R Z4100 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,Z5112,Z1389,Z1389⟩,⟨Z2349,Z6434,Z2349,Z2349⟩,⟨Z3194,(R (R Z7255 u82 82) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),Z4340,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1619,(R (R (R Z5245 u20 20) u84 84) u124 124),Z1619,Z1619⟩,⟨(R u113 Z2531 113),Z6826,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,Z7626,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z792 79),(R Z4704 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1919 u102 102),Z5516,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6977 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,(R Z7720 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3861,Z7833,(R (R Z188 u76 76) u84 84)⟩,⟨Z1287,(R Z4978 u76 76),Z1287,Z1287⟩,⟨Z2240,(R Z5846 u106 106),Z2240,Z2240⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7155 u40 40) u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z472,Z4160,Z472,Z472⟩,⟨Z1421,Z5153,Z1421,Z1421⟩,⟨(R u38 Z2365 38),(R Z6546 u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3220,(R Z7283 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z690,(R Z4444 u106 106),Z690,Z690⟩,⟨(R u38 Z1729 38),(R (R Z5265 u20 20) u84 84),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2548 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,(R Z7650 u98 98),Z3412,Z3412⟩⟩,⟨⟨Z917,(R (R Z4749 u76 76) u124 124),Z917,Z917⟩,⟨Z1977,Z5546,Z1977,Z1977⟩,⟨Z2806,(R (R (R (R Z6994 u40 40) u70 70) u98 98) u104 104),Z2806,Z2806⟩,⟨Z3641,(R Z7740 u98 98),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7760 u98 98),(R u65 Z28 65)⟩,⟨Z1075,(R Z4819 u106 106),Z1075,Z1075⟩,⟨Z2121,(R Z5665 u106 106),Z2121,Z2121⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7026 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3982 u20 20) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1308,(R (R Z5041 u76 76) u106 106),Z1308,Z1308⟩,⟨Z2260,Z6014,Z2260,Z2260⟩,⟨Z3087,(R (R Z7216 u82 82) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4210 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1495 u94 94),(R (R Z5214 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6643 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4548 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2636 113),(R (R Z6891 u70 70) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,Z7681,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,Z7795,(R u1 Z45 1)⟩,⟨Z1168,(R Z4917 u76 76),Z1168,Z1168⟩,⟨Z2147,(R Z5734 u106 106),Z2147,Z2147⟩,⟨(R u49 Z2932 49),(R Z7096 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,(R Z4044 u124 124),Z353,Z353⟩,⟨Z1364,(R (R Z5069 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2329,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z587,(R (R Z4240 u20 20) u84 84),Z587,Z587⟩,⟨(R Z1525 u22 22),(R (R Z5231 u20 20) u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2510 49),Z6742,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R (R Z7578 u94 94) u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4664 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5311 u20 20) u84 84),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R (R Z6925 u40 40) u70 70) u104 104),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3540,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R (R Z7821 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1260,(R Z4952 u76 76),Z1260,Z1260⟩,⟨Z2214,(R Z5777 u124 124),Z2214,Z2214⟩,⟨Z2979,(R Z7131 u98 98),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),(R Z4110 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5127,Z1394,Z1394⟩,⟨(R u38 Z2353 38),(R Z6450 u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3198,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),Z4356,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5251 u20 20) u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2535 113),(R Z6834 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3341,(R Z7638 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4714 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1929 38),(R Z5525 u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2745 113),(R Z6981 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z7726 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3868,Z7839,(R (R Z192 u76 76) u84 84)⟩,⟨Z1291,(R Z5001 u76 76),Z1291,Z1291⟩,⟨Z2244,(R (R Z5850 u106 106) u124 124),Z2244,Z2244⟩,⟨(R u63 Z3025 63),Z7159,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z480,Z4170,Z480,Z480⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5173 u106 106),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2377,Z6570,Z2377,Z2377⟩,⟨(R Z3227 u94 94),(R Z7290 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z695,Z4458,Z695,Z695⟩,⟨Z1787,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2568 113),Z6855,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3432,Z7657,Z3432,Z3432⟩⟩,⟨⟨(R Z941 u20 20),(R Z4761 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2016,(R Z5559 u106 106),Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R (R Z6998 u70 70) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,(R Z7744 u98 98),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R (R (R Z7749 u40 40) u98 98) u104 104),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R (R Z4773 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2027 u104 104),Z5574,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,Z7847,(R u1 Z201 1)⟩,⟨Z1296,(R (R Z5010 u76 76) u124 124),Z1296,Z1296⟩,⟨Z2249,(R Z5872 u124 124),Z2249,Z2249⟩,⟨(R u127 Z3061 127),Z7165,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z502,(R Z4184 u124 124),Z502,Z502⟩,⟨Z1455,Z5179,Z1455,Z1455⟩,⟨(R (R Z2396 u102 102) u106 106),Z6590,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4492,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1798,(R (R (R Z5275 u20 20) u84 84) u124 124),Z1798,Z1798⟩,⟨(R u49 Z2597 49),(R (R Z6866 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,(R (R Z7667 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R Z7765 u98 98),(R u65 Z34 65)⟩,⟨Z1142,(R Z4857 u124 124),Z1142,Z1142⟩,⟨Z2135,(R (R Z5691 u106 106) u124 124),Z2135,Z2135⟩,⟨(R u88 Z2889 88),(R Z7036 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z320 15),Z4002,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1330,(R (R Z5054 u76 76) u124 124),Z1330,Z1330⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6066 u70 70),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3095,(R Z7226 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4222 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,(R (R Z5219 u20 20) u84 84),Z1503,Z1503⟩,⟨Z2477,Z6702,Z2477,Z2477⟩,⟨(R u127 Z3261 127),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4632,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1832,(R (R Z5300 u20 20) u84 84),Z1832,Z1832⟩,⟨Z2664,(R Z6899 u70 70),Z2664,Z2664⟩,⟨Z3498,(R (R Z7689 u94 94) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R (R Z7801 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2152,(R Z5748 u124 124),Z2152,Z2152⟩,⟨(R u113 Z2952 113),Z7112,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4072 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1375,(R Z5095 u106 106),Z1375,Z1375⟩,⟨Z2340,(R (R Z6323 u40 40) u104 104),Z2340,Z2340⟩,⟨(R u127 Z3164 127),(R (R Z7248 u82 82) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,(R (R (R Z4245 u20 20) u84 84) u124 124),Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5236 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R (R (R Z7590 u40 40) u98 98) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4676,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1873 38),Z5427,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2707 49),(R (R Z6961 u70 70) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z148,Z3847,(R (R Z7826 u40 40) u104 104),Z148⟩,⟨Z1268,(R Z4968 u76 76),Z1268,Z1268⟩,⟨Z2224,(R Z5786 u124 124),Z2224,Z2224⟩,⟨Z2990,(R Z7136 u98 98),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4124 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5137,Z1401,Z1401⟩,⟨Z2358,(R Z6498 u94 94),Z2358,Z2358⟩,⟨Z3203,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z669,Z4406,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5257 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R (R (R Z6841 u40 40) u98 98) u104 104),Z2541,Z2541⟩,⟨Z3380,(R Z7643 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1934 38),Z5537,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2781,(R (R Z6987 u70 70) u94 94),Z2781,Z2781⟩,⟨Z3618,(R Z7733 u98 98),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R (R (R Z7753 u40 40) u98 98) u104 104),(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),(R (R Z4779 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2084,Z5583,Z2084,Z2084⟩,⟨(R u127 Z2852 127),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1301,(R Z5017 u76 76),Z1301,Z1301⟩,⟨Z2253,Z5982,Z2253,Z2253⟩,⟨Z3073,(R (R Z7177 u82 82) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4199 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1467,Z5189,Z1467,Z1467⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6603 u40 40) u104 104),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3245 63),(R (R (R Z7355 u40 40) u98 98) u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4502,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1812,(R (R Z5288 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2622 113),Z6875,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R (R Z7671 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R (R Z7777 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R Z1154 u24 24),(R Z4888 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2140,(R Z5710 u106 106),Z2140,Z2140⟩,⟨(R u88 Z2903 88),(R Z7047 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4024 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5061 u20 20) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6134,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3127 63),(R Z7232 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4229 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1510,(R (R Z5223 u20 20) u84 84),Z1510,Z1510⟩,⟨Z2493,(R (R Z6721 u70 70) u98 98),Z2493,Z2493⟩,⟨(R u63 Z3266 63),(R (R Z7470 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4648,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1843 u40 40),(R (R Z5304 u20 20) u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2672 u20 20),(R (R (R Z6907 u70 70) u82 82) u98 98),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3506,(R (R Z7693 u94 94) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7807,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2156,Z5767,Z2156,Z2156⟩,⟨(R u113 Z2958 113),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4092 u76 76),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1382,(R Z5108 u106 106),Z1382,Z1382⟩,⟨Z2345,Z6414,Z2345,Z2345⟩,⟨Z3177,(R (R Z7252 u82 82) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4250 u20 20) u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5242 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6820,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,(R (R Z7617 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z786 79),Z4694,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,Z5472,Z1911,Z1911⟩,⟨(R u113 Z2727 113),(R Z6974 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3577,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3858,(R (R Z7830 u40 40) u104 104),(R Z165 u20 20)⟩,⟨Z1283,(R Z4975 u76 76),Z1283,Z1283⟩,⟨Z2236,(R (R Z5841 u106 106) u124 124),Z2236,Z2236⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7152 u40 40) u104 104),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,⟨Z1410,(R Z5146 u124 124),Z1410,Z1410⟩,⟨(R u38 Z2362 38),(R (R (R Z6541 u40 40) u98 98) u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3214,(R Z7278 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z685,Z4426,Z685,Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5262 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6845 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,(R Z7647 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4740 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1944 38),Z5541,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u86 Z2794 86),(R (R Z6991 u70 70) u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3633,(R Z7737 u98 98),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R Z7757 u98 98),(R u65 Z25 65)⟩,⟨(R u86 Z1053 86),(R (R Z4783 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2107,(R Z5656 u106 106),Z2107,Z2107⟩,⟨Z2870,(R (R (R Z7020 u40 40) u70 70) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R Z244 u70 70),Z3886,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1305,(R (R Z5038 u76 76) u106 106),Z1305,Z1305⟩,⟨Z2257,(R (R Z6002 u40 40) u104 104),Z2257,Z2257⟩,⟨Z3084,(R Z7196 u82 82),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4206 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1492,(R (R Z5210 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6636 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4538,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2633 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,Z7678,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7781 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u88 Z1161 88),(R Z4910 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,Z5716,Z2144,Z2144⟩,⟨(R u49 Z2920 49),Z7062,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4036,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1355,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1355,Z1355⟩,⟨Z2326,(R (R Z6190 u82 82) u94 94),Z2326,Z2326⟩,⟨(R u63 Z3138 63),(R Z7236 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z580,(R (R Z4236 u20 20) u84 84),Z580,Z580⟩,⟨Z1519,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1519,Z1519⟩,⟨(R Z2504 u104 104),(R Z6731 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3270 63),(R Z7567 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4656 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1864,(R (R (R Z5308 u20 20) u84 84) u124 124),Z1864,Z1864⟩,⟨(R Z2694 u124 124),(R (R Z6915 u70 70) u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3524,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R (R Z7818 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1235,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1235,Z1235⟩,⟨Z2191,(R (R Z5772 u106 106) u124 124),Z2191,Z2191⟩,⟨Z2968,(R Z7127 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z415 1),(R Z4104 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,Z5114,Z1390,Z1390⟩,⟨(R u38 Z2350 38),Z6438,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3195,(R (R Z7256 u82 82) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R Z4344 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),(R (R Z5246 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2532 113),(R (R Z6829 u94 94) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,Z7629,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z793 79),Z4708,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1920 u102 102),Z5517,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6978 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,(R Z7722 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3863,Z7835,(R Z189 u76 76)⟩,⟨Z1288,(R Z4980 u76 76),Z1288,Z1288⟩,⟨Z2241,(R Z5847 u106 106),Z2241,Z2241⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z7156 u40 40) u104 104),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z474,(R Z4162 u106 106),Z474,Z474⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5155 u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u38 Z2366 38),(R Z6554 u98 98),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3224,(R Z7284 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z691,Z4452,Z691,Z691⟩,⟨(R u38 Z1730 38),(R (R (R Z5266 u20 20) u84 84) u124 124),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2549 49),Z6851,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3413,(R Z7651 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4751 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2001 u40 40),Z5547,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),(R (R Z6995 u70 70) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3642,(R (R (R Z7741 u40 40) u98 98) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R Z7761 u98 98),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4820,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2130 u106 106),(R Z5670 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7027 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z300,(R (R Z3984 u20 20) u84 84),Z300,Z300⟩,⟨Z1311,(R Z5043 u76 76),Z1311,Z1311⟩,⟨Z2261,Z6018,Z2261,Z2261⟩,⟨Z3091,(R (R Z7217 u82 82) u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4211 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1496 u94 94),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6646 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7381 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4550,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1822,(R (R (R (R Z5296 u20 20) u84 84) u106 106) u124 124),Z1822,Z1822⟩,⟨Z2645,(R Z6893 u70 70),Z2645,Z2645⟩,⟨Z3491,Z7683,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R (R Z7797 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z1174,(R (R Z4919 u76 76) u124 124),Z1174,Z1174⟩,⟨Z2148,(R (R Z5736 u106 106) u124 124),Z2148,Z2148⟩,⟨(R u113 Z2940 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,Z4048,Z354,Z354⟩,⟨Z1366,(R (R Z5070 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2330,(R Z6222 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R (R Z7243 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z588,(R (R Z4241 u20 20) u84 84),Z588,Z588⟩,⟨(R Z1526 u22 22),(R (R Z5232 u20 20) u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2511 49),Z6747,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4666 u106 106) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1868 u98 98),(R (R (R Z5312 u20 20) u84 84) u124 124),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6934 u70 70),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3542,(R Z7707 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R (R Z7822 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1262,(R Z4953 u76 76),Z1262,Z1262⟩,⟨Z2217,Z5778,Z2217,Z2217⟩,⟨Z2981,(R Z7132 u98 98),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z437 65),(R Z4112 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,Z5128,Z1395,Z1395⟩,⟨Z2354,(R Z6454 u98 98),Z2354,Z2354⟩,⟨Z3199,(R Z7268 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),Z4360,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1649 88),(R (R Z5252 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2536 113),(R Z6835 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,(R Z7639 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4716 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1930 38),Z5528,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2753,(R (R (R Z6982 u70 70) u94 94) u98 98),Z2753,Z2753⟩,⟨Z3614,(R Z7727 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3873,Z7841,(R (R Z193 u76 76) u84 84)⟩,⟨Z1292,(R Z5002 u76 76),Z1292,Z1292⟩,⟨Z2245,(R (R Z5852 u106 106) u124 124),Z2245,Z2245⟩,⟨(R u63 Z3031 63),Z7160,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z481,Z4172,Z481,Z481⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5174 u106 106),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2378,(R (R Z6574 u40 40) u104 104),Z2378,Z2378⟩,⟨(R Z3228 u94 94),(R Z7291 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z696,Z4460,Z696,Z696⟩,⟨Z1788,(R (R Z5271 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2569 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3433,(R (R Z7660 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z960,(R (R Z4769 u20 20) u84 84),Z960,Z960⟩,⟨Z2019,(R Z5566 u106 106),Z2019,Z2019⟩,⟨(R u63 Z2826 63),(R (R Z6999 u70 70) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,(R Z7745 u98 98),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R (R (R Z7750 u40 40) u98 98) u104 104),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R Z4774 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2028 u104 104),Z5576,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),(R Z7012 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3879,Z7850,(R u1 Z211 1)⟩,⟨Z1297,(R Z5011 u76 76),Z1297,Z1297⟩,⟨Z2250,Z5919,Z2250,Z2250⟩,⟨(R u127 Z3062 127),Z7166,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4188,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1456,Z5183,Z1456,Z1456⟩,⟨(R Z2397 u106 106),Z6591,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3237 63),Z7338,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4496,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1799,(R (R Z5276 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2598 49),(R (R Z6867 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R (R Z7668 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7766 u98 98),Z35⟩,⟨(R Z1150 u24 24),(R Z4861 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2137,(R Z5692 u106 106),Z2137,Z2137⟩,⟨(R u88 Z2892 88),(R Z7041 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z328 79),Z4004,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5058 u20 20) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z6075 u40 40) u70 70) u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3096,(R (R Z7227 u82 82) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4225 u20 20) u84 84) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,(R (R (R Z5220 u20 20) u84 84) u124 124),Z1504,Z1504⟩,⟨(R Z2478 u40 40),(R Z6713 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3263 127),(R (R (R Z7446 u40 40) u98 98) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4636,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1833,(R (R (R Z5301 u20 20) u84 84) u124 124),Z1833,Z1833⟩,⟨(R Z2669 u20 20),(R Z6900 u70 70),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3500,(R (R (R (R Z7690 u40 40) u94 94) u98 98) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R (R Z7802 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u88 Z1216 88),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2153,Z5749,Z2153,Z2153⟩,⟨(R u113 Z2953 113),Z7113,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4076 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1376,Z5103,Z1376,Z1376⟩,⟨Z2342,Z6338,Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R (R Z7249 u82 82) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4246 u20 20) u84 84) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5237 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6761 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),(R Z7593 u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4680,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1874 38),Z5432,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2713 49),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3566,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z152,Z3848,(R (R Z7827 u40 40) u104 104),Z152⟩,⟨Z1271,(R Z4969 u76 76),Z1271,Z1271⟩,⟨Z2225,(R Z5788 u124 124),Z2225,Z2225⟩,⟨Z2991,(R (R Z7138 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),Z4132,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z5138,Z1404,Z1404⟩,⟨(R u38 Z2359 38),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3208,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z671,Z4410,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5258 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6842 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,(R Z7644 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1941 38),Z5538,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u86 Z2783 86),(R (R Z6988 u70 70) u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3619,(R (R (R Z7734 u40 40) u98 98) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,(R Z7754 u98 98),(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),(R (R Z4780 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2087,Z5585,Z2087,Z2087⟩,⟨Z2855,(R (R (R Z7017 u40 40) u70 70) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1302,(R (R Z5019 u76 76) u124 124),Z1302,Z1302⟩,⟨Z2254,(R Z5990 u98 98),Z2254,Z2254⟩,⟨Z3075,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4201 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1470,(R Z5192 u124 124),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6618,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7356 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4504,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1813,(R (R Z5289 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u113 Z2623 113),Z6877,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R (R Z7672 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R (R Z7778 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u88 Z1156 88),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2141,Z5713,Z2141,Z2141⟩,⟨(R Z2906 u104 104),(R Z7048 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z340 79),Z4028,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5062 u20 20) u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2317,(R (R Z6143 u40 40) u104 104),Z2317,Z2317⟩,⟨(R u63 Z3128 63),(R Z7233 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z568,(R (R Z4230 u20 20) u84 84),Z568,Z568⟩,⟨Z1512,(R (R Z5224 u20 20) u84 84),Z1512,Z1512⟩,⟨(R Z2501 u104 104),(R Z6722 u70 70),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3267 63),(R (R Z7471 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4650 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1852,(R (R (R Z5305 u20 20) u84 84) u124 124),Z1852,Z1852⟩,⟨(R Z2673 u20 20),(R (R Z6909 u70 70) u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3517,(R (R Z7694 u94 94) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,Z7811,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2159,(R Z5768 u106 106),Z2159,Z2159⟩,⟨Z2961,(R Z7123 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4096 u76 76) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,Z5109,Z1383,Z1383⟩,⟨Z2347,(R (R Z6423 u40 40) u104 104),Z2347,Z2347⟩,⟨Z3184,(R (R Z7253 u82 82) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4252 u20 20) u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5243 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7619,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z787 79),Z4696,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1912,Z5510,Z1912,Z1912⟩,⟨(R u113 Z2731 113),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3579,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z174,Z3859,(R (R Z7831 u40 40) u104 104),Z174⟩,⟨Z1285,(R Z4976 u76 76),Z1285,Z1285⟩,⟨Z2237,(R Z5842 u106 106),Z2237,Z2237⟩,⟨(R Z3013 u124 124),(R (R Z7153 u40 40) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z463,Z4146,Z463,Z463⟩,⟨Z1413,Z5147,Z1413,Z1413⟩,⟨(R u38 Z2363 38),(R (R (R Z6542 u40 40) u98 98) u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3215,(R Z7279 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z688,Z4428,Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5263 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6846 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R Z7648 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4744 u76 76) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5543,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u86 Z2797 86),(R (R Z6992 u70 70) u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3637,(R Z7738 u98 98),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R Z7758 u98 98),(R u65 Z26 65)⟩,⟨(R u86 Z1057 86),Z4815,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2108,Z5659,Z2108,Z2108⟩,⟨(R Z2880 u40 40),(R (R (R Z7021 u40 40) u70 70) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u38 Z260 38),Z3978,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1306,(R (R Z5039 u76 76) u106 106),Z1306,Z1306⟩,⟨Z2258,(R (R Z6003 u40 40) u104 104),Z2258,Z2258⟩,⟨Z3085,(R Z7201 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4208 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1493,(R (R Z5211 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6639 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7378 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4542,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2634 113),(R Z6889 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,Z7679,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z7788,(R u1 Z43 1)⟩,⟨(R u88 Z1162 88),(R Z4911 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,(R Z5732 u106 106),Z2145,Z2145⟩,⟨(R u49 Z2921 49),Z7067,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4038,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1356,(R (R Z5067 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2327,(R (R Z6194 u82 82) u98 98),Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z7237 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z585,(R (R Z4238 u20 20) u84 84),Z585,Z585⟩,⟨(R Z1521 u22 22),(R (R Z5229 u20 20) u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2505 u104 104),(R Z6738 u98 98),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3271 63),(R (R Z7571 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z758,(R Z4658 u106 106),Z758,Z758⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5309 u20 20) u84 84),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6916 u70 70) u82 82),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3536,(R Z7699 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R (R Z7819 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1257,(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),Z1257,Z1257⟩,⟨Z2210,(R Z5773 u106 106),Z2210,Z2210⟩,⟨Z2977,(R Z7129 u98 98),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z420 1),(R Z4106 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1392,Z5116,Z1392,Z1392⟩,⟨Z2351,Z6442,Z2351,Z2351⟩,⟨Z3196,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),Z4348,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,(R (R Z5247 u20 20) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2533 113),(R Z6830 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,(R (R Z7633 u94 94) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z794 79),Z4710,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1922 u102 102),(R Z5519 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6979 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3601,(R Z7723 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3864,Z7836,(R Z190 u84 84)⟩,⟨Z1289,(R (R Z4989 u76 76) u124 124),Z1289,Z1289⟩,⟨Z2242,(R (R Z5848 u106 106) u124 124),Z2242,Z2242⟩,⟨Z3018,(R (R Z7157 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z475,(R Z4164 u106 106),Z475,Z475⟩,⟨(R (R Z1442 u84 84) u124 124),Z5156,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2367,(R Z6558 u98 98),Z2367,Z2367⟩,⟨(R Z3225 u94 94),(R Z7286 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z693,Z4454,Z693,Z693⟩,⟨Z1736,(R (R Z5267 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2550 49),Z6853,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,(R (R Z7653 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z939 u20 20),Z4754,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2002 u40 40),Z5548,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),(R (R Z6996 u70 70) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3644,(R Z7742 u98 98),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,(R Z7762 u98 98),(R u65 Z30 65)⟩,⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),Z4827,(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94)⟩,⟨(R Z2131 u106 106),Z5671,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7029 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3996,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1317,(R (R Z5045 u76 76) u124 124),Z1317,Z1317⟩,⟨Z2262,Z6019,Z2262,Z2262⟩,⟨Z3092,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4212 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1497 u94 94),(R (R Z5216 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,(R (R Z6647 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z7387,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4580,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1826,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1826,Z1826⟩,⟨Z2647,(R (R (R Z6894 u40 40) u70 70) u104 104),Z2647,Z2647⟩,⟨Z3493,Z7684,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z3763,(R (R Z7798 u40 40) u104 104),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z1181,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1181,Z1181⟩,⟨Z2149,(R Z5737 u106 106),Z2149,Z2149⟩,⟨(R u113 Z2943 113),(R Z7107 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4052 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1369,(R (R (R Z5071 u20 20) u84 84) u124 124),Z1369,Z1369⟩,⟨Z2331,(R (R Z6266 u40 40) u104 104),Z2331,Z2331⟩,⟨(R u127 Z3154 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z589,(R (R Z4242 u20 20) u84 84),Z589,Z589⟩,⟨Z1553,(R (R (R Z5233 u20 20) u84 84) u124 124),Z1553,Z1553⟩,⟨(R u49 Z2514 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z7583 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4668 u106 106) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1869 u104 104),Z5420,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6936 u70 70) u98 98),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3543,(R Z7708 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R (R Z7823 u40 40) u104 104),Z139⟩,⟨Z1264,(R Z4955 u76 76),Z1264,Z1264⟩,⟨Z2218,Z5782,Z2218,Z2218⟩,⟨Z2984,(R Z7133 u98 98),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4116 u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,(R Z5131 u106 106),Z1397,Z1397⟩,⟨Z2355,(R (R Z6466 u40 40) u104 104),Z2355,Z2355⟩,⟨Z3200,(R Z7270 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),Z4372,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1650 88),(R (R Z5254 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2537 113),(R Z6836 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,(R Z7640 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4722 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1931 38),Z5531,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2756 38),(R (R Z6984 u70 70) u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3615,(R Z7728 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3874,Z7844,Z194⟩,⟨Z1293,(R (R Z5005 u76 76) u106 106),Z1293,Z1293⟩,⟨Z2246,(R Z5858 u124 124),Z2246,Z2246⟩,⟨(R u63 Z3037 63),Z7161,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z483,Z4174,Z483,Z483⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5175 u106 106),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2384,(R (R Z6575 u40 40) u104 104),Z2384,Z2384⟩,⟨(R Z3229 u94 94),(R Z7292 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z697,(R Z4464 u124 124),Z697,Z697⟩,⟨Z1789,(R (R Z5272 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2572 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,Z7662,Z3434,Z3434⟩⟩,⟨⟨Z961,(R (R Z4770 u20 20) u84 84),Z961,Z961⟩,⟨Z2022,(R Z5568 u106 106),Z2022,Z2022⟩,⟨(R u127 Z2834 127),(R (R Z7000 u70 70) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3672,(R Z7746 u98 98),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33611 ok33611)
