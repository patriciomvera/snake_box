import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s26084 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 1026927930309902400) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 9371954901322555981888) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241449) (lf 122056126218266) (lf 15638241449) (lf 15638241449))) (node (node (lf 148437156880390) (lf 3539327) (lf 148437156880390) (lf 148437156880390)) (node (lf 59926403964965) (lf 125353654714468) (lf 59926403964965) (lf 59926403964965)) (node (lf 122610110881943) (lf 974928) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 127555160834096) (lf 2023635) (lf 2023635))) (node (node (lf 84628054252200188107210760) (lf 878307491057238046) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12148056213) (lf 9371729701549977747484) (lf 12148056213) (lf 12148056213)) (node (lf 1810525) (lf 972858889278226444) (lf 1810525) (lf 1810525)) (lf 14020102025499227619436)) (node (node (lf 88521357615247) (lf 136352529055788) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592303) (lf 9150611973642008690728) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564909216) (lf 9530114062) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227925))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 15503532199) (lf 1026930679290298440) (lf 15503532199) (lf 15503532199)) (node (lf 1053962173398139018) (lf 963886876812034132) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 16846250155) (lf 118757993938976) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 900827138058944536) (lf 10403094675) (lf 10403094675)) (node (lf 105015240155307) (lf 9150287705672744402968) (lf 105015240155307) (lf 105015240155307)) (node (lf 53332287348809) (lf 738665108095467528) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852433461) (lf 130855172161606) (lf 7852433461) (lf 7852433461))) (node (node (lf 7969822190145161576596) (lf 1144001176099864606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2023591) (lf 963856090486456348) (lf 2023591) (lf 2023591)) (node (lf 1576329145255452758) (lf 1153009474127265804) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 9445881518900173848766)) (node (node (lf 18144022470681) (lf 1008913530592428078) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 1116998268757737516) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132901) (lf 9445426601454356086804) (lf 130307766132901) (lf 130307766132901)) (lf 3211553))) (node (node (node (lf 4764803079) (lf 3408231) (lf 4764803079) (lf 4764803079)) (node (lf 89464347826474012186542088) (lf 1117009265149542484) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14698586323) (lf 9150621013826612281444) (lf 14698586323) (lf 14698586323)) (node (lf 17114718415) (lf 8117360116132747804708) (lf 17114718415) (lf 17114718415))) (node (node (lf 99516339658901) (lf 756690508633669660) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 8264852999531353325596) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 84671522357256) (lf 136903762043093) (lf 136903762043093)) (node (lf 2039929) (lf 130857453863016) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 963862688562855976) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 1116979577059901470) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 14496235532) (lf 1843297) (lf 1843297)) (lf 17249067233)) (node (node (lf 106113677910169) (lf 1026919680415924276) (lf 106113677910169) (lf 106113677910169)) (node (lf 17248559265) (lf 1008923970718318636) (lf 17248559265) (lf 17248559265)) (node (lf 128108608413863) (lf 108861583835156) (lf 128108608413863) (lf 128108608413863)) (lf 3178801))) (node (node (node (lf 9740205152083657170950) (lf 3424633) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8560118009301034123400) (lf 1144031962425442390) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 134705007206549) (lf 738671710735466516) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753462198504) (lf 120957688315946) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10268893331) (lf 963877533110681628) (lf 10268893331) (lf 10268893331)) (node (lf 1450153) (lf 864776894657429532) (lf 1450153) (lf 1450153)) (node (lf 136904298930329) (lf 127552476479496) (lf 136904298930329) (lf 136904298930329)) (lf 9445854497302812229816)) (node (node (lf 121506572230805) (lf 98965375057964) (lf 121506572230805) (lf 121506572230805)) (node (lf 16845856939) (lf 783718702461075496) (lf 16845856939) (lf 16845856939)) (node (lf 53332287299617) (lf 1153043558988234764) (lf 53332287299617) (lf 53332287299617)) (lf 3178761)) (node (node (lf 11476967587) (lf 1008908580441292858) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 9371846805035894243374) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 7305631313796454940698) (lf 66527500738601) (lf 66527500738601)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 1026919682362613922) (lf 1116999922857476160) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 127556839325832) (lf 954873080487510088) (lf 127556839325832) (lf 127556839325832)) (node (lf 16712016041) (lf 1153006175592775706) (lf 16712016041) (lf 16712016041))) (node (node (lf 10805698697) (lf 711652313336627224) (lf 10805698697) (lf 10805698697)) (node (lf 59926672416781) (lf 1117019160754192486) (lf 59926672416781) (lf 59926672416781)) (node (lf 118211661586583) (lf 16577790056) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 891809488611885104) (lf 1859795) (lf 1859795))) (node (node (lf 119307817394327) (lf 963857191004717086) (lf 119307817394327) (lf 119307817394327)) (node (lf 466967) (lf 9371783744745506291740) (lf 466967) (lf 466967)) (node (lf 68725718556701) (lf 720660604922314764) (lf 68725718556701) (lf 68725718556701)) (lf 70927023726687)) (node (node (lf 105014166282383) (lf 139651063988268) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 1144006672785571880) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 129751902421006) (lf 15504023779) (lf 15504023779)) (lf 3408153))) (node (node (node (lf 1597603) (lf 3211615) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 1117002671837872200) (lf 15503581351) (lf 15503581351)) (node (lf 761869) (lf 9150611997831264501844) (lf 761869) (lf 761869)) (node (lf 7315693613) (lf 1044923081460154400) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 1008913529116033048) (lf 14161240211) (lf 14161240211)) (node (lf 96218744414351) (lf 9150485864056349065240) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106505241) (lf 1044909887320064008) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443547861) (lf 14898937936) (lf 16443547861) (lf 16443547861))) (node (node (lf 1270031589472165906) (lf 783718703467708456) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 3825639465) (lf 1008892086760243228) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 990882084149297164) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841377)) (node (node (lf 53328528793625) (lf 1116988374428614702) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862583857) (lf 963880277192015916) (lf 70922862583857) (lf 70922862583857)) (node (lf 1062977070778040484) (lf 8117288049742616723476) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3375401))) (node (node (node (lf 9597689991) (lf 3162479) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 1144030862913814612) (lf 128104447402149) (lf 128104447402149)) (node (lf 14698569875) (lf 666607519627640840) (lf 14698569875) (lf 14698569875)) (node (lf 140203773452463) (lf 122056797306916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 783712106397941788) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416605737) (lf 6862945485923151052828) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622509721) (lf 8117288043145546956808) (lf 123709622509721) (lf 123709622509721)) (node (lf 113643749955258445950943320) (lf 999917870841004112) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51129237069837) (lf 1026913083346157608) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416524441) (lf 8264979101420431556638) (lf 12416524441) (lf 12416524441)) (node (lf 53332690018385) (lf 15838576652) (lf 53332690018385) (lf 53332690018385)) (lf 17249018049)) (node (node (lf 10805813401) (lf 1116991672963498036) (lf 10805813401) (lf 10805813401)) (node (lf 1859779) (lf 123153624596524) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394278) (lf 891794095449096212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375413))) (node (node (node (lf 10268778629) (lf 3539321) (lf 10268778629) (lf 10268778629)) (node (lf 1342097980676988962) (lf 1035951068926492768) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1098999269653364884) (lf 1112510064977739808) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753462165680) (lf 8560181056392919564330) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 10671546515) (lf 1035935127148740636) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 1116978477548273692) (lf 1482931) (lf 1482931)) (node (lf 9150593986187843240088) (lf 8560181037701221892104) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 8523849851)) (node (node (lf 14832378013) (lf 105562444922924) (lf 14832378013) (lf 14832378013)) (node (lf 12953542837) (lf 9150449844055423057960) (lf 12953542837) (lf 12953542837)) (node (lf 123710025212121) (lf 8117234003248553295886) (lf 123710025212121) (lf 123710025212121)) (lf 3178765)) (node (node (lf 15235113123) (lf 102263910531130) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 9150611976940543574062) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 738675006653104154) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (node (lf 1026919682362613892) (lf 1144021520621748288) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1794255) (lf 1008916276016054344) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 8117306070738196004896) (lf 16040960235) (lf 16040960235))) (node (node (lf 96767761825928) (lf 107212584615960) (lf 96767761825928) (lf 96767761825928)) (node (lf 26941189349391) (lf 1144040758518464614) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076770979996205891734) (lf 1112510067527876678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131109) (lf 1044931877553176624) (lf 8121131109) (lf 8121131109))) (node (node (lf 119307817394325) (lf 1026907585788018718) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564857) (lf 900805695703154716) (lf 1564857) (lf 1564857)) (node (lf 123160135155868) (lf 990876586591076364) (lf 123160135155868) (lf 123160135155868)) (lf 141304358756543)) (node (node (lf 122608365592719) (lf 878307492130979886) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 954865381221548076) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 6493947549655459119124) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162395))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 1144024269602144328) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165199) (lf 9150593984532266614870) (lf 13893165199) (lf 13893165199)) (node (lf 69826438291503) (lf 8707854082677108604960) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 1035935126880305176) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403384938639) (lf 8265105198911463276568) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426865737) (lf 5682263782215928414216) (lf 66526426865737) (lf 66526426865737)) (node (lf 991351) (lf 17180917840) (lf 991351) (lf 991351))) (node (node (lf 102815008792731) (lf 837761898996252712) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 9150620974244193681436) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612375) (lf 999892582073188364) (lf 140202699612375) (lf 140202699612375)) (lf 70927023611969)) (node (node (lf 53330676293661) (lf 1144021519413788718) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806492703664705568816) (lf 109959484866604) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1892455) (lf 8191093040436098662420) (lf 1892455) (lf 1892455)) (lf 3506473))) (node (node (node (lf 13355835527) (lf 3309935) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 1026938372113596502) (lf 101716168319113) (lf 101716168319113)) (node (lf 12544308438262711230546) (lf 417804) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16040960177) (lf 1071946878650286116) (lf 16040960177) (lf 16040960177))) (node (node (lf 7822230218758660702340) (lf 878304192388087836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369129474381414440) (lf 8264898035527627112476) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 123709622493385) (lf 8707601867903835865096) (lf 123709622493385) (lf 123709622493385)) (node (lf 113643749955258445145505848) (lf 1044957166320730192) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237020685) (lf 1116985075893731368) (lf 51129237020685) (lf 51129237020685)) (node (lf 1531963) (lf 9371954882630858309662) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 122052099571724) (lf 53332689952801) (lf 53332689952801)) (lf 3260675)) (node (node (lf 123708011454621) (lf 1144013270727770164) (lf 123708011454621) (lf 123708011454621)) (node (lf 1468229559387750471) (lf 1144039658134208556) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1908841) (lf 8191345242015231868948) (lf 1908841) (lf 1908841)) (lf 3506485))) (node (node (node (lf 13490266249) (lf 3391869) (lf 13490266249) (lf 13490266249)) (node (lf 1053937981793255562) (lf 123154631458912) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 52232641470535) (lf 11811577904) (lf 52232641470535) (lf 52232641470535)) (node (lf 111830139851395718072385586) (lf 8191327239711350259754) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 107212853706780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 7379481341585722294300) (lf 1482805) (lf 1482805)) (node (lf 14832853203) (lf 8560280116893024223240) (lf 14832853203) (lf 14832853203)) (lf 17114816731)) (node (node (lf 18144022454295) (lf 116557561364524) (lf 18144022454295) (lf 18144022454295)) (node (lf 105565599989916) (lf 8486403086197690269736) (lf 105565599989916) (lf 105565599989916)) (node (lf 123710025179297) (lf 8560009904213916385294) (lf 123710025179297) (lf 123710025179297)) (lf 3293453)) (node (node (lf 55528357437477) (lf 900827140743299136) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333810761) (lf 8412724206189379584058) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608659657) (lf 96767358402586) (lf 128108608659657) (lf 128108608659657)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 963880284506996808) (lf 6912598055) (lf 6912598055)) (node (lf 1925315) (lf 9150620998433449492552) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 8560054950105794822176) (lf 16040943843) (lf 16040943843))) (node (node (lf 11812470920) (lf 878300893584719896) (lf 11812470920) (lf 11812470920)) (node (lf 61026049777679) (lf 1144050654123114616) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287348821) (lf 1112516666074136668) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566549) (lf 120959567364166) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715631349897) (lf 1116979578335592478) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564839) (lf 9150539909450900865052) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 10737680396) (lf 69825498701911) (lf 69825498701911)) (lf 140203773386943)) (node (node (lf 8191210140627843104910) (lf 954870335063883822) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 1116994970222805036) (lf 17114341567) (lf 17114341567)) (node (lf 13134604255219359170596) (lf 7969687075554907602964) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 1026937272601968724) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998018190) (lf 1035951067919859808) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1648386740300070958) (lf 765702101975515172) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 83418980840616371454885892) (lf 107212585271320) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781442908838841073806) (lf 6198817663272125448220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526963769369) (lf 666607517010395144) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040055) (lf 122060555403356) (lf 2040055) (lf 2040055))) (node (node (lf 8043618171440365453450) (lf 900812293779554344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639513) (lf 756691601769955358) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194654) (lf 999895880608120844) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926620958785)) (node (node (lf 10625756967207516225560) (lf 900827139937992756) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17248559295) (lf 1026937269984591916) (lf 17248559295) (lf 17248559295)) (node (lf 131407277777123) (lf 8560054943508725055508) (lf 131407277777123) (lf 131407277777123)) (lf 3309867))) (node (node (node (lf 40134926082057) (lf 3391859) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 1117010364661170262) (lf 128104984289417) (lf 128104984289417)) (node (lf 121510599237843) (lf 135802974158860) (lf 121510599237843) (lf 121510599237843)) (node (lf 17248919785) (lf 792726998274670634) (lf 17248919785) (lf 17248919785))) (node (node (lf 2080579607) (lf 900827138327379996) (lf 2080579607) (lf 2080579607)) (node (lf 12953460911) (lf 756690507627036700) (lf 12953460911) (lf 12953460911)) (node (lf 119311307448473) (lf 108860778528776) (lf 119311307448473) (lf 119311307448473)) (node (lf 141303956185305) (lf 9445732883612413182040) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521223397525) (lf 1144006673658003496) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751532957909018) (lf 1026913080728453160) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010313297) (lf 1044956066809085964) (lf 70925010313297) (lf 70925010313297)) (lf 3482023)) (node (node (lf 15101075617) (lf 900822189384204346) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489772093634) (lf 8412553062806469427246) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500755017) (lf 9445723839029763080212) (lf 66527500755017) (lf 66527500755017)) (lf 3424567))) (node (node (node (lf 1400971) (lf 3359103) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 1035953267949748324) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215052822) (lf 1112497971423395888) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007251) (lf 108863462883376) (lf 2007251) (lf 2007251))) (node (node (lf 48929945329673) (lf 878294296917508126) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568007182266614972436) (lf 8412499009715336232988) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846151899) (lf 720657306387382284) (lf 16846151899) (lf 16846151899)) (lf 70926889607277)) (node (node (lf 52229017165839) (lf 125353654517804) (lf 52229017165839) (lf 52229017165839)) (node (lf 12483723420) (lf 8412724196293774934056) (lf 12483723420) (lf 12483723420)) (node (lf 141302345441441) (lf 96766553096206) (lf 141302345441441) (lf 141302345441441)) (lf 3260687)) (node (node (lf 88255274414891845003001860) (lf 963877535526600768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12101532535098593321030) (lf 900825486912454720) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15638257833) (lf 8707655920994969059354) (lf 15638257833) (lf 15638257833)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 125905424130181) (lf 1035933476740448320) (lf 125905424130181) (lf 125905424130181)) (node (lf 128107668906121) (lf 1116998269026631744) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899593) (lf 127553684439066) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 148437157003279) (lf 3309953) (lf 148437157003279) (lf 148437157003279)) (node (lf 59926403964941) (lf 125357412810852) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441649815) (lf 2023504) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 129754184122416) (lf 2056419) (lf 2056419))) (node (node (lf 84628054252200188107194376) (lf 900806796221415454) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16443154597) (lf 8264979100320919928860) (lf 16443154597) (lf 16443154597)) (node (lf 68725987057749) (lf 990873288056143884) (lf 68725987057749) (lf 68725987057749)) (lf 14020102025499227619420)) (node (node (lf 105014166282395) (lf 9329147948) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 1026913082339524648) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214430691488) (lf 120955809267726) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3277077))) (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 11745419427) (lf 1035937874786959432) (lf 11745419427) (lf 11745419427)) (node (lf 761937) (lf 8412724220483030745172) (lf 761937) (lf 761937)) (node (lf 1941613) (lf 120957017227296) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 954846693215076376) (lf 14161191059) (lf 14161191059)) (node (lf 97318524510351) (lf 9371648634557661675544) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526963769431) (lf 792708304429219848) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 140750776959046) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969822190145161576584) (lf 1144021518340046878) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653869361316282518) (lf 9371909845535072895004) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1576312652513853470) (lf 792723697592205324) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 9408965512754617893054)) (node (node (lf 35736342749213) (lf 1026916381881040942) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325167) (lf 105561438289964) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644005) (lf 87970862596116) (lf 134705812644005) (lf 134705812644005)) (lf 3277089))) (node (node (node (lf 1543626759) (lf 3457383) (lf 1543626759) (lf 1543626759)) (node (lf 89464347826477860678582280) (lf 1117009268907638868) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14295916691) (lf 1117018060235931748) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 108862657576996) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108525703317) (lf 878294296783290396) (lf 117108525703317) (lf 117108525703317)) (node (lf 26941189365801) (lf 9371657643955939688476) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441764505) (lf 8117261021547782684680) (lf 119311441764505) (lf 119311441764505)) (node (lf 70926621122665) (lf 130857722298476) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51129505521691) (lf 963877533915988008) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 86869740453918) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051161) (lf 14764703756) (lf 53332690051161) (lf 53332690051161)) (lf 17249067201)) (node (node (lf 12953329823) (lf 1026927929504596020) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933327044768) (lf 1117010363385823276) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526599) (lf 9932767252) (lf 131407143526599) (lf 131407143526599)) (lf 3211569))) (node (node (node (lf 9740205152083657170948) (lf 3449251) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8560118009301034107016) (lf 1144031966183538774) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1098999269854716114) (lf 1112510064172433428) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153052362330144944) (lf 127554758180906) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10671562903) (lf 1008892087766876188) (lf 10671562903) (lf 10671562903)) (node (lf 1581233) (lf 900805692213264412) (lf 1581233) (lf 1581233)) (node (lf 136903761928345) (lf 130851011411976) (lf 136903761928345) (lf 136903761928345)) (lf 9187586568371679461560)) (node (node (lf 14832345243) (lf 107214463729708) (lf 14832345243) (lf 14832345243)) (node (lf 16845856923) (lf 8412553059507934543912) (lf 16845856923) (lf 16845856923)) (node (lf 70925010280481) (lf 5682263785514463297550) (lf 70925010280481) (lf 70925010280481)) (lf 3211529)) (node (node (lf 15235063971) (lf 1008913531397734458) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 954858786836348974) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 8117288053041151606810) (lf 57731139051561) (lf 57731139051561)) (lf 3391803)))) (node (node (node (node (lf 1161947396767268868) (lf 3178833) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 1026913085091496068) (lf 105562445414464) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1044953874296258696) (lf 8265105225299742343240) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638012073) (lf 8191345245313766752282) (lf 15638012073) (lf 15638012073))) (node (node (lf 11879440521) (lf 756688309610414104) (lf 11879440521) (lf 11879440521)) (node (lf 59926403915789) (lf 1117019164512288870) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609976533143) (lf 16577839214) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 7969885249331675054128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 119307280507017) (lf 963877533244899358) (lf 119307280507017) (lf 119307280507017)) (node (lf 516119) (lf 8412616103305648078876) (lf 516119) (lf 516119)) (node (lf 123709890928797) (lf 792718200033984524) (lf 123709890928797) (lf 123709890928797)) (lf 115457138711704186634747998)) (node (node (lf 122606352326799) (lf 878300895061114926) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341883) (lf 1144009971319816236) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 130851414065166) (lf 15369789603) (lf 15369789603)) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 109960491925576) (lf 15503515783) (lf 15503515783)) (node (lf 892941) (lf 1026937271595335764) (lf 892941) (lf 892941)) (node (lf 15906726117) (lf 8117540257918819696672) (lf 15906726117) (lf 15906726117))) (node (node (lf 7748434236364146507923) (lf 1026904287253135384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384971431) (lf 7896161310237346398232) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526426882073) (lf 5460875831733246869512) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547829) (lf 15570108496) (lf 16443547829) (lf 16443547829))) (node (node (lf 1270046982769180699) (lf 878297596123529256) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 3825639449) (lf 9371954881531346681884) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 792726996127137804) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841345)) (node (node (lf 53330676293663) (lf 1116999921649516590) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862583841) (lf 1008916274136809516) (lf 70922862583841) (lf 70922862583841)) (node (lf 1099005867797004452) (lf 8191075026037589147668) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408169))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 1144030866671910996) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043744303020015894674) (lf 9127223304) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372022478413690945710) (lf 127554355527716) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6641530511650192507012) (lf 810733704162213916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1369121227842879528) (lf 7379454319987958022172) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 136903762043081) (lf 6272631650169745866760) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643749955258445950943288) (lf 1153040260453302352) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143888187405) (lf 1026927928699289640) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 954849990743326750) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329689) (lf 15972810764) (lf 70925010329689) (lf 70925010329689)) (lf 17248821441)) (node (node (lf 123705863938201) (lf 1116999922052169780) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630279) (lf 1144037459110920236) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 999880487445594132) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391797))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (node (lf 1342104577746755618) (lf 1035951072684589152) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1098999269854716052) (lf 16577282090) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 140753327947952) (lf 990885382684540970) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 14429642899) (lf 1116978478823964700) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 85770228826140) (lf 1532083) (lf 1532083)) (node (lf 9150593986187843141784) (lf 972852292208951304) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 8389615675)) (node (node (lf 14832345237) (lf 107215269134380) (lf 14832345237) (lf 14832345237)) (node (lf 12953542813) (lf 9371810772940340330536) (lf 12953542813) (lf 12953542813)) (node (lf 141302345490653) (lf 8559955861018387841038) (lf 141302345490653) (lf 141302345490653)) (lf 3195149)) (node (node (lf 8338730055520019054755) (lf 107214866972730) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 1026916380874407982) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757367775272) (lf 8117306067439661121562) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 954873081494143048) (lf 1368103) (lf 1368103)) (node (lf 1925327) (lf 9371954905720602493000) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 8560027928508030550048) (lf 15906726115) (lf 15906726115))) (node (node (lf 10738581640) (lf 783709907374686232) (lf 10738581640) (lf 10738581640)) (node (lf 61026184060971) (lf 1144040762276560998) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798002144061472918) (lf 1153057307581481030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131093) (lf 8191345257408394657840) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715094446217) (lf 1026927928028200990) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515687) (lf 9371846795140289593372) (lf 1515687) (lf 1515687)) (node (lf 121510666338460) (lf 1153006175592333324) (lf 121510666338460) (lf 121510666338460)) (lf 140204578824415)) (node (node (lf 7010483411371519295630) (lf 900815592314437678) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 963872580610506796) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 84672327663636) (lf 1876069) (lf 1876069)) (lf 3195163))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061861) (lf 963886877818667092) (lf 31339370061861) (lf 31339370061861)) (node (lf 16040845519) (lf 1008923972597448790) (lf 16040845519) (lf 16040845519)) (node (lf 201219084509286) (lf 9445723845626832846880) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 46732801155093) (lf 1116976279800709144) (lf 46732801155093) (lf 46732801155093)) (node (lf 131404458745999) (lf 9150548914451132366872) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526426865689) (lf 5903624711100845686792) (lf 66526426865689) (lf 66526426865689)) (node (lf 1040503) (lf 122060286967896) (lf 1040503) (lf 1040503))) (node (node (lf 6862900449933387776138) (lf 878304193193394216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120705081) (lf 1035913684524515356) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 11811553292) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590881)) (node (node (lf 53330676293657) (lf 864790093830291508) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806492703664705568800) (lf 1144024264971190316) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 61029942616135) (lf 8560027921910960783380) (lf 61029942616135) (lf 61029942616135)) (lf 3162411))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160357) (lf 1026938375871692886) (lf 128105521160357) (lf 128105521160357)) (node (lf 102762974726248130400632852) (lf 1466380) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248936169) (lf 8560280132286187012132) (lf 17248936169) (lf 17248936169))) (node (node (lf 7822230220957683957892) (lf 864776899690758172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 8412471988117571960860) (lf 106114751783081) (lf 106114751783081)) (node (lf 136904298930389) (lf 93467615510536) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303956283609) (lf 1153043558988234832) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10477894764999764770828) (lf 1116999921246863400) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 34638576050203) (lf 837761893560320040) (lf 34638576050203) (lf 34638576050203)) (node (lf 70925010329633) (lf 140746078945292) (lf 70925010329633) (lf 70925010329633)) (lf 3318163)) (node (node (lf 12953329817) (lf 1144021519816441908) (lf 12953329817) (lf 12953329817)) (node (lf 1468220762355195910) (lf 136347764326444) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 66527500755045) (lf 8560280123490093989908) (lf 66527500755045) (lf 66527500755045)) (lf 3522869))) (node (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053944579064422538) (lf 123158389555296) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 103367511432038939215151174) (lf 12013928496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 8191345254109859774506) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 1144000076588236828) (lf 1253401) (lf 1253401)) (node (lf 11363446580124630417428) (lf 7822203199355556839452) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16846135515) (lf 8560289124092278980616) (lf 16846135515) (lf 16846135515)) (lf 17114816699)) (node (node (lf 18144022454287) (lf 116561319460908) (lf 18144022454287) (lf 18144022454287)) (node (lf 12886425780) (lf 9150485872852442087464) (lf 12886425780) (lf 12886425780)) (node (lf 141302345474265) (lf 93468018163726) (lf 141302345474265) (lf 141302345474265)) (lf 3162383)) (node (node (lf 55528894308389) (lf 954868683447631936) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852041) (lf 9150611983537613340730) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608659625) (lf 7969786158045244817434) (lf 128108608659625) (lf 128108608659625)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 11342766243) (lf 1008916277022687304) (lf 11342766243) (lf 11342766243)) (node (lf 1925339) (lf 1117002667073142856) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 96767761055776) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 864774700667502616) (lf 1204243) (lf 1204243)) (node (lf 61027123585039) (lf 1144050657881211000) (lf 61027123585039) (lf 61027123585039)) (node (lf 48934106603593) (lf 1112516666208354398) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566517) (lf 122059079008326) (lf 8389566517) (lf 8389566517))) (node (node (lf 119307817394313) (lf 1116999920575774750) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564823) (lf 954848891231698972) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 990879885126008844) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099734106334)) (node (node (lf 8191210140627843072142) (lf 963865987097739310) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 102262903357484) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132963) (lf 8117261028144852451348) (lf 130307766132963) (lf 130307766132963)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 1026937276360065108) (lf 57727649128457) (lf 57727649128457)) (node (lf 184724396580936) (lf 1117015861212676192) (lf 184724396580936) (lf 184724396580936)) (node (lf 17114718443) (lf 8117333094534983532580) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371656237060) (lf 1143997877564981272) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715651726) (lf 711654505984540700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526426767385) (lf 8117233999950018412552) (lf 66526426767385) (lf 66526426767385)) (node (lf 2089207) (lf 127558113624156) (lf 2089207) (lf 2089207))) (node (node (lf 8043618172539877081226) (lf 900827139132686376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 954849988058644510) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161129118) (lf 1044931877552914444) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 14167680482238152835136)) (node (node (lf 10625756967207516209176) (lf 954862086377865268) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953526433) (lf 1117009263874179116) (lf 12953526433) (lf 12953526433)) (node (lf 128108608643271) (lf 96766955749396) (lf 128108608643271) (lf 128108608643271)) (lf 3326251))) (node (node (node (lf 9740061028098481635332) (lf 3252619) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6789194545579406164104) (lf 1117010368419266646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121510330785941) (lf 135804450734092) (lf 121510330785941) (lf 121510330785941)) (node (lf 15906709681) (lf 8117360119431282688042) (lf 15906709681) (lf 15906709681))) (node (node (lf 5838675991) (lf 954848892238331932) (lf 5838675991) (lf 5838675991)) (node (lf 1450159) (lf 9371702679952213475356) (lf 1450159) (lf 1450159)) (node (lf 136903762026649) (lf 9127460872) (lf 136903762026649) (lf 136903762026649)) (node (lf 136904835801273) (lf 9445732885811436437596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805813403) (lf 1144021519011135528) (lf 10805813403) (lf 10805813403)) (node (lf 12819325099) (lf 92367298592808) (lf 12819325099) (lf 12819325099)) (node (lf 53332555735073) (lf 1062970465587003404) (lf 53332555735073) (lf 53332555735073)) (lf 3514795)) (node (node (lf 1335331) (lf 900827140340645946) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 8265006131814288850990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 8560289130689348747284) (lf 66527500754985) (lf 66527500754985)) (lf 3473719))) (node (node (node (lf 1206988891270258692) (lf 3383707) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 26941055131661) (lf 1035953271707844708) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610110882003) (lf 16577511494) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 11811815472) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233353) (lf 86870747086878) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416622757) (lf 8486285986010308657180) (lf 12416622757) (lf 12416622757)) (node (lf 14967070875) (lf 738671705165299724) (lf 14967070875) (lf 14967070875)) (lf 70926889558125)) (node (node (lf 52228882915343) (lf 125357412614188) (lf 52228882915343) (lf 52228882915343)) (node (lf 12886376604) (lf 1008898683830009896) (lf 12886376604) (lf 12886376604)) (node (lf 1153045214564942040) (lf 792711605111881742) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293455)) (node (node (lf 99517145063587) (lf 1008911878976176192) (lf 99517145063587) (lf 99517145063587)) (node (lf 12101532535098593320968) (lf 9371846814931498893376) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 136904835915945) (lf 8781442897289941483546) (lf 136904835915945) (lf 136904835915945)) (lf 3162439))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 1035935129564659776) (lf 125906229436549) (lf 125906229436549)) (node (lf 127557845983430) (lf 9372062987713613070400) (lf 127557845983430) (lf 127557845983430)) (node (lf 136904835899561) (lf 891797393983979546) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745353871) (lf 702645114081869848) (lf 11745353871) (lf 11745353871)) (node (lf 26941055082509) (lf 1144039659006836836) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631495) (lf 15570722920) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 130853695766576) (lf 2056403) (lf 2056403))) (node (node (lf 84122774184073) (lf 900827138461597726) (lf 84122774184073) (lf 84122774184073)) (node (lf 16443154581) (lf 9150422815860589019164) (lf 16443154581) (lf 16443154581)) (node (lf 53332555767837) (lf 999880487445102604) (lf 53332555767837) (lf 53332555767837)) (lf 14020088513050675347548)) (node (node (lf 88521357582479) (lf 13087244332) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 9150620980841263448104) (lf 8523358271) (lf 8523358271)) (node (lf 1859683) (lf 122055320911886) (lf 1859683) (lf 1859683)) (lf 3277079))) (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 1035937878545055816) (lf 15503515811) (lf 15503515811)) (node (lf 893009) (lf 9150593983432754987092) (lf 893009) (lf 893009)) (node (lf 8389501029) (lf 122056528871456) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403111059) (lf 963853892469833752) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221931) (lf 7896107267041817853976) (lf 131403519221931) (lf 131403519221931)) (node (lf 53332287348761) (lf 9126903816) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712114389) (lf 14496235600) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 92368305225768) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 8412724189696705167388) (lf 1515577) (lf 1515577)) (node (lf 1576329145255452702) (lf 11006148620) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 2105473)) (node (node (lf 53328528793629) (lf 1035923581135798318) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325151) (lf 1144019866924613676) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079461) (lf 7305631310497920057364) (lf 134706081079461) (lf 134706081079461)) (lf 3326241))) (node (node (node (lf 2617368583) (lf 3539303) (lf 2617368583) (lf 2617368583)) (node (lf 89464347826477860678565896) (lf 116557561692244) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14698602707) (lf 9372063007504822370404) (lf 14698602707) (lf 14698602707)) (node (lf 16040714415) (lf 11006509092) (lf 16040714415) (lf 16040714415))) (node (node (lf 99516071190661) (lf 85771235459100) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416622125) (lf 756690502258327580) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709622509769) (lf 8559982879317617229832) (lf 123709622509769) (lf 123709622509769)) (node (lf 70926621024345) (lf 972886377069412422) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 15944730714125) (lf 1008898684836642856) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 1144001175226777630) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051153) (lf 14898937868) (lf 53332690051153) (lf 53332690051153)) (lf 141304358772929)) (node (node (lf 15100813471) (lf 1035926879670681652) (lf 15100813471) (lf 15100813471)) (node (lf 1630403) (lf 1144031961552699436) (lf 1630403) (lf 1630403)) (node (lf 131407143297191) (lf 120956211920916) (lf 131407143297191) (lf 131407143297191)) (lf 3244337))) (node (node (node (lf 10268778631) (lf 3473785) (lf 10268778631) (lf 10268778631)) (node (lf 1400875) (lf 1026943869671735392) (lf 1400875) (lf 1400875)) (node (lf 990910679573217428) (lf 1044916485397217300) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 130857723297968) (lf 129753781469226) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10268893319) (lf 1008913529384468508) (lf 10268893319) (lf 10268893319)) (node (lf 434227) (lf 954848888547016732) (lf 434227) (lf 434227)) (node (lf 9150593986187843240136) (lf 891787498379329544) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 9445854497302006923448)) (node (node (lf 10805813397) (lf 102263909990444) (lf 10805813397) (lf 10805813397)) (node (lf 138001260044443) (lf 837761897989619752) (lf 138001260044443) (lf 138001260044443)) (node (lf 70925010214945) (lf 5903624714399380570126) (lf 70925010214945) (lf 70925010214945)) (lf 3227913)) (node (node (lf 11476983971) (lf 1116994971498381370) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 8412724199592309817390) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500509225) (lf 8191075029336124031002) (lf 66527500509225) (lf 66527500509225)) (lf 3440955)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 107215269625920) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127557845983368) (lf 9150548940839411433544) (lf 127557845983368) (lf 127557845983368)) (node (lf 136904835670185) (lf 8560280126788628873242) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11879587983) (lf 878294296514854936) (lf 11879587983) (lf 11879587983)) (node (lf 11068532859376786292748) (lf 126453166342246) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9076798002144061571270) (lf 108863664291910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 990888681219424304) (lf 2007157) (lf 2007157))) (node (node (lf 88520954912905) (lf 1008893187278503966) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123072213014) (lf 8486403079600620503068) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123160135155924) (lf 10334978060) (lf 123160135155924) (lf 123160135155924)) (lf 115457138711704186634747966)) (node (node (lf 122608365609119) (lf 878304193596047406) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228243487) (lf 900818886352863276) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 5903651739295679725588) (lf 15772475619) (lf 15772475619)) (lf 3473689))) (node (node (node (lf 872488965) (lf 3293535) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 109964250021960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972615) (lf 1117009264142909524) (lf 14966972615) (lf 14966972615)) (node (lf 15906717924) (lf 8191345248612301635616) (lf 15906717924) (lf 15906717924))) (node (node (lf 1220629) (lf 1026927927625547800) (lf 1220629) (lf 1220629)) (node (lf 105015105904783) (lf 8265096191712208519192) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526963769429) (lf 78074452492296) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443416757) (lf 15838576720) (lf 16443416757) (lf 16443416757))) (node (node (lf 1270046982634954770) (lf 810740301231980584) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8120639541) (lf 9150611967044938924060) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 11408850956) (lf 123710025162911) (lf 123710025162911)) (lf 70927023808609)) (node (node (lf 35736342732825) (lf 95666840764462) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862469153) (lf 1026930672914726956) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008066820260004) (lf 90169885884436) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424553))) (node (node (node (lf 11208302727) (lf 3260783) (lf 11208302727) (lf 11208302727)) (node (lf 97318121808009) (lf 1008923973604081750) (lf 97318121808009) (lf 97318121808009)) (node (lf 1744981) (lf 135799618306060) (lf 1744981) (lf 1744981)) (node (lf 16040960233) (lf 129753378816036) (lf 16040960233) (lf 16040960233))) (node (node (lf 7822122132367603810436) (lf 878300893853155356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1369129474381430828) (lf 7822176177757792567324) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 119311441666201) (lf 90169080578056) (lf 119311441666201) (lf 119311441666201)) (node (lf 113643749955258445950812216) (lf 999920069864292432) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129505521685) (lf 1035920282600914984) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622809) (lf 9150593953745941037086) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018337) (lf 17180917772) (lf 53332690018337) (lf 53332690018337)) (lf 1157564758855778496)) (node (node (lf 12953329821) (lf 98965375647796) (lf 12953329821) (lf 12953329821)) (node (lf 56630687899719) (lf 1117018059967332396) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 1044916484390387732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424565))) (node (node (node (lf 11342651529) (lf 3219847) (lf 11342651529) (lf 11342651529)) (node (lf 1342104577880973346) (lf 1117015862219309152) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1761367) (lf 1112497971020742698) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 999892582073499690) (lf 958547) (lf 958547))) (node (node (lf 14429708439) (lf 1116999920441557020) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 1144000075715149852) (lf 1466531) (lf 1466531)) (node (lf 9150593986187708924056) (lf 1044909887320621064) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 8523833403)) (node (node (lf 990879889489084564) (lf 109960491499564) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12550840477) (lf 8265042157312772997160) (lf 12550840477) (lf 12550840477)) (node (lf 123710025212065) (lf 84671925010446) (lf 123710025212065) (lf 123710025212065)) (lf 3244301)) (node (node (lf 1351717) (lf 1144016569262653498) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 1116988373421981742) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257893) (lf 6494019610548032061466) (lf 15638257893) (lf 15638257893)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 3154452519) (lf 954873085252239432) (lf 3154452519) (lf 3154452519)) (node (lf 1695883) (lf 8486529204579442917448) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 93469226123296) (lf 16846266603) (lf 16846266603))) (node (node (lf 11812323464) (lf 878297595049787416) (lf 11812323464) (lf 11812323464)) (node (lf 61026184060943) (lf 136348770992248) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798001593970114710) (lf 135805256138832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 13288210502) (lf 8121131061) (lf 8121131061))) (node (node (lf 119307280490633) (lf 1035914785042776094) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515671) (lf 8265096193911231774748) (lf 1515671) (lf 1515671)) (node (lf 123160135106716) (lf 765699900402040844) (lf 123160135106716) (lf 123160135106716)) (lf 140204578824383)) (node (node (lf 8191075032088930599054) (lf 900827139535339566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575599) (lf 1026922976333217836) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 7305604288900155785236) (lf 59930430971941) (lf 59930430971941)) (lf 3277083))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 1008922874092453972) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972559) (lf 9150612004428334268512) (lf 14966972559) (lf 14966972559)) (node (lf 201218077802542) (lf 9445732852826087604256) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 46732801187861) (lf 1116999920173121560) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010555477762724118670) (lf 9150593950447406153752) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 66526963769417) (lf 6051198663690790535176) (lf 66526963769417) (lf 66526963769417)) (node (lf 974951) (lf 127557845188696) (lf 974951) (lf 974951))) (node (node (lf 8043492070650799079562) (lf 864783496760524840) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825541145) (lf 1116978477817331740) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161194702) (lf 891809487940616204) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590849)) (node (node (lf 10625756950164884652056) (lf 878307492533633076) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575601) (lf 963886874261880876) (lf 12953575601) (lf 12953575601)) (node (lf 108203214782563847118798886) (lf 765693305882492948) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195179))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 1035945571368353878) (lf 128104447385737) (lf 128104447385737)) (node (lf 12544308436063486623764) (lf 974860) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16040927409) (lf 8560289139485441769508) (lf 16040927409) (lf 16040927409))) (node (node (lf 7822230220957885309060) (lf 878307490923020316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702697) (lf 8486258964412544385052) (lf 11879702697) (lf 11879702697)) (node (lf 123709622493337) (lf 8707628889501600137224) (lf 123709622493337) (lf 123709622493337)) (node (lf 136905641238745) (lf 8191345279398627213400) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164982626875818004) (lf 92368305881128) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 67623924883483) (lf 900812289283031080) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555800657) (lf 990910671452045324) (lf 53332555800657) (lf 53332555800657)) (lf 3416479)) (node (node (lf 15100813465) (lf 864793392365174842) (lf 15100813465) (lf 15100813465)) (node (lf 1468229558448218118) (lf 1144050653250650156) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 57731273498697) (lf 8707854076080038838292) (lf 57731273498697) (lf 57731273498697)) (lf 3359031))) (node (node (node (lf 1171595) (lf 3441021) (lf 1171595) (lf 1171595)) (node (lf 1053944578863022218) (lf 1144037459983581280) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215151126) (lf 11812134960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056437) (lf 9445723851124390985770) (lf 2056437) (lf 2056437))) (node (node (lf 18143619751945) (lf 1144021518205829148) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363716797751741530148) (lf 7895990175650529263644) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832853147) (lf 9529573388) (lf 14832853147) (lf 14832853147)) (lf 16846119099)) (node (node (lf 52229017165851) (lf 123154631229484) (lf 52229017165851) (lf 52229017165851)) (node (lf 105565599989916) (lf 8265096200508301541416) (lf 105565599989916) (lf 105565599989916)) (node (lf 123709890961569) (lf 765690007347609614) (lf 123709890961569) (lf 123709890961569)) (lf 3211535)) (node (node (lf 55528894341157) (lf 954870336271843392) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 8265042170506912530496) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 8117360110635189665818) (lf 16712016103) (lf 16712016103)) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 1008916280780783688) (lf 11745435815) (lf 11745435815)) (node (lf 1794187) (lf 8265105231896812109908) (lf 1794187) (lf 1794187)) (node (lf 16040943787) (lf 8117360113933724549152) (lf 16040943787) (lf 16040943787))) (node (node (lf 1812111379) (lf 878307490654584856) (lf 1812111379) (lf 1812111379)) (node (lf 91276186993368266130636814) (lf 139647305891964) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 66526426882133) (lf 666607512983797768) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564565) (lf 127556637229126) (lf 7852564565) (lf 7852564565))) (node (node (lf 119309428007049) (lf 86870747742238) (lf 119309428007049) (lf 119309428007049)) (node (lf 2023615) (lf 9371900838335818137628) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 999887084514967564) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099734106302)) (node (node (lf 8191210140077751713934) (lf 963877534318641198) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 1144016568389681196) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 8191048004439824875540) (lf 130307497681061) (lf 130307497681061)) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (node (lf 89462576903014139050622984) (lf 1035944471856726100) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5839167571) (lf 9372063005305799114848) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 96768029491236) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516071190675) (lf 1144021517937393688) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715618958) (lf 6420178592157042720796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709622509781) (lf 8191020976244990836744) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023655) (lf 129757136912476) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 954855489308098600) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 963857187447603230) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918370892693662) (lf 13288128524) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 17249067257)) (node (node (lf 10805829789) (lf 963869285632622644) (lf 10805829789) (lf 10805829789)) (node (lf 12953460897) (lf 116556554731564) (lf 12953460897) (lf 12953460897)) (node (lf 128108608643239) (lf 8117360107336654782484) (lf 128108608643239) (lf 128108608643239)) (lf 3457325))) (node (node (node (lf 9740205143286557491204) (lf 3375481) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8560118009301034123428) (lf 117657073320022) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 134705007239381) (lf 135804584968204) (lf 134705007239381) (lf 134705007239381)) (node (lf 17248919729) (lf 108863060230186) (lf 17248919729) (lf 17248919729))) (node (node (lf 5838725143) (lf 954870333855924252) (lf 5838725143) (lf 5838725143)) (node (lf 12953460905) (lf 783712100156801052) (lf 12953460905) (lf 12953460905)) (node (lf 136904298930377) (lf 118756383326216) (lf 136904298930377) (lf 136904298930377)) (lf 9445854497302812360920)) (node (node (lf 121506840682651) (lf 95666840125484) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845889723) (lf 1144006672784916520) (lf 16845889723) (lf 16845889723)) (node (lf 70925010313249) (lf 1153042459476590604) (lf 70925010313249) (lf 70925010313249)) (lf 3547567)) (node (node (lf 2885984291) (lf 954865384912748602) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 8265042160611307880494) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273269289) (lf 6272613645666841002010) (lf 57731273269289) (lf 57731273269289)) (lf 3506487))) (node (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 59926672416811) (lf 1117018061242564708) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311441748167) (lf 655411) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 118759067680816) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210772) (lf 878297595452440606) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622741) (lf 9150368772665060474908) (lf 12416622741) (lf 12416622741)) (node (lf 14698569883) (lf 792714901499052044) (lf 14698569883) (lf 14698569883)) (lf 70926889492573)) (node (node (lf 86441664369572614550798358) (lf 126456924258348) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 9371954888128416448552) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191840) (lf 8117360104038119899150) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326223)) (node (node (lf 125905424130211) (lf 1008913531800387648) (lf 125905424130211) (lf 125905424130211)) (node (lf 128107668906183) (lf 9150593972437638709312) (lf 128107668906183) (lf 128107668906183)) (node (lf 16712016101) (lf 10335420442) (lf 16712016101) (lf 16712016101)) (lf 3211591))))) (node (node (node (node (node (lf 286727) (lf 3457353) (lf 286727) (lf 286727)) (node (lf 810740302977712260) (lf 1116998270033264704) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 118760746303624) (lf 1144019866925105216) (lf 118760746303624) (lf 118760746303624)) (node (lf 16712016073) (lf 1044919782925271066) (lf 16712016073) (lf 16712016073))) (node (node (lf 7600842271574514024582) (lf 878287699444989976) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 59926672416805) (lf 1144039662764933220) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609976631447) (lf 15570231400) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 140749300564016) (lf 2056371) (lf 2056371))) (node (node (lf 88520954929289) (lf 954849991749959710) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002839869819446395028) (lf 837755300919853084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057693) (lf 1153002877057400844) (lf 68725987057693) (lf 68725987057693)) (lf 2089087)) (node (node (lf 122606352326807) (lf 139647305891884) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341807) (lf 1116985074887098408) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 127552879132686) (lf 6913040483) (lf 6913040483)) (lf 3375385))) (node (node (node (lf 1597587) (lf 3162463) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 1117002668079775816) (lf 11745419399) (lf 11745419399)) (node (lf 663565) (lf 1008922873085821012) (lf 663565) (lf 663565)) (node (lf 68726792429613) (lf 127554087092256) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161207443) (lf 1008889888743620632) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221927) (lf 8265042148516679974936) (lf 131403519221927) (lf 131403519221927)) (node (lf 66526426882121) (lf 990866690986311688) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114357) (lf 14764703824) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437673631771) (lf 107213658357800) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 9150593952646429409308) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357932668993566) (lf 90165322481676) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 70927023841401)) (node (node (lf 35736342749209) (lf 1035935128356700206) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 954873077803057196) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611234) (lf 720657309608706068) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3195173))) (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 116561319788628) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430134419) (lf 1144039658134405220) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 120957285662756) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136316053) (lf 107212853051420) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 6420223628153316507676) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930391) (lf 87970057289736) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926621024313) (lf 990910671452045392) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 51129237069845) (lf 1008913530189774888) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711688377) (lf 8264925058224903012382) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 15570108428) (lf 70925010329693) (lf 70925010329693)) (lf 17249018081)) (node (node (lf 123708011454623) (lf 1035935128759353396) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 1117015860944044076) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394310) (lf 127553281785876) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309873))) (node (node (node (lf 92919001325703) (lf 3506553) (lf 92919001325703) (lf 92919001325703)) (node (lf 32438747504683) (lf 1026943873429831776) (lf 32438747504683) (lf 32438747504683)) (node (lf 1098997070630109332) (lf 806241100657721370) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140753462198448) (lf 130853293113386) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 14429659287) (lf 1026927927893983260) (lf 14429659287) (lf 14429659287)) (node (lf 483379) (lf 1008892084880769052) (lf 483379) (lf 483379)) (node (lf 8265118743802991411352) (lf 7969885227341442498568) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 2056315)) (node (node (lf 121506840682645) (lf 107214866432044) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 8265006128515753967656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537184) (lf 6051198666989325418510) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326217)) (node (node (lf 15235080355) (lf 1116999922454822970) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 1008901982364893230) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004680) (lf 6493992588950267789338) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473723)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 1026919682161262724) (lf 1144019867797536832) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695939) (lf 9150593976835685220424) (lf 1695939) (lf 1695939)) (node (lf 9150634525732254580904) (lf 90170691190816) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11879587977) (lf 83572212203544) (lf 11879587977) (lf 11879587977)) (node (lf 1433647) (lf 126456924438630) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 135802974240838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389599349) (lf 999895880608383024) (lf 8389599349) (lf 8389599349))) (node (node (lf 101715631349909) (lf 1008913529518686238) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515699) (lf 9150485866255372320796) (lf 1515699) (lf 1515699)) (node (lf 1008927827197329564) (lf 972862187813158924) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 115457138711704186634616894)) (node (node (lf 122606218076303) (lf 864786795295408174) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 900822184887795756) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 6051225691885624573972) (lf 15504007331) (lf 15504007331)) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 1144024265844047944) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 1144030862041382996) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 8560280130087163756576) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 1035911486507892760) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384971407) (lf 9150539907251877609496) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287332377) (lf 8559928836122088685576) (lf 53332287332377) (lf 53332287332377)) (node (lf 1117027413064843444) (lf 15972810832) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1270046982769172498) (lf 878300894658461736) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 4362543145) (lf 1026906485269757980) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 990885382684229644) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808577)) (node (node (lf 53328528777241) (lf 107214061666350) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806208975238511067168) (lf 1117002666804314156) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1099008067021611172) (lf 8117306064141126238228) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289445) (lf 1008923977362178134) (lf 128104984289445) (lf 128104984289445)) (node (lf 51133264076821) (lf 135800423710732) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248936173) (lf 891802891542118436) (lf 17248936173) (lf 17248936173))) (node (node (lf 7822230220957885309074) (lf 837755301926486044) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1369129474381430824) (lf 7895963154052764991516) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 136903762043033) (lf 8560027915313891016712) (lf 136903762043033) (lf 136903762043033)) (node (lf 113643491687329514818043960) (lf 1153042459476590672) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129505521677) (lf 1035935127954047016) (lf 51129505521677) (lf 51129505521677)) (node (lf 9150449853405299277976) (lf 1008893186271871006) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329681) (lf 120952453726220) (lf 70925010329681) (lf 70925010329681)) (lf 3219847)) (node (node (lf 15100813469) (lf 107214464319540) (lf 15100813469) (lf 15100813469)) (node (lf 56629748359175) (lf 125352647884844) (lf 56629748359175) (lf 56629748359175)) (node (lf 9076870067985174806694) (lf 8117540251321749930004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473717))) (node (node (node (lf 13490135177) (lf 3375485) (lf 13490135177) (lf 13490135177)) (node (lf 837765199679471754) (lf 1117015865977405536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232775721031) (lf 135801095192618) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 1044928579018293290) (lf 811091) (lf 811091))) (node (node (lf 14429642887) (lf 85771236114460) (lf 14429642887) (lf 14429642887)) (node (lf 1466515) (lf 6862972507520915324956) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 1152996279988125704) (lf 14967087323) (lf 14967087323)) (lf 17114816747)) (node (node (lf 1302559) (lf 109964249595948) (lf 1302559) (lf 1302559)) (node (lf 12953493661) (lf 8412616109902717845544) (lf 12953493661) (lf 12953493661)) (node (lf 141302345490649) (lf 87970459942926) (lf 141302345490649) (lf 141302345490649)) (lf 3260685)) (node (node (lf 29140078370853) (lf 900825487919087680) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 954865383906115642) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835916005) (lf 8560054946807259938842) (lf 136904835916005) (lf 136904835916005)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 6912548903) (lf 963880280748900424) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 9150611991234194735176) (lf 1794243) (lf 1794243)) (node (lf 15906726059) (lf 8117333092335960277024) (lf 15906726059) (lf 15906726059))) (node (node (lf 11812470926) (lf 810731505138958360) (lf 11812470926) (lf 11812470926)) (node (lf 61026049810447) (lf 136352529088632) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777753) (lf 140754065293392) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 118760544075846) (lf 8389566565) (lf 8389566565))) (node (node (lf 119309428007061) (lf 1035935127282958366) (lf 119309428007061) (lf 119309428007061)) (node (lf 2023609) (lf 8412670146501176623132) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 792721498568917004) (lf 1826911) (lf 1826911)) (lf 140204578693311)) (node (node (lf 8191210140627843104918) (lf 954858787842981934) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 1035930175722176556) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418583777378) (lf 693635711844433940) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3326235))) (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 1008922877850550356) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714383) (lf 1026943868665102432) (lf 16040714383) (lf 16040714383)) (node (lf 201219084509230) (lf 93469494558756) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 83418980732527781374738436) (lf 83572212858904) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781505959783715651750) (lf 9371954879332323426328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287234073) (lf 81372987424776) (lf 53332287234073) (lf 53332287234073)) (node (lf 974935) (lf 140751984918616) (lf 974935) (lf 974935))) (node (node (lf 8043618172539944263818) (lf 878307491728326696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639529) (lf 1144000075715805212) (lf 8120639529) (lf 8120639529)) (node (lf 8265145767599913156766) (lf 990888681219162124) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889394241)) (node (node (lf 10625756967207516225564) (lf 900818890849321012) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575585) (lf 1008922871206674476) (lf 12953575585) (lf 12953575585)) (node (lf 108203214755541699262988326) (lf 8117333085738890510356) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260715))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 1035945575126450262) (lf 101716705222793) (lf 101716705222793)) (node (lf 12544308438262711230484) (lf 2023436) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 17248936113) (lf 96768432144426) (lf 17248936113) (lf 17248936113))) (node (node (lf 1237015) (lf 900805696709787676) (lf 1237015) (lf 1237015)) (node (lf 11879702697) (lf 9150341751067296202780) (lf 11879702697) (lf 11879702697)) (node (lf 136903762026697) (lf 96766150443016) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905641107641) (lf 9445723876413158424664) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478164982626875817996) (lf 107213659013160) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11585104751532957909034) (lf 954855485616783400) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 70925010313305) (lf 999920069864292364) (lf 70925010313305) (lf 70925010313305)) (lf 3449251)) (node (node (lf 123708011454617) (lf 878307492936286266) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023060679) (lf 139646433460268) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 8781641052375011262484) (lf 57731273498665) (lf 57731273498665)) (lf 3408183))) (node (node (node (lf 1269899) (lf 3539325) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 1144037463741677664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511405016791359471638) (lf 16577331248) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007267) (lf 8707863095373921501226) (lf 2007267) (lf 2007267))) (node (node (lf 48930482233365) (lf 756691608145297438) (lf 48930482233365) (lf 48930482233365)) (node (lf 11363716797751741530132) (lf 8264925057125391384604) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14967070931) (lf 693635708220506124) (lf 14967070931) (lf 14967070931)) (lf 1144052309766652090)) (node (node (lf 18144022421519) (lf 123158389325868) (lf 18144022421519) (lf 18144022421519)) (node (lf 12886425756) (lf 954855488301465640) (lf 12886425756) (lf 12886425756)) (node (lf 141302345474209) (lf 8560054940210190172174) (lf 141302345474209) (lf 141302345474209)) (lf 3244303)) (node (node (lf 88255274378863047984037892) (lf 963875882702389312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745161) (lf 9150485886046581620800) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257865) (lf 8191147086930162090010) (lf 15638257865) (lf 15638257865)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 11342766215) (lf 1026930675532202056) (lf 11342766215) (lf 11342766215)) (node (lf 1925259) (lf 9150548947436481200212) (lf 1925259) (lf 1925259)) (node (lf 15772442795) (lf 10738073632) (lf 15772442795) (lf 15772442795))) (node (node (lf 10134659219) (lf 900803497686532120) (lf 10134659219) (lf 10134659219)) (node (lf 97318524510375) (lf 139651063988348) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106603545) (lf 693629111150673928) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852564533) (lf 129755660517446) (lf 7852564533) (lf 7852564533))) (node (node (lf 6789122479188201341064) (lf 107212987924510) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1368215) (lf 8265105201110486532124) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 1044923081459761164) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099733975230)) (node (node (lf 1318945) (lf 1008901983371526190) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 1008911876090232876) (lf 17114325179) (lf 17114325179)) (node (lf 134706081112293) (lf 8559982885914686996500) (lf 134706081112293) (lf 134706081112293)) (lf 3178785))) (node (node (node (lf 1006706695) (lf 3359079) (lf 1006706695) (lf 1006706695)) (node (lf 89464347826477860678582308) (lf 1035944475614822484) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14430150867) (lf 1144037459111149664) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 792723699739787300) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283283) (lf 711654512359882780) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959233624260750) (lf 7895918118056491204636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441764553) (lf 8559955857719852957704) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023639) (lf 127558247841886) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236565) (lf 954870334661230632) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 1008893184392396830) (lf 12416622745) (lf 12416622745)) (node (lf 9371950412022486253726) (lf 655372) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358969537)) (node (node (lf 123705863954589) (lf 1008905281906409524) (lf 123705863954589) (lf 123705863954589)) (node (lf 17248559281) (lf 1144030862041055276) (lf 17248559281) (lf 17248559281)) (node (lf 131407277777095) (lf 8191147083631627206676) (lf 131407277777095) (lf 131407277777095)) (lf 3457327))) (node (node (node (lf 9740205152082650513412) (lf 3408249) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8560081976655523119240) (lf 117660831416406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 121510599237781) (lf 135805256138764) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248886961) (lf 11409162282) (lf 17248886961) (lf 17248886961))) (node (node (lf 84023517438318590189256710) (lf 963856091493089308) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460905) (lf 837755296490553372) (lf 12953460905) (lf 12953460905)) (node (lf 123709622395033) (lf 120955406614536) (lf 123709622395033) (lf 123709622395033)) (lf 9445854497302812360888)) (node (node (lf 10537361557) (lf 107214061027372) (lf 10537361557) (lf 10537361557)) (node (lf 12550758555) (lf 8264925063722461151272) (lf 12550758555) (lf 12550758555)) (node (lf 70925010280529) (lf 1062971565098647564) (lf 70925010280529) (lf 70925010280529)) (lf 3383707)) (node (node (lf 11208532131) (lf 963872584167505978) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 9150485876150976970798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 87971265249306) (lf 66527500738633) (lf 66527500738633)) (lf 3522871))) (node (node (node (lf 148436083138566) (lf 3441023) (lf 148436083138566) (lf 148436083138566)) (node (lf 24741897609229) (lf 1117018065000661092) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881991) (lf 1466448) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 120958090969136) (lf 2023651) (lf 2023651))) (node (node (lf 84628054252196339615170568) (lf 878300893987373086) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101716973625493) (lf 783712105391308828) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846119067) (lf 9932275724) (lf 16846119067) (lf 16846119067)) (lf 114852675792889672658419804)) (node (node (lf 88521357615255) (lf 136348770959404) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592315) (lf 8486529186987256873000) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564941984) (lf 108861181181966) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195157)) (node (node (lf 125906229436579) (lf 1026926277485690944) (lf 125906229436579) (lf 125906229436579)) (node (lf 119310502125705) (lf 1008911877969543232) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241481) (lf 120956614574106) (lf 15638241481) (lf 15638241481)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p26084 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x131c039888f1436276439883670de628ba496c34d068e005c00789f71136132c059807313de223e02c85dd197d222e35082e5069a0c941bf830d0faa1d7c3e482f705ea02cc0f7888e903f0fec4a8888b1ebe222c4a286b900f201dc0108017092e0d1c36f86750cf61a3435186a50d4e25244aa893d125a1ca4172895907321c7c38e83670a2e190c31e8931129a08b437586b50b0e0c8c06b8481128210f440f84749117005c007849709c2134c26384dd111601cc49e894101b63d9a7b6c2290c7e17327b3c075012602540cf81d9038a073c160893511ee230419883831ecb02c407e83af1e871e2c43187f29d8701d42b880929c2b2abc38f4d89829e3632343c687064535fe19a824302021ebc42a878c908b16d43ae884499c7007c00b8481030e03c2557c41d082a01dc03a80230042005c0078537155e07040c94cd38d560c1a65ec07700ea32ac65e817b19610a9e35d83a30e3e1c8434382a7064533462018cb3823601ca15dc8a714ca26fc50d81f3057532b617482eb06e1328603a8092993f01d404b4a7981e20c8a4d2c22d0645268e6c6814f19ed264e4498cf90286340a449c149028236a2239c077196211cc659483f827e052c64f4473828232721fdcf4319a211cc32a83fa8b6f1d6c3c74473858217444d489290cb617f42fa8607134a0b8c239832f131d11ce4d185871252085c35a8993001e008400b820b12ba07c411f87a90ebe20fc2db83cd1336133c039889300b232821fdcf430582174403a83fb12a208542398a27080617fc53e82e3012625fc503819f03e20cbc7b249798a6606724b6c4df101329b43d5cf4d140d11ce1f1865b082a005c23983dd0bda1eaa239c65b0f5617b42398a888db70bac35d86f30d1511ce1f18079002e003c36d8e5f1cba0fa41e6847314b2023c03984c91c2a159453647ab92a201e4010800f14fa1b6c105897f03e238da36dc6db052e352c761828312fd1b6e03c80751b1225fa1fdcf43082a01e403a80170cb617d430383dd07f6253449c86db099e35fc4a046db9272005c007807308e6249436d80791a7e3ab41418e5e8db701e41f48d3d1d3e0a0c72e43fb802e3d0c303800f0db60fec039847380f201d46698cad052e338a1fdc6db042a005c20a86070bea0f742fe82c10ba2125c26784db09c225b41718979065e090c3d487ab0f5a1ec43af87550eae1d6c40e883f102e1fcc40483fb1ece29e451c8a5114ca1ad421e83cd0a9e11ca7b3cf67147a2954534869d087a15642284f6787021ad42c385b7079a29342b283ae92f301e403a8a031afe27da4b6c6071ed91b6e10a86070bea17f436a86db0ba225b47b384cf09c225e47b6ca1b1e820b8c4f74f418e6e28aa4bcc05712f135fe1e68ea11afe0a5c72e4979858201d4010800f05c6024c105819f02220c1c4b0897906520cbc4d94979842a3d0411f496192c207c40f789c092c325e40f989609ed727fc0f889689e831ea43d6875f0eae20fc3f98f69140627fc4fb86b50b0e3d027b4c381075d3d9e00782c10042227c45588af0b0e1ad4171820b111e226c0f8832f047e1ea43af883f0b6e0fa4722496d80ae08541608075066a016450f82e3012625b44f7819f03e23d961c0823f0f5a1d5c3f983ae860f0ba41834f63883a14327b0c3cd1cf13d7e4aa89350e6e25127aec8a7116e1cdc44d4f5b9d061bf473f4f59802e003c7abc11500e53d5654a8a990e56281a7a9c3871ea3099c7a7c6eb06af0b9c1ab4f4d8e6e2a52668ccd11e853d2e02b80949e930f3466c4f4780ea3d1c04a4f4380ea005c0078f431e8a01cc7a3c11b012d3d1603a80949e8701d4201809499a319546684cd583e208fa668c07900ea0b6c15c4ccb90f62072650cca500f23284145827f19a9328603c8ca119960a0c6684f41879a16da15dc05919990ae615c831905753cfe30b8f3d80f207841384f3b83be08b23c1c84f0f053ce621f84669e6f13d409a4f1f8d7e039c21f848e96d71ae478f45af8d7a08942c785c88b5316a433b85ae96d32dac5b3872d16d13cd635485a69b13362467a82831ae53cce3a283990e3d3cc61a48260908f11fc1ed47538ea6211a23cc6b708f13cbe1a386e49e5b218c3ec43dd878a0f72795c6b91e530d2c3724531953229b43988a0688d71afc31d8421088a14c4378848f06361c7a232c4650cf211aa793c6750d0a118a3dfc8550f7d098e11085cc84bf097c18982629e4b0d2c3714aaf81c6038429b841d00552ab65568aaf1566126455a4f23818e119a790c34d0dc93c7e1a686e2955b2aac558849d15592aae25184ad15553c761148f1b8b12172278cc6a30db93c5e1f78f028f6b21ac3d9474f8e9e1ed41344f1582e63c4e023807e9e2300c411c805e8f731d4c3dc4f0f8c221082786c86d0f693c2e01f80809e13011c783c29501013c160408eed9dda1ed2781c04100bd3c0614982689dff0d2412e4efd868a0f0a40fc671103e21cc42c47fb90d61fea77dc30d0f9221ec3ea4ef98f6621ac3b44ef7808e020277ac86b0ee53bce08383229de321ac3c84eef8f263bb643687749dd7140c34c8702906720d44194ee986fe0b9c133835688eb10f423a4ee7886e021a772c34503a6048a324c6bb0c923b8e11485ce9dc3133476e4edf891a125407384ec9dbb039c24745b58b0e16d2364c6b10d91) (q (ReplayFast.packedGroup 6 0x286c27180d1114e16160598dac861f003c19482f105ca1adc00f8497061e161451a8a6503e60bd43e587550f121b5c50d84e301a23d7406d80b31b6603f407f83ab122916161878329092e1cdc4d28a8103e616147ae84e314561b5e2f18e4a8b0b0b9406d80b303660be44a080fc86ab21cc3c4430f883a14344f989fb13fe282c0f985031c8d067640f82f105761adc35c83fb003e003c24b830f06220d1c36b834d1112137426b80d1129a06744f989fb113602cc06d835513aa27cc35089fb083a01e403b850d1416140c6e98d9b1b6e0d4e1a9891486ab01e403b83670de6282c3948a0e833b11b4011801f083a112c00782f101a20c54188830f0d6e3d7406d8911146a10f435080b306aa1a0c0ce89e10db629c43958a74833b1a8419482e50d6e01dc03a837f122a0bdc6b58d9f0f921d7c40e84750a2e05ec0ce890c86ab0ca4172807900ee0d9c34589e10b0a0dfc48a82f71b72367c3e483550ebe215c338491181b624424a8c81d08e924464d283291221253615d888909ae13741a68347103e125c7ae8329129a269451a494d81b60b9435080b3129a03fa4a0c9bd0f11244635080b312a1222e010800f128122261a6834706260bc415d846d0d72207c1fd84150046008400b800f00e60f6c44484d31eba222c02c88a31222280c509820d13be27fa488c059082a005c01183db062a0c4c188841d00ee01d44ee8535033a24445098a690e622a42509c5890b9524461788021001e083448885e3150a1cc4532491180ee01d46578cc519e6333c0bd81f31221277e0f989de93bb0c4c4cb8a690e6e2a324cbc63d0b99228e2ee83cd19d1222e4f78f411435222615d846d002e003c1a68073068e207c19482f10d720fec03a801f01a2139c445889b1146265c444838301261a841728075033e073c04a8885058202d41d782f70fe31fc44dec8730f95265e18a831100ee01d40c985710339222e011846d082a005c1ed831106520b9435b849701b6222c50989f300b2265c4de81010f0e1d7c3ea830d070a0dfc1c18a4913ba241c29789d98de61c7a4dec315062201dc03a819f034e064c4834997842e085451e8f6d132d222e06d831506220ca435b807700ea125c35080b3127a27bc4458ec3033a240c1c189151bb635ac0bd8d9e922b0ca4172823904623bec17c48a58ebe1f54186488b81b60c5418886b700ee01d407f8cab19621e1c3af881d08ea145c0bd819d12050aee35c881f07f6007c00b800f05761b7c1a683411116134c26384dd01a228cc4de88a5142e01cc528488b87f61ae415d86df068e222c265891491170fec35c82bb0dbe222c1a68347103e005c007807313b2130448a47ad90c61eb24ecc6b90dbe0d041a6801f001e03444ec89bf146a229c5288a1a93b31ae436f834d09ce0d041a3831506222762528c0b31279276600f800f01a2107403b80751eba143406c892d134a02cc4ec8a0b123a1cc40ce85331539276639b850313b227ba4d2ca450e6e27ca496c9cd0e6e26ca15dc81f07f6107400b800f0d461a9435382bb137626f44e089cd0996131c2678073136e26fc286889700b2178c2818cf085770084353800f0d460834352881f07f6107400f8017125a132c26384cf00e6143406882bb134a288e4518a39142607cc02c89df8bc6333a4d2c9a503e622ac5408a1f0166140c4ecc059197526964d288ab116e227c28185e31ca526960598daf196a140c02c8a2a933722ec39488b69293008400b871d0e3e190c31e8481134924b601086a7001e1a8c10686a50cea1ae440f83fb083a28cc5288a5d03e624b4526850d0e6e1ca428189f714c2394c1cc85d70e3a18f452a492d8d4629440f986a514660084353800f041a007c00b84e109ba03444528073142e02cc02c8cb491170d1c44584c109a624564fb8a4d0e6e2972445c915068e222c51989f3098e28d439b8a44922b0d041a389b3137a131c4df87371399223e35a830c9117007c0078341069a03441a3881f07f6008400b84970d42222c49680b318ca223c2658073189208e41038c60911f0b941928315062201dc03a89f705ee1f2c3aa878901fa067c0d381931211222e1a383130622207c1fd807900ea223c48a89f71292222c10a89d9133524561fd881f111e24b4059801f001e0d041a680d10dae0d1c0108017099601cc48a89ef00b232fc2f189ff12831624498c2070b5524560078017069a132c03984c707f6207c447892d01661a8400f834101a20c9418a831306221ae420a807700ea008c24b89df0d06172c423819d12a2286c4a0890c911f223c00f800f06820d340688315062201dc03a8931033a24524efc311061e01e403b8367098e207c49680b30d420c941898075092e25444f0888b042a267c4ecc63f057d254617281b301fa25363c782f70eb61f42496c34d068e22942638f5c911f007c0078341069a03441a38217125a222c447894986220c3c03c807713be0d9c3798a610e56297248ac017001e22bc52a89150166132c0398a231283016465e4931803e003c1a0834d01a2005c49888af14aa02cc2658073144624f602c8cb69263007c0078341069a03441a38217125a222c498888f898e3d74059888e92630c54188830f083a105403c807700ea277c1b386f30a6a14fc2b88192911f0d34188830f00f201dc00b800f0996) (ReplayFast.packedGroup 6 0xa9e17981ef12fd08c624b810301fa016406d8a27098a2962088c19d00ee04444758335046205b41b78a95140e1cdc0e78a6c84630cd40ce811111d60a9c51382bb103e0fec0b48a4100ea125c187836d06de137c262856912fe2a544f28a071166296416482e70dd60cbc1bf872b0d6e036c54c89111232069c1d787ef0fe61d7c3ab87d50fc220743c5830d06b211d4080823102f635c2488c07700ea0e940cc4335833a0444475816b066921163aa878901fe209602b8092866b207c0ce811111d6030445982a7144e0aec5208165066a125c1b6836f12fe2a544f28a0705921cac1bf8737153229b4262857f14b2145c29786b701b6246423a81a7104a0ebc3fbc75d0fed04460ce82a7144e0aec520881f07f6107403b801f001e04f442280cd022a044426f84cd14da143c28289111bc638346618553036208ec7058a071bea0ed45574911922205047178cc904720c0470849119ab2329c11c83011a51211609e82bb083a144c422488f85c6025a422c19d054e289c15d8a4100ee211444785cd114622be0a5813f1a21228e03b88a2911f01dc4574845833a0aec5208911111e06741538a270576290440f83fb108a245445984df099a24b40e0896c925b2964536841d082a01dc48c85370a36374470581451aad245603c8075016232ec6db8d691a0608ec6de897f0506375416d865113520a5c6eb488f833a0a9c51382bb148201e4447811b116602c404789111b6e36f4681827b12fd24462848a94911f01dc44788af8a0a29b426f88b3016222ae4c989a2911f01dc2e6888f14da137c45980b11147264c6cd488f835e01bc45945cd80ee346c6d481451bc50a9e0ce82bb103e1734459833f111e046c1538a6d152a1cdc3948a071532227e171839907850c3e20e80770a1a05b2153c19d07f6207c15d85cd1166223c08583e3002e046c7ac833f0046290420a807900ee01d426483db1e8e2a54187889f11d605b41b7856906da281c0ca897f13ca1cac48c8a99054e26a41338d771c3205cc6f7489f883a04f4284851310890c3e2ee85e3151229f435e85890d560c3c2d3488f833a207c15d85cd116601d444781110125225e7068d59028238ba447c7ab11d6290420e8077152a144c2848dff1a8605146e2484580ee374c70681451ab11eae03a81c90125173600783e3002e03cc03980f307c613b43d580591482125c4bf8a950b9a211447580b10a1232ea422c33500ee05b40cf81bf03a22464503838301b20b241d787f59e8604023d5c0750aea024a2e6c0f300ea007c0078497015a03340498335033e06fc0e881031232281c3c7838305920ebc3ad87f48577067440f83fb082a008c00b800f0576135426884bd1166289c1ed807314b2036c02c86b711462a242e687aa908701dc6628ca9029233c22e6c36913ca1af47b685cd13511eae0ce82bb140e1eac54c872b15291eae0ce83fb103e12f452c84d1144e105400b802307b6003c26a8073116601644518a890d7a1eac31e871d0d06171a3d5c6bd0632265a15dc19d14da1eac40f819d0576296426188b3066a12fc51380590d7e29b417483fb092e0cec54a872915320e644a486f313ca208c48c80d9035204043c3875f0faa210c390863d0c862a244d486b50b99210e37989e5104624641c482e70d061afc23f84810e26171c1918a890426223a411c07700ea03b44bc42bb833a29b415d86bb10450aee0ce8a6d103e0fec40482bb10472a643948a9485771adc03c807507320aec45980db10461c7437989e50b9a26a416c82b88b9b0b9c19a8215070e0c343eb87550fc61732411c8b314da107403c864313520dbc1b48a9512fe23ac28889e50586099c0d785071cb60ef470b45cd870e2a547a8897e85770e64236841500f2008c00b84d9155e289c1ed872106d218f4321897f13ca2a244d48267079a1774734419d903e0fec20a8023002e003c35c82bb08da067417c882309ae136c35284d307b626dc44b80730dbe26fc02c8313068e228c4d989c50e62173431e89d090470fec17c819d05761ae440f8845137e208c351884290470be44df89bb0d72125c4e0889f09c6225c06d882310871b7c1a3892c90471adc35c8675125a273439489d107321c7438f862f0c7a145c4e28475042e175c2da882310aa210a44fc2f9138226fc4dd841d136e178c4e6850d0a063aea422c2f908da10540118017001e138426e807307b6225c4db80591146271442b88451381215e35c86a314260c4c36f48458bc6338217cc6b90d4e0d0436f419d8d72207c1fd8021003e005c00782f1033a1b7c35186a5041a0be427084dd01a201cc51188451156294450f484583e61b5c2c2889e861f19442e342f980420bc400783fb0d72067436f86a3041a1a943468675103e0ca417282bb0d6e0c3c42b82f9148a28e439481f314920e6438e862f0c7a28f417a82170bae21143e942f987f6207c15d86b9033a1b7c34686a30d4a0084178800f041a215c187841d0a1a19d4194846d003e125c4578a810e522a141cc871f155e0344455896105f122be20e850d08da1ae424b81f30dae22bc2718a2b0e5228bc1cc8e14915f07cc19482f1003e003c06882f9116e266c28183990e3a394c2eb88898c7a22ba17cc2e50d6e036c05982f91b5e1f242a3875f12a1215e00782f1003e28d453281f30dae))) (q (ReplayFast.packedGroup 6 0xbda19ac07700ea35946d5817b1b190afe160809685770c3436787d5046321ec42e41118dae040c06b8075092e1f340888955116e08c4505833705920cd415f80570576016451582db09a2024c4d68a45039e0e047b288ee857f0afc19b82310d7604046bf878b0ba2176c2f08757151a2a043f9863d1ed23c744d64335833e069c360891c857f01e403a8213042e085454689ad0c7a0e8c15f41118206035c358807900ea125c39a868f126a226c19b81110d9e219c3ad878f10321e2416082c3066a263a40cc075092e015c02c89ef09a2131404989f313ee067c0e780db01fa02c44694789866e1ac436788650eb21ebc35d830f048a084c10b8f6b140617b431e8f1a822324d435d85d1022217942ed868313de280c31e85c90b8e0c641ff8788861f0cdc358830e901321543d747cd92d21cd44c147cb83b2223a3c4cec30e411b5e08181d900ea223a360c07700ea14bc0ca46a180f201dc17586f306cd115e0ec83528207040c4ba80d70e66040c4c142bb80ea3d2a118c0db01b2297415d891c8207035c0818116835f1fcc0d1c86310c1044635d85d10bb6178450189ff0c7a16242e483190e39040e08880d7092e19ec081873303460dbc1b4833b035e23ba0d1c67b0dae26b41cc86bb04620cdc0d1845705ca1a540f7819d11de0bd42ed836b0f922a344f4875f0c7a099c1c387e10e3a1b9c1ab410381ae19ec118849702221b043c481a3033a17843508a6509d21aa408147898cf60dbc1b4833b035e238a350c6bb0ba217942ed85e1143629a4532863d0b120f5c2e3467b8cf629d43938a708cf71ccc3968a9c835f08c403c80770d421ccc45b89e9035e1b5c4d682670cf60ef470b8ddd0292345236bc07900ea0b6419a46a1873201e403a89e10b9a0ef433d8335133d19ee03c80770586099c72d8ded029234aa2e6c2e30785115e09e82310042007c00782070196068c1bc84570b9a0e4c35d86f30e39115e007801f019619ec350872d114e115c4df46a19176274422bc0af03de115a33dc8e30e5a23ca2e6c1ef033a176c22b80af1111115e03b8daf1b1e052467d411182223d8a1fdc5b710cd044606b849708ba044219ac64305710c3e12186cf054f1ebc42a8864822310742888117022208c41b781028463251439989548207068c081819c834726fc39989cc833b0cdc35882e50d2a07bc36782f5033326f442f4117822e29c439a89fa822f1ccc39c8a0a822325d43998982820717442ed85e102061ccc532888b14d1040e540888b1519035e010800f07f6207c0ce811113920b9419480d70a02040c0b48117033229b454a869b0e6e281c1b5897f040e27940f786eb05ea1f343ab88750e0a188c31385a914f9066645989c905ca01dc03a84970ad2142c0ca8a951482246434d80b301b20bdc42287ca822f035c0ce811113922a5434d881f020605a419482e507f61074010800f12fe081c0f782f50fa21d6c40c811714da1434394873708ba130c26c8a99140e289c1cc8231155e384c2a98e54822f140424b84d50992290452c843d08a1040e06b881f033a04444e48329083a125c4758199022e067c2ba850f034622cc05782a70f961d543c480fd0206036c02c830f14b1068e06b81110332045c2ba819d0669066600f800f08be034a08bc19d11d6035c08889c9103e01dc03a81170332068c53681af034a06c44598919140e038c1cb81928347005c00784d509a222cc0398a27015e24f20ccc8eb083a01dc03a850f0ad2065448c81a3111e281a0cac1950636066208bc19d11d6045c6d142318bba178c544888b14f9045e03b8ddf028a346206bc19d0222272403b8231022e035c0b688eb06a602bc45984d514da115c298c5cd02a213360a38d0888af01dc2ae88ae86a701dc45588a281af045c118819d0222207c1a98a271392007c0078a950d36035c06584d5098629b439487371532281c35d8399155e1c7c379837881af02b419482e500ee01d424b80c311660bdc02c87cb0eaa1e2407f80d701b6036452c8919097a064c15d83970a610d4e0568117103e067408889c906520b941fd807900ee008400f800f092e134426c84bf14da22cc0658a590d6e036c22b836b152a25fc10389e50d3607bc17b87cb0eaa1e2407e80ff0aba394c71d83531bd5115e2688808822f08c440f819d022227241948117152a272452086a105ca01dc00f800f092e24540b680ad01a2137c26682f714da29643e88503087a1d6c40c8452822f067408889c914821a84118881f06520b941fd8077003e003c24b8a270dae2a5422b85dd15121af42c488230cea19ec48a816d015a034408b82f70fa21d6c40c8931099229b439487371532281c1cc894892632964496c43d08a9245652089c9003e003c47580d3016a142445148238042003c4984457801e272452086a105ca007c41180ad01a20bdc3e8875b1032125c713845508ae10f42ae8a59099229b2488c1ef1c95208e03b816d11d602d44c98d9e8daf2724010800f14fa0834179c1f30dad08c6179819d103e0444118833583a62022179c19d103e0444118849705e623ac0e68808861f12fc51342f39166067c4e48329015e0a9c3e587550f1203f406d80d914b224640e1853105770e9441142a786520b941534231833e272419482e5039e23ac0ea88b3015e08c43c487550f96) (q (ReplayFast.packedGroup 6 0x1a2a3c8c79110d61e7a33dc4ef0cf51e963f687a491e7108430cc61b0c321a2a40bc2770036021a1aac355102d237e013842091971c6429d48bf87921a2a45dc113064522de0f082068f47213c3d147b38f6621ac3e048b389de14ea457c07701423cda455c0a109f604d2451c6bf0d7614d244dc02d00bd1e564278794911734642b08d4091130784105488585de0bb4015453d8a7a3b9a3e3c6430e99155e41787c68aab062c29b45438aae150c2a485551db5150e2ab8ecf0a863b4a2abc54b0abe155c766487b8c2e108229ec18503120c8a29cc53d082214e243cc413083614da31dc6410c761082430c0eb091d207e35d839f13b11c7e35d871e8f9b3d543e68a0b0e4e283a40cc41d08be144a3e6c72f0e6a2a723c3c05d0ee71dcc4358760822f1f3408b8f4d14d919ee2b68510866b207c0ec841d039a14440e9800f003e0f041dd8e870cf6238c4778335110a23ac3c386a50d4e033446d88cb0a0602cc6de47878d721b8436f8609019119ee40c881f07823a1c1db83bb03b210740e685110386074c3c38077082a19ec35d886110f214142ab85470a0e291445b891d13d2049c6338df31bee338c29b83230982084c06b8a9490f301dc0078079003e34dc6fa8e5b028a36f406583011c8209fc4b2812711f5218603b800f00f2007c48689e1024e37b46858df502a2364406583011bce09fc4ba467b9032207c1e08e8703b210740e685110386074c03b800f082a007c29d867b10c221e44868a7514da27840938d0b1bea37dc0a886fd0e1236446fc8dfb0196193417c487980ee1ca4283892113da049c6fa4861903e076420a841d038614ec03b8a71123a27a454e81270a3a37da40cc81f07823a1c1db81d9083a073428881c303a601dc007841500f2007c175845306ce0da429d86850cea032c430881914e223bc45b89cd0a8e02bc6df4819801e007c0658e871032141c28484691469218603b80751afa34dc6fa8e931b7a05ec0a288be908b1ae426e878e9087017c3b2c85b0ec920fe19a88ea90470c0412f46e58d721b9240fc7871c35207620e84150a76207429a4231846221e240ec07700ea0e5c07681929033238c39488f28f5f1a9430487ae8fc30e643a183c28187030c090435985ce049c1ac47d585ce0d62048c06d01211f4e43d88788f9b045c50347af8d720d2c36f47ab82f604a23c7c60d1e511e363ff885b0eed1e2e03f800502511e2643d87e08f0f01d43afc19f012d1d760a48d928bf317e43ab475b85c2025a3acc2e1193d1d5e11085ca8eab365c2138cf68a630e5429846d79b4633fc0a08d928d43166c345466d8166371a302c199032915c635d852b0e3e0c6c24a4531843a0b4c15a44778d72181436f40d785ce0e2409386b10672036406b4473869201b408f445788b21a2a122c60905f1040e300820e81af05f41868f2d0f35032608180c901ae045c0e9824486a70084007820b060d091606480d70206045c122867a866b238c39988ee8207032406b849709aa137c081833506de0d4c22b85e50f56015c7a382db058211cc1878215131e1cd44d644738d1e1a4c522445794561cd44f7435392aa1cd449a4335892e3d1c19a82e30f9a0dcc1a9872f0e6a2a74229c39f0d410d4e49a89ef0bca067219ac9cd0e6a0b8c4d942f78eba1f4a0cac2e505ed040e24b8103019213540ca88db0992237c21e80d70d26230419b86b109be235c2f286cf10be1d5440b8454832b03240ea81030192132426f84d501ae115c358807700ea125c1a985010ad2065419a88f7120e240c48483370d26114a19ac077066a11cc68281411b3911ce03b807502f205d46b14457822a3282229c5e5087a1b3c229885f022321cc40b41038192135406b81d5083a144c08187350e4e044447988d3048b0d1444f4111815a01dc29880770dad040e20e851300ee23bc36b80ad00ee14c2064c0d700ea005c0078497020604443ab8339019211dc39787271416255433688ef08ae134425e80731456297402c85e501b611cc0578571139a040419d86ad0f1a0c1c3ac81ed0f5e091416081d9012d11ce03b8473196232742ba81491975115e33688ef083a291428980b108ad19b64aa807700ea008400781d102da0dbc2b4850b139a06545228983040e02cc48e81ef066a363c0b98d6688ef1d5c19c86b100ee005c007849712b22a7439a868f141e11dc26884bd0ebe01cc5178a6100b2179406d86cf10ce1d6c3c78101033e15c4479850b02d915c603b883e88ef292423b80b3016227441b788f288ef256403b80750042003c23b81d102da0dbc2b489d1032a081c4c3892103de0cd46b381791b6111de5248a9d083a01dc03a851311e614241a98d9b1ad215c40e38dd102f62482064c0d702221d5c081801f001e02b40648959153a1cd43478a0f0cda11dc3afc3390d62125c26884bd145e298402c85e501b61b3c1fd80fe8cdb007c007849701a227442688a2f0bca06744c340c981ae04443ab8103003e003c24b872f0e4e282c4aa80c9139a03442688a2b0bca06744c140c9803e003c064847786de0332064c955015a0ce43588017001e125c26884bd08be03240398a2b14ba23bc02c85e501b6210c07f87870f1e1d7c3ad881d10ce1b3c336869108ee2a041e685ed15191d5e45b872711751b5e0a5813f029a3442360c2e50166) (ReplayFast.packedGroup 6 0xf6a4bcc207041617f417c460d8c1a135c4bc4d7d845217226bbc4fb026d266e295899b0d0a2552111c02b110a088c19141a981b206a40804d71871e1c3212bc401009e095a6b5c6950d9d35a637687d49acf1a64284870287f71ba438640fd8d2612cc07e83fb0d9935963958c19870a0eca60bc63d0e410e0e1c183b2982b127423a4b73895a1b325b8c0b301f9175e2eb8b7316e2174c5b745d78bae17842ed8c148baf30642eb8c169ac70e0c0d7c73506661b340d783b29ab313bc21984209367011c4d94d2b882621e643c8535074a1c72658c8090f9d218e65888629a2b116422e8a269a1713d409c49b7936e1d82684c77d102934163b3881499f71f744074cf38596020c678cef50f8133a60bc808291e70f144794ce3885a0f72455c4fb0335063e0c788aa999f16243454cc989060f6a479c42f11e5331614a808299870d4413547f9809e0f141ff87f8997f0cb43654cbd852e3bda65dc173008e02744d94cb7813a312265ac6f3073e1c72658c39d027132be14b8cab9e0a220a654c82f0e012946020802f07de21c44e28a50994f18d4428877a95332a640414ca18ad2143208ec11d02160c8a158c2b105660c8a64ec45b144d0ab615482ac98cf0584050813898cb12142254c6183fe00aa624c17502512abe2b9850c936726cc0944a8183ca0c8a227c44f15012aae14b8a1b153b3bb40414a3d878a28f254cc7a30ef12a5601c8f56952300ec039824d012d2a3602a83229513027405b4a8582f201fa540c0f7016d29f60508a698072117c08a80cc94cb0a5c0414a5d88c2144a52cc1e90b21295611c8f1694a303d402e4a49843a0ada12bc42f04ad29061488080947b18444a44a398d4e0d0437043d188de0f4214fc29f04e128ce0bd808283f707ec0154a2f81961ab40664a2b8aee14421e8c5b307a1289e30a86130d15288e04e81450f55287e0f485aa943709fc4414a1788de0f4a441c1dd1105284e498868b0c2a1082507c5df15ad224e449877300b5282e012820a81ab1e3477b40cf81aa00440674a078c2e09c2501c5a50b3a27ba4ffc4fd0d1527de1578f3e93e7167c2cd89ef926214424d6c145135927b60bd807e93d300d40ee807b1df23c024e0c29113c21dd43b58f0d138201ea391c39f0de61c8a350c59f0d4127962c485c893c30a4477b49df852e3c2a4eec43f091d276632d85aa93ab0a8c79f49d182323bca4e6c48b01e127260f082748bcf17ac0f885e6938b1fec3b049c1800609a24ddc09d028e04a24dbcef500fd26ce3ca877900fd26b604e812893531444289857508cd26963548468934707741344903809e00aa465c5b70201224e01f8f0682b305644314883852e09a243dc1df005521ce3f58880821f00f408748718b660f52436c3d510d718d4428880290c7028409a4861807e01fa42dc42f07b521562188051010d205e30e82728b7f009406542578b7e0f72125c24b04ae0c8a320c437102d14f603a853c88d71904235484f8cfa240a424c6bf1dbd035e0d080d686a70cec1a9481780f2205a423c07910f520ee21988ca906b051444947f9885a211a3f6c6ad1e451ade25c8aaa8b6b1ad42da44758d6e11d2366c6b10d991b4635886d08d971ac436546cf8d621b3a387c6b30e1d1c2e359870a8e1b1acc38642f585ca0bd23f5c7f90fd51e1643187848f771fb43dd47978fda1e5a3bec7ed0ef91e9e43687a68f3320d43cc483990aa20ea3dec8550f79201e42a88068ce321cc338482f90e621c2413c87310711f8e43987e28fff20bc44140df909e037a3eec85b0ffd1f6e43588488fb321ac413430d8fba0c323ebc7db06191e163ec830c8ea31f5c18640df8f0a037a005c75100151e3e35c878e8eaf1af43ab45f98d7a17e242bc44710c111de1a584768213042467145ef8bde215a4cfc6bd1425266e35d8f32932f01dc79b49938d723c824c3c6b91e31260e35c8f2e92f31ae479242638d7a098a09bc077026d04ce03b8132827301dc09c413b80ee04ea13ac07904e909be03c826e87c30f141f043d9878a0f624b6c0751dcd021e03a80868e371aec38d436785d60d9a391c6bb0e451c7635d871c84e701e4139427780f209da138c07904e104d603b813488970f1c22546e38d721b8a36fc6b90dbd1b7635c86dc8e431aec39040ab85de02aa370c6b90dc1172e35e85ca92c31af477145cf8d7a173a2e3c6bd0b8d172635e85c887bf0f141ef43db878a0f6a2c8c3c90b2107ae17681ea92b31afc77049558d7e3b72246c6bf0919125635f8494891f1afc24744938d7e124a064c725019125462618f1e929b2134415c84f1055043e191810f05fe032a4a4c42f084124c627989308a1f10442874851905e21422aac7090c6d013621a84ef0ada1552025c04b009a0c8a4a0c5b30bcd24f621984ef0ada14da48cc02f01f201723b3c7ed0ecd226e020889a8423010448c42098422004c104493189e21a2a3efc30d0ff21f7a3c9c86d0f25247601d825504211dae436876a923303ec1f6805c90b300b442c48ab80ee22aa48ac6f10e3d241e5c38b7b0e5a2e22156c2ad0645240e341861b0b96192a248c6bf0921216611d8f168ce3216433848fb8036082a40bc2af0c3a205a3cec8350f391dfe2a680fb0369018e436877e80c3018c00080608f03216c3c0482190c6208247bc6210c3e)))) (q (q (ReplayFast.packedGroup 6 0x31861028c60941700445054fe982760bbc0548a269fcf1af435f805107c13f96779862c8983130421f84629c6b15142ac8e349fc71af41f04ee1887e3b827f0c2e104113f7e0ba812a9fbb185c15182729fb7185c1518f1a9fb30bbc17581389faf03a40718aac9fab15442b28eda9fa702840af803d0602034a4ffc4ff13fd364630b8d9090f700940994183883618b2087c18310f6043a3ddc7bb10293f4600a8029040d3f3e21a80869f9b028409d4fcb882618b27e4c6750d0616aa7e3c6bf01da0c8a7e2c1690cf53e263ed880a9bef0c0410448fb81d623ea3fac1a70fe9220e14b88829aff013c6bf40fd867203f26b1c68f1ac527a613d89e89bb70cb47c44d0f827a343a24cc4991bed2dce1fa8dda939b1a4c5b9405380a627327cac4991f293ca601c8f289e5b00ec7964f83870a3e0a7bfc38b1efd2ad62178ab49f8715dc408499b8992266a6b5c32d1ad535a61c58d6894b3185c4e4461f8c3e2962072c33f01c9215e35f885688ef1a8c23b4a7d82c229f27e0c4f502ba14427dfc3ad059936461af8d91026523ee0738483091223ea7dec6ab0b4d3eee1ff8a949e5f00f479748af82c222ba7dccfb7032e32862778ca09f6f13d40b1851286b7185c1ad82729f6b00ec12a81e11f6716841054fb1823a01ca7d7c5611f5b03dc0da4fab83461f927d4c42d08413e9e05e802a917f0f1c45f4cb7827e32da7d2c0f5151304fc54446dd8d4a1b727d1c3ef10e13e86142807a9f3f13244aa487387161bb41ab88730e193e267c48199197d3e76050813290f70f1402a887a8987039c26181209f371c8440f839906ed3e6637587029f2f1a7c0ca4db98d2e36e27cac51b08e90d4e35680c706a53e4e34885e10d970cdc3654db98c4e36e2709c3391c251fd606c83310fea0e0a7c8c39b05691836352860c9f1f085411f4f8d8d3606527c5c41f0c593e2634a82f49da71a547694f878fa60fea7c2c3a30e413e0e3958f818dd21c3a54ec82f10bd220e54e88829ef73dec6a041af8d1e06ba7bfc6ed0e1d3df619e86ab04020c1a7bdc4271d491b8e35386e2808b010c02287848dc70d043714d0f91de29c42848a34938309ec4e04a45828e343a477c8ef0a0a141c52248ef91b6140c47749098a3214744844f79878a0f1c7294f779e12011c3c688709eeb18e44a685209ee71df44184f71805209c27b7c03b05f609441034f3b83ba3c02124c2490b823cea6c6c4f51b193dae27a81631ed53db619182ad06b609ba7b5c35f026d09ae0ee826a9ed30a445208f6799e20b2a7b2c29105953d8e20c864a90d716cc149886a825b02743c9812c9ebf0c7c12d474f83ba0b2c3a787c29e4701447914f579eae02027aec04710e13d662ff85a882ef1064015407f808605dc03f4a2f89c2264a47dca2f08c60332006c00d11f53d5e3bd88510c6d3d5600d85af07b90f561f785b307aa200c428863294ab00c452a486b90d60f527a8c63510a71eec4294f4d809e0f727a1c5890b8d3d06137802502713cde09d802504dd3c5e02083ef1e2e27144384f33814a05fc09a4f2f8602081a0c7c15f031d2ac60b28ab09e5b091c0ef82069e53027c08280d09e4b16942ce868a9e4710c4409880b10a21f64292852102de11b404383e1051e16c431c4f21838a021a78fc3c1077a19a23efc2e707121f7a78ec43700a2170c1ee4f1b86be09ca46fc07709fe0d8c46f4f198c22356448a84209df7082c10481e306061a2a77cc1e106be09d2779c41b0a250f5602083d49dcf0eb42b181ba9dc707841374ee1897a123a76fc4ef0ad61432553c52d154d3b76277884696e30cac5b8447581ba11d2385c6e90e153b4e19686cc951b014c5464ecf90d21b3a2afc55f08753b36277842d0a693b16012801301a13b0e11f82a70d9d39a66f58eac9a0b341421d4949878a252272ac05108620f6a729c0e7092138be1ed842d0b0138660208a1691bf237c09c486182f6218270ac16b019d384e25986930d99384629783a50e41338e2488ce3091d26de01f89b700bd38360b4837695630f041bd40e5818e2ac2070c0e501c200aa3c3c03f0f0e02026ebcdd71bb6336a408c1690a291e563ca8810935b00cc4d64dfb81d600aa6fcc2ed03d224c2618c42b181b109c7564c0b803609c255ac5c307c126b64d681450f2a1dbc03d4ab38836104435e86bb0c952ac635683069553109c7554aa58d521452253c82f10f912962538aa5094a2a9c2518aa8894b12ac2528c0e954b129c6058aa509723032253c4a7156a2ac425a8ab2956b12ec25b8c30894f128425384a9156937de28c84749be7109c69e4def9bce37b62128deb884e35225b7c59516dd379e7568ddd885634fa69ac4271a69376e1f78e949baf0f9c1fa8cd89b5f0fc46d74dd39d5205ec6c04cbf8d2a32fa6dcc6eb0e0136de17b88769b671e244374ceb9d56339e2138d46984b0f9c1f58ea4983f00fc02f4c1d80a60f72556c03d01951eae3d58aad07d60fbc6754aad8f563b141fb8ce48f570f9c1fa83f119cd1ade77787aa895f2ab435b84af094a127c61244af983e12bc61846b789661adc2558c1c9b6317c44cf4daf87ce3a5a6d5c3d70c9536a602383d49b3f1c24292499782ba265a6cec46f07a7011c1e94d978c2e09d26c9c1391b23009413a4d8f80820f4a6c6c35f027135fe1ff8073099e) (q (ReplayFast.packedGroup 6 0x8d411d8e4a97ff1cbc5ff438386620e0a71ad04f20bd156e2ad8e349e7709e479d50b58b3a431276cc3471db1039e26480e690c70284431508b871642d281ac427211540760c69034a02f014480e44c18d4a130277dd0171df5431e37784209c330fb470c5083899214fa02fc031046a017a2cdc59b210543160f185c30b211e6e3cd817c974f2e9c5d7849d1751430e32183a30e390a2e1458e6887430e8415e50c18e522ff25ffc7270e5a2ffa85fcd3d008e33d2145c28b051238f285ece691a660a1c69250319cd216546924f679ece02027d6c2d72061365e2a68fac92330fb40208e19138a24624ddc17b13763bbc789494d929a18ca323c647045216320afc4ff02bd1e460ba8d970f2232da85dc04f0b120f72766cf5708fe1c1c7664fa989f601dc1e28fa8a00b00b403d4fcf80923f3a767c2250b1e172a3efc07503c2401225dc0d909761f7c7674ed98e9217f436f4ed789c228e21c1c1a70705039e0eb834501ce048276ac5fd130d3b2e01e8301041d3b1e7638ed70a8a3b2a763c5470a9e3b1a764c5431db23b242ac8ed48b23184c2c850b99e0e42de684843aa16b1bb41ab477f82ea1dfa075c44701d602aa859c5730a2142c68508c7ea15f0e4c37b50ad80a210c41ee49a39dda268a7ecc15d1fb142ae3088d58a1530fd478842eb85d60ba40b48378a14f3c0414987b38f660b2a852c06b00ce00aa851c5cb0c953ebe0b584ef0a2524762d0891c9b2f04fc7d742ed85da0bac6cb50a1884e314a481c2ed05de0f14481509f82c63f6284ec4df02453f6627a8fd8a1370194015508d819a0cfc06950838b3e284a82fccdd07e23382827c3f507e63ad27fdc05108620f1403a904f1eaa3fea0afc0a106c6057a553c431154e413a770c5111dc2144a2c6c58d0b913e8e1d2885490f3282c09a405d90f2017484a48799c3e017643c842701160174652487980ba022c66d426384c63d0c2d7820a80bb017443c905f084e0fa46a38fa30fba108c4078d43087615842a88d412106351282fd09900b929462118d42913710946a4405d90f2379c02e8a508ecf1044289405d9a7e226c82f8eab1f4620143b3842900ba05ac753489b87de423202ec02d060200f4020889b00ba08bc07985bf8b7e3cba82fc24f20bd420e22f8ca09bbb13d4756813894a337747224879a13634fc84d808b19b6420c84d8e1f1b862944755447b882615a423d8878a107426c32d9082a137022c2139095213232946a38a5119fd426621390978cb641c46a45095884e34627d1c0411f4541960ba9065196d424e21a8edca123336c847c427194920062378e190e12200441585209d5b0d441354ddd8116336c6ee8ead1e2e423632d8eaa9e2f00c478b508b88523a9a844c0a102bd3c5e11c8f169e8313d40b18f40a10f109c6a55085944e18b2841c42b1d5942062138c82a0f741ec65b507f884e3a5283ec4271a4941ee7fa87978f2e20c21e8c3eb07a141e64d187b90ee201ea83bcd2520eb109c7224f519ea2268a2f4c3e70bd141ce8398d25050638da839c28b050234b2838c4251bb941be4b181f312f541b60738492a0d700d40198daca0d319fc2d550678546281a832c79310521492534c16b14d1415607683e09fab16ac35586a91d893786296848e9b4b1ae435e86730cfe41526cac55b1fa91a1e343814b02823652343cde1028a369233ec67d0d0d410e0b290429f77013c7dd410f82ce043a455c8ab027141462779050971b2d540f98b8c9e830d7c7a0506388020f6a830c2a106b5417e2d08df6a0bb05ec6cf505b869a1384090505994721b84351820ca0af0ba417682069b1b058c6c6503d85d240f2761c3371d8541562d6860e97ef013c1ef461f8b76187a009c0250026034a0acc72717ed043e27a8f3302ce00f403b84f502b2028408750538d4a136c5b54d9d8eee1f746ce505188fe10b429b445788ba115a827c05107b5413627a81630a213fc61808ff09fef05847fb504b85e2081a804c54d201141260a081b4a08f0d7c633501182d64042822c16b0a29410e2ba845f0a29410611d8f1698df0f240f1802a8c3b1874637503f855e25b281ec33b064540ee2b2843aa0730bf406750378146118a81ac56d09de20ea819c4350316021a2f4c5b30bd14076218901c830306044cb5031843a0972817c6b909d517c62f883e0a05b10fc248502b87321c82814c09f1ed9409e1568270a047408c206502587c211b47fa412b82de04aa811c47f07c1408638986f6a03f14b42c0501d87fa0f7230ec4370d761af4157861d0c95406e265874ca0330c6c18f82b6854f0a9c12041b9875a15940dc501785d20bb410650158b663faa809c039020a027c06650118ad61452807c251048e0c8a806c4031529402e230868a82bf057c09c500988de3fd25afc2c9058a2d7a803c4031f614016015809f055906660cc8ed2a007158421d50018a661d3217fc03b04a20bfa7ffc025040d3ff615988549fcf10c47f34ffb90ae00aa7fcc2930c6d0646159819112d90296052813a9fef13d428942ff85fe081a7bac7091ee93fd60ba85229fe71f8c3a84ff18142057c5564fef89ea04da7f6c5731b353f3627d8fcc9fd70a4c31a4de3875a0b426cdc5110a2a11744984c6789ea319a6c4c075009200ec4424835906a36240a581511bc5362641a8d891b35) (ReplayFast.packedGroup 6 0x137c1838bf700ce30dc64441e78382075c0f38399067e1d142e641e783ce0cfc00c81c103ae0c1409085730b1d16e6713814b1b8d163e171866a83cf0dbc0e081d71b46096c10f87671de600641b4833f05d216f42dc8307018a079c1ca83b9076a01941e4802b0b1e192c33141e787920ba481e804b03ce00aa2dcc68307921a2401d8efb00ce096e20e8512843f0dbc0e081d71b463bcc00c8369067e0ba408f8b81024602f4180830509c213242b9821f04b60f0c18e83990b7a19ac30785b90ccd16f64988c4084b70ba419f81c103ae0dbc6d18b81023e02f4180812309c213242b988190ad20da410f83051de600641da825b0c1e369460b903d045616f420b8c4084b70dbc0e081d71b461d9c19f8b81023e0da409184e10ad20ba405e8301099215cc40c821f076a0c14779825b064233ac2eb822b182e105c7d3425ba07a1af42eb8c95084e317a10fc2dd04b60f0a0e0c36f067e145406390d706de1454072803b038207ee12381de8383074c1b7851501ca00ec063833f0986048422c84db09b20704208841d082e13d427980ab00ce003477d8c6f07b61af461b860f191107061b7851080cf00ec03381fa81230034043888e80330dbc0c181d300323f946d185108033283c10f82e9067e0da41b78091186a34ec0e981831f96422409c813700320e5c7e3903d0a6a19cc0cd83070116296450583c30382193c15b44a7894e1c3a10fc897012230d450782e9067e3f2c0c1836f1a76074c86d821f05c601b4032806f1bb20e545c2903d07860f7435f867f0d72196455f8c371935225e174833f1f96060c0488c351a76074c50790db2106434c44b82e300da01bc2eb8b851bb1436e1cb8fc70a6a065a841cfcb067e196c32c83c3072e3e2e1ca8dd9812e01940434a0f8e96024461a81d303063f2c6ec8397141d376619f82e31649368e19f80c709aa0482507ca0f0b05357607580ab0886139269dc1d31a3f0b8c04c4a0fa10615fa048c2e30122074c04c806903be039419f831903a60f0c1b78099012201bc32c87491fca347c5078d239a4633fc6a1814d1a31348e691814f02963712691cda302a2388a507ca0f19d5347e19f81d306320f0c04c806906de3f9404881df00de0c84174804b0cb21d243f081831f16208c1b480bd0456422411185d71c96225c7408d47050a434244bc8971c06050c0a48d1e9947328c69d82391a453556308862c9a0f35540a481471a0d35566ae81451bb134067168d570282382a522cd01148a3552411c4190c59087e7e581830a7502467e58319043a087c0e082df03a602420e0c087038201b44114b2583ae1d2c1e1482385be0cfc1e1811f0cb2208a58bcb2f162e140c592435987120d627cac51d07223e0255ecabd15de0e247ca48d791ae23640154b1980de2c627b1c40f1ec52c660e98098962b2c543998b18a1ab1a4434e8b1891df23bc4714f9595e62af45778b0115fe2be457b869d0a3a1ca47c08b7f10fe2bf44108f9515ea133c3a48a3896ff12b43968b7ea1a32bac5728aed15be2b745748ac50d321c9c865885d0d953a0e3498699166908c65758aed15d23e0411886c896632d0428e8bd4949b0cdc5264b0b858643524e6c3371399283e5078b0a95ab2b545984a0f9d06178c5074e83965a179456946538ca643426dccdb9165a2cd457e8ae90c4e0b0c7414db98d920cdc432885f101220bc120821515f22bbc57f8db915b930de2e885cb0bad2dfe36482311efd2c2e5bf8b0a9847308c28285071855308e6118509186d2dd65ba850916f53b260e08397032d089e1ca82272079150e2a18ec89157070445550d991d6236c7bd4ee580de3b9246dc8db095a238a86bc1d3023d077e0ef820aa1ab085476150d38e920be2868c5cf0c1d11d628f8474962738d47554b0f96261c9c587509d97ee0f6c21785ae9f4f10841e48c40961b338474e83e91d5522ae1cb88aa95ab2c342ec85e515a92c3656585db1619311e20885130b05310622586f70d1530d635d839920792eb63968733188d2e161ca86bd045240f2455c8ab03252cc65878ad70bba2cc25c0c1d721392dfe56585e1161d175e2eb8b7f0baa178c2ef8b8496ff2dfc2ec85dd17012dfe5bf85e518812cae5e68b590bca2eb2591cc4518861ca461a48ab915604ca115c22504552c7e2848507146d08ae1158fa69587350c560c4271d4d2afe55f8ac1163e147c5954ac18a3a146c5914abf95822afc28c8ac2a19f2b9c575850315c925664ac83dd09293e9e0628fa68437087c10d50cd9b66422a1d0c21d010a0e827afc34908e601b47af50cb8dda1e243e9908b052635c230dc61b0841432623685b117ed33160bc8cc4a18b0a5c7ab421b843600aa82fc68908cd1bbe377871a9e9f05ac7f24f0f86023cb2777c075086e3c3a654cca910bd3b1e30b827299f7165475d4cd58b1607aa65fc6750d0616b25e2c2250b1e07aa12dc3190622096a4d1c291148209e44d14bc182f626da5b5c187031a403a511ca231dde2182530ccfb0875117622e8ca0949b08541618cd4838f0e5c0e3819a92430e247a7490d899e2daa302c6950c0a32fa484c90914ea293428f890c92132424530851b1241150e28b85431d8d2cf659e8bc1167e147c5e54b3d978a2cf428c8b44978b146c28e8bc4a067014481980989e0700c411a8f02a09f))) (q (q (ReplayFast.packedGroup 6 0x1aac76c409187321cfc1e14069906a04dc6888d03027e346a033cd0d1a86051c67f400d867e0244063800d09b604841e08a38801b0b8c0064019807607ea006c091018e0394226806700320cfc07981d308e6130c08f8da300d2077c4448c35001a078c05d8dbd1baa318c144903d072e14e459e8dd083c730d469b8d2f1ab6316c13e903d072e14e459e8d56817730d417880bb1c6231a470e8289207a0e5c29c8b3d1c5902ee019814b01761e0c3b785bd00f500360e98091018e11cc072833f023e01a40ef8889001a0d4c5058c6f00de368c261801906de0da40f1839711560f0c81e8e55186e194c2118c9483c730d41b783690266079c2148c350a720dbc09b8abf1a3a34c46af8c5d04fa40f40f183b91ac1079e29c81e703d6053455f84291a7107ae29c8cfd1b7e053c55f41e78852345a0f1c6fd0aba2f220d2cdd7161902460d2809100ce0dbc19f81e3043e079c0f5821e83c70cfc048830105ba0694337806706de34940f181e703d70efc1dc8b2483cf074c2c181151a3d078e0f381f103d5069633780671a8504de09b84cd19f104de0a6814319ed0246048866f00323522048c019012204dc1dc83b50cd504de09b8091067e074c08f806908e619bc12d806706de0da40d28d470bae0b8c59286bd170a40f40ef822504de078c10f81eb0c4e178c2f08c1a83c7078c72d82811c81078e143827d1c7504de048833f03a6047c034812108e619bc12d8067003204dc3fc81e305f2351c2eb8b2b1d9e082c81841e386de0ee42b781e7034a139435f903d03be351c59585951c8d04de048833f03a6047c03484730032163c1dc8137034b1ae4353856b207904de1dc83bf01220cfc0e98121023e01a4239866f04b600646a385d70e961af4272903d03be0c1c33c88490b8a1992048c33f03a6047c034812108e6096c033801906de0da417480910d721a9c82d824b099e1b6418383c31416082c4448397073204cc0f18539082635fc09b81e7167a107c7058e2d027e374209bc33f07860e641cb8539072a04dc313821f034a096413e8e871d26154c70e41a597e22de45f282c304ce396a09bc33f07860e641cb8539072a17442fa81a5157a2c445908b33026e3d820d2c53907162fbc6108b4b184e30bc28c81a5024e37921c5c38b16f630445f38c3318720b0c7b0438b8a0a096413e8dbd1c3a04fc6fa42599cea385c2a98e728123174419f81d30242125c08f806500d2015c239866f04b6019c00c836f06d2183c5c282e30fc21c3c04884a70716308c0f5862703e217043488b0b04b1170661d850518590e2e2e0870307162c8c5f48c2917e6311434c8267219a3e621c5c68f07162de45b18bad0d921d1654e8f9887171a3c19b86cf10be20bc1c58be517b22eb47cc47039856310c5c18beb0d260e2a2e0c6270b822e1c5f682c31cfd170634885c1120e2d845b28b890d92099c331c85d0f12422a2e0c69103e20cdc58586cf0cc62f8a253c4a721aa189c5948b35166e2b6439681f11b71129e5698b2d165e2be4347838b842a0b0c187409189ca1f8430786bd0ba2125c1b7836905d2079c3a287250772401c0ef85c1060e19e434688490a2e02445748ae515be2bb45bf8ae681231c0c0488b9917a62f543758f990716129a3a2c1e70fc2183c5c285d107860e5c69b8d1b1a06434409f87451aee34423a2c70301222f1c5988eb881231a4404886c90d9e0cdc483872716b91c3e17181d30e962c942bf83971f9e025a048c85f105e1a440488bbd17222efc3938f98812321743c4869101222e6c5eb8d691b8a04fc711409190be20bc42e87890e1e1c9439386f907862e741cb835901211c3e7cc8d670dd22e72381cbcf17722e545e68b5917a21a6428486eb066e1c9c3818a9d0d9d19be00c8c3085bb074c03682dd0131198e432885f107204442cc866f08a1198637583591b663e622decebd051239fa125c6a70d720cfc17483bf076a092c51c903d022a01a42b5c1df060d107e0f38ae715d62bb43948eda826f0b0c09b44138822104c620425b85c62c6212ccbe70a0a2f8a10fcc23162d079e867821f03ce2f2210fc5090a0e2eda0f5c21f03d6141c2818acc843f2ddc5bd850515b1086e399872917a907ae5ba8ad083cf14145de4177883e05da0e0c41d082e00aa033c1c10e9607040eb821f00ce04542b584ef0b0102465a28727168501ae024808680cf087c034833f0382075c09084df00ce416c1b4836f1b463bcc10f825b0ad6105c0f3857300d61d9c27a84ef1d92183c5c2809104e62f1484d406b867e01ac12a821b04b2429418383c30cee0e5413981ea8ad707040eb8da306de144a0c9c3970ad6064a09bcadb15922b645698ac715722b3c13386270a3e39da033c21f0382075c1b78369067e019c0088025017a04842b9856903ce071c09b80ab0cf20c1c239820a838f0e5c0e3856b81160f0a0f3c4f509e202aa033c33f06de07040eb8da304b6019c35f84c91ef2039c062836918ce087c3b381e70ad63b248368581009e0ee41118dd88ad7075c2b5852d1f160f0a0f3c33f06de07040eb8da304b6019c35f84c91ef2039c062899b043e1d9c779801905d20efc1da903d009608ac111864b0cc1019e19f81c103ae368c1b7821f03ce0c7412d8513082e13bc59286b90cfe19cc19086bd03ae0cfc1df8581022a) (ReplayFast.packedGroup 6 0x136482681c70852318c6348c9902962b520e3c6bd189a316c6278c5f029a2b520e0c6bf00de139209bc00d017a01940ff8205005601bc09983b9067e0da41b7800d0176039c1df80bd060204840bb81ff04021aac1748d5d01520704341859d026e025c1588664838304846ae80a90d1613fc1df87e10dee18ac30c866482ef07fc10085a102ee17b407281c682ef174424b872505d21f8404b80851cd20394156819302ee348c28a84591fde02aa0c9c1931cae0a0c699419384fa0a24696417795ce2ba45758adf15762bb434783890a3a08c2072d08118ad02f609983bf01ce02ec00686ab06de0cfc66980e5208a0454062817700ca02f20bbc07921b23dec68781e312e225d4256897e818b0f240bb40bd801a0cfc66980bd018a00ac2c581330d5605de2d586590b5904ce1718132826f1aac1748ccf038d04ce032833f0286064c09b830101ce0034355836f06d20f0c1cb813302ee110c0eb80aa826708140ff8133038214440344193867e04dc1808193001a08140ff806d01ce1aac1b7814300ca079c0e0821518c2230446488c505c60b0c19a4215878e1444234421391ca238c63041e786d20c04355836f088602ac2e681d7872e3fbc2344193867e04dc180812101ce02ec006836f06d2050c0378ee309ca17341cb83b503ae064a08fc20503fe1aac174811e83af145447788cf1192231441f82671ce905de07380bb067e0c04090806f09ca003464f8192823f31840bb81c1023d064e03280971bb221547e7840f092a111c630414795ce2c0c1338af6826f003435581470b560da4006833f02860dbc6698115017a0314072806d0cfe1a241e485890b1604dc0c981c7073201941b780e70a2a02ec015841521b2343c40e8959121234020e3c2e9207a012c1164147867e050c00686ab028e162c17183c30632079a0a3c33f001a334c05e80c501ce045417183c3072e1f840a38539103a3de484d414785d20cfc1b4836f001a334c05e80c50176039c07281150bfe050c13782e307860c7409b83970fc217b428a86ab038e01940e081770dee22fc01584151a1e0f740f18d0120da051a0e3c0e505d2436403281c102ee00ac08fc6f7117d039e16e874b03ae368c1b7833f0286071c073411193b216b2073c33f03ae1d2c0a180e71b460dbc1b4811f02420444034857f044e35da0f3ccd506b616b20e3c1d705c60f0c1cb81c7022a019462380870f95071e0eb8098826f089c7ce41118ece15a40e382e31bb1039e19f81d70e96050c073836f03ce2b1c088813715e104461b78aff06d22bbc37580bb15fa1a3c0eb8da315e61d2c19f824b10ba217c3c4882f02220b041e1837d07320d5c580827d0e4e1c02088c1d71b460dbc57980bb15fa2bfc347824b10be044425885e50e960cfc109830f00ae048c08f84c9015a24b457a421386de2bfc1098217186a2bec58086bd0e4e40f41da8e8683cf039c3a581d71b4602ec1b78369067e075c09b82e307860df41cc821505862b5c56c8ac9159a2b2c56d81e70d1e099c86584b110e6217431786c90ba219a210ace8703ce2cd45828ad704ce3d4c10a87e70f7e0a740fdc07d012d079e0f38ad90e4e2b6a0f3c1e7160e2c6c5888b3704ce3a0c331824a83cf2c3c3478727163a2c241258fab1ea5039e3a581d71b4602ec1b78369067e039c17181d702862b745628adf15d62ba41e1839915da1c9c74390d12196179442e8ae303f63b920a1c39505b20f0a073c74b03ae368c05d8369067e039c5ad8bd3177a2e6c34981d705c60f0c3f0839717ae2d0c37683590fca068c1258bb1026f137c77240e78e96075c6d180bb06de0cfc0a181e712fe26041118bc30d7e13240738123188e031405e813700ca1f2c80f8086844702ec19f874b06d22e64375825b03ae368c113846d17aa2d041ac87e5104211d424b849b1dca2e9a0f3c14303ae0da419f81e716a6088c12c8b9c84470cdc1b4896512ce1a640eb8da3001a0cfc39386e91ace21d40d1824b0d9607ec3668b8f0bb6048424e8b97172608ac1eb8db083cf050c34c850906d20cfc375822304b62d7439382251ace21bc3c487d303cd096e0eb825985c61f82111c6eb05ce1ac434c85090e96075c6d1836f066e088c1c483590fca1fac0d188771f321c1439386230496096c61a899b04261e1406e82591751096e0eb800d067e2ecc26f812106023d62125c3370962179436742238e96075c6d1833f04b6088c125425b8e96075c19f889e84b3137c2c185810a52144a125c1d7168a089e1cb85cc84471bac0eb87271ace21d443781a30fa607ec7bf85170b01050e3a581d71b4602ec1b48b5717762e4419b86eb04462efc39382270a02092c6b4814302923482125c7e50fc6068c43e81fb1efe145c2be422383ae368c1b48b9105ce02ec5dd86b10e960cfc61a899b0446084c5da8b3b07120d6406e8ff2844f075c6d1836917221bac05d8bbb0d1e1d2c1b7833f1f3221d443781a30f1207ec1ac812102462cec05e81c70326063c455422596a6198459c42238732075c29781c70e3e3b240af811e843f3e1c42e41fb866e125c26f86cd0da21a4c34785e5181107ae133838706ad079e6b48f7f024a145c76441e383c634a469b82791a5d078e0f1828504f638ea0f1ce4104fe396a0a3c517167a0e6438f4137872a089c11140bb801a)) (q (ReplayFast.packedGroup 6 0x238622a899091a30f1474285b31cf1233e43b895691930f24014801512f222ce35185aa9157174c514489f8052005417c889788ee081a11ecec11cc60a5c6c341018cb61bac0808c89047a1944645423d878a31ec35d86b90d7a16cc5458a930e4e2a3a080c65b02020b8411e487590ea2a3a3d8c9810bb225f211ec4190c5a0f242d586a3078a19442e38029047a0b6c1388ceb078a222443787b11a7a0f9c69f486f878a39141f38e42847b106431683c90b561a8c35583c50ca2171c0858409011633ac11e886f11121ec483a4889930225f42ed892690df0f1467a8d3d1a5a352c85f82970b6621b23d8c27f084e397a11ec41900520b6c138410b92de24ec51489b9144a176c48841018832196c858862d0ca200a400a83c71e4a20fc4bc83ed078a0f242e390b10dd600a400a83c7003a21bc045810107c601cc16d82e3045a042c729823d10ea21dc3d887270e2f1cac504410b802a00741f18073078a0f242e38419082e0f1c085811d06ba1bdc3838717092a08f443a87b110ef24dc39a895290eb2a2c39a8a048f630f142ee8ec11d3a398c6c383cf218908f61e28a8f12ae297c2ee81a7879a3a72080c08b078a0f242e386eb02022a3c54b89570bb60b8c7608e9d1cc6361c5068047052e1cbc7ab410180ae07b41e283c90b8e0b04375887514522a2c4a98405042e125c1718a090e6e0cbc3958a6f047a2a6c70884c509be1ec448d8a5b116a16dc06e81a7020121d60f682c10dd60f14347873510ea101424b82e3140a24dc10b85db1d8521d617189f090df0f1420481a5127628a451285db19d520fe37583c5049a11dc16f88398812069441ac9f114521cd4516406580ca3a9c2b28e229033206466f481d839e29ca40cc3c51d4e0fa474c4801883200a413a44b580b222e2251c7131e49128625184b50942296a251ca290946286225cc8a1097228a23f8c015003a264c79580728fd70a1c4bd47e78f1a3c523f2c8e9079a23823c3c02d0f0d1bae3758eb08fc71af418e83210d760ad432547df805200547d947cf8d5a119a3e5ca191ef222823dfc5b311d1186e21a807509f2186a3d9c04f20c5004e0b580128f5f01dc27a8a3c8f3b1aa44b9478586be364a3b9c1690d0a26a23aec0cf206e032a2dfc03d060205942df47458b42351a0bfc47712f102a617780a91e4902960bf80a480cf019c0a8c1510eba371239fd0351a7d1c3e27b8f248e0b13e479247039c6a336c1fb8ea48ddb3a142758d8a8dd7109c6a646e1884e3ac236bc139004a09da367c34305be1f82348c5e114990e063f883808d0707847b746818d46169a22ac9af0e6a26aa1aad0b109a21aa447985cc81ff10f407f835508a919fe34787330d990b4e1ca82d3078519be34d81ef05ea32c433746799b6e0bd224fc49f01b62dc21d8c0ed1bc10e061c083b08cdf0b0c7c746638d463b62125c24b05e906662778510832b1a5439681990329055e54683e082ab05542948156899b291429484cc82fb049c0be4605824e1812330c8c3119a07cc47346538dae14a468c813f1a1902ee35a8219017518e60e98efc8c33190c333460581b205f22e6c5ff0809171676785cb079200aa2e1cebd19f6391a2e0c28504f234b22dece810522398a275c291052a399a253ce7f1cc227046c14475894e11d2273c4e70f5e13aa2ddc6bf205d0a9615282708b230c04558458f846e14e22c4c2930aa915f6279851280270c040098eca8adb0ffc2e18f4c8ad70754039455d8306144229cc28505221d3a1ecc6bf0d7a0f62294c427028a37f220ec617108e10743164151828a05446ff401b93e6366c28885bb0822164400d83dc89cb30f461f87351801136634286750dea119c28944cd9b9e05246cc44ad862a0c440cd44a7894e2e8c3938ba0894f1cbc3958bd288eb2f5c5d2873517a91076278841d0822166a239c32d0c090aa60f282a9140d0e2e13c838a888f08d4018812082fb0e243ea817d0f3a1fa20d7c381035d107e0ad8d908827013c200807286e30d741b843ed8c420d844e443bf81460efa1ebc4271c3d0efe01e816b0602116c06943b98836297464e43b5852a1c2431c438d80aa17141ee438b85263d421c3c7b31e75048601f8c1f0ee63c1a070c0e102410df61f8843a8617103472a40fd807a1f7a058c1ad016212cc39a81af061603f21abc3470dbd0d4e1cc8914866b1a6c17a42dd89ae1b7216cc4d30db90a8e352834d09b61b8214ec4f90a6909be06d810084b70d247af806d08e607b418f8ddb0ba2098209bc34d026d09663538341060d03be0778dfa8497166441c87ce84631a9426986e081ff036c24f80fe845710fc67142258a960892113c2a310a908961f6880084471c248324213a1423232102c4350ada062c45941e78862014472a85f707c1075e50d8eed13bd071e5b489070e561cd439b8c3c838300b482041778e4e284209bc4e10dc104ce14a8f6681cf176453f40bd8a660e94076871f0d0a125205dc38d01b22292032c5590aba387a006cd3b03a6039c05d800d06de0da419f8133077e02f4180812100ca05dc7a3813682ef080418087250d56009c20b90b3042a04e4034821311ba23b447888d111863a0c4e685030e8904de032833f017a0c04090800d040a07fc100813307720efc07380bb06de0da40158177026e1af434080ab0382) (ReplayFast.packedGroup 6 0x24844958265056d07463f0819f03a205f4461423d81fe04b620c85fd0c5903fe096882301fe11dc46440ff8dd602940808e8101fe17bc4118325062632141e483c7119e0cf41a4823d0d8e28244da868f0e4e1ccc50889fd06e6207c36d86f30a561aa447389f913ea015c24e82d28d8f0eb42de8e27039e0dea2f7c957141a0d2c19e83ad152e389c39c881d06f5172e39989fc8b7b1cd439b8a6e847b22d439a889c845b190c334412d81fe0d0c1a389530dd6255c393895b067602940808e81005200544118927040e392c7e48279218612f473140ff8b960294080822d11de03fc09685bd0c863eb410e8261011208f22dec3a7078a3a74740853d1b0e011c25e8e630b7a290467882ce8a7b007420781c3010d03fe11688ef014a0404740853d0c8603fc71385ef0d8e26bc16289848d8f08b4477853d0c8602940808e8101fe389c2f786eb0e6e12f43638d870b7a238423b88228d8f007420783c501123c8415581a5143917be0528101078a264425e85bd1b0e022415581a513e112f620c8f7081ff3aac64383c51d3a1bac1d68565141a03fc4c889fd04320aac4f881a507ca0f340368eb513f2227425e84c70a5602f44fa8a09103e240434c83390976275a29ec0a5045a23bc75585cb02023a046428c890dd600740138f631f5a0874130823d01120ac471383ad0aca284450689fd0e4e01b4038808514121fc426380f0847b32146448419082e0f1c4118f250dee0d741b082b4845b1bac4ab822d119e1b7c3518822845b08f42e580a502021bac477822d0c86256c39481d9128d08b66428c89083200a400e892b045a14f46c382710b7908f62e580a502023a04375801d081e389c1d6893707861f840a1839706b63d8c49580870479172e1e286eb0e2e17bc411449f879200a400a83c5151629fc4c085c70eae18fc4a9820b135607c41618e3c86ab18f42e340ff87920f145028757126d029624f80a50ba2040437583c9078a22ac07f85c70b9618f41aa86c70bc22a0c3938a868d8f0c6418986eb152e2a6c3958729141229bc361c1d90785137e2f185e514fd0d561e285d107920404052849f115603fc2e3863d0c7e172c11786eb06aa2a5c4d58a9b13020b0c3958e791cf628241f384df14510d561e285d107920404052849f115603fc2e3863f0b960c6418f863d0d7a08bc3758417078e008c2f28907080a102426f88e108ea0b0c73d86c30a820d541e28e79003a103c21d880b0ff636a46bc808701123ee469984291cfd1b0e5ff84e5153e1cdc50844df878a1024202831906260c7c20b83c9078e103c1e1811b03b2070c0e6853b0a22125427486a908d216fc2d540ff8ba21bac1e28a8b10ea2a3c36386c50d8617842f287270e6629ec5128a9314d617341cc84df0812134426288b100ae28fc52b81d901fe0f0c059833b138d22ae24f80a50ba204043758717151621d4547894f0e4e1ccc1a18a9314d607643f0471787920f1438b85c68ee70f241e28a7b0eae252a38bc3c9078a1d5c31e895312ae1c9c4ad449f88320f1424f85ef0c591b3e4ab872b12b5127e2e882f9014a271c3758015004e0f14547869b093e2a4c3958729140a29ac4c18a2f05b2137426384971162034451f8a2514ae0cac0598dc107de03fa24fc0a5151e17440808419093e2814331862c893f0be44e3869b0dd600541e38027078a0c9c39b8a6b145e0b6445880d1147e1b0405987d11b7616dc1d6849f14ae1616263852b0919129e50485d314010cd61938334825b106420786cf0686050c32540e7825a039c510412d8baa22aa085c9c3147622b4529832b05a5029641185b1025a1744464888902020f2400a8027078a19a405285ab1f921a3435586a90216176c0a889cb1486102403781ef116a03442c2410b8b62174437583c512ae254c467892f127e1c9c39985d90d8e1b144ad894702160e6438f852b081201bc4a18057111a0b4e05980fe82a3176c2ee8a28814b16942d8812d0ba2232444490b102021bac1e48029078e00741698f3f1ec608b435d86db1e4a029446788e10bb60b0c4f382671cad029638a8713078e0f2436d86bb1e7e3f4485881010dd6105c00e833b186a18e43f080a5039a076429e85bf0ee6085438b88f302a2129c4788b151223140c47248f399ea33fc6a28d0d1376350a38bc3c51cf2397413d8d3c85a704b47e885b10ba2232444481010dd6190c38b836905a51c5e46785db152e1c5c54d42d3804600740138a59023e31dc635827b18ad04b62d88419081e11dc479812d0b4a080416983c9078e1b6c1b989098d9e21be0e6837885a7192c2e886eb078a0aac48381a50bb2094454b8a9b0e561ca45048a6f03b20b4a3d8c7b112dd0aae1e28071081104b61e2812d1d2a0f146f9412d8ba2040412f88f308ee16c4375812d055621bc1f38071145228b439a873313e228740ec86ce90df174412f8e7b1c8a397c13c87b100e225ba155c5d104be1064207864b1f5a0d0c23a8071120e21bc1f385c11cf504b62e883c90b561aa4355825f083200a400a802704e209d414782af0c860aac7d6835106be3bfc1a180d106f604f40968e7b07ce01c4483412d825a11d2483ca29145a1c9c518412d920e343467a8cff1dee04b43ba4907850a41d2479c5d111df040433448e9878a31ec2d98c8a91cf097c13083171e49))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc3938977131214bc04c90070b010a2e0a4888e812305241a3814301ba17d400582e301223d8c333419383a601ca0a4c0dd0326182430386b9001642c420b83c9002a007401383bd0206249c4b781cd0386074c0ec88c7026a2244039897700b212dc6528cc119ba05246cd8cde8327002c06e83bd0206076414541039cd21064014801503a2064c4e483690206081a145c6eb130226143998976848714bc40f41e383c608b603385750ca5078e00a80270196135406941d1851642f20c5c3c9078a0d520bbc957145a2a0c17989ce82030f2401480150b52169c181820681bb0b8c06bc00b0cd502ee0c98e68814b389c6428c890b7205040a78e031d76057c7db8461117d002e0528ceb001604041e390b10c9a062c05d839505720af4400832110460d8435040bb8316035c0bb864d001602ec05281010dd612f4169898b135e26ac17283290d2a1c9c39989b113420e6438e902b0a563844379899d11fa263406e838903a2090c1e141d18d620f241e28313068a173c44a89a70956085c15d418b82ee002c05d822f02021bac1e48015078e00740f18393104617fc2cf86db031607641e1834503a1078e0058419020242c4326817701ae21bc40086eb0176078c3168419082e0f1c00e840f045a0f0c18b83130d420adc37b8e11010d078e1178015003a062c3f08345104617fc0e8c0730131062e0c581d114ee1c9c53941d18e5a1ccc54f418b952e2a6c3948a6e81af05dc32690b10016035c05d822f02021bac20c841700520f1c19d836906de1f7c41182750bfe08b41e1819f048614f404482b720320c8400686a10dce1bdc81585170cf6062c0ec82d903a21ccc4c088ed0a0e078a0e8c985145a17040e842d9921e23944f186051151090e15c82d3135e26ac39981d9134108b620c8417078e0c741cc83930dee1a820e8c3c51c8639141f48ccc82ef002c33188228017035c00580bb045e0404375896b058626440bb8823141a23245048727045a28420bbc96b083200a40e8827502ee208a0e8c22f0fbe170471b827b1a4905de1e483c70bfa167c5048a0d0db605da096c3c9078a18fc4b040d781ae208a06fd06f03de07c44e140d7820231cc0528e8118ee0f1c35083c51cf2002c05d86eb01ae037c50685fd0bda39ec504887507d20f943478217061d037e08080bb045e029474080df07c60f1473c8419082e005400e8e7b07d2335c03983450c721f8485740d78202029474085a11c7a167c3758419079200a41e380d70bfa241c4b786db04ea395c13f8d3281af040405285ff1d01002e05d822f014a040437583a701ae3a0400588230182037e73d83c51cf20fa41f28cd703a239f2060c5ff0bfa20d2005c00b104500de2138e7a80171bac08080d71c360eac63a8c7718e20f1473c8c73014a3a0405d832f074e08bc00a83c7003a16843508e3d0bfe17f42f68e7b106a21d41f283e9042e0f341e78e7d19ae090c0608073201a1ea41b0836301e636ec4528e571be2027401b817103ba037c00540d9896a28b206bc3a7017608bc37583c9078e0eb416482d901ae036441185a10b3e383c36d8235198e03062cf85a1002a00742ff807306e60ddc19f80c1060d0366275812d0951035e16c80bb0592029431186eb01ae13ac25486070bea17f406c830d82fa2a7c3988a7282fb1cdc3958a7681b307141d483ad065e08bc00a801d078a05f454f8a2d151e247c0ea86b3042e22e4039805901b2312c66d8cd9061a0f94465417d87520cbc1178015003a1cac5188a93150e248c0ea86b5042e1a5c2c388bd00e6165c02c80d9104e312c3a840d785b202ec326812d0dd60eb416383a707920f14470864921863e1443a86e70de6145c10b85ef01ae16f439a83490a56279c48d8a5b039e03740be88ec81af2a5c4f58a73039e07140ea88f1123e035c45c45ef8e6e1ce454b42d98dd602ec16383a7020217bc16c822d11c119b62de8a970e7229ca16cc5ef0dd60eb40528e2701760b2416389850e6e0be4080866d05b208b44c5466d945e0d344d086df0cea430a16cc2f9017608bc0528015003a19b416e82d900e62874454805919c119b60528101002a009c0688dc70cda28dc05988a88cdb19b411689988cdb02cc05a81cf110d17be05286eb01760b2400a802709d612a417c89850e6e1cac4e98a7705b228bc0688a4b0cda22f2275c72f1311074600a801d19a103fe1e689f8817703fc0e880ba89532a6c3958a9688f3109c69940bb89d602ec07f80a50c461bac1e483c5126e255c46786cf0e6e19244a3894f0c9a181c86185fd1c223e1449d8675129623e428b852b026e1a5c2c38943111a165c1e680dd095220dc665847889d702ec07f81010dd6007420784eb126e24ac25e89570d9e1cdc4a3864d1c22021c16944eb897a02ec07f86eb09d6182447044eb817603fc08086eb003a103c326860905a6021c1928349152e1ce43978a731c222a7a1a4c6eb0b7a1cd43958e1115350c963758a0d14121c9c3998a111c2227f2169c6ed05a613ac14b8e5685a735cc1498d78847b39fc73082911b0502ee07f80bb03a3180441140bb81fe029408086eb07920f144ab864d047a254c393873312b6251c1cc871d0e42384437386f30a2e14ac47c893312860b9c06e81d106260c941a2833b0b9e2234497894f095635ac42e87890176) (q (ReplayFast.packedGroup 6 0x7ac4f3839f02c60d9a16bc6eb02ee02ec060873506750a060b8830f018105c6060800b00520054140817104160a2e1e48fbc82e30a040608029002a05c4355820a8503002c3758177017639a4060820106761cd411fca7f0c4e26020b8c5d100161bac0bb8091017639a406081ed07920f1c467832f050217b419488750e6a1be435a82170952260436d82c913ce08fc173837f0f521eb43c488a50fe63ba43ea83af11c205c4321834912350a060148015041508361e486a30bfa169a0bbc0c102ee00a400a8897041d05de060820d05f1030602c8149018205dc0b5825882ef02ec00586eb083200a40bb87350e5e0bcc54f417781820524005841900520db414589808183002c060817705020b5c54b428182ee03042c9814900b21bac05d866d0a161abc04883c9078e1cd43978a9f04971b6c1b941778182164c05d82d9139e0c9c34f82dd145a0a044ab817703e6178c2fa8a8f0b0e092a16ec059082e0b744ab88450c1a143216ec05903e60b743038e4a85bb105c2e882dd033a143216cc34501810a06005860905c219aa060c0bb00b20524048800b0dd60f2400a8027078a030417882d91506270c4a587370e56299c54385f90c12142c0ce828114f628bc51d8a2114a622b406882e485e3233c1788a830e6a29fa178c6010b51030605d80590a02052437580c11506270c39a87370e561a6c53f8a67150e142c1408a3b14a610f40ce8a210936114440d80df05ee0cd20cec3c50c0e137420240c181760cbc00586eb197e16a416c85d101822a5c25489cb21861154337898081831bac00585a9012202ec06085d1079216b43548735139e291c4c284b1033902ee02c809100161bac20b83c901760bc42d685a905b21aac35485d10182282450689b513ea143425887271cd218042f68d6b142228144328343100e10941fc434580160b5a05dc0bb05e30244500800b1cd20d1450642d78c4a39a2127c5870b3102ee0a4805902c6024400586eb08320f244b58a0d049e0c0c1b682010b4e272449b80c101760b042e881ed1cd208342f686fb14122814399821713fa3b0c28584b113e9093e50686eb083200a400a8373040e11dc504872714221bcc1cf82d71e7a0d9a02cc09100b22834048800b0dd6093c17885a91402170c37e8e6885e31bac005824f05e202441a382d91402182449b81f112d50d1e375800b049e0aec0488e69068e18043128a00868f02443758a090e6627f43938a11001639a41a28a01018217b41a18a04868b189c4b5434387c6024400583c7078a16c41e6860f13f232fc2b8424f8dd6002c15d8091079200a400a83c7078a0d0c50486b10e4e1a3c3998e69142227f437e824f0ba20d1410588770182168c2f683370db628144eb8217079a27e429580bd1f3e240425d889c868b182c12a881913e1093e375800b012239a437e8a090e4e284475d818b140a176c467824f0cd50d0e00583c9041a1a0410682f9061f00a400a820e841b00a400a85fd0c12082a02cc14900b20832178ce4d0dfa391a15dc3c51d3e1bf474c4281878e0f142c240598dd61cdc005841900520c3c17882d900b20d2c73486090dfa3eb47238cfb04e225ec1408e6080b3002c16c86eb1cd21bf472380590576189c06f894a80b3391c0058e6905b20074493897b12ee037c67d8ed704b228e480686071122337c02c896e85e31bac39a800b083200a44c084a91cd20bc437e82711cc20a04723430f8dd6002c39a841900520054187820706da09d41a189811cd21bf473082831a850d0e014801512f10cfe02c8f48861f00a400a830f08ee0914107430f8dd61cd40058981095239a416b862708aa29fc1628601107e3d6a106c20d061e0cee3758a970e5e2a7c0058091083200a44c2832905ae09c405d824f878a093c126883885af106401483a30c86430c16b86f304ea2922194c98503da1bac54b872f153e1aec19986b1012242c42f78a7300160f240148015078e255c105820705921aac2d388bf0db617442f686e713d621d4173837f042e08fc3d487ad0f1222943f987d503d60ebc47081710c86384448f430f8dd62a5c3978a9f0016106401482f3930a0bc413880dc85e3002c32182db0ccd0b9605983cd1b81069e3528a4707920f1417286d509c6133c3ab8a2d14be2a3c2ea81a685cb0d2c1e383c50dca394c3c785fb14be28b4547849b079a3a5a16cc3c905b108360148015041a0b94107824504150b962fe889e841b26140a4800b07920aec10682d98d4616b215dc41900520db4145c27501b9083654189850016273c0fa86291c99052604886eb11aa052439b88f082930a2c476814900161bac1e288e5041a233417c8a3909ba131c46c88f11cd217d437e87e51d3108364728015004e0bc41068887019623c4178828b11da052404888d500161bac1e483c70e5623d41ba8e690db61bf43528dc501662372106c28b11da052400586eb00520054517813711e21a8c73486090dfa08343308e468517024446a86eb0e6a23c20a4c09111aa1bac20b8015078e009c28888f10a261cd447684d3054628e435280cb08cd040e0ec851081bb41cc7328d4904fe3932048c1490016037404882e30dd6040c4c089850e4e18644c441498292002c06e809105c60074207828b010e0e5c1e1831706260d0c0818981130a42c43758015003a) (ReplayFast.packedGroup 6 0x67c0d881ab0366235c48288a109b60d3407180c2835b0cbc198893b1142182482941379f0604dc28b8519120a07d450c40c794521a3c00587250942286428c81ad10fe068c410867f0d923b4c0f9830901ce26e445084991efa031c50a41ad8dd2002c39281ad054a1c2c4ca89050c5e03fa15dc6ab04020312152c3910a3e3e020f8ca29127628842f08029002a082c4b781f10d22392c4ca812d0c1d0a8e1178059092e1c943a5874113e228b451883330d1e1ba41c286cd10ba21a43e987f71f061c340d6862f132a03fc482851f143213241c188a08503093c0d682811329093e00587250d1e0f241e3887d10fe20bc0d186cd049e285435484631e6a140431186fe85030e14374800b0e4a0f1c1e28f830e1a145c317848d01fe286428f890484c3188c79a424f893a12cc3e542498db21022122c3c50cb21012121c749041a280211fc8d11d0108f63018176846308c414a82931ae908c66bd82971cb108b618a831f04c1086620b83c7081e0f14246849101da14ea0fac3c7078a03b424a41f386721b320f5c2b9073629620f1cec11d420f9c75741c581ce1dcc51285df151506b63188d70834f002c1e383c501da124424a856f200106866128e9482fb146c5314123863e0c4c0914177879222ca06cc4f101b105c620d8d2a82ab185c3c2415382d228aa0a6c32b0d810526027909c82730fbc43541378e523e52093c42f0ad9043e2b4905081ff0b541d0405580aa092206fc42f07190366342847a81af053422740c18b163f5205ecfd9021d02ee20d8fe8816b0f1420240af81be252c49781f5124d02960bd8dde81230da408f405987920f1451285f91275002e375800b0122016409e80a5017602f406b815501b239a40578a9f0dfa371406084d308c902be00580a50dd603fc1068e6900b204f406b8155017a1cac4e78a83064e02d445c81ad015e3e5c3e8879900ce04942158152816b002c05286eb017603fc1068a83017a273c04880d901ae01640148015069a0a8c09b84e1148e069c82c80b50d9e07cc6d640ff80b204f405280d702aa02f4048800b0dd628344da8e690dfa371405780b5113a0a8c4fa40d9861a2844506872913f9035e05e80a500b204f400a802702e102f606b86eb017602f405282450d9e0be42fa86071472005400e83c5153e28b4547873114e63b5c263807301b23d2452f40d78dd602ec05e8419082e029435c82e90d4e22fc37b817d06c6035a05ec0a50d720ba435388bf0176016409e80910dd610642078a11141a1ca44fe88df01ad02ee0528059027a024400586eb082e0f241e38027078a052450680bb0d4e0be436d813913ae035c4fe85110a0e0aec6ff81270c0e17d448089f1140a02f407f40bb814a016409e8015004e02ec0b8c0d30546032a05dc091029226d450680a500b204f41e483c702aa0dd436d86a513ea142405d4155882e0f1c28885130d4a134c233414980b2052409e809106f505260528059027a002c3758417079200541e3801d004e0f1435382f914721b6c09c80d70a2209142fa860702aa01cc03380cd0982052445c8a5f145a255c19f8a8e82ab016409e84170a22029400586eb078a0a8c267814914be291c5168a73151e0f342828e9882931cdc15d8a4f143a0f3453540d7814a0d0402c813d002a009c76b8231019a0522052c0590122002c0d080d7014a2a5c7348155051608fa0aac13d06e902960aa86eb0e6a05c40138059027a105c06b81390342024400583c50cda062c43a80a50ba6176454188350516078c2e640a582aa016406b89eb03421bac3368027027a105c09c8e031a8e049c05281c5123d05560b8802700b204f420b80d702720684048800b0dd60f241e28a0913ae1ac41738a0d1cd2062c34786f90dfa1ccc43a89fd02aa240419283a5017a14bc317864313f21c7c47086750432169c50084a70b0e16d474e8ebf108211c4338417181221bac0bb81710dd5035e37580d702e21bac04880d702ef282450887271419035e04886eb01ae19b450485cb1419035e02c813d02ee106401486f3073e1c741b382a501ae068602c813d01221bac20c802903d6282450687270e6628444fe817703420e7c3798367218609c20d0c059027a02440f586eb141a282439989fd0e4e28440bb800b1cd21bf437c8419082e00a40aa8901064a14bc32a8643132209dc11681a10a2508b600e840f047a3c842bf41a180b204f4048837503d628343758a090e4e28440058e690df21bf439989fd02ee055448083250c7a28141e280bd13f208b426881a1106a0f3415d422d8a5e07142c041a188be05220aac9d7027a105c1e3812706b237fc3f483750a261e640aa81a1113a13543f641eb80b204f4048837b00b204f4375866d02e205dc048814906ee0f241e383050db505de20b80270272090c09a417189521cd43978a9e829304f420b83c700ce08b43e785128183292c05a89d2817702d46e240598dd602440a48059017603040bb817103d607b4336850b1fa217441e483c50c02182c2fc883510ea093c41e882705ee217c14089cb066a2a5a140c735148e273c2588d6a849f093c39a8a471506161c3498598849f29fc54b8697049d07ae0b88177018207b405d80590292002c375841907920a042d386751cd20b5c4e58a9709521be419a90c30f9211543c48f3d1302))) (q (ReplayFast.packedGroup 6 0x2cc6f780590016005401383c5104617fc15284091fa201bc06286a901a102ce048805900160f146f780c7054a19642048dc700de258c4118fd111220314059879c818f02442d88059054a2222061c54512ed02b62128e7a8123016420c8029002a024441182a50416037413882db03a1024602c800b082e0f24056822f0162030c32781ab0bfe091411f81f10e9629bc04885ab0d521aac55782d7139607bc723409180161d0c32780c711d20242063c00b0e8601642ff8c890121030e05880ad042e176c19b805900161c941e281ab0bfe09142048e81092e015c3688865101209041428d46815b02b4058c059054a17fc08040ad815a0164005872507920f1485882a50bfe0914204895712a6322424b806f0d1e1b24446885f105e02c42d586a90d5624fc49780b3035902b602c800b0e4a0f241e285d1015a42c4152864f048a10244ab895311d2125c037868f111a07cc19c885f137a20bc05885ab0d521aac49f892f01663e32058c62305e6002a056c5d100b20aac0804059801603fc05880590e921d1c061405981ce08bc17385d107920f142fc81c501fe28a40588a3100b2002c3928a2d026e1ba44dc832d015a1d2c151828113e102b607f8a2901ce08bc17385d107920f142fc81c5026e26e41968a2d0d1e02c451886e900b20b840058725143a031c10c849701961b340ca885f015a20bc12d870104c2036a058c0ff07920f1407385f905c208bc17385d100161c943a1873d0e8227c40e28a29016228b4199806d1e621a3c4b7813704be08744dc81ed132a0bd4162838081ff0f241e280e70bf208bc17385d100160f1c0d281a100da03fc3a1873d0e82071427686a9026e092a07fc0e705c20f140a682e707ce31ec2e881a1079217e4858800b0832105c0148015081e04c43a3834b0da622fc37b80ff02a219943258fad041e002c369841700520f14765836d042a42cc16a8e9882a3208c07fc00b0262106420b90b1078a053417383e718f6068436988bf0dee1b9c3a480e705c239e42e881a500da0fc45b983c90bf21c9410681770c46193c09b81ed03c603fc1ae83ed141a261452482c5135d04c6073822f05ce17441e483c50bf2071409881378576002a098c13105ce0f1407385d1029a0f9c0d2806d0342005401380d108be0b62098c0e7045e0b9c2e883c9078a17e40e2814d07ce31ec0d090b10016105c0de8aaf05b1039e09880e7026e0b9c0be85e502a22a2a0bec9530bb2253a073c3c500160b9c09b80e70ba23d0c3278100826f0b9c2e8800b0e4a0f1449d8a2902a20cdc2f08a25144204b40c58f43132a28c4317864f071e0a2c51689b90dd20fec43f824f0346125c769413180161d2409b87470186002c3a381370d72053417385d12162106420b8015003a103c1e281a503420f9c03986d3152a046c26d890d117e2abc29a86f71d323a6c16a817d026205b20a6c2f11cf60f1474a82e70ba2002c1e481f51cd2193c75785c70b6628944be814d129e17941648a8b0e9228120a6c2e7078a3a542e883c9001607d4734864f0b8e3abc2d98a2507d62dcc0d28a8f083218b4392806d029a2a2c3a4813702ee2a4c0f682010dd203fa0a6c3c51d2a0b9c00581f51cd2193c75785b30ba20f242e38a25034a01b445883eb190642c454784190c5a1c9434781f310be26f441782f70b561aa43558a3f029a271a17bc00b151e0bce39283c71e4a1b9c38041f585e239ec1e282e70ba20f2431181f5020208342fc87b1051234fa0fac2e705e239ec17985d10c46199464183c51d2a42c40058419082e0f240148015081e082c107822f0bf20cf40e28749026e1d1c37186a70186192c45f81a516e6087437b806d07360c8c0fa85d512fa090e3138a8e83eb125c00587470e9204dc061862305ce17443928773115a090c1e687f514a6244c24081f485e7188c2e885a91c8a16543f542f1878a3a5417385d100160f2401480150cae19740d582e11d5e171c734820b0b6639142ca8a7a85cf0b9c0058eab0cb237ba173cded0016196467342e58582026216ed0871d5d06861e28daf0341078e1e281e285b3108c74c42d79486140c54b42d585aa291c478850514e50b5658f891111b909261e28249080d0a9630582aa83e32824164895281ff07c413389d3138e226431887f5131603fc47f42678d360cd46db870083e326d444e869b065619e438041ab85c2197c32e81008197005401385790e9a074c0e684ed019606aa0dec419082e0f241e386a908d21a2c7f685730dee0dac3a640918046007401380911fa106c618e83c281cf0f241e285d109be039c0e287730eae177c4a9417d836229dc0be8922836306c44878519121506c628e851f149d06be1338872835b254c239892e8357105c3548214826f1cf400540b1945227c450e8739145a1a3c20b8029002a0f1c00e8027078a228425c81b303e6219c4198137142a143427685030162159c71588d70a2e06f442489050a36286209bca1d097228a44f887390dd628b434788a103e621a43fb8865101206cc19983c9078e358c0d783b3120a26541bf87c713b603fc36d86a903e1030e4f88a1d14621cc437580c30e99036e4508a291462287450a84ed1c26086442e8a191996146406d8c1481871cc4516813711021fdc43e882f0dd200a400a801d004e3bac50a81ad1aca) (q (ReplayFast.packedGroup 6 0x17c6a1423f884e34cc6a18027046e0914213823f00bf351402f8d2c848b09e406e423f804e08dc213823f1a5a170406e423f804e011c21383e70c9e35342a7843b10163bd478989ed02de107c6864221804e039c6f6842707ce352c7ae8f770fba34cc407808f212a40ec0dbc65d1a99039e6f680e7036e022c0f441b7884e009c1f3823f212a158421d880b0fb207a40db861100ea350c096819d1a8a13d48048d0c836f109c699802707ce158421d880d1e1a009c2138d4b036e3cec12041e9884e33d2073c427044237b40f48427004e0f9c2e883cb047e425467a8d33046e35040ce80750c22428462b8d43025a13d46a28d0d0aa207d421d8cff1026045422f855702d6385428a83050ae6039c6a685c11bc5090e69685c10e9d07a66f68427004e08fc84a8d4b19ea34cc2d9838b03d209066a18d2d032a35120f4c027046e109c1f385170aa210ec40987530bd2164c0f4423f884e08f60448cf48443022c67a41b787ce152453083d0833315cc28a402799d6426401340c793a229e202fc0790315013604e80c6804f11e421381b7079606646928a511a8e352c2128d49004e32940448d4b18ae314c1e58cf51e121dd47868f3b1a5a3f1421c81a0804f0fa4020805f004e111c2368cf5009a35142a781f2804f009c4e28d8e836f109c0db421f9f8a351210ec0470185086603e8094842b109c528420f950a154485b420d8a824132105c54f087507d62a88cb70f2a10ea063c047018d07c62d48b6e836313e407e4013802618b40b58df7060219641bd83b904a606c20e8c2c317b506ce21a81b2838b196451c4199833206de2128d470c9a35220ccc425212a07140cc8d491a96351c2b0804707ca42e40db41999a9229446a581c5212a42846928d47033206de32d8d32833301f478487750ef23c343d18f3b1a82315c69681a102aa196421c8d0d1a9a15a40cc81730aca0eb409e81b6838b294484a8d2503a207d46a48d4b038a34cc02e8cf4838b0f94801880b0fb235140e2900903e107d684a8a5103a234946a48cf514a2352c84a805d1a6635046a38d450aa207d4105845f0cb2083467f420b83ea35142a890a10416196467f8d45041b3534384906503e1082e62b81a102d61d9a0facd2d0b823cec14987b50f823efc0f9c6591a9907c6686815589ea05520f7cfb71a1907a60ef81c59a8a34b42a881c483bf185c316415582c605520e8cd2503a233d46a4819503be078e6a5805d1a65077e1f28d4b200620347868f3b1a5907466a08cf5214201d421a8d491a8e06ce2b484ef114603f422e86590365071679d87bb087506f668a850c80bf341402f41b381b2289a0d6c35f1e6d06ae1f290028353011c4d14113a0260c8c089903881a3011c06841a786c209d20d1c6bd0d72183a005c00b0c350686005841c81df002c07740e1801603820cec00b1ddd065600590928317002c855417d8016166a0bbc00b18c1056e0058d8882a3002c509414d80163b7209bc00b1e3104c60058884825b002c6ac410b8016211a080c00b0c7503fe005846a81fb002c210402b801600aa073c00b0c9e01e430884371dde0abc1ad8817140e0d840f48ecf0d16192c27b802881bb011c7b440db8ab638ca068c29710d9032e005804903c23cfc17f80fc818f1adc4f640c387ca15245308a16816b0d4440b40b388923c92006c105001902c6149823504f20e1a057c6ad067a0c1a056c2210be6267a048c50b06f501ae6848cc480cf002c65a90ab103d016604b806b013100a60058915218e1c7a013c3e91e05008e1fa843a803b0d7c0ad887b04ed00561388f3d143d002e1e280150052105c20c800b00b2007435c80230d1a42c430382a5033a1cf445f84050dee135c2868027041a08f4327826300ce081a013c023004e2a0c34e8a46804f008c34c86971475008e00e80590c0e008c24b80b500b1008e00e86b900b2002c20c841707920f1401182e90d4e22fc303819d0e7a1b8c37b84d70a1a009c734864f0b8e208c0bb806786020db41b182d505ba019c74c87bf1d75009e00e80590c0e1b8c27184d7054a188c106801d00520054013820b06da033412c40238122007402c800b078a092420280570996008a048c01d0c0e0162011c059003a0674005824900de0f1420284d70832105c39e90b10d721b4c45f86f70a1a103c29a82a506c23f4411e810b0c5a02bc2e180dd1c8a030c724401d8046007400583c9078a193c32c85c68047008c00e809100b2002c39283c515162a3c502868f066602b453582450cb2125c20486cd00ae01bc43388b10b6e06cc0d4826f122e069c52b40ad81222a2c0118a0506662a3c347801d0c4601640058725048a1d0424b8a930d9a1ba4654402380161d0c00e805900160f14011806f0cb21022011c01d0016196402c83c5080a125c00e86230122002c39283c90c9e171c5458a8f152622c434786e9195207ca00ec0b3025a0054013801d00b217dc01183c50b8a02441528e6900160f242e38657015a031c317818b0e4a02c424f892712be26244bd838f1f26087c4c240c79cd20164152841900520054143827d016209c40ef8e36816702444be8e690162090c53d40919bde02cc048805900161c941e483c5018e26044c28823026e1a3c2ff86ab124e10242d58217066e1b2c02b81ed054d03162138d408167) (ReplayFast.packedGroup 6 0x4ba0fac3f10abd06ee2d885ea837337cc74a41ab80463a540d4c0231be5057662c8427191d04de01182151d2904b613c8f6481b319cc83440c389ea0672011c6510045029603d80351c89019e2d2868a80bf169449880c2809b10dc03a8611055e192c3278067026e0e943204023809a008a02cc179014901361e581f5035601640dc804d00be13d40ae8f330926193400980d904f6055472f40d980260f2c2028ea51d523aac23783eb1751017e096805f0372013432681ba809b01340fa80590aea004c30890b102d218b46418a02809b04b40098d810356193402680d90026392c0d48e6e809b07d40dc804d0c9a05540ddc0131d4a37f41108ea9008e06ea026c1b9025a01640d581f5002619347548d811d56036482181551b8637f4294804c837301647e281f4825b016404481b880b3025c0d581b903ea004c3088075025a087c0ad8058843f06ac009821f03e908861f58eaa843f067427a8e1f1c8a37f43268143806a0a140a08eab00f608dc3b885571bc6193c7584059833a13cc27886110c5a193c7928059028506e60d580990026336c11081ed085206e40098611046a087c326825f0796102c75581a51d4a216449c8761025a1fec70c8ea8843f10a40dc864d2086088414284290372004c7558dc310b202543b1819d0ed613d410f42218026336c04c8221085206e400986111d4a193475588590ec21fec70c8ea91e8a04b2110c4290372410c32684290372004c7558e451b8621643b1876b012a27dc0ce8e5f09ea09ec10fc529200906360c6883a83eb10a40dc41e38a8e354a0ddcd9d13d906e60098ea68357004c73d41a3850a09ec71c40d98026391472f828501b1058672f81a91c89050e18b86b90c3a325c559814302bf09ec23a413988ea0b2460190c11809037603b80a10055036611b80dc819700ac055c449015502a666d904f1d2208e471f4061a09e328a013c0271a65016621b80750c8600a41d2805880170674005870e80bf004c6c040278b823492011c0131a7d0066345832306ba0de2009c427084a008c009865b1a91004e6a4822119d600640098047004e21c43ee81b7101e40ea011c01300fa1d7c01340198196352a009ccf5084a004c0658027033e008c6a48d4b1a8a017469980610032017c6a08ca503563ed44098d2d10a20a4c2aa81f28033008c2d080cb1a96009c2a88a5121420f2c32c823f102610ec1f48019194901860658d4b004e067c02e8d330aa2315c03a90a1004608846a3843b0272204c65288510076012480a8d2d00c2078452c861719fe00ac31681f51a1a0d9405440198806168412a81a3123a18b400c818314160c0c30a8613210a115c2e7844b0a1a131c3074013884a33d406c815f0ba22944277851701961404013819f2142008c6a481610e8a352c4458d4103c609041f282930876204c40a85570f4a004c32c8cff1a9a03dc1d681b9059e06ec0b7822f027a21e4329421d88c232720afc4250442145c0658a510a02009c0cf80d91a8e352c6a48cf51116017421d8f8902bd05860cf805d1a95057e6a58241202a34ca06cc0cb14a2428467a856909de01d46a4843508ba228c07e8a2701b2116476f40e7877e3f4c0af900a8197226c3288027033e07ec065864d1a8d032e32880ca81c713c479240cb804629440738027033e032c0718cf513ee0674279810982d60c041bc837b07260d9a071c4f502c222bc0ce88630336038c7f840e7804e29441f380cb1a8a33d40ce84f519fe07d468640d19e4a18b2065c19f09de030e0ce809680c3315c0658d2c80831c4c4274027884a35240208651004d010669984251a9201841f2804114a2009c10e821f048a039a030d0a100c2010403e8f4a80c301045288027212a008c62b8d41194a193411080611dea202c21d80c31a9a153c6a2818b203a042480780c88187193c013406181a2008a020c42514a2009c6a4824b008234cc0308cf500ea062c0618d4480c3352452880270c9a33d4030824f80ea062c6a24061849629446a48027212a350467a8575033a13c46a380570796102428b83e90476193c6a6854f04162db4407822d0eca125403080f309cd092e652823d21290916405855e843f009c84a80231dea1fec77b8f1313c20f4c147816f08da3cfc49e8d3081a327841258ef6804f226c6a59095004e0344528865b0046168467a80471a663c1c32c877b047e087a068c027212a0914675804107d2008c2d98cf510da0344125c28f04933cfc6964245848a023c65242459a8e34cc1f38f7719e908861f38d46804f352c5289095004e088410f805f87d2017c40587fb1c323502110ca51212a0884046802700ea42840d98d450046168432c83e91a9a153c21d8813047f21446998d4d03be162469641b18c2a06c2110c027212a33ac52881391a9635141ea8707040904e66a5804107d2008c2d983d510da1c241478d4d1e7e197469681391a65017e21d85491a81009e84a80891949008e2138d250046088421284270ca23522011c425084e3524211805f00ae009c2e8825f04420f9c11c84270796008c2048d431a8a24e40c5402380be009c1108a550eca203c21380230a9e039a110c02700be3c5c843405f8846017a107c6171e35039e3278d4c80bf109c65280e71bda08843288027008e109c1f38d33046e091411f9095041e)))) (q (q (ReplayFast.packedGroup 6 0x30c0a390b10c2210bc02781bb016a252400f820106f60dcc0e581bf00a6090410141478c9e184482b80b51292007c01082071e5e11946328f2504421c4c1b687cd1d0e098c46088c50592234a061c7f9005242d42d2803b014a10bc02781bb0c22031c10082472162030c05a83731e4a063436d829d091619f2063c64f0c22415c05a89490042081c7978f7b08ca030c0078f2504c608841b6809f91b623aa008c0290c9e169421780a902321b7c0b281d9005210bc1db90b10c9e00441008247018e027c07f84531211027e014864f0a8607f410083b703a621bc85a85a500760294327842f009e06ec1b580b3013e29c45368a7511c61c9c13140c7809e06ec1ff825c80230edc014803b009e022404790b50b4a0294327861120ae05dc0e983ff0b7e150c23281cd038600441b4814701fe031a0a3c24b1ef5031e52c81ff005602ac42b831f095e0ad42668147157e39c2008c03b20ae05dc217804f037602247968011116e0de406382b5103e36aa0b2c0290c9e10bc054804f037600ec0b2857b07fe046c42d81cf00e6120c23e8cad0402403c1b88f2482cb00a432780a902ca150c2d2842f02321b7c0f6862304e208040fe8373103e078c05989fb14e229d4374823e816728f437a80b284e300a432780a902ca150c2d2842f02321b7c04781a901fe078c0c44259860202aa0d4c97513f6251400781a8845b081c45b837300420d9c37a8a3c82ef10bc02781bb01be274403941658b4a10bc08c86df023605dc180816506f5046601d8251023235fc4c3411984a20bec1dd8119069d080e792835d201d02a630880a90c5906a61648e86818710bc24284f70a6e252429a8017018502a60148651015242c404a817f9fce002a05ac4f70e09019603280b48153194485880a9025e0264065cfe700a210bc1db83bb0386215431f82b102ae0f74241840c8153032c327857f0ca202a404a40cb8ca205fc065864f031105fe014861100ee3be451e81a909fa13fc85880d08197184431680290ca205fc014864f001e28f42d28651012a27dc12c826f0272080c0fe822d019509be17c86df06e60c4437a836682ff0c041bd81650131003e007802102fe045a133c5590a9e39cc13d8d5684c7341c68985291b41071e1ce8ffc827311d40f181c704c204e41648bff0e66301a130c2610a8e156474742619d26153c746425d951a3324191425b888a110427442598c863e8c48a4245848a2eaa05ac0b51d6102ce217804f037600ec481802b016628f20bbc04f07fe13b442d843f134902ae0bb80ab1479094e23b8d7f1da9027e01d809f0eba2ab47dd82ef201d0296217804f037601dc48180a4819701d402880cb033900460088ffe81ff013c217863d1e9a0f841ff80fe848b2fd41628bdc82b3094c5fc81590489094e16282450e5e2f7a127c4af1d6d02a6028842f1e4218fc85680a90819092e51a8a6d0966229a122cbe1058a2fea120c42f090a13dc1f0863d0a7d08fe4df826714e1088627c9020831308540c440c3885e18f406141e389ca2ffc61d872b17f906ee35f8fe2835310bc7f387e2820b014485683e1097e103204fc04f007a027c47d81051fae03c2052c0770149062681a8d528287353c0f18d50824f085439f40db9d8a3ca445d40b59b2a036a054c051215a13141f0406180c22d9a026c051204642b2014c0291c8a00a40118e950c9a0132052c9ff147901360148d3f016a194404a8029009a1ebc6fe8c7f190602d403a819d031613c405285290282370c70f9043081a3c7472a893112aa0c142308e14814b00a402686511cf60a1405a825f015202943b8855700a200a43288e7b085e193c7588de305960b4470f828f02d23c8456c873715a101865bd872b16f9013639f8029a0fa00a405a908e805306a43268427028600a40938215084e1ebc0188d47047233d45e08d0c8053109c05a865100c200a410a865100a210bc32780b504be18440138d4d009a0abc81f862d0c7a0264790801503861a8c0e34029816a109c093865100c2351c12f8d330c9e3534105854f1026202c2ab87530fb2378c1658d19051e00a20a1c3f51a8d049e09380b5025f194404a4127884e093c10a40c38a660f82014c64f00a2184428b843700ea25b4790816f0312070c292802916ce192c39781ba816b0904110812f016a030c11f8257024e022c6fe8e7b02863912120c1271a7d08fe05a81270112387a110c1270e7d04be0978127884e02d403a812703162942093c1a904ae351c11f80b5044206a42118d4300ea28f46a285511a1a13cc0458fe704ae4284024824107fe049c42d80df08ae11b483d8cff1f76045412e833d1c2909066a28551033e3f9c8508d4107e21e448018cff10161f647fa864f08da05ac2c08ab513de118428a423f816a022468c4221816a109c0618a50843f1e843cf87931dea1e2a05ac0b50ca2025a06ec03901b906ae2118c90825f008c74a40c19b5e3a7205ac0b50356095c09787af0ca23f147228d811a7e3aac6fe8e7b1ba608dc14289ad0a7233cc6e18e5f051e04340ef80c1140d04be39f80b5884e33d40d582152142095c0968427016904b60b4842f0aea0ffc09383d91b3502d63288fc50f5e35046a28d251a8e3434699854907e205ec11b843b101a204c40587930aae3bd40968a3313da34b41478005016a) (q (ReplayFast.packedGroup 6 0x199402780eb00f102fe213801181be049c8588e45190634fc75782851bde03bc05f801101b102fe64180be81df360414a80cb1d5615dc11b8fc1026633cc6fe80471ba6030c74a40d9880205a40ef86010b3e17b406d8bf71e9a3ce43b340bf9f8a10e400740798aee01e40b481df02a63f0c1e080d9154a13c41bd84671bf202fc01c802a81d7046c2bb83ff0b7605a40ef80b32176366a073c00b1bd9037e0058dee8047008c51940db8072043420940cb8cd6002c33440c989ea3dac0b7835f01060a3c36b40c79f8a049a061c42d029903062808126816b08c465540b38822054a056c301009201d401d81e10d0600ac796902881573f9c63d4021814231bc01040a984aa104a052c0131a79027e23685b107bd025e377871b0de203f2034c94d0a4101862a787091e45017e0098df280b3002c843404180823cea029c2950a9e109c384855510962134786882b1e7641742928d2d1a1a05bc7b5401182d215d4008404b852e286c020c8530c6d00a643080239ee64172010d09f01cd006e4c38058802f18840d3401187fa006a007c2ed0341002e32680230022084c32786110c5a00a43288053001e008400b80490112002c0c883170785005e3288053001e008421980110046184402f8ea300f21f8c04b801700f200a42d2859d007600443088041019210140c940418866091c05685310082192c38c804a801f193c007404b80961a2a007cd550022003c20280530046017c75180710191003e0298021002200a4011800f011627dc00586b90d7631e46498c6d02be3162007c0290022008c751805f001e11dc10087cd08a60dca007c6510052014c00880231d46017c007809680bf00a401084330022008c30880fd02ba02d2007c03b002e15ac007404b84a2091c8078b6b0096274424380a701e1014e6aa8029004204bc008802318f6002a010c64f013e004401480230c2218b42ce85a500be027c32880210c2218b404b81d900a500863088651013e18b404b80210a82014e01485a50b3a0044011816900a61442010c61100460044328809f005218b475185a50b3a008404b8061014a073c2ba840500ca01a440f837680d318440118011005218b40348ea30b4a167423a87cd02b2191402980fc814b045c0f186bb12620402030c61100460044014862d00d23a8c2d2859d00761ae417c8477130e24c47968373019222dc2ba81011f2202a4052806081532f2c5cf872b179102965af81d0813f004409b40699a6a3a22032c0c11d290086308862d005200440108651004602542d2859d00bf0674029c15d12610086308862d0046004432880291d46017c0d28409012a02644fb819d00a60d4c0ec806504c2008410d8bb080cb304c6088727181d014e308801100521674328809513ee06742d28023034a01944ff80690132017c20483770392073c02986430de23c94222825b094a3a2c2a1824480d310dc40f86f506ce0c6415990a280cb06ac64740538132073c0c4805303c5017e32880290b4a0d5c35c859d012a27dc0ce89ff04dd0046326801100be062c03a8651012e00447e2805fa1621944034842f00ca013c0dd8029002242d4308805f0c5901a60088069013e0734081409f8c22004401484f3085e019402781bb09e20342039c4791cf501a6328842f00ca013c0dd8029002242d4308862d0c9e16944988a3d033a025c217803b04a6013c0b4812d1c1a0dec289881f0602080479c87cd07c23a1c31f806900e62494162892880e70b24163895c80d325a449a82c3131d019632880991aaa004432882eb00ca032c04a40658052004417581690ca216943d790b5085e38341bd830100ca071c04a406582d201942ba840d09b20f641b38931021501960b4851112623f9c04a405985f23cac104405384c211d4010c267028609ec73685471cd500460088d54803f013c1ff8cb2802310bc054804f037600a401d90b50b4a193c0528011003e1fe44c3858300420934014805302fe025a010c61120ae02d44a48021040e3cbc03480c706de3dec232809e803f004401480a90c9e007c02c824d04a20f0c1cb8ffd012d016600f8073072e3ff41ca8399072600a4327801100ca16941ab857f216a02a401d80a50c5e01645a88b4716922cfc05581ae80b301646c28e2502e6380202cc0591ade05d46b640ab96a22d3c3938b4c80e700a4054803b20ae193c2d2801f002242d4052842f009e06ec039865107860c4c7b7868305f6008451e80b31e4a0d9c22080aa81673c9c37a80ab81b605b41bc4073885e013c0dd83ff01be3ec200fc0110152007c01481fd04020dcc3ac80b280a7056c04b401f805202a4008864f216a169401d80a5003e261c02986510636150c2bf804f035201cc12c837280e7194400881c7012d014e01490b50b4a00ec05280530c9e007c2a1857f009e194411681a901fe0c040ff80ab01de04e423280e1049d014e01d831105f608b200fc0290076415c217804f03760ffc7dd80df10b601cc23e80eb023a3c94328871506ba3d1c08f8372802300a405485a50c9e10bc08c86df0022030c1db8147216210bc02781bb0c22074c05a900f1292061c00f8052828f0edc3fc808f0c9e10bc02781bb0076184482b81d3016a16fc4a484650d86070c00f8c65094614ea061c7f90052023c85a85a500760294217804f0376) (ReplayFast.packedGroup 6 0x4d421f83b080c737b42188075008600ec85081b1090a3c940388efa802f37b485081e103be042c00b80e280bf010416080590026010c00880011bda002c6928cf518ae222c6a380fb1a7a017c024880b086234b43ec81950216351427a8d0d01b6409202cc04300223462020c4790086022c0f48001884e37b400580011a9500160e2860e800301ac2138ded0cb6010c6f680ef014a016402080010ff235140bc80830ef621442aa81b68003010c6f68d4701de029402780590082067c6a080fb101a202c0318f0d1dea02040418007000200140b7817302f234346a2807f1a86035c67f80dd1f9a07841a8826d1a5901fe27d80431bda315c12680c31f5234b41368351017604ec2d28a0a80f300440fd406b80d603ba02cc42700b2012a035c07d0ebd012e0258dec80b3109c035805901de010c05287f907fe01e2035c215084e016407780431a4a0294035840100fe01e2030c19f0ac2018203ccd3300f2351203fc043009e10046f6805900fa002c061842d05a60f742d88027804e03aa035cd4700fe067c69980fb00d6351203fc19f01fe03ec6a3405980fe01646f6407f884e37b40778d250cb601fc0808a5080ff010c6f680f11a9a15946a380a5009e314462a82c10c461fe41ff8d4502f21c2404f903b011220a441688310f4e21443ff877d0aaa18cc03f8a8505320a6c2ee85d50bb2001c00081f903ee1cec19387d70f7a2994146409f9026202c42887d9013d04060788d4d0aca351c0cf80fb10163bd43ec80ff1a8a05e482e8a6505b634347a08d2c81ff202c77a880d1e1a02946f680c31a5a0a5c0ee8a6504da05bc0b983511a1a058c6bb40fb91160df46a040f18cba37b2077c42701d303a468c40eb9bda002c6928d2d1ea2352a074c04301c3023c008401986020efc0b58018804301dc010409f8c66027c29340c982c605ac686879119fd03160b99048817f058c0644095812a1054216895102923dbc0704095809e0f6c7aa8f6f098501e62a88043198a05e414a877b0ef2214441586352192148a02fc23700f1010e212804300bd01e60ee8279214d010e021908e80c33acc2a88e20808701e4160809501de03a46f5800b210e031403c82c1017e03ac0308043013101861fa8cea808701e414980510862109c6a38d450476010c40980610aae21446a682cf1fd63fe41d385b10e0e42b41f0840d098a406a021c00b01e2010c09340c58016421c03c80bf01d60a4c062901707fa16c432c8e5508da109c6a28d4d0a9e3dd2078c427087635142a78d4c818b03c41f980c481e3109c6a08d450a9210ec03081f2817f01e41608099017e049a077c0e91bd601e4005908720fa02c4075c4271a5903a66f580e900f20b0410c40e9884e33d42188c57001603a403c82c10132085406d8669020a3f0a074c079058208646f581e91fce10c4007812681cf058c77040db83be003c15489e4817f02fc10240d987c217dc1ed40bf886a01d40d88195001640cc1d1871d056e08a432c804c816b023405a407988f201e484740b5818602d2044c5511b3d01e621380790016226a03cc423216201e42138088816b10c4028822720ce3f6c83085af20aa065a059c43100a201d40be84850be23952044cd431a96023468c805d20e234f46a490971a8e0fd40448d450aa210ec03081b6811310c462b807509de01340d880fd0c26191c2c68855011215a423f84571dbe05c2044cd4707ea34646a0888b081a048c07d8aa680f3108c2138d430126004c69e8cf5007e352c44d80791a8215d432d8d4707ea410c67f802f01123494020865d0102353477a880b04163b346a2408987ea004c69e803f04723c444db876502de203c087843b1a8a153c0db40798cb6351c01f80792152349402080810cba3bd46a6880b03e901e63b2880f03ea06da02acf6b1b1a0a84074819a80a7281c0128996808b087c0da401d835a106c00e4041851e0a5c124401f82f6027482e8797025100460088d33006e00460448011024e02cc03c8013008237cc12a803b2162095c0548401003e0ae408381d50392074c02a80450d7a17d42f6805280f302cc09380111a7e360405a8eaf052a01e415c8e5f04f637bc32c8eb102d23f147cd8b8b0e123aa2059c1270022032c05f80e7016502fe09380cb002202d4059c0b30cc902d60058de680a7014c4e840b38016010a020c041002201e67da8dee8083049c00880df0081014e029855d0ccd014e0598fc30e9a1ecc3888950808b013c7a68bf70456143a021c57721623f1478f81531c1a1c8c27984f103061d3435c8f24808342c406586650c2e3cfc31681eb057a16942ce83211262054a008c127002201e402280271a4a02246288c551a7e34b40cf8cf5052202d46a382570802352c79d838b0082220c65782430f6a16c410b8391008608cc3e08f4d114a0b3421687ef1a8a014c60c40b583ba34fc11b8425214e39a4025c00b1a950116044842700f200440cf81a31cbe391463e8c81017e360412b853905223abc1178233143637bc0258aab13d2036c78680b50cb20e446e1884b0086011475881450aaa1e6a03cc079002202242138d8102c23a5205fcd811d56397c2c78e44802302240084079814a34fa008c12701be004402f8079017e349467a8d4b1bde030c32c8d4500a6353203cc12701be004402f90b10196))) (q (q (ReplayFast.packedGroup 6 0x154c1114001800201f415f80df05ba005400083d6802b30c4039804f20ee00540dc8047003a016c0528017085205545614015809e41dc02f9091007e1fe4074817900fa00045558017002a1dd4041828f0296197410786eb0aa6007a00ac0e90f2610a465b8ac3002a0292027c05f2122052c01f800100fa02d403081b9009e0ffc3fc8a9101d203cc0bc8ce90eea1de43c987a3085232dc0da8ac3041a0292030c0b50cb633ac77b85b3194d017e000807d1049016e14b8f05143500062148ac300023dec7e280690aea41340528a2301d101667f384311fba419c113839d032e0c5407681570cb616ba02ad0770162005a003c23b000e000c8534007852608ec16590a70f8a001c4214053885601160058e6880831d6c7dd403f80023dea01bc0e908de06e2000c0df000100a627a807701fa08747fb402395c22b7403682c71589000600082dc800b087407e4001800a00040fd401b80fa024a002c07d000a0004049401580aa3d02002c057002a0304009805300262aa40098ac10076008c0dc804f002641c46068005000218bc07280b50cba1bac362801b0282052c052802101c5006e3758563092e006c12680291bee05ac31588eb164e01042c040298076125c07180f7005202947db8163154201bc04a402982e62a640624023802641c460680b50045005600a806119d500760a58cba802b049c00a8013000a41dc00b80351556286c13f816f02e61ee40528771115e01ec0a580e2802b37bc00a80c30cba000424b85810ba2001403e862f01d21bac2a681790d8a1c2416d8ec70e4630f45a884ad0dc900560938def0026420401f85d1216200740b5907700b200a4315803700fe418400a8461022500de83f80ef002d005631582db002900a6316821d1e9d007601f8029002641ac00e8497006e3edc354905f022100de32e803f0052004c835801d09ea174424b8405000218bc7e5810b1f6e413401b8580807f174424b83eb00c900de2e8862d0c26171c30a865d0dba175c05782df01220dcc826817106ce0c6c816401d80260014000801d00c6020434380f702e619747518563008900760098005020216cc07887550ffa200c0a5865d0ed61d4c044801d00f500a602f802907d603c407788051c6e1df430b80be8053001402f8101013d008e06a80f0800b009c000c0c101c2067c03e8013000237bc0638ac301d20394848802d016a3c2c3bb87dd1c3206e4014807300d633ac00280e3017a196405280230dd500160cf807d000237bc016806b19d6168406380e9016a3c2c3bb87650ef6214401f849701f200dc02d83e3045e196437583b50b6200141044029833e01f484880c701d237bc00080b51e161ddc3ee8e190372039424b865b020600dc071865d0dd6152c01480bd014902d6147829701673cfc00b40ad801602d2054c15b015901fe0f2829e80e310a47e28ac280d708ec1fb8120806f03e43c3401d8d8a179a000c12700260f5c009800100d600fc83b8037050a08d4099400180c20074009807107ae125c02b810320ee3f14554802d047226dc0b78001115e0292038c01307ae01a6034806b80224242034c08f2121007600e810720ee038c84880f9020a01ca00ec01d00c3004c029c65b1861007608390771bde00740758013006a02ec059803f03ae0fdc11c8f171e22035c4db80630ec205bc0618ef501923c2c0bd828f00a61d5200ecdef020e41dc009801d00d601fc0eb80691f8a05540388a230151007608390770026024c01a909103ae0fdc11c80f9136e1e1c0b7828f1f8a000400b801d0149016624b806108161eac07885b310061d4c32e80590d8a17ac07d85e7175e08bc17c8b8c820f041c0088026803f03a4375801f0149041e009808f07ad0416018803f046a224a081c703162504063f380f081f70fac07d80f081ff0c7c2e48c1c81f7200c3a9894081e30fac7ae40ef9eba1e3465e40018002374a075c0011b9903a60008ea881cf00046c040e38002370a06bc0011b6903260008dca8177000465c40b38002369a054c0011c0d02960008dfc813f00046f4408980023822040c0011c0901fe0008cec80e30004768406b800238a2034c0011cdd018e0008dc880c30004672405f8002393a02cc00119dd012e0008d268087000472840238a96008a020c42d09de03f2013c0011c3d005e0008e5e802734fc000c4270096109c093804300be0b040088017004e100c0008ded2142002c67a8d1900ea06cc0098d451a7a154421887b3215a11b42d886591a9a1c24034402794a203a402080610086016404580171a8a34cc0098d3d080210c43d990ad08da16c40318d2d05263fac013884d007602a441589511fea07ba031c01718ae003c6f640419bda010c02c808b00ea005c8508435032a06c462b8d331a5a0a4c0098d3d08021ecc05990ad090a16c4013803b04aa3bea00bc4270096109c10a801700be010402c8d190026010c69e87f907fe351472a90ad0aa211b424185b100c634b47f5884d10563fd468684f501cd018e0098d3d086202ac6f6800b01b5017e0218059011634ca02cc00119e90106000823d0085005e213821500be010416080590026010c008800119ea315c4458d411a8e03ec69e80491026202c21888510fb2005c6968feb0b6242b41f0846d00c6351442b80c91fea343427a8fb7209a) (ReplayFast.packedGroup 6 0xc6008817c805f3954000402d83020002015c017203100a642a8000804b005c04c4023802e01ca010c01101f9007e00b825e803b0614000401b8862000200cc0510001005e000808d0009004603a8000801b1a2433b84668013067c002400784f6001a002c01301be0b740029077002a000403a80e5216200340048011002e09ec14180731cd201740dc84310cb640d401f801902a21ab42d28fe08033116421f830a80230034002801b20ed0026093800d212200b40138011029640143b68015089a1e0400e8fa5014a002404d87710f72006200dc2e5000200bc6f740199b1a058c00b8cc31a1500460718019002201ca00cc00d05c9004606f82dd000a41dc00a800100ea0394858805d20e206e47348431206a116c230803f02a1003606f800520ee0054013800d01c6004418d8319062203948588429158611842158e69007e0062008c001011601cc83b803b00920b7407280a9002e09ec1498429158605ac01080a502823c3c15b8adc801b009c0029077002a30c4311803b00020124226807501ca42c4006801703c20fb401584431e4a077a006c001011601cc0088033029600ec13d807b0ee21db42ab87b90f02006c134822f0012076c02d40058026014c000800d000a42c416e805d20e206e4734804f1fb60162006c01318620014011828f00e6009c142801f006a01ec3b8855705960b3411b83ad001a33aa011c0050046185c6184023800a302c1398073004e0a14002801f006a01ec3b48ef100020d441af80a51fbe03a421a812b010d007e0a0814f02960294561904701c500160f68027002e0014039801f01c6004c0a58022803f005c002807303da00540138013003e02940a0802380a6011a00fc27901ca42c4000818f01d210a45618c6708be22bc1a88f7b02de09ac2a687b7105610ac7348523005210c401b4005802e00540008005014a007c071818f002610ac7348127209a117c32e8580803f0014052801f0f721dc4000808b2122009c009827f02964012002c001011642440188015089a009c00280e301ea04fc54487830ede004c13f9004800b0004045909100620054013801304fe40d40098001011642440a090050ede1e8c3b6876500ea0394858845f1ef608443bf81b901d210c42779071000a39a200fc01f01c6004c13f842915863ab4633401f8002022c8488031002a1134013801304fe052c03d876d0f02007404d80c11586058c6ee40158026000e00180150132007c03880e8803f008c00b801500e6000c8488025007204f421580451cd20b7400f842900aa009c5618fc31fca1684065403984f600b403d87710aae2144165823b19d641c40228e6905ba155400640258046005c00a807305260092011cdef024e007c013801500463f0c0654023803e009c07281690ece003a00fc015004601ca00ac003212200b4000802500720294026802700ba41c40dc8e69002a41dc00f80e900be005c0608ac30cb602b202fc175028209fc03d89ad0ee2038c3dc826b024e0d440b582e306ed007e8388e69009e007c00b404f800203040ca8ac2803f01340138039014a0504012800120e239a400a907700ba06e40019091005a007c13f828f00f621543b48ef1009e02740718faf024d013e0b7804d004e00e4052814102510136046800080733edc81a401f80064244016801f20ee09fc83c402581be0b7200fcc31002b00040118073033e002c16e805d03720144218802f01ca42c4001865b206a3edc01f80a5003e038c32e86eb002a03a402684ef194235f4286840d10aa14b47174023833e000c172401b8596004602282dd1cd20a3c14980b2801b1964375400381be000c027800d0026049c09e80012162039400b80110ed210ac00d8e69004a41da008c16b01c6058c0528001011600440138ef1196e008a012c2a90c2e012403a803b03c21a0c1f6802b1eda00fc31680a700cd003600980010006005c00680a51862083c0428d90801b00040018017001a008e074842b024e0654734400d801a038c000808b0022009c16e81250ca632dc0ba8ef1002a049c3cf86eb1b2e06647bd400d809e000c000808b0022012403a8039202604c402f800d004a026c051802701ca004c00b80a5028202a483b801b0ed23bc462480e900c2033c18288f700450186009804f0002022c008802701ca000c00b80a920ee006c3b787a301e604540938f7b1dce4044375402385fa409a006c039019a034c006908d0002012403a802b00be04c4809804f0006022c008802701ca004c00b80a5055a07840a09077050a008a02fc001009201d401c81312026000c06e80a1211a049c27a886301ca2a0400b404f8002022c03940038002022c03982dd009e004c3708293002609ec0938107075a0b343e187c10ed63c343ed8f010aaa000c074807b09de04f4289405ba09602e2027c1271f6e004c09380010116004476f804f07ae02940a08046809f004c000808b00220f5c009827b024e099405280e902ea26b400f80e2808f41dc4f482dc80030004073402f93aa01ca00ec02f0039010620d81bc807f1a2433b859d2109007607a80b68003004c000903500f200fc00e808f00fa010401f801d14fa01e404783d7037202940b981411366026c534401b806a3e82000d035007e000400d904301c5007e0b5857d0211007600080e2802b)) (q (ReplayFast.packedGroup 4 0x5a40024001800a000c7bd8007018e00040dc891901d10006003800b00023dec07c8659018e004c00d80350022215c00a86eb05ba03a401689510e12152c2948ab7039e2a8a000c0c7000e004c0058ceb0002008400a8017005e277400680188013006c005801d0012204200bc2dd000e005c0dc402180ae103200fc055000d007635e80388033006c07f40178382008a003c0690009000e0718001800606e400280df024e37bc8218167000e031c00c801b0006000485880d9002e00742448029006200ac30f810b1262118400a401793ba123c77984450041001e00381268013006400d8033097e0f82003c0230012041c00b8007212208ec6754017800606e2003c007092e005a003c013003e009c070840d02060a241428e69000e33aa00fc01f020e040c2068ceb1bde001e01990910036000c000800b004a031c01b803d0096010c00380391c6d007e0f68107003e040c2068b54800700140018126802f00fc00a4003807637bc2c88003002d00ee093803b20e239a4001c0c701d20384848800b0cb20b7400986eb0006089401fc45f1ef500ee01180e1212241dc11a83cb0812069400f8ceb0076002c16e81c1002500ee0f88e68800302ac0004017802e032a01cc0db000100de7fd80008023004404b403583ce0002019d0ad0001) (ReplayFast.packedGroup 1 0x1822b0c6f78001000615d4002400381ca0004858800309e6010427880d10046004c208800b000a0b7400f800f0012005c67540038a22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26084 : (runProg 6 (evenMask 217) (s26084,get4 s26084 0) p26084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h86 h94 h98 h104 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26084 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,Z4532,Z924,Z924⟩,⟨Z1854,Z5737,Z1854,Z1854⟩,⟨(R u120 Z2686 120),(R (R Z7357 u34 34) u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3886,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1102,(R Z4686 u126 126),Z1102,Z1102⟩,⟨Z2203,(R (R (R Z6539 u34 34) u98 98) u104 104),Z2203,Z2203⟩,⟨(R u121 Z2937 121),(R (R Z7648 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z590,Z4212,Z590,Z590⟩,⟨(R u94 Z1350 94),Z5114,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2329,(R Z6910 u70 70),Z2329,Z2329⟩,(R Z3180 u30 30)⟩,⟨⟨Z752,(R Z4360 u86 86),Z752,Z752⟩,⟨(R u27 Z1558 27),Z5405,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2486 u104 104),(R (R (R Z7129 u34 34) u98 98) u104 104),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z971 91),Z4568,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5794 u126 126),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u101 Z2746 101),(R (R Z7446 u34 34) u98 98),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u65 Z437 65),Z4084,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1176,Z4918,Z1176,Z1176⟩,⟨Z2228,(R Z6717 u70 70),Z2228,Z2228⟩,⟨(R u57 Z2956 57),(R (R Z7739 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z614,Z4250,Z614,Z614⟩,⟨(R u91 Z1391 91),(R Z5170 u126 126),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z6945 u70 70),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3262⟩,⟨⟨Z778,Z4396,Z778,Z778⟩,⟨(R u91 Z1596 91),(R Z5461 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2580,Z7187,Z2580,Z2580⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3786,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1013,Z4610,Z1013,Z1013⟩,⟨(R u121 Z2096 121),Z5854,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2840 120),Z7506,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,⟨Z1201,Z5066,Z1201,Z1201⟩,⟨Z2252,(R (R Z6769 u34 34) u98 98),Z2252,Z2252⟩,⟨Z3052,(R (R Z7764 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z673,Z4282,Z673,Z673⟩,⟨(R u91 Z1424 91),(R Z5219 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,(R (R (R Z6994 u34 34) u70 70) u98 98),Z2435,Z2435⟩,(R u120 Z3298 120)⟩,⟨⟨Z809,Z4446,Z809,Z809⟩,⟨(R u94 Z1648 94),(R Z5481 u86 86),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2630,(R (R Z7248 u34 34) u98 98),Z2630,Z2630⟩,Z3545⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3860,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1040,Z4646,Z1040,Z1040⟩,⟨Z2162,Z6179,Z2162,Z2162⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z7591 u34 34) u98 98),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4160,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u120 (R u72 Z1246 72) 120),(R Z5091 u86 86),(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨Z2268,(R (R Z6844 u34 34) u98 98),Z2268,Z2268⟩,Z3101⟩,⟨⟨Z704,(R Z4318 u86 86),Z704,Z704⟩,⟨(R u94 Z1482 94),(R Z5338 u126 126),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2453,(R Z7030 u70 70),Z2453,Z2453⟩,Z3351⟩,⟨⟨(R u65 Z862 65),Z4486,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1817,Z5550,Z1817,Z1817⟩,⟨Z2662,Z7298,Z2662,Z2662⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z931 u86 86),Z4544,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5759 u126 126),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u120 Z2691 120),(R Z7376 u104 104),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u72 Z384 72),Z4054,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1111,Z4698,Z1111,Z1111⟩,⟨Z2211,(R (R Z6556 u34 34) u98 98),Z2211,Z2211⟩,⟨(R u121 Z2942 121),(R Z7652 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z598,Z4222,Z598,Z598⟩,⟨(R u27 Z1365 27),Z5137,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2348,(R Z6917 u70 70),Z2348,Z2348⟩,Z3219⟩,⟨⟨Z758,(R Z4368 u86 86),Z758,Z758⟩,⟨(R u27 Z1565 27),(R Z5417 u126 126),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),(R (R Z7134 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),Z4580,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5804,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u38 Z2772 38),(R Z7464 u104 104),(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨(R u65 Z450 65),Z4096,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1186,Z5018,Z1186,Z1186⟩,⟨Z2232,(R Z6727 u70 70),Z2232,Z2232⟩,⟨(R u121 Z2980 121),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4258,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1396 27),(R Z5176 u126 126),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,(R Z6953 u70 70),Z2411,Z2411⟩,Z3267⟩,⟨⟨Z784,Z4410,Z784,Z784⟩,⟨Z1615,(R Z5465 u86 86),Z1615,Z1615⟩,⟨(R Z2590 u98 98),Z7196,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,Z4618,Z1019,Z1019⟩,⟨(R u121 Z2109 121),Z5963,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2850,(R (R Z7526 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z504,Z4134,Z504,Z504⟩,⟨Z1212,Z5076,Z1212,Z1212⟩,⟨Z2256,Z6787,Z2256,Z2256⟩,⟨Z3073,(R Z7798 u104 104),Z3073,Z3073⟩⟩,⟨⟨Z680,Z4290,Z680,Z680⟩,⟨(R u91 Z1428 91),Z5251,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2440,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2440,Z2440⟩,(R u120 Z3308 120)⟩,⟨⟨(R u72 Z814 72),Z4458,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5492 u86 86) u126 126),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2642,(R Z7257 u104 104),Z2642,Z2642⟩,Z3563⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3864,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4654,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z2168 u98 98),Z6328,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z7601,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4172,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5099 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2272,Z6852,Z2272,Z2272⟩,(R u57 Z3106 57)⟩,⟨⟨(R u94 Z713 94),(R Z4326 u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1527 94),Z5370,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2462,Z7047,Z2462,Z2462⟩,Z3372⟩,⟨⟨(R u65 Z875 65),(R Z4506 u126 126),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1825,Z5574,Z1825,Z1825⟩,⟨(R Z2670 u56 56),(R Z7312 u104 104),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z935 u86 86),Z4552,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1895 101),(R Z5772 u126 126),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),Z7405,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 (R Z400 u70 70) 72),(R Z4064 u86 86),(R u72 (R Z400 u70 70) 72),(R u72 (R Z400 u70 70) 72)⟩,⟨Z1151,Z4706,Z1151,Z1151⟩,⟨Z2220,Z6580,Z2220,Z2220⟩,⟨(R u57 Z2948 57),(R Z7663 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z604,Z4230,Z604,Z604⟩,⟨(R u91 Z1379 91),(R Z5155 u126 126),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2379 u102 102) u126 126),(R Z6926 u70 70),(R (R Z2379 u102 102) u126 126),(R (R Z2379 u102 102) u126 126)⟩,Z3247⟩,⟨⟨Z770,Z4380,Z770,Z770⟩,⟨(R u27 Z1572 27),(R Z5445 u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,Z7176,Z2537,Z2537⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,Z4588,Z999,Z999⟩,⟨(R u101 Z1997 101),Z5820,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2824,Z7476,Z2824,Z2824⟩⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,⟨Z1193,Z5029,Z1193,Z1193⟩,⟨Z2237,Z6748,Z2237,Z2237⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7747 u34 34) u98 98) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z647,Z4266,Z647,Z647⟩,⟨(R u27 Z1400 27),Z5184,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2420,(R Z6966 u70 70),Z2420,Z2420⟩,Z3274⟩,⟨⟨Z793,Z4420,Z793,Z793⟩,⟨(R Z1628 u30 30),(R (R Z5471 u86 86) u126 126),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2594,Z7210,Z2594,Z2594⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,Z4626,Z1029,Z1029⟩,⟨(R Z2138 u34 34),(R (R (R Z6061 u34 34) u70 70) u98 98),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u120 Z2889 120),(R Z7544 u104 104),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z509,Z4144,Z509,Z509⟩,⟨(R (R Z1227 u8 8) u56 56),Z5081,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2260,Z6803,Z2260,Z2260⟩,⟨Z3077,(R Z7808 u104 104),Z3077,Z3077⟩⟩,⟨⟨Z689,Z4302,Z689,Z689⟩,⟨Z1447,Z5297,Z1447,Z1447⟩,⟨Z2444,(R (R Z7011 u70 70) u104 104),Z2444,Z2444⟩,Z3323⟩,⟨⟨Z819,Z4466,Z819,Z819⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z5498 u86 86),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2647,Z7278,Z2647,Z2647⟩,Z3569⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3874,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1091 u86 86),(R Z4666 u126 126),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2181,(R (R Z6453 u34 34) u98 98),Z2181,Z2181⟩,⟨(R u57 Z2929 57),Z7613,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z560,(R Z4184 u126 126),Z560,Z560⟩,⟨Z1307,Z5105,Z1307,Z1307⟩,⟨(R u101 Z2307 101),Z6870,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z725,(R Z4334 u86 86),Z725,Z725⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5377,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2468,Z7078,Z2468,Z2468⟩,Z3378⟩,⟨⟨Z896,Z4516,Z896,Z896⟩,⟨Z1835,Z5687,Z1835,Z1835⟩,⟨Z2676,(R (R Z7333 u34 34) u98 98),Z2676,Z2676⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z954 27),Z4560,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1899 101),Z5780,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),Z7419,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u104 104),Z4072,(R (R u72 (R Z405 u70 70) 72) u104 104),(R (R u72 (R Z405 u70 70) 72) u104 104)⟩,⟨Z1167,Z4726,Z1167,Z1167⟩,⟨Z2224,Z6660,Z2224,Z2224⟩,⟨(R u57 Z2952 57),(R (R Z7735 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z608,Z4242,Z608,Z608⟩,⟨(R u91 Z1387 91),Z5162,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R (R (R Z6936 u34 34) u70 70) u98 98),Z2388,Z2388⟩,Z3257⟩,⟨⟨Z774,Z4388,Z774,Z774⟩,⟨(R u91 Z1586 91),(R Z5451 u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2565 u34 34),Z7181,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,Z4598,Z1005,Z1005⟩,⟨(R Z2009 u104 104),(R Z5845 u126 126),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z7493 u104 104),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z484,(R Z4116 u126 126),Z484,Z484⟩,⟨Z1197,Z5057,Z1197,Z1197⟩,⟨Z2242,(R Z6756 u104 104),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7754 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z669,Z4274,Z669,Z669⟩,⟨(R u27 Z1404 27),(R Z5193 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2431,(R Z6977 u70 70),Z2431,Z2431⟩,Z3283⟩,⟨⟨(R Z802 u8 8),Z4432,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1636 94),(R Z5475 u86 86),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2621,Z7223,Z2621,Z2621⟩,Z3524⟩⟩,⟨⟨⟨Z161,Z3835,Z161,Z161⟩,⟨Z1034,Z4638,Z1034,Z1034⟩,⟨Z2144,(R Z6068 u70 70),Z2144,Z2144⟩,⟨(R u120 Z2896 120),(R Z7570 u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u27 Z518 27),Z4152,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u120 Z1236 120),(R Z5086 u126 126),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2264,(R (R Z6839 u34 34) u98 98),Z2264,Z2264⟩,⟨Z3095,Z7826,Z3095,Z3095⟩⟩,⟨⟨Z698,Z4310,Z698,Z698⟩,⟨(R Z1470 u30 30),(R Z5321 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2449,(R Z7023 u70 70),Z2449,Z2449⟩,Z3335⟩,⟨⟨(R u72 Z823 72),Z4474,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1812,Z5526,Z1812,Z1812⟩,⟨Z2655,Z7282,Z2655,Z2655⟩,Z3575⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z3880,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1096,Z4674,Z1096,Z1096⟩,⟨Z2195,Z6460,Z2195,Z2195⟩,⟨(R u121 Z2933 121),(R (R Z7643 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z580,Z4192,Z580,Z580⟩,⟨Z1331,Z5109,Z1331,Z1331⟩,⟨(R u101 Z2316 101),(R Z6902 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3160⟩,⟨⟨Z733,(R Z4346 u86 86),Z733,Z733⟩,⟨(R (R u94 (R Z1551 u86 86) 94) u126 126),Z5397,(R (R u94 (R Z1551 u86 86) 94) u126 126),(R (R u94 (R Z1551 u86 86) 94) u126 126)⟩,⟨Z2480,(R (R Z7108 u34 34) u98 98),Z2480,Z2480⟩,Z3386⟩,⟨⟨Z907,Z4524,Z907,Z907⟩,⟨(R Z1839 u34 34),(R Z5715 u126 126),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u120 Z2680 120),Z7340,(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z925,Z4534,Z925,Z925⟩,⟨Z1864,(R Z5750 u126 126),Z1864,Z1864⟩,⟨Z2687,(R (R Z7358 u34 34) u98 98),Z2687,Z2687⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3891,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1105,(R Z4688 u126 126),Z1105,Z1105⟩,⟨Z2205,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2205,Z2205⟩,⟨(R u121 Z2939 121),(R (R Z7649 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z591,Z4214,Z591,Z591⟩,⟨(R u94 Z1351 94),Z5131,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2341,(R Z6911 u70 70),Z2341,Z2341⟩,(R Z3181 u30 30)⟩,⟨⟨Z753,(R (R Z4362 u86 86) u126 126),Z753,Z753⟩,⟨(R u27 Z1559 27),(R Z5406 u126 126),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2487 u104 104),(R (R Z7131 u34 34) u98 98),(R Z2487 u104 104),(R Z2487 u104 104)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z973 91),Z4570,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5796,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2753,(R (R Z7447 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z441 65),Z4086,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1177,Z4920,Z1177,Z1177⟩,⟨Z2229,(R Z6719 u70 70),Z2229,Z2229⟩,⟨(R u121 Z2974 121),(R (R Z7740 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z616,Z4252,Z616,Z616⟩,⟨(R u91 Z1393 91),Z5171,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6947 u70 70),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3263⟩,⟨⟨Z780,Z4398,Z780,Z780⟩,⟨(R u91 Z1597 91),(R (R Z5462 u86 86) u126 126),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2582,(R (R Z7192 u34 34) u98 98),Z2582,Z2582⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3789,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1014,Z4612,Z1014,Z1014⟩,⟨(R u121 Z2100 121),(R Z5860 u126 126),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2841 120),(R (R Z7522 u34 34) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z498,Z4128,Z498,Z498⟩,⟨Z1202,Z5072,Z1202,Z1202⟩,⟨Z2253,Z6773,Z2253,Z2253⟩,⟨Z3063,(R (R Z7766 u34 34) u98 98),Z3063,Z3063⟩⟩,⟨⟨Z675,Z4284,Z675,Z675⟩,⟨(R u91 Z1425 91),(R (R Z5220 u86 86) u126 126),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2436,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2436,Z2436⟩,(R u120 Z3299 120)⟩,⟨⟨(R u72 Z811 72),Z4448,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1657,(R Z5485 u86 86),Z1657,Z1657⟩,⟨Z2632,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2632,Z2632⟩,Z3546⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3861,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1041,Z4648,Z1041,Z1041⟩,⟨(R Z2164 u98 98),Z6212,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u120 Z2907 120),(R (R Z7593 u34 34) u98 98),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4162,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z5092 u86 86),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨Z2269,(R (R Z6846 u34 34) u98 98),Z2269,Z2269⟩,Z3102⟩,⟨⟨(R u94 Z707 94),(R Z4320 u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1483 94),Z5357,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2454,Z7037,Z2454,Z2454⟩,Z3352⟩,⟨⟨(R u65 Z866 65),Z4488,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1818,(R Z5557 u126 126),Z1818,Z1818⟩,⟨Z2663,Z7301,Z2663,Z2663⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3689,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z932 u86 86),(R Z4546 u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1869 u104 104),Z5761,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2692 120),Z7383,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u72 Z385 72),Z4058,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1114,Z4700,Z1114,Z1114⟩,⟨Z2214,(R (R Z6564 u34 34) u98 98),Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z7653,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z600,Z4224,Z600,Z600⟩,⟨(R u27 Z1372 27),Z5151,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2368,(R Z6920 u70 70),Z2368,Z2368⟩,Z3232⟩,⟨⟨Z759,Z4372,Z759,Z759⟩,⟨(R u27 Z1566 27),(R Z5430 u86 86),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2523 121),(R (R Z7135 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z982 91),(R Z4582 u126 126),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z5805 u126 126),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u120 Z2780 120),Z7468,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z455,Z4098,Z455,Z455⟩,⟨Z1187,Z5021,Z1187,Z1187⟩,⟨Z2233,Z6731,Z2233,Z2233⟩,⟨(R u121 Z2981 121),(R (R (R Z7744 u34 34) u98 98) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4260,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1397 27),Z5177,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,(R Z6959 u70 70),Z2414,Z2414⟩,Z3268⟩,⟨⟨Z787,Z4412,Z787,Z787⟩,⟨Z1616,(R Z5466 u86 86),Z1616,Z1616⟩,⟨(R Z2591 u98 98),Z7197,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,Z4620,Z1021,Z1021⟩,⟨Z2112,(R (R Z5989 u34 34) u98 98),Z2112,Z2112⟩,⟨Z2858,(R (R Z7527 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,⟨(R (R Z1224 u8 8) u56 56),Z5078,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2257,Z6793,Z2257,Z2257⟩,⟨Z3074,(R Z7802 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z682,Z4292,Z682,Z682⟩,⟨(R u91 Z1429 91),(R Z5283 u126 126),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2441,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2441,Z2441⟩,(R u120 Z3310 120)⟩,⟨⟨Z816,Z4460,Z816,Z816⟩,⟨Z1765,(R Z5493 u86 86),Z1765,Z1765⟩,⟨Z2644,(R Z7267 u104 104),Z2644,Z2644⟩,Z3564⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,⟨(R (R Z1067 u5 5) u53 53),Z4656,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R Z2169 u98 98),(R (R Z6412 u34 34) u98 98),(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7606 u104 104),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4178,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5100 u86 86) u126 126),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2274,(R Z6856 u104 104),Z2274,Z2274⟩,(R u57 Z3112 57)⟩,⟨⟨(R u94 Z716 94),(R Z4328 u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1529 94),Z5372,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2464,Z7049,Z2464,Z2464⟩,Z3373⟩,⟨⟨Z878,(R Z4508 u126 126),Z878,Z878⟩,⟨Z1826,(R Z5575 u126 126),Z1826,Z1826⟩,⟨(R Z2672 u56 56),Z7314,(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,Z4554,Z936,Z936⟩,⟨(R u101 Z1896 101),Z5773,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),Z7407,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u104 104),Z4066,(R (R u72 (R Z401 u70 70) 72) u104 104),(R (R u72 (R Z401 u70 70) 72) u104 104)⟩,⟨Z1152,Z4708,Z1152,Z1152⟩,⟨Z2221,Z6600,Z2221,Z2221⟩,⟨(R u57 Z2949 57),Z7673,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z605,Z4232,Z605,Z605⟩,⟨(R u91 Z1380 91),Z5156,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2380 u102 102) u126 126),(R Z6931 u70 70),(R (R Z2380 u102 102) u126 126),(R (R Z2380 u102 102) u126 126)⟩,Z3251⟩,⟨⟨Z771,Z4382,Z771,Z771⟩,⟨(R u91 Z1580 91),(R Z5446 u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R (R Z7178 u34 34) u98 98),Z2541,Z2541⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,Z4590,Z1000,Z1000⟩,⟨(R u101 Z1998 101),(R Z5821 u126 126),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),Z7478,(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z475,Z4110,Z475,Z475⟩,⟨Z1194,Z5033,Z1194,Z1194⟩,⟨Z2239,Z6749,Z2239,Z2239⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7749 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z665,Z4268,Z665,Z665⟩,⟨(R u27 Z1401 27),(R Z5185 u126 126),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2427,Z2427⟩,Z3276⟩,⟨⟨Z796,Z4426,Z796,Z796⟩,⟨(R Z1629 u30 30),(R Z5472 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2600,Z7211,Z2600,Z2600⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1030,Z4628,Z1030,Z1030⟩,⟨Z2140,(R (R (R Z6062 u34 34) u70 70) u98 98),Z2140,Z2140⟩,⟨(R u120 Z2890 120),Z7553,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z510,Z4146,Z510,Z510⟩,⟨Z1232,Z5082,Z1232,Z1232⟩,⟨Z2261,(R (R Z6808 u34 34) u98 98),Z2261,Z2261⟩,⟨Z3090,(R Z7811 u104 104),Z3090,Z3090⟩⟩,⟨⟨(R Z692 u30 30),Z4304,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1461,(R Z5315 u86 86),Z1461,Z1461⟩,⟨Z2445,(R (R Z7015 u70 70) u104 104),Z2445,Z2445⟩,Z3326⟩,⟨⟨(R u72 Z820 72),Z4468,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z5506 u86 86) u126 126),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2649,Z7279,Z2649,Z2649⟩,Z3570⟩⟩,⟨⟨⟨Z191,Z3875,Z191,Z191⟩,⟨(R Z1092 u86 86),(R Z4668 u126 126),(R Z1092 u86 86),(R Z1092 u86 86)⟩,⟨Z2191,(R (R Z6454 u34 34) u98 98),Z2191,Z2191⟩,⟨(R u121 Z2930 121),Z7618,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z565,Z4186,Z565,Z565⟩,⟨(R Z1328 u30 30),Z5106,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u101 Z2310 101),Z6874,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z726,(R Z4336 u86 86),Z726,Z726⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u126 126),Z5379,(R (R u94 (R Z1548 u86 86) 94) u126 126),(R (R u94 (R Z1548 u86 86) 94) u126 126)⟩,⟨Z2473,(R (R Z7097 u34 34) u98 98),Z2473,Z2473⟩,Z3382⟩,⟨⟨Z898,Z4518,Z898,Z898⟩,⟨Z1836,Z5695,Z1836,Z1836⟩,⟨Z2677,Z7336,Z2677,Z2677⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z964 91),Z4562,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1901 101),(R Z5786 u126 126),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),(R (R Z7424 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z406,Z4078,Z406,Z406⟩,⟨Z1168,Z4728,Z1168,Z1168⟩,⟨Z2225,Z6676,Z2225,Z2225⟩,⟨(R u57 Z2953 57),(R (R Z7736 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z609,Z4244,Z609,Z609⟩,⟨(R u91 Z1388 91),(R Z5163 u126 126),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,(R Z6940 u70 70),Z2389,Z2389⟩,Z3258⟩,⟨⟨Z775,Z4390,Z775,Z775⟩,⟨(R u91 Z1590 91),(R (R Z5452 u86 86) u126 126),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2568,Z7182,Z2568,Z2568⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,Z4600,Z1008,Z1008⟩,⟨(R (R (R Z2036 u8 8) u39 39) u56 56),(R Z5850 u126 126),(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R (R Z2036 u8 8) u39 39) u56 56)⟩,⟨(R u120 Z2834 120),Z7495,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z485,Z4118,Z485,Z485⟩,⟨Z1198,(R Z5058 u86 86),Z1198,Z1198⟩,⟨Z2243,Z6758,Z2243,Z2243⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7755 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z670,Z4276,Z670,Z670⟩,⟨(R u91 Z1421 91),(R Z5213 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2432,(R Z6978 u70 70),Z2432,Z2432⟩,(R Z3289 u56 56)⟩,⟨⟨(R Z803 u8 8),Z4434,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1644 94),(R Z5478 u86 86),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2623,(R (R Z7228 u34 34) u98 98),Z2623,Z2623⟩,Z3525⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3854,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1036,Z4640,Z1036,Z1036⟩,⟨Z2150,(R Z6080 u70 70),Z2150,Z2150⟩,⟨(R u120 Z2898 120),Z7572,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4154,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u120 (R u72 Z1237 72) 120),Z5087,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨Z2265,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2265,Z2265⟩,⟨Z3098,Z7836,Z3098,Z3098⟩⟩,⟨⟨(R u94 Z700 94),Z4312,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1475 94),(R (R Z5325 u86 86) u126 126),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2450,(R Z7024 u70 70),Z2450,Z2450⟩,Z3337⟩,⟨⟨Z830,Z4476,Z830,Z830⟩,⟨Z1813,Z5535,Z1813,Z1813⟩,⟨Z2656,Z7283,Z2656,Z2656⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3881,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1098,Z4676,Z1098,Z1098⟩,⟨Z2197,(R (R Z6536 u34 34) u98 98),Z2197,Z2197⟩,⟨(R u121 Z2934 121),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z583,(R Z4194 u86 86),Z583,Z583⟩,⟨(R u94 Z1344 94),Z5110,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u101 Z2317 101),(R Z6903 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3169⟩,⟨⟨Z739,(R Z4348 u86 86),Z739,Z739⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u126 126),(R Z5401 u126 126),(R (R u94 (R Z1552 u86 86) 94) u126 126),(R (R u94 (R Z1552 u86 86) 94) u126 126)⟩,⟨(R Z2482 u104 104),(R Z7110 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3388⟩,⟨⟨Z911,Z4526,Z911,Z911⟩,⟨(R Z1844 u34 34),Z5716,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2682,Z7341,Z2682,Z2682⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,Z4536,Z929,Z929⟩,⟨(R (R Z1865 u98 98) u104 104),Z5751,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2688,(R Z7362 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u72 Z334 72),Z4050,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1107,Z4690,Z1107,Z1107⟩,⟨Z2207,(R (R Z6554 u34 34) u98 98),Z2207,Z2207⟩,⟨(R u121 Z2940 121),(R (R Z7650 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z593,Z4216,Z593,Z593⟩,⟨(R u94 Z1352 94),Z5135,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2342,(R Z6912 u70 70),Z2342,Z2342⟩,(R Z3183 u30 30)⟩,⟨⟨Z755,(R (R Z4364 u86 86) u126 126),Z755,Z755⟩,⟨(R u27 Z1560 27),Z5409,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2488,(R (R Z7132 u34 34) u98 98),Z2488,Z2488⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z4572,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5799,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u38 Z2770 38),(R (R Z7448 u34 34) u98 98),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1178,Z5013,Z1178,Z1178⟩,⟨Z2230,(R (R (R Z6721 u34 34) u70 70) u98 98),Z2230,Z2230⟩,⟨(R u121 Z2975 121),(R (R (R Z7741 u34 34) u98 98) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z618,(R Z4254 u86 86),Z618,Z618⟩,⟨Z1394,Z5172,Z1394,Z1394⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R (R Z6949 u34 34) u70 70) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3264⟩,⟨⟨Z781,Z4402,Z781,Z781⟩,⟨(R u91 Z1598 91),(R Z5463 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,Z7193,Z2585,Z2585⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3792,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1015,(R Z4614 u126 126),Z1015,Z1015⟩,⟨(R u121 Z2102 121),Z5861,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2842 120),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨Z499,(R Z4130 u86 86),Z499,Z499⟩,⟨Z1203,(R Z5073 u86 86),Z1203,Z1203⟩,⟨Z2254,Z6775,Z2254,Z2254⟩,⟨Z3069,(R Z7769 u104 104),Z3069,Z3069⟩⟩,⟨⟨Z676,Z4286,Z676,Z676⟩,⟨(R u91 Z1426 91),(R Z5221 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2437,(R (R (R Z6996 u34 34) u70 70) u98 98),Z2437,Z2437⟩,Z3300⟩,⟨⟨(R u72 Z812 72),Z4450,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5487 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2639,(R (R Z7251 u34 34) u98 98),Z2639,Z2639⟩,Z3547⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3862,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1042,Z4650,Z1042,Z1042⟩,⟨(R Z2165 u98 98),Z6219,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z7594 u34 34) u98 98),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4164,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5093 u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2270,(R Z6848 u104 104),Z2270,Z2270⟩,Z3103⟩,⟨⟨(R u94 Z709 94),(R Z4322 u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1493,(R Z5361 u126 126),Z1493,Z1493⟩,⟨Z2455,Z7038,Z2455,Z2455⟩,Z3353⟩,⟨⟨(R u65 Z868 65),Z4502,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1823,Z5566,Z1823,Z1823⟩,⟨Z2667,Z7302,Z2667,Z2667⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R Z4548 u126 126),Z933,Z933⟩,⟨(R (R Z1870 u98 98) u104 104),Z5765,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2693,Z7384,Z2693,Z2693⟩⟩,⟨⟨(R u72 Z387 72),Z4060,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R Z1119 u30 30),(R Z4702 u126 126),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2217,(R Z6570 u104 104),Z2217,Z2217⟩,⟨Z2946,(R Z7661 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z602,Z4226,Z602,Z602⟩,⟨(R u27 Z1377 27),Z5152,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2376 u102 102) u126 126),(R (R (R Z6922 u34 34) u70 70) u98 98),(R (R Z2376 u102 102) u126 126),(R (R Z2376 u102 102) u126 126)⟩,Z3233⟩,⟨⟨Z760,Z4376,Z760,Z760⟩,⟨(R u27 Z1570 27),(R Z5433 u86 86),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),Z7173,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3755,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,(R Z4584 u126 126),Z985,Z985⟩,⟨(R u101 Z1995 101),(R Z5814 u126 126),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z7474,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,⟨Z1188,Z5022,Z1188,Z1188⟩,⟨Z2235,(R (R Z6738 u34 34) u98 98),Z2235,Z2235⟩,⟨(R u121 Z2982 121),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4262,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1398 27),Z5180,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,(R (R (R Z6961 u34 34) u70 70) u98 98),Z2415,Z2415⟩,Z3270⟩,⟨⟨Z789,(R Z4414 u126 126),Z789,Z789⟩,⟨Z1626,(R Z5467 u86 86),Z1626,Z1626⟩,⟨(R Z2592 u98 98),(R (R Z7205 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3822,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1027,Z4622,Z1027,Z1027⟩,⟨Z2117,(R Z6036 u70 70),Z2117,Z2117⟩,⟨(R u120 Z2886 120),(R (R Z7528 u34 34) u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z507,Z4140,Z507,Z507⟩,⟨(R (R Z1225 u8 8) u56 56),Z5079,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2258,(R (R Z6796 u34 34) u98 98),Z2258,Z2258⟩,⟨Z3075,(R Z7803 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z684,Z4294,Z684,Z684⟩,⟨(R u91 Z1430 91),Z5295,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2442,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2442,Z2442⟩,(R Z3313 u126 126)⟩,⟨⟨(R u72 Z817 72),(R Z4462 u126 126),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1773,(R Z5496 u86 86),Z1773,Z1773⟩,⟨Z2645,(R Z7268 u104 104),Z2645,Z2645⟩,Z3566⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3868,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4662,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2170,Z6416,Z2170,Z2170⟩,⟨(R u57 Z2917 57),(R Z7607 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4180,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5101 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2275,(R Z6859 u104 104),Z2275,Z2275⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z719 u70 70),(R Z4330 u86 86),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u94 Z1532 94),Z5375,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2465,(R (R Z7058 u34 34) u98 98),Z2465,Z2465⟩,Z3375⟩,⟨⟨Z883,Z4510,Z883,Z883⟩,⟨Z1827,(R Z5584 u126 126),Z1827,Z1827⟩,⟨(R u120 Z2674 120),Z7320,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z941 27),Z4556,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1897 101),Z5774,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),(R (R Z7413 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u104 104),Z4068,(R (R u72 (R Z402 u70 70) 72) u104 104),(R (R u72 (R Z402 u70 70) 72) u104 104)⟩,⟨Z1158,(R Z4722 u126 126),Z1158,Z1158⟩,⟨Z2222,(R Z6616 u104 104),Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z606,Z4234,Z606,Z606⟩,⟨(R u91 Z1381 91),Z5158,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6933 u70 70),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3252⟩,⟨⟨Z772,Z4384,Z772,Z772⟩,⟨(R u91 Z1584 91),(R Z5448 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,Z7179,Z2554,Z2554⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1001,Z4594,Z1001,Z1001⟩,⟨(R u101 Z1999 101),Z5840,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),Z7482,(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z478,Z4112,Z478,Z478⟩,⟨Z1195,Z5039,Z1195,Z1195⟩,⟨Z2240,Z6750,Z2240,Z2240⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7750 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z666,Z4270,Z666,Z666⟩,⟨(R u27 Z1402 27),(R Z5190 u126 126),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2429,(R Z6973 u70 70),Z2429,Z2429⟩,Z3277⟩,⟨⟨(R Z799 u8 8),Z4428,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1634 94),(R Z5473 u86 86),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2616,(R Z7219 u104 104),Z2616,Z2616⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z4630,Z1031,Z1031⟩,⟨(R Z2141 u34 34),(R (R (R Z6063 u34 34) u70 70) u98 98),(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u120 Z2892 120),Z7557,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z511,Z4148,Z511,Z511⟩,⟨(R u72 Z1233 72),Z5083,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2262,Z6815,Z2262,Z2262⟩,⟨Z3092,Z7818,Z3092,Z3092⟩⟩,⟨⟨(R Z694 u30 30),(R Z4306 u126 126),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1467,(R Z5317 u86 86),Z1467,Z1467⟩,⟨Z2446,(R Z7016 u70 70),Z2446,Z2446⟩,Z3331⟩,⟨⟨(R u72 Z821 72),Z4470,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5507 u86 86),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2650,Z7280,Z2650,Z2650⟩,Z3572⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3876,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1093 u86 86),Z4670,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2193,(R (R Z6455 u34 34) u98 98),Z2193,Z2193⟩,⟨(R u121 Z2931 121),Z7622,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z576,Z4188,Z576,Z576⟩,⟨(R Z1329 u30 30),Z5107,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2311 101),(R (R (R Z6891 u34 34) u70 70) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z728,(R Z4342 u86 86),Z728,Z728⟩,⟨(R (R u94 Z1549 94) u126 126),Z5383,(R (R u94 Z1549 94) u126 126),(R (R u94 Z1549 94) u126 126)⟩,⟨Z2474,(R Z7099 u104 104),Z2474,Z2474⟩,Z3384⟩,⟨⟨Z901,Z4520,Z901,Z901⟩,⟨Z1837,Z5710,Z1837,Z1837⟩,⟨(R u120 Z2678 120),Z7337,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z967 91),Z4564,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1902 101),Z5789,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2742 101),Z7428,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u1 Z411 1),Z4080,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1169,(R Z4730 u126 126),Z1169,Z1169⟩,⟨Z2226,(R Z6714 u70 70),Z2226,Z2226⟩,⟨(R u57 Z2954 57),(R (R Z7737 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z611,(R Z4246 u126 126),Z611,Z611⟩,⟨(R u91 Z1389 91),Z5164,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,(R Z6941 u70 70),Z2392,Z2392⟩,Z3259⟩,⟨⟨Z776,Z4392,Z776,Z776⟩,⟨(R u91 Z1591 91),(R Z5453 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,Z7183,Z2574,Z2574⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1010,Z4602,Z1010,Z1010⟩,⟨(R u57 Z2067 57),Z5851,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2837 120),(R (R Z7502 u34 34) u98 98),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z488,Z4120,Z488,Z488⟩,⟨Z1199,Z5059,Z1199,Z1199⟩,⟨Z2250,Z6759,Z2250,Z2250⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7756 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z671,Z4278,Z671,Z671⟩,⟨(R u91 Z1422 91),(R Z5214 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2433,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2433,Z2433⟩,(R u120 Z3295 120)⟩,⟨⟨(R u72 Z805 72),Z4438,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u94 Z1646 94),(R (R Z5479 u86 86) u126 126),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2624,Z7232,Z2624,Z2624⟩,Z3531⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3858,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1037,(R Z4642 u126 126),Z1037,Z1037⟩,⟨Z2155,(R Z6084 u70 70),Z2155,Z2155⟩,⟨(R u120 Z2900 120),(R (R Z7588 u34 34) u98 98),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4156,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u72 Z1244 72),(R Z5088 u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2266,(R (R Z6841 u34 34) u98 98),Z2266,Z2266⟩,Z3099⟩,⟨⟨Z701,(R Z4314 u86 86),Z701,Z701⟩,⟨(R u94 Z1477 94),(R Z5326 u86 86),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2451,(R Z7026 u70 70),Z2451,Z2451⟩,Z3339⟩,⟨⟨(R u1 Z836 1),Z4478,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1814,Z5544,Z1814,Z1814⟩,⟨Z2657,Z7294,Z2657,Z2657⟩,Z3578⟩⟩,⟨⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1099,Z4682,Z1099,Z1099⟩,⟨Z2198,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2198,Z2198⟩,⟨(R u121 Z2935 121),(R (R Z7645 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z588,Z4200,Z588,Z588⟩,⟨(R u94 Z1345 94),Z5112,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u101 Z2320 101),(R Z6905 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3172⟩,⟨⟨Z747,(R Z4352 u86 86),Z747,Z747⟩,⟨Z1553,Z5402,Z1553,Z1553⟩,⟨Z2484,Z7112,Z2484,Z2484⟩,Z3390⟩,⟨⟨Z913,Z4528,Z913,Z913⟩,⟨Z1852,Z5735,Z1852,Z1852⟩,⟨(R u120 Z2684 120),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3656,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z930 u86 86),Z4542,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5752 u126 126),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u120 Z2690 120),(R Z7373 u104 104),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z352,Z4052,Z352,Z352⟩,⟨Z1108,Z4692,Z1108,Z1108⟩,⟨Z2209,(R (R Z6555 u34 34) u98 98),Z2209,Z2209⟩,⟨(R u121 Z2941 121),(R (R Z7651 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z596,Z4218,Z596,Z596⟩,⟨Z1357,(R Z5136 u126 126),Z1357,Z1357⟩,⟨Z2345,(R Z6916 u70 70),Z2345,Z2345⟩,Z3211⟩,⟨⟨Z757,(R Z4366 u86 86),Z757,Z757⟩,⟨(R u27 Z1564 27),(R Z5415 u126 126),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2490 57),(R (R Z7133 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z4578,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u38 (R u37 Z1909 37) 38),(R Z5800 u126 126),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2771,(R (R Z7449 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),Z4094,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1181,Z5014,Z1181,Z1181⟩,⟨Z2231,(R Z6725 u70 70),Z2231,Z2231⟩,⟨(R u121 Z2976 121),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z621,(R Z4256 u86 86),Z621,Z621⟩,⟨(R u27 Z1395 27),Z5175,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2407 u39 39),(R (R Z6951 u70 70) u104 104),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3265⟩,⟨⟨Z783,Z4404,Z783,Z783⟩,⟨Z1606,(R Z5464 u86 86),Z1606,Z1606⟩,⟨(R Z2588 u98 98),(R Z7194 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,(R Z4616 u126 126),Z1018,Z1018⟩,⟨(R u121 Z2106 121),(R Z5862 u126 126),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2845,(R (R Z7525 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z501,(R Z4132 u86 86),Z501,Z501⟩,⟨Z1206,Z5074,Z1206,Z1206⟩,⟨Z2255,(R (R Z6783 u34 34) u98 98),Z2255,Z2255⟩,⟨Z3070,(R Z7797 u104 104),Z3070,Z3070⟩⟩,⟨⟨Z678,Z4288,Z678,Z678⟩,⟨(R u91 Z1427 91),Z5228,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2438,Z2438⟩,(R u120 Z3307 120)⟩,⟨⟨Z813,Z4452,Z813,Z813⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5491 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2641,(R (R Z7253 u34 34) u98 98),Z2641,Z2641⟩,Z3550⟩⟩,⟨⟨⟨Z175,Z3863,Z175,Z175⟩,⟨Z1044,Z4652,Z1044,Z1044⟩,⟨(R Z2167 u98 98),Z6246,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7595 u34 34) u98 98),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4168,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5095 u86 86),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2271,Z6849,Z2271,Z2271⟩,Z3105⟩,⟨⟨Z710,(R Z4324 u86 86),Z710,Z710⟩,⟨Z1499,Z5366,Z1499,Z1499⟩,⟨Z2458,Z7039,Z2458,Z2458⟩,Z3359⟩,⟨⟨(R u65 Z872 65),Z4504,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1824,(R Z5570 u126 126),Z1824,Z1824⟩,⟨(R Z2668 u56 56),Z7308,(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z934 u86 86),Z4550,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1894 101),Z5771,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2697,(R (R Z7401 u34 34) u98 98),Z2697,Z2697⟩⟩,⟨⟨(R u72 Z396 72),(R Z4062 u86 86),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1148,(R Z4704 u126 126),Z1148,Z1148⟩,⟨Z2219,(R Z6572 u104 104),Z2219,Z2219⟩,⟨(R u57 Z2947 57),(R Z7662 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z603,Z4228,Z603,Z603⟩,⟨(R u91 Z1378 91),Z5154,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2377 u102 102),(R Z6925 u70 70),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3234⟩,⟨⟨Z765,Z4378,Z765,Z765⟩,⟨(R u27 Z1571 27),(R Z5444 u86 86),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),Z7174,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z4586,Z989,Z989⟩,⟨(R u101 Z1996 101),(R Z5816 u126 126),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2806,Z7475,Z2806,Z2806⟩⟩,⟨⟨Z471,Z4102,Z471,Z471⟩,⟨Z1190,Z5026,Z1190,Z1190⟩,⟨Z2236,Z6744,Z2236,Z2236⟩,⟨(R Z2998 u126 126),(R (R (R Z7746 u34 34) u98 98) u104 104),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4264,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1399 27),(R Z5181 u126 126),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,(R Z6965 u70 70),Z2418,Z2418⟩,Z3271⟩,⟨⟨Z790,(R Z4416 u126 126),Z790,Z790⟩,⟨(R Z1627 u30 30),(R Z5470 u86 86),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2593 u98 98),Z7209,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1028,Z4624,Z1028,Z1028⟩,⟨Z2130,(R Z6044 u70 70),Z2130,Z2130⟩,⟨(R u120 Z2887 120),(R Z7531 u104 104),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z508,Z4142,Z508,Z508⟩,⟨(R (R Z1226 u8 8) u56 56),Z5080,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2259,Z6802,Z2259,Z2259⟩,⟨Z3076,(R Z7807 u104 104),Z3076,Z3076⟩⟩,⟨⟨Z686,Z4296,Z686,Z686⟩,⟨Z1446,(R Z5296 u126 126),Z1446,Z1446⟩,⟨Z2443,(R (R Z7010 u70 70) u104 104),Z2443,Z2443⟩,Z3320⟩,⟨⟨(R u72 Z818 72),(R Z4464 u126 126),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1775,(R (R Z5497 u86 86) u126 126),Z1775,Z1775⟩,⟨Z2646,Z7272,Z2646,Z2646⟩,Z3568⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3873,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1089 u86 86),Z4664,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z2175,(R Z6420 u104 104),Z2175,Z2175⟩,⟨(R u57 Z2926 57),(R Z7608 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4182 u126 126),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5103,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6862 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z724,(R Z4332 u86 86),Z724,Z724⟩,⟨(R u94 Z1538 94),Z5376,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2467,(R (R Z7072 u34 34) u98 98),Z2467,Z2467⟩,Z3376⟩,⟨⟨Z894,Z4514,Z894,Z894⟩,⟨Z1828,(R Z5678 u126 126),Z1828,Z1828⟩,⟨Z2675,Z7328,Z2675,Z2675⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z945 27),Z4558,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),Z5776,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2736 101),Z7417,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u104 104),Z4070,(R (R u72 (R Z403 u70 70) 72) u104 104),(R (R u72 (R Z403 u70 70) 72) u104 104)⟩,⟨Z1164,(R Z4724 u126 126),Z1164,Z1164⟩,⟨Z2223,(R Z6628 u104 104),Z2223,Z2223⟩,⟨(R u57 Z2951 57),(R (R Z7734 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z607,Z4236,Z607,Z607⟩,⟨(R u91 Z1382 91),Z5159,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,(R Z6934 u70 70),Z2382,Z2382⟩,Z3253⟩,⟨⟨Z773,Z4386,Z773,Z773⟩,⟨(R u91 Z1585 91),(R Z5449 u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2562 u34 34),(R Z7180 u104 104),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1002,Z4596,Z1002,Z1002⟩,⟨(R u101 Z2000 101),(R Z5841 u126 126),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R Z7491 u34 34) u98 98),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z481,(R Z4114 u126 126),Z481,Z481⟩,⟨Z1196,Z5041,Z1196,Z1196⟩,⟨Z2241,(R (R Z6754 u34 34) u98 98),Z2241,Z2241⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7753 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z668,Z4272,Z668,Z668⟩,⟨(R u27 Z1403 27),(R Z5192 u126 126),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2430,(R Z6976 u70 70),Z2430,Z2430⟩,Z3280⟩,⟨⟨(R Z801 u8 8),Z4430,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1635 94),(R Z5474 u86 86),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2618,Z7221,Z2618,Z2618⟩,Z3522⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨Z1032,Z4632,Z1032,Z1032⟩,⟨(R Z2143 u34 34),(R (R (R Z6064 u34 34) u70 70) u98 98),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u120 Z2894 120),(R (R Z7568 u34 34) u98 98),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,⟨(R u120 Z1234 120),Z5085,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2263,(R (R Z6819 u34 34) u98 98),Z2263,Z2263⟩,⟨Z3094,Z7822,Z3094,Z3094⟩⟩,⟨⟨(R Z695 u30 30),(R Z4308 u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1469 u30 30),(R Z5318 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2447,(R Z7022 u70 70),Z2447,Z2447⟩,Z3333⟩,⟨⟨Z822,Z4472,Z822,Z822⟩,⟨Z1799,(R (R Z5508 u86 86) u126 126),Z1799,Z1799⟩,⟨Z2651,Z7281,Z2651,Z2651⟩,Z3574⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3879,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1094,Z4672,Z1094,Z1094⟩,⟨Z2194,(R (R Z6456 u34 34) u98 98),Z2194,Z2194⟩,⟨(R u121 Z2932 121),Z7624,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z578,Z4190,Z578,Z578⟩,⟨(R Z1330 u30 30),Z5108,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2313 101),(R Z6901 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3155 u126 126)⟩,⟨⟨Z729,(R Z4344 u86 86),Z729,Z729⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u126 126),(R Z5388 u126 126),(R (R u94 (R Z1550 u86 86) 94) u126 126),(R (R u94 (R Z1550 u86 86) 94) u126 126)⟩,⟨Z2477,Z7103,Z2477,Z2477⟩,Z3385⟩,⟨⟨Z906,Z4522,Z906,Z906⟩,⟨Z1838,Z5714,Z1838,Z1838⟩,⟨(R u120 Z2679 120),Z7338,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z970 91),Z4566,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1903 101),Z5793,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2745 101),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u65 Z434 65),Z4082,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1175,(R Z4732 u126 126),Z1175,Z1175⟩,⟨Z2227,(R Z6715 u70 70),Z2227,Z2227⟩,⟨(R u57 Z2955 57),(R (R Z7738 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z612,(R Z4248 u126 126),Z612,Z612⟩,⟨(R u91 Z1390 91),Z5165,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,(R Z6942 u70 70),Z2401,Z2401⟩,Z3260⟩,⟨⟨Z777,Z4394,Z777,Z777⟩,⟨(R u91 Z1592 91),(R Z5457 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2578,Z7184,Z2578,Z2578⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3784,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1011,Z4604,Z1011,Z1011⟩,⟨(R u121 Z2093 121),(R Z5852 u126 126),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2839 120),(R Z7504 u104 104),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z495,Z4122,Z495,Z495⟩,⟨Z1200,Z5065,Z1200,Z1200⟩,⟨Z2251,Z6760,Z2251,Z2251⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7759 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z672,Z4280,Z672,Z672⟩,⟨(R u91 Z1423 91),(R Z5215 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2434,(R (R (R (R Z6993 u34 34) u70 70) u98 98) u104 104),Z2434,Z2434⟩,Z3297⟩,⟨⟨Z807,Z4442,Z807,Z807⟩,⟨(R u94 Z1647 94),(R Z5480 u86 86),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2626,Z7233,Z2626,Z2626⟩,Z3540⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3859,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1038,(R Z4644 u126 126),Z1038,Z1038⟩,⟨Z2156,(R Z6088 u70 70),Z2156,Z2156⟩,⟨(R u120 Z2903 120),(R (R (R Z7589 u34 34) u98 98) u104 104),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z534,Z4158,Z534,Z534⟩,⟨(R u120 Z1245 120),(R Z5090 u86 86),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2267,(R (R Z6842 u34 34) u98 98),Z2267,Z2267⟩,Z3100⟩,⟨⟨(R u94 Z703 94),(R Z4316 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1481 94),Z5333,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2452,(R Z7028 u70 70),Z2452,Z2452⟩,Z3341⟩,⟨⟨(R u65 Z859 65),Z4482,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1815,Z5548,Z1815,Z1815⟩,⟨Z2661,(R (R Z7297 u34 34) u98 98),Z2661,Z2661⟩,Z3579⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3883,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1101,Z4684,Z1101,Z1101⟩,⟨Z2201,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2201,Z2201⟩,⟨(R u121 Z2936 121),(R (R Z7646 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z589,Z4204,Z589,Z589⟩,⟨Z1347,(R Z5113 u126 126),Z1347,Z1347⟩,⟨(R u101 Z2322 101),(R (R (R Z6907 u34 34) u70 70) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3179⟩,⟨⟨Z751,(R Z4358 u86 86),Z751,Z751⟩,⟨(R u27 Z1554 27),Z5403,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2485 u104 104),(R (R Z7128 u34 34) u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3413⟩,⟨⟨Z918,Z4530,Z918,Z918⟩,⟨Z1853,(R Z5736 u126 126),Z1853,Z1853⟩,⟨(R u120 Z2685 120),(R (R Z7356 u34 34) u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26084 ok26084)
