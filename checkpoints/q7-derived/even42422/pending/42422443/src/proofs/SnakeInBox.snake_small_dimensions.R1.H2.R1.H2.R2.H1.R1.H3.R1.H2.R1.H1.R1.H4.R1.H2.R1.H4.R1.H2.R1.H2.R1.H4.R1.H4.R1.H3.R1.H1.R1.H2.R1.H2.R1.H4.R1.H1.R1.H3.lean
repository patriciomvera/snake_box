import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s19213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837765197531136046) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 6862999537914772619308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 8191327230915257237530) (lf 127008023044231) (lf 127008023044231)) (lf 14020088513050675216444)) (node (node (lf 11342651529) (lf 136348770959432) (lf 11342651529) (lf 11342651529)) (node (lf 12617883818) (lf 12013371424) (lf 12617883818) (lf 12617883818)) (node (lf 9076798002144061571270) (lf 972870983906525226) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309861)) (node (node (lf 10671562903) (lf 6862963498122637312024) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 3221487628) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1144036915530088606) (lf 3506553)) (node (node (lf 120958896808084) (lf 7084360458003596869660) (lf 120958896808084) (lf 120958896808084)) (node (lf 106115557187741) (lf 7969732108252646506510) (lf 106115557187741) (lf 106115557187741)) (lf 2007267) (lf 1134992877333479452))) (node (node (node (lf 1204363) (lf 878304193998700596) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 1135001672419639340) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794243) (lf 108856349163552) (lf 1794243) (lf 1794243)) (lf 1148555360443547838)) (node (node (lf 783713206178758790) (lf 117657073090646) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 104465350049934) (lf 74773770272776) (lf 104465350049934) (lf 104465350049934)) (node (lf 53332287332425) (lf 999917870841004080) (lf 53332287332425) (lf 53332287332425)) (lf 3408183)) (node (node (lf 119307280490633) (lf 83569326751768) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526425) (lf 90167201529868) (lf 12953526425) (lf 12953526425)) (lf 57731139264549) (lf 878287699444989976)) (node (node (lf 122606218043535) (lf 1134992876326420508) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 6936669407425293664276) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8389566517) (lf 86870747512862))) (node (node (node (lf 11074084997) (lf 107214866743354) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 1117019159478976584) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430134419) (lf 108858899480608) (lf 14430134419) (lf 14430134419)) (lf 3211529)) (node (node (lf 29139004497941) (lf 138551552344160) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 74774173515784) (lf 1466515) (lf 1466515)) (node (lf 136354006204568) (lf 8117459208518689669180) (lf 136354006204568) (lf 136354006204568)) (lf 3162439)) (node (node (lf 8043492070650799079562) (lf 9150296715071022415900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7010609527555859234970) (lf 972880879511109644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1108012517094375590) (lf 1026904287253135384)) (node (node (lf 53330676293661) (lf 9298275991627431346204) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 8117414150532183326740) (lf 12953575583) (lf 12953575583)) (lf 1040503) (lf 107213658587176))) (node (node (node (lf 11208351879) (lf 1035935129564659776) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898317) (lf 7986511884) (lf 33538124898317) (lf 33538124898317)) (node (lf 1098999269854716114) (lf 846766894463025188) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3227925)) (node (node (lf 117110136316053) (lf 1135043458626453624) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 972858889278226444) (lf 466967) (lf 466967)) (node (lf 139103053717661) (lf 8117540278809540624454) (lf 139103053717661) (lf 139103053717661)) (lf 3359079)) (node (node (lf 33537319477269) (lf 7084324429206577840156) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221977645) (lf 118754235842572) (lf 35738221977645) (lf 35738221977645)) (lf 137454725906602) (lf 878300893853155356)) (node (node (lf 88253503491431971867082756) (lf 783718700582027304) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238779502624) (lf 7969732114849716273178) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 2056315) (lf 878307491996762156)))) (node (node (node (node (lf 286727) (lf 107214061240366) (lf 286727) (lf 286727)) (node (lf 3154436131) (lf 7822257251347178405932) (lf 3154436131) (lf 3154436131)) (node (lf 1035945575395639430) (lf 84669643948058) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980598973)) (node (node (lf 1400971) (lf 139651063988296) (lf 1400971) (lf 1400971)) (node (lf 61026184060971) (lf 7248314419) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798001593970114710) (lf 8191327239711350259754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309867)) (node (node (lf 14429708439) (lf 7895981166252251250712) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 118753161641996) (lf 8120639541) (lf 8120639541)) (lf 1585320401457348696) (lf 3375485)) (node (node (lf 52229017165851) (lf 837755299040804892) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399599773) (lf 972855590743572494) (lf 103916399599773) (lf 103916399599773)) (lf 2056419) (lf 774706006654812190))) (node (node (node (lf 1597587) (lf 98965375418420) (lf 1597587) (lf 1597587)) (node (lf 101166412513444) (lf 1026916379263565870) (lf 101166412513444) (lf 101166412513444)) (node (lf 1925259) (lf 7248150560) (lf 1925259) (lf 1925259)) (lf 2089209)) (node (node (lf 1543675923) (lf 1035945575126450262) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 846751503716155400) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865689) (lf 120953527566384) (lf 66526426865689) (lf 66526426865689)) (lf 3440955)) (node (node (lf 972878684850667668) (lf 963853889584152600) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16711622809) (lf 972870983906312204) (lf 16711622809) (lf 16711622809)) (lf 59930162274341) (lf 774702708119928856)) (node (node (lf 999903581552459926) (lf 9298113862040845713436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808193998979228) (lf 693635713723482132) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16980582645) (lf 1035914785042776094))) (node (node (node (lf 1006706695) (lf 1135009370007896122) (lf 1006706695) (lf 1006706695)) (node (lf 6862972516324592599178) (lf 1026937269984690260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51133264076821) (lf 999920069864292384) (lf 51133264076821) (lf 51133264076821)) (lf 3178765)) (node (node (lf 83417800140907063963435012) (lf 1035953271707844708) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568007182266614972436) (lf 78069889089548) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853147) (lf 999907975236206660) (lf 14832853147) (lf 14832853147)) (lf 3391829)) (node (node (lf 1286173) (lf 6862945485923151052828) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 103361341259788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 57731273498697) (lf 1116976279800709144)) (node (node (lf 10625756967207516225560) (lf 7895981169550786134046) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325179) (lf 81371108769812) (lf 17114325179) (lf 17114325179)) (lf 2089207) (lf 1026913083346157608))) (node (node (node (lf 1122313) (lf 1135014321366990912) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 135804182265868) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269854716052) (lf 972867686713983012) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3424537)) (node (node (lf 7822122132367603810436) (lf 6862891440528599253016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515687) (lf 84664543035404) (lf 1515687) (lf 1515687)) (node (lf 138553297895580) (lf 108858899759174) (lf 138553297895580) (lf 138553297895580)) (lf 3285391)) (node (node (lf 51131384602653) (lf 8412490002516081475612) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311917) (lf 120953259130892) (lf 68723839311917) (lf 68723839311917)) (lf 201219084509230) (lf 878307490923020316)) (node (node (lf 99517145063587) (lf 1116985074618269736) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115624304824) (lf 990876586591256602) (lf 106115624304824) (lf 106115624304824)) (lf 17114833147) (lf 963864887586111532)))) (node (node (node (node (lf 1138821) (lf 95666840535086) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 864785692898099244) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745223) (lf 990882084149297184) (lf 57730333745223) (lf 57730333745223)) (lf 139104664395965)) (node (node (lf 25840603750407) (lf 1026937272601968724) (lf 25840603750407) (lf 25840603750407)) (node (lf 34637770743823) (lf 135804450832476) (lf 34637770743823) (lf 34637770743823)) (node (lf 66526426882133) (lf 103358656905264) (lf 66526426882133) (lf 66526426882133)) (lf 3260721)) (node (node (lf 48930482233365) (lf 9297933715856727310360) (lf 48930482233365) (lf 48930482233365)) (node (lf 3825541145) (lf 7248019468) (lf 3825541145) (lf 3825541145)) (lf 6913040483) (lf 3539325)) (node (node (lf 17044242358287) (lf 9371783744745506291740) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557138589) (lf 7969840194643703595022) (lf 106115557138589) (lf 106115557138589)) (lf 9224480056518695862450) (lf 878304192522305566))) (node (node (node (lf 1409359877) (lf 1035935128759353396) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1135002771931267118) (lf 1400875) (lf 1400875)) (node (lf 565261) (lf 103361341259808) (lf 565261) (lf 565261)) (lf 2072769)) (node (node (lf 10134659219) (lf 1144031966183538774) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474381430824) (lf 8117459179931387346952) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 66526426767385) (lf 7382859824) (lf 66526426767385) (lf 66526426767385)) (lf 3309885)) (node (node (lf 32437673631771) (lf 6346391615862070296604) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665770) (lf 4563795980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 134155788370084) (lf 878307490654584856)) (node (node (lf 18144022470681) (lf 1026906483659112476) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592287) (lf 972858889278324756) (lf 4362592287) (lf 4362592287)) (lf 16980549861) (lf 1135014319085289502))) (node (node (node (lf 1543626759) (lf 954870336271843392) (lf 1543626759) (lf 1543626759)) (node (lf 8633913991695749628042) (lf 1135032458745249888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102762974726248130400632852) (lf 7382827040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293453)) (node (node (lf 99516071190675) (lf 1135032463510175844) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460773) (lf 78072305008652) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 118754235842628) (lf 16846119067) (lf 16846119067)) (lf 3490135)) (node (node (lf 51129505521691) (lf 8412471988117571960860) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026781) (lf 122052099473420) (lf 35738222026781) (lf 35738222026781)) (lf 57731273269289) (lf 1144021517937393688)) (node (node (lf 11476967587) (lf 1026907583170543646) (lf 11476967587) (lf 11476967587)) (node (lf 1581121) (lf 990873289130475540) (lf 1581121) (lf 1581121)) (lf 13872496543863466164280) (lf 1116985075893731368))) (node (node (node (lf 9740205152082650513412) (lf 116561319460936) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416781) (lf 12013371404) (lf 59926672416781) (lf 59926672416781)) (node (lf 103367511432038939215052822) (lf 972870983906361386) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244315)) (node (node (lf 7822230220957885309060) (lf 702645111196188696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466535) (lf 84666958954508) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 118754504409176) (lf 69825498701855) (lf 69825498701855)) (lf 3391859)) (node (node (lf 51131384569869) (lf 6862972507520915324956) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 7248609292) (lf 68723570810909) (lf 68723570810909)) (lf 958515) (lf 954870333855924252)) (node (node (lf 99517413531813) (lf 1026913080728879144) (lf 99517413531813) (lf 99517413531813)) (node (lf 5704851525) (lf 8117414153830718210074) (lf 5704851525) (lf 5704851525)) (lf 17114816747) (lf 1026927928967725100)))) (node (node (node (node (lf 1138823) (lf 1116988374428614702) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 9298113870836938735660) (lf 1384489) (lf 1384489)) (node (lf 48933166948361) (lf 93463052107808) (lf 48933166948361) (lf 48933166948361)) (lf 14093884496544902398014)) (node (node (lf 148437157003279) (lf 1117009268907638868) (lf 148437157003279) (lf 148437157003279)) (node (lf 855780147877691534) (lf 74770012012552) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348761) (lf 7248314416) (lf 53332287348761) (lf 53332287348761)) (lf 3424565)) (node (node (lf 84628054252200188107210772) (lf 837753100017549336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622761) (lf 90164517175308) (lf 12416622761) (lf 12416622761)) (lf 15772475619) (lf 3441023)) (node (node (lf 86440483642843358226989070) (lf 85768350007324) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 103915996946589) (lf 8117540248023215046670) (lf 103915996946589) (lf 103915996946589)) (lf 8121131093) (lf 107212987498526))) (node (node (node (lf 2483200005) (lf 878307492936286266) (lf 2483200005) (lf 2483200005)) (node (lf 1342104577880981547) (lf 9298023803242437673012) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1728595) (lf 6979878944) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 14161207443) (lf 126456924258400) (lf 14161207443) (lf 14161207443)) (node (lf 417827) (lf 972852293282758664) (lf 417827) (lf 417827)) (node (lf 136903762026649) (lf 999902477678051388) (lf 136903762026649) (lf 136903762026649)) (lf 3440961)) (node (node (lf 1270046982769180699) (lf 7822131141761518780444) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103916399583387) (lf 7248150540) (lf 103916399583387) (lf 103916399583387)) (lf 61029942616135) (lf 963853892469833752)) (node (node (lf 53328528793625) (lf 9150611967044938924060) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341871) (lf 738671707312914452) (lf 8523341871) (lf 8523341871)) (lf 16443547829) (lf 783718703467708456))) (node (node (node (lf 10134560903) (lf 107215269396544) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131661) (lf 16576151564) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785941) (lf 765702103988781092) (lf 121510330785941) (lf 121510330785941)) (lf 3293455)) (node (node (lf 99516339658901) (lf 1117019164512288870) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759972) (lf 765693303332175884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402717) (lf 122052770775108) (lf 8389402717) (lf 8389402717)) (lf 3440993)) (node (node (lf 33537051025421) (lf 9371702679952213475356) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 972886377069330444) (lf 68723570860085) (lf 68723570860085)) (lf 66527500509225) (lf 774704907143184412)) (node (node (lf 1351717) (lf 8412490009113151242280) (lf 1351717) (lf 1351717)) (node (lf 35738221944865) (lf 84666959003674) (lf 35738221944865) (lf 35738221944865)) (lf 16712114393) (lf 878300894926897196))) (node (node (node (lf 92919001325703) (lf 125353654517832) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723149) (lf 16576446496) (lf 59927477723149) (lf 59927477723149)) (node (lf 122610110881943) (lf 93465736511530) (lf 122610110881943) (lf 122610110881943)) (lf 3178785)) (node (node (lf 2080563219) (lf 756688305114120216) (lf 2080563219) (lf 2080563219)) (node (lf 2023615) (lf 84669374873612) (lf 2023615) (lf 2023615)) (lf 139652943790294) (lf 3408249)) (node (node (lf 121508719730837) (lf 9150368772665060474908) (lf 121508719730837) (lf 121508719730837)) (node (lf 95509714816837451367415836) (lf 7969687072256372719630) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 679987) (lf 1026906486276390940)) (node (node (lf 125906229436549) (lf 9150611973642008690728) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 84669375217690) (lf 56630687899719) (lf 56630687899719)) (lf 9372081034554964132026) (lf 1135001673426501676))))) (node (node (node (node (node (lf 155653) (lf 864786795295408174) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 7084360466799689891884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200121538) (lf 972862189155844122) (lf 126458200121538) (lf 126458200121538)) (lf 14020088513050138345532)) (node (node (lf 756688309476966532) (lf 136352529055816) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12617883812) (lf 16576774176) (lf 12617883812) (lf 12617883812)) (node (lf 9076798002144061571222) (lf 93465736675370) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3457321)) (node (node (lf 10268893319) (lf 7084324427007554584600) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 103358119804940) (lf 1515577) (lf 1515577)) (lf 53332690051105) (lf 3539321)) (node (node (lf 1302559) (lf 7084387479601361141788) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 738668411596603406) (lf 103916399665325) (lf 103916399665325)) (lf 2007251) (lf 1135014318951071772))) (node (node (node (lf 1335435) (lf 878307492533633076) (lf 1335435) (lf 1335435)) (node (lf 89464347826477860678582308) (lf 1144008871808598060) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925315) (lf 118753161773088) (lf 1925315) (lf 1925315)) (lf 17114833145)) (node (node (lf 1171593) (lf 117660831187030) (lf 1171593) (lf 1171593)) (node (lf 26941189365801) (lf 7305676339897124077576) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769429) (lf 118754235842608) (lf 66526963769429) (lf 66526963769429)) (lf 3424567)) (node (node (lf 119309428007061) (lf 7896161310237346398232) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711688377) (lf 93461709930508) (lf 16711688377) (lf 16711688377)) (lf 59930430971973) (lf 711652313336627224)) (node (node (lf 122608365592719) (lf 954848889352650780) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 693635711039127572) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7852564565) (lf 107212987695134))) (node (node (node (lf 11074183301) (lf 1026922978950807610) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 1135043453861691464) (lf 129205167038635) (lf 129205167038635)) (node (lf 8043744303020015894674) (lf 990910671452045344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227913)) (node (node (lf 46731190542357) (lf 139647305891936) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 78067473170444) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 8117540273311982485564) (lf 14967087323) (lf 14967087323)) (lf 3227975)) (node (node (lf 8043618172539944263818) (lf 9297870667660967264284) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9224227824150620029098) (lf 990895278289027084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 135255433986214) (lf 1026927927625547800)) (node (node (lf 53330676293657) (lf 9372062967922403770396) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 846758101054357524) (lf 17114341567) (lf 17114341567)) (lf 974951) (lf 954870334661230632))) (node (node (node (lf 13355835527) (lf 1116998270033264704) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 16576446476) (lf 59927477723179) (lf 59927477723179)) (node (lf 990910679573217428) (lf 846766897147379748) (lf 990910679573217428) (lf 990910679573217428)) (lf 3277077)) (node (node (lf 117108525670533) (lf 1144050657881211000) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123072213014) (lf 990873288056143884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 138553297944788) (lf 972886378143219782) (lf 138553297944788) (lf 138553297944788)) (lf 3309929)) (node (node (lf 51129505521685) (lf 774704902646890524) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738221977629) (lf 118754504278028) (lf 35738221977629) (lf 35738221977629)) (lf 68726792429613) (lf 837755301926486044)) (node (node (lf 88255274378863047984037892) (lf 864783493874843688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238511067168) (lf 738675008532152346) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 8523849851) (lf 107213927022636)))) (node (node (node (node (lf 286739) (lf 954858787842981934) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 837764095133827116) (lf 6912598055) (lf 6912598055)) (node (lf 48933166964805) (lf 765702099425329184) (lf 48933166964805) (lf 48933166964805)) (lf 16980549853)) (node (node (lf 3020136461) (lf 963886881576763476) (lf 3020136461) (lf 3020136461)) (node (lf 61026184060967) (lf 12013371460) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777753) (lf 972870984980430890) (lf 1777753) (lf 1777753)) (lf 3178801)) (node (node (lf 14429642887) (lf 774702705234247704) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 120952453333004) (lf 4362543145) (lf 4362543145)) (lf 12986944728738600517664) (lf 3391869)) (node (node (lf 18144022421519) (lf 8412553052910864777244) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 990869989521489934) (lf 139100906021037) (lf 139100906021037)) (lf 2056403) (lf 783713205909569566))) (node (node (node (lf 1597603) (lf 107214464090164) (lf 1597603) (lf 1597603)) (node (lf 92919873962120) (lf 954858784957300782) (lf 92919873962120) (lf 92919873962120)) (node (lf 128657491771530) (lf 103358656905248) (lf 128657491771530) (lf 128657491771530)) (lf 17114800321)) (node (node (lf 1812111379) (lf 1117010364661170262) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681343016) (lf 990866690986770440) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 66526963769417) (lf 122053173428272) (lf 66526963769417) (lf 66526963769417)) (lf 3522875)) (node (node (lf 972878684850667656) (lf 9150548914451132366872) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1531963) (lf 990885382684229644) (lf 1531963) (lf 1531963)) (lf 107598678058756990325784612) (lf 783709907374686232)) (node (node (lf 999903581552459918) (lf 9371900838335818137628) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 81367081943060) (lf 1564735) (lf 1564735)) (lf 16712114405) (lf 1116979578335592478))) (node (node (node (lf 1543577607) (lf 1135014320964337722) (lf 1543577607) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 1117009263874277460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972254741) (lf 120953259130912) (lf 48933972254741) (lf 48933972254741)) (lf 3195149)) (node (node (lf 83418980732527781374738436) (lf 1117018061242564708) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 891790796242665484) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070931) (lf 108858631045188) (lf 14967070931) (lf 14967070931)) (lf 3490133)) (node (node (lf 18143888236565) (lf 756690504137375772) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548349) (lf 108856349327372) (lf 1548349) (lf 1548349)) (lf 57731273498665) (lf 1116999920173121560)) (node (node (lf 10625756967207516209176) (lf 774706003769131038) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819226783) (lf 8117540251321749930004) (lf 12819226783) (lf 12819226783)) (lf 2023655) (lf 1026927928699289640))) (node (node (node (lf 40134926082057) (lf 1144019867797536832) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416805) (lf 135804450734092) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 990882085223497764) (lf 1761367) (lf 1761367)) (lf 3522841)) (node (node (lf 7822230220957885309074) (lf 7084252369413516525592) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515671) (lf 738675003700232204) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 108859033976902) (lf 1826911) (lf 1826911)) (lf 3309935)) (node (node (lf 33537050976269) (lf 9150359765465805717532) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 120953527566348) (lf 68723839311901) (lf 68723839311901)) (lf 974965) (lf 85771235688476)) (node (node (lf 99517413499043) (lf 954855486422417448) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630403) (lf 999883785980215322) (lf 1630403) (lf 1630403)) (lf 16980599019) (lf 94567328907308)))) (node (node (node (node (lf 1204357) (lf 107214061436974) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 9298023798844391161900) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964745) (lf 90166933094432) (lf 48933166964745) (lf 48933166964745)) (lf 1139548161054572732)) (node (node (lf 1215997190170861574) (lf 1026937276360065108) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61026049810447) (lf 135804450865244) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106603545) (lf 103361341259824) (lf 48934106603545) (lf 48934106603545)) (lf 3309873)) (node (node (lf 48929945329673) (lf 7084387477402337886232) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639529) (lf 765702099425329164) (lf 8120639529) (lf 8120639529)) (lf 15504023779) (lf 3359103)) (node (node (lf 52228882915351) (lf 864776895194464284) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472885) (lf 972855590743736334) (lf 139101174472885) (lf 139101174472885)) (lf 2007157) (lf 864777999202385950))) (node (node (node (lf 4630585349) (lf 1116999922052169780) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 1144009971320225838) (lf 32438747504683) (lf 32438747504683)) (node (lf 893021) (lf 118753161936928) (lf 893021) (lf 893021)) (lf 2040001)) (node (node (lf 10403094675) (lf 125353654517856) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381414440) (lf 8191246156226359771144) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 136903762043093) (lf 891816085010546748) (lf 136903762043093) (lf 136903762043093)) (lf 3350935)) (node (node (lf 32437673615379) (lf 6420178592157042720796) (lf 32437673615379) (lf 32437673615379)) (node (lf 94905178124558541550665754) (lf 118753161773068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 134155788370084) (lf 83572212432920)) (node (node (lf 35736342749213) (lf 1116978477548699676) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523358271) (lf 990873288056242196) (lf 8523358271) (lf 8523358271)) (lf 16980549845) (lf 1144001176099864606))) (node (node (node (lf 2617368583) (lf 963875882702389312) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 9150621013826612281444) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 765702099828031524) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3162383)) (node (node (lf 117108257235091) (lf 1144039659006836836) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 78072573444108) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810525) (lf 118754504278084) (lf 1810525) (lf 1810525)) (lf 3277151)) (node (node (lf 15944730714125) (lf 8486258964412544385052) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 6979878924) (lf 68723839311931) (lf 68723839311931)) (lf 66527500738633) (lf 711654512359882780)) (node (node (lf 15235063971) (lf 774711499716657192) (lf 15235063971) (lf 15235063971)) (node (lf 35738356260913) (lf 738675003700281370) (lf 35738356260913) (lf 35738356260913)) (lf 13872496543863466033208) (lf 1116999921246863400))) (node (node (node (lf 9740205152083657170950) (lf 117660831105096) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 33538124849165) (lf 16576774156) (lf 33538124849165) (lf 33538124849165)) (node (lf 122610110882003) (lf 990885382684278826) (lf 122610110882003) (lf 122610110882003)) (lf 3277083)) (node (node (lf 1237015) (lf 6346391613663047041048) (lf 1237015) (lf 1237015)) (node (lf 1466519) (lf 891797393312530444) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 999920070535397468) (lf 69825364418591) (lf 69825364418591)) (lf 3424627)) (node (node (lf 103914386186389) (lf 7822203199355556839452) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570745373) (lf 7382859788) (lf 68723570745373) (lf 68723570745373)) (lf 974931) (lf 963877533110681628)) (node (node (lf 125905692598437) (lf 1116985074618466344) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 846761399589240858) (lf 55531042054213) (lf 55531042054213)) (lf 17114816699) (lf 1035935128222482476)))) (node (node (node (node (lf 1204359) (lf 1116999921649516590) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 963864884700430380) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 972870983906312224) (lf 57729259970569) (lf 57729259970569)) (lf 17114816735)) (node (node (lf 10671480967) (lf 1135023663659057236) (lf 10671480967) (lf 10671480967)) (node (lf 104465350082726) (lf 74771354189832) (lf 104465350082726) (lf 104465350082726)) (node (lf 66526426882121) (lf 7382532144) (lf 66526426882121) (lf 66526426882121)) (lf 3506485)) (node (node (lf 84628054252196339615170568) (lf 9150422813661565763608) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416622745) (lf 972867685371379724) (lf 12416622745) (lf 12416622745)) (lf 15504007331) (lf 3506559)) (node (node (lf 86441664369572614550798350) (lf 1026906483658915868) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100905971885) (lf 8191327224318187470862) (lf 139100905971885) (lf 139100905971885)) (lf 8121131061) (lf 954870333990141982))) (node (node (node (lf 4630683653) (lf 107214866546746) (lf 4630683653) (lf 4630683653)) (node (lf 1342104577746755618) (lf 9298023806540972556346) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 5839167571) (lf 7248314400) (lf 5839167571) (lf 5839167571)) (lf 3547567)) (node (node (lf 14161240211) (lf 136348770959456) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 990866691792273416) (lf 1482931) (lf 1482931)) (node (lf 136354006221012) (lf 103361072889916) (lf 136354006221012) (lf 136354006221012)) (lf 3522881)) (node (node (lf 1270046982634954770) (lf 7895918118056491204636) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 138001394393259) (lf 7382368268) (lf 138001394393259) (lf 138001394393259)) (lf 108203214782563847118798886) (lf 963877532842246168)) (node (node (lf 53330676293663) (lf 9298185919634883772444) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341855) (lf 7969759133148945661972) (lf 8523341855) (lf 8523341855)) (lf 16443416757) (lf 878300894658461736))) (node (node (node (lf 11208302727) (lf 1026926277485690944) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416811) (lf 135800692178956) (lf 59926672416811) (lf 59926672416811)) (node (lf 134705007239381) (lf 846766893926055972) (lf 134705007239381) (lf 134705007239381)) (lf 3326223)) (node (node (lf 117108525703317) (lf 1135033563021803622) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 81367081844748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057693) (lf 122053039210564) (lf 68725987057693) (lf 68725987057693)) (lf 3490145)) (node (node (lf 51129237069837) (lf 6420241642551826022428) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064438813) (lf 108858631045132) (lf 33539064438813) (lf 33539064438813)) (lf 13282128667113555558440) (lf 878296495806578716)) (node (node (lf 55528357437477) (lf 9150359772062875484200) (lf 55528357437477) (lf 55528357437477)) (node (lf 35737953509409) (lf 972862187813208090) (lf 35737953509409) (lf 35737953509409)) (lf 16712114361) (lf 837764098019508268))) (node (node (node (lf 10268778629) (lf 125357412614216) (lf 10268778629) (lf 10268778629)) (node (lf 103915460059301) (lf 118755242475552) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311441649815) (lf 7969840210036866383914) (lf 119311441649815) (lf 119311441649815)) (lf 3277089)) (node (node (lf 2080563207) (lf 7822176175558769311768) (lf 2080563207) (lf 2080563207)) (node (lf 1368215) (lf 84669643309068) (lf 1368215) (lf 1368215)) (lf 122610177982622) (lf 3424633)) (node (node (lf 103364630364308) (lf 9297942725255005323292) (lf 103364630364308) (lf 103364630364308)) (node (lf 95509714830349899516968988) (lf 78069889237006) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 111830139851395718072385586) (lf 1026927927893983260)) (node (node (lf 6641602578041397330052) (lf 9150620980841263448104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56629748359175) (lf 84669643653146) (lf 56629748359175) (lf 56629748359175)) (lf 2072701) (lf 1135014320024813612))))) (node (node (node (node (node (lf 286725) (lf 878307492130979886) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 9297969755648862617644) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 117661100425350) (lf 972862189290061850) (lf 117661100425350) (lf 117661100425350)) (lf 14020088509751603462204)) (node (node (lf 1171595) (lf 138547794247752) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 135802974158916) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 93465870893098) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162411)) (node (node (lf 14429659287) (lf 774702703623634968) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 4563664908) (lf 4362543157) (lf 4362543157)) (lf 53332690018337) (lf 3187075)) (node (node (lf 18144022454295) (lf 837755297430192156) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399665309) (lf 7969759129850410778638) (lf 103916399665309) (lf 103916399665309)) (lf 2023635) (lf 1144021518205829148))) (node (node (node (lf 1597579) (lf 107214463893556) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 864786792409727022) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 120952453464096) (lf 1925339) (lf 1925339)) (lf 2089213)) (node (node (lf 1163400) (lf 1026938372113596502) (lf 1163400) (lf 1163400)) (node (lf 35737416622125) (lf 765686710423339016) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332377) (lf 118754638495792) (lf 53332287332377) (lf 53332287332377)) (lf 3522871)) (node (node (lf 828746454143238280) (lf 954846690329395224) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416524441) (lf 846770192460890124) (lf 12416524441) (lf 12416524441)) (lf 59930430971941) (lf 878288798956634136)) (node (node (lf 855771350710796430) (lf 8412670146501176623132) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808194401632412) (lf 7969687075554907602964) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7852564533) (lf 1026907585788018718))) (node (node (node (lf 90169886703749) (lf 1026927929907249210) (lf 90169886703749) (lf 90169886703749)) (node (lf 129204361715875) (lf 963886874932985940) (lf 129204361715875) (lf 129204361715875)) (node (lf 1744981) (lf 999917870841004064) (lf 1744981) (lf 1744981)) (lf 3260681)) (node (node (lf 46732801155093) (lf 139651063988320) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 765690004797243404) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 972880880853516348) (lf 14832853203) (lf 14832853203)) (lf 3260743)) (node (node (lf 8043618171440365453450) (lf 9371657643955939688476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 999902477677985804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1108012517094375590) (lf 1035911486507892760)) (node (node (lf 10625612834976808796184) (lf 9372080982320913285148) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 972858889278619668) (lf 12819325103) (lf 12819325103)) (lf 974935) (lf 92368305651752))) (node (node (node (lf 13355901063) (lf 1116999922857476160) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 118753161797644) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098997070630109332) (lf 90166933356580) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3375385)) (node (node (lf 117110136348821) (lf 5829873772398985314328) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515699) (lf 81370839941132) (lf 1515699) (lf 1515699)) (node (lf 121510666338460) (lf 990900776652734534) (lf 121510666338460) (lf 121510666338460)) (lf 3162479)) (node (node (lf 33537319477261) (lf 7822194192156302082076) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311925) (lf 118754638495756) (lf 68723839311925) (lf 68723839311925)) (lf 69826438291503) (lf 878304192388087836)) (node (node (lf 88255274414894044026257412) (lf 1026913080728682536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208974138999439392) (lf 7969759136447480545306) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 8389615675) (lf 954857688331354156)))) (node (node (node (node (lf 1161947396767268868) (lf 954870335063883822) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 11745435815) (lf 9150422824656682041388) (lf 11745435815) (lf 11745435815)) (node (lf 57729259987013) (lf 90164517175328) (lf 57729259987013) (lf 57729259987013)) (lf 16980549821)) (node (node (lf 1206988891270258692) (lf 116557561462868) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 61026184060943) (lf 7986839620) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287348821) (lf 972870985248866346) (lf 53332287348821) (lf 53332287348821)) (lf 3211569)) (node (node (lf 1253401) (lf 8412490000317058220056) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 122052099178508) (lf 4362543129) (lf 4362543129)) (lf 1585320401457315872) (lf 3416479)) (node (node (lf 52229017165847) (lf 9150422815860589019164) (lf 52229017165847) (lf 52229017165847)) (node (lf 139100906021021) (lf 999877188910448654) (lf 139100906021021) (lf 139100906021021)) (lf 1859795) (lf 878300893987373086))) (node (node (node (lf 7158066364012550996100) (lf 1026919680415924276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166412513416) (lf 1026916379263762478) (lf 101166412513416) (lf 101166412513416)) (node (lf 761925) (lf 972880879511109664) (lf 761925) (lf 761925)) (lf 2089153)) (node (node (lf 1812127763) (lf 1117010368419266646) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227842879528) (lf 74774039003144) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 53332287234073) (lf 7248609328) (lf 53332287234073) (lf 53332287234073)) (lf 3178813)) (node (node (lf 972878684850651272) (lf 1116976278525444120) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 33539064422427) (lf 93465736462348) (lf 33539064422427) (lf 33539064422427)) (lf 16376439010) (lf 878297595049787416)) (node (node (lf 999903581552427150) (lf 963856088607408156) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592315) (lf 846758097832902676) (lf 4362592315) (lf 4362592315)) (lf 16712114389) (lf 1116999920575774750))) (node (node (node (lf 2617319431) (lf 105562444988480) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695816810634) (lf 9298185950421209350228) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 51132995510293) (lf 120953527566368) (lf 51132995510293) (lf 51132995510293)) (lf 3244301)) (node (node (lf 83418980840616371656237060) (lf 1117018065000661092) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 972855590743293964) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 108858899480644) (lf 16846151899) (lf 16846151899)) (lf 3359063)) (node (node (lf 18143888236557) (lf 7822176177757792567324) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026805) (lf 118753161936908) (lf 35738222026805) (lf 35738222026805)) (lf 66527500755017) (lf 1134990678310223896)) (node (node (lf 2885984291) (lf 9371720695450234617886) (lf 2885984291) (lf 2885984291)) (node (lf 17114325167) (lf 8191345242015231868948) (lf 17114325167) (lf 17114325167)) (lf 2023639) (lf 1035920282600914984))) (node (node (node (lf 9740061028098481635332) (lf 1144021520621748288) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 135804584968204) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775721031) (lf 846770192460939306) (lf 52232775721031) (lf 52232775721031)) (lf 3162395)) (node (node (lf 7822230218758660702340) (lf 702645109585575960) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023609) (lf 84665616777228) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 990910672257384536) (lf 69825498701911) (lf 69825498701911)) (lf 3342703)) (node (node (lf 51129237020685) (lf 9297933718055750565916) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 122052770775052) (lf 33538661785629) (lf 33538661785629)) (lf 1007733) (lf 107212853280796)) (node (node (lf 125905692565667) (lf 9150539916047970631720) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 846761396904886298) (lf 1728707) (lf 1728707)) (lf 16980599003) (lf 107213927219244)))) (node (node (node (node (lf 1335429) (lf 1026916381881040942) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 954857685445673004) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 90167201529888) (lf 57729259986953) (lf 57729259986953)) (lf 2089087)) (node (node (lf 148436083138566) (lf 1035944475614822484) (lf 148436083138566) (lf 148436083138566)) (node (lf 96218744414351) (lf 16576774248) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348809) (lf 108856349327408) (lf 53332287348809) (lf 53332287348809)) (lf 3375413)) (node (node (lf 48930482233353) (lf 7822257240352062128152) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120639513) (lf 90163174998028) (lf 8120639513) (lf 8120639513)) (lf 15772459235) (lf 3383707)) (node (node (lf 34636696870927) (lf 864776896805077020) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557073053) (lf 990869989521653774) (lf 106115557073053) (lf 106115557073053)) (lf 8389599349) (lf 878307491057238046))) (node (node (node (lf 1409392645) (lf 1135014320561684532) (lf 1409392645) (lf 1409392645)) (node (lf 10994520702001000833058) (lf 7084387492795500675124) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 761869) (lf 120952453627936) (lf 761869) (lf 761869)) (lf 139654890193088)) (node (node (lf 14161191059) (lf 125357412614240) (lf 14161191059) (lf 14161191059)) (node (lf 434227) (lf 891787499989942280) (lf 434227) (lf 434227)) (node (lf 119311441764505) (lf 972880879511175228) (lf 119311441764505) (lf 119311441764505)) (lf 3375425)) (node (node (lf 10404224882845128286226) (lf 7084261378811794538524) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 94905178124557991190806554) (lf 120952453464076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16376438948) (lf 107212584845336)) (node (node (lf 53328528793629) (lf 1134992876326617116) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341883) (lf 81370840039444) (lf 8523341883) (lf 8523341883)) (lf 16980549813) (lf 1144021518340046878))) (node (node (node (lf 4764852231) (lf 963877535526600768) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131685) (lf 135799215603724) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237843) (lf 8117333094534983532580) (lf 121510599237843) (lf 121510599237843)) (lf 3211535)) (node (node (lf 99516339626131) (lf 1144039662764933220) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 693635708220506124) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057749) (lf 118754638495812) (lf 68725987057749) (lf 68725987057749)) (lf 3318163)) (node (node (lf 33537051025429) (lf 9150341751067296202780) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 7248314380) (lf 33539064504365) (lf 33539064504365)) (lf 66527500738601) (lf 756690508633669660)) (node (node (lf 11476983971) (lf 7822194198753371848744) (lf 11476983971) (lf 11476983971)) (node (lf 35738356162593) (lf 84665616826394) (lf 35738356162593) (lf 35738356162593)) (lf 113643491687329514818043960) (lf 1135014319756378152))) (node (node (node (lf 9740205152083657170948) (lf 9328918600) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59927477723173) (lf 1112510064172433428) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311441748167) (lf 999892582073237546) (lf 119311441748167) (lf 119311441748167)) (lf 3293467)) (node (node (lf 2080579607) (lf 7084261376612771282968) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 972862187813158924) (lf 1564839) (lf 1564839)) (node (lf 1576312652513853470) (lf 120953527664732) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 3252619)) (node (node (lf 121506572230805) (lf 783712103512260636) (lf 121506572230805) (lf 121506572230805)) (node (lf 95507501207548606221221916) (lf 7969660050658608447502) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1007699) (lf 85771235885084)) (node (node (lf 125906229469349) (lf 1134999473396383784) (lf 125906229469349) (lf 125906229469349)) (node (lf 55530236715013) (lf 891797393312874522) (lf 55530236715013) (lf 55530236715013)) (lf 16846250171) (lf 1116987274916986924)))) (node (node (node (node (lf 1335431) (lf 1135002772938129454) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 9371909854331165917228) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745161) (lf 93465736462368) (lf 57730333745161) (lf 57730333745161)) (lf 17114816703)) (node (node (lf 11745353871) (lf 1135023667417153620) (lf 11745353871) (lf 11745353871)) (node (lf 96218677297294) (lf 990866690986311688) (lf 96218677297294) (lf 96218677297294)) (node (lf 48934106505241) (lf 972886377069330480) (lf 48934106505241) (lf 48934106505241)) (lf 3522869)) (node (node (lf 84628054252200188107210760) (lf 864774697781821464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 990882084149297164) (lf 16711622837) (lf 16711622837)) (lf 15772442787) (lf 3539327)) (node (node (lf 87421577519247) (lf 1035913683047874588) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971869) (lf 990869990327156750) (lf 139100905971869) (lf 139100905971869)) (lf 8389566565) (lf 963857191004717086))) (node (node (node (lf 4630814725) (lf 954870335869190202) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 1035953265466703944) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430150867) (lf 990900775847247904) (lf 14430150867) (lf 14430150867)) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 136352529055840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 999873891047030792) (lf 1532083) (lf 1532083)) (node (lf 119311374647448) (lf 103361341325372) (lf 119311374647448) (lf 119311374647448)) (lf 3547567)) (node (node (lf 102815008792731) (lf 711654509474201628) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 103358656905228) (lf 138001394393243) (lf 138001394393243)) (lf 135255434215622) (lf 83572212629528)) (node (node (lf 35736342732825) (lf 9371972895929856196636) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 990873288056373268) (lf 12953575611) (lf 12953575611)) (lf 9298276040562678857908) (lf 878307491728326696))) (node (node (node (lf 13355786375) (lf 1026927930309902400) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 4563820556) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237781) (lf 990882084149395492) (lf 121510599237781) (lf 121510599237781)) (lf 3178773)) (node (node (lf 99516071190661) (lf 1144040762276560998) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 846758097832804364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718556701) (lf 7248609348) (lf 68725718556701) (lf 68725718556701)) (lf 3514795)) (node (node (lf 51131384569883) (lf 6641602571436743295004) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 108858899480588) (lf 68723570860077) (lf 68723570860077)) (lf 15772442795) (lf 783712106397941788)) (node (node (lf 55528894308389) (lf 9297933724652820332584) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806208975238779568176) (lf 990876586591125530) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16711884985) (lf 878304193461829676))) (node (node (node (lf 11342520453) (lf 126453166161992) (lf 11342520453) (lf 11342520453)) (node (lf 103365704237220) (lf 135804450734112) (lf 103365704237220) (lf 103365704237220)) (node (lf 122609976631495) (lf 846770195682263082) (lf 122609976631495) (lf 122609976631495)) (lf 3293473)) (node (node (lf 5838725143) (lf 9150341748868272947224) (lf 5838725143) (lf 5838725143)) (node (lf 2023591) (lf 90162369658892) (lf 2023591) (lf 2023591)) (lf 139652943790238) (lf 3449251)) (node (node (lf 120956816408724) (lf 9371729701549977747484) (lf 120956816408724) (lf 120956816408724)) (node (lf 106115557187765) (lf 972855590743441422) (lf 106115557187765) (lf 106115557187765)) (lf 2023669) (lf 1116978478823964700)) (node (node (lf 8412526040113757855906) (lf 783720899605282860) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1468220762355195910) (lf 84669777870874) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 68726792364093) (lf 1144008872681259052))))) (node (node (node (node (node (lf 155655) (lf 95666840338478) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 7084387488397454164012) (lf 3154452519) (lf 3154452519)) (node (lf 126457193447558) (lf 990876587665358874) (lf 126457193447558) (lf 126457193447558)) (lf 16980599005)) (node (node (lf 1269899) (lf 138551552344136) (lf 1269899) (lf 1269899)) (node (lf 26941189349391) (lf 16576741444) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798002144061472918) (lf 891806191687614506) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195179)) (node (node (lf 14429642899) (lf 7822194189957278826520) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 108856349032460) (lf 3825639449) (lf 3825639449)) (lf 53332555800609) (lf 3219847)) (node (node (lf 18144022454287) (lf 7822257242551085383708) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021045) (lf 765690009226657806) (lf 139100906021045) (lf 139100906021045)) (lf 2023603) (lf 756691608145297438))) (node (node (node (lf 1335443) (lf 954870335466537012) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 95663954657326) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794187) (lf 6979715104) (lf 1794187) (lf 1794187)) (lf 17114833089)) (node (node (lf 1204243) (lf 1026938375871692886) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 74773770403848) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865737) (lf 120953259130928) (lf 66526426865737) (lf 66526426865737)) (lf 3359035)) (node (node (lf 972861642219094152) (lf 9150539907251877609496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16711622825) (lf 93463052107788) (lf 16711622825) (lf 16711622825)) (lf 57731139018789) (lf 878294296514854936)) (node (node (lf 999886538786652302) (lf 9150539909450900865052) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298010295745849426076) (lf 8117261028144852451348) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 7852433461) (lf 1026927928028200990))) (node (node (node (lf 1105927) (lf 1116999922454822970) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 9150548947436481200212) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076869) (lf 118754504278048) (lf 51133264076869) (lf 51133264076869)) (lf 3293449)) (node (node (lf 46732801187861) (lf 1035953267949748324) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 78068546912268) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846135515) (lf 972886377069330500) (lf 16846135515) (lf 16846135515)) (lf 3457353)) (node (node (lf 8043618172539877081226) (lf 6346436651858344083484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224218816401005428890) (lf 103361072824332) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 66527500755045) (lf 1035935126880305176)) (node (node (lf 10625756950164884652056) (lf 7084324430306089467934) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 990873288056537108) (lf 12819325087) (lf 12819325087)) (lf 2040055) (lf 107213658783784))) (node (node (node (lf 13356032135) (lf 1135012668542779456) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350181) (lf 118755242475532) (lf 33538393350181) (lf 33538393350181)) (node (lf 1098999269653364884) (lf 90167201792036) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3408153)) (node (node (lf 6641530511650192507012) (lf 6346382606463792283672) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564857) (lf 81371108376588) (lf 1564857) (lf 1564857)) (node (lf 138553297944732) (lf 999907975907491910) (lf 138553297944732) (lf 138553297944732)) (lf 3211631)) (node (node (lf 51129505521677) (lf 774704904257503260) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221912093) (lf 999920069864292364) (lf 35738221912093) (lf 35738221912093)) (lf 201218077802542) (lf 864776899690758172)) (node (node (lf 95119098552483) (lf 1035920280117641256) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575613) (lf 972862187813339162) (lf 12953575613) (lf 12953575613)) (lf 8523833403) (lf 954870334929666092)))) (node (node (node (node (lf 1106053) (lf 963877534318641198) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 9297996777246626889772) (lf 15503532199) (lf 15503532199)) (node (lf 40136939708425) (lf 972867685371379744) (lf 40136939708425) (lf 40136939708425)) (lf 16980353213)) (node (node (lf 1171471) (lf 116561319559252) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 16576774212) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106603593) (lf 990885383758381098) (lf 48934106603593) (lf 48934106603593)) (lf 3244337)) (node (node (lf 18143619751945) (lf 9150359763266782461976) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120705081) (lf 6979584012) (lf 8120705081) (lf 8120705081)) (lf 1585320401323098144) (lf 3441021)) (node (node (lf 52229017165839) (lf 9297996768450533867548) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138605) (lf 78072305287182) (lf 106115557138605) (lf 106115557138605)) (lf 1859763) (lf 837756401438113822))) (node (node (node (lf 872488965) (lf 1026927929504596020) (lf 872488965) (lf 872488965)) (node (lf 101166412497032) (lf 1116988373153349678) (lf 101166412497032) (lf 101166412497032)) (node (lf 892997) (lf 990895278289027104) (lf 892997) (lf 892997)) (lf 2072825)) (node (node (lf 5570256915) (lf 1135024766928781398) (lf 5570256915) (lf 5570256915)) (node (lf 1369129474381430828) (lf 7969885227341442498568) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 66526963769369) (lf 7382827056) (lf 66526963769369) (lf 66526963769369)) (lf 3277117)) (node (node (lf 1269787) (lf 6198817663272125448220) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 103358119936012) (lf 34638576050203) (lf 34638576050203)) (lf 15369781412) (lf 864774700667502616)) (node (node (lf 8191210140077751713934) (lf 9371909845535072895004) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 81368424120340) (lf 4362592303) (lf 4362592303)) (lf 16712114357) (lf 1134993976845107230))) (node (node (node (lf 4764803079) (lf 107215269199936) (lf 4764803079) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 1117010363385905238) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102762974726248130400632900) (lf 7248609312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3260685)) (node (node (lf 86321931657363) (lf 1135032459752079460) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 990869989521211404) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070875) (lf 999917870841004100) (lf 14967070875) (lf 14967070875)) (lf 3424599)) (node (node (lf 33537319477275) (lf 756690505747988508) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026797) (lf 120952453627916) (lf 35738222026797) (lf 35738222026797)) (lf 66527500754985) (lf 1135014318682636312)) (node (node (lf 11208532131) (lf 864777996316704798) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 990873288862040084) (lf 17114325151) (lf 17114325151)) (lf 13872496543863466164312) (lf 1035935127954047016))) (node (node (node (lf 9740205143286557491204) (lf 116557561364552) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59927477755949) (lf 16576741388) (lf 59927477755949) (lf 59927477755949)) (node (lf 103367511432038939215151126) (lf 93463052156970) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195163)) (node (node (lf 7822230220957683957892) (lf 7822122132363240767512) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 846761396367736844) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 990910672525819992) (lf 53332690001951) (lf 53332690001951)) (lf 3482023)) (node (node (lf 51131384569877) (lf 9371720694350722990108) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 122053039210508) (lf 68723570810925) (lf 68723570810925)) (lf 958547) (lf 954848892238331932)) (node (node (lf 125906229436579) (lf 9298113868637915480104) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 7969840201240773361690) (lf 1859779) (lf 1859779)) (lf 16980598971) (lf 1026915282369413164)))) (node (node (node (node (lf 1597573) (lf 1026927929101942830) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 9150539918246993887276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745221) (lf 93461709930528) (lf 57730333745221) (lf 57730333745221)) (lf 14093884496544902529086)) (node (node (lf 148437156880390) (lf 1117009265149542484) (lf 148437156880390) (lf 148437156880390)) (node (lf 105015105904783) (lf 666607512983797768) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526963769431) (lf 120952453627952) (lf 66526963769431) (lf 66526963769431)) (lf 3391797)) (node (node (lf 84628054144109948558278664) (lf 7896044216647034552344) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953526453) (lf 846766893925957644) (lf 12953526453) (lf 12953526453)) (lf 15369789603) (lf 3408255)) (node (node (lf 52228882915343) (lf 954848888547246108) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472877) (lf 78072573886478) (lf 139101174472877) (lf 139101174472877)) (lf 8121131109) (lf 86870747316254))) (node (node (node (lf 2483134469) (lf 1144021519816441908) (lf 2483134469) (lf 2483134469)) (node (lf 1342097980676988962) (lf 9297996781644673400884) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 892941) (lf 122052099473440) (lf 892941) (lf 892941)) (lf 3227907)) (node (node (lf 10403111059) (lf 126453166162016) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 891787500392595464) (lf 483379) (lf 483379)) (node (lf 136903762043033) (lf 990895278289092668) (lf 136903762043033) (lf 136903762043033)) (lf 3408193)) (node (node (lf 1270031589472165906) (lf 711654507863588892) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 105016045559979) (lf 6979715084) (lf 105016045559979) (lf 105016045559979)) (lf 1892455) (lf 954870333587488792)) (node (node (lf 35736342749209) (lf 1144000075715575836) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228243487) (lf 81371108474900) (lf 4228243487) (lf 4228243487)) (lf 16443547861) (lf 774711504212951080))) (node (node (node (lf 9597689991) (lf 105562445185088) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350187) (lf 135799618306060) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311307530389) (lf 765702103854563364) (lf 119311307530389) (lf 119311307530389)) (lf 3244303)) (node (node (lf 86321931657349) (lf 1117019160754192486) (lf 86321931657349) (lf 86321931657349)) (node (lf 6936804533563976614036) (lf 81366008102924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332555767837) (lf 120953527566404) (lf 53332555767837) (lf 53332555767837)) (lf 3375457)) (node (node (lf 51129237069845) (lf 9297915703657241051164) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504349) (lf 7382532108) (lf 33539064504349) (lf 33539064504349)) (lf 57731139051561) (lf 878294296783290396)) (node (node (lf 8338730055520019054755) (lf 774711501327269928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738222010417) (lf 846761396367786010) (lf 35738222010417) (lf 35738222010417)) (lf 13872496543862660726840) (lf 1144021519011135528))) (node (node (node (lf 10268778631) (lf 13087014984) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 972862189894041626) (lf 59926403915789) (lf 59926403915789)) (node (lf 122610110881991) (lf 93465468076074) (lf 122610110881991) (lf 122610110881991)) (lf 3359007)) (node (node (lf 5838675991) (lf 711652310450946072) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 990876586591076364) (lf 1564823) (lf 1564823)) (node (lf 140202699579551) (lf 122053173510238) (lf 140202699579551) (lf 140202699579551)) (lf 3375481)) (node (node (lf 121508719730843) (lf 8412499009715336232988) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899919687724) (lf 693632411162066958) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 811091) (lf 107212853477404)) (node (node (lf 125906229502117) (lf 8486529186987256873000) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910847266820) (lf 972862187813503002) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16846119099) (lf 1116999921515298860)))) (node (node (node (node (lf 1597575) (lf 1135014320159031342) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 1116987273641721900) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123534344) (lf 4563796000) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 17114587327)) (node (node (lf 96217938911367) (lf 1144030866671910996) (lf 96217938911367) (lf 96217938911367)) (node (lf 104465350082702) (lf 74774038544392) (lf 104465350082702) (lf 104465350082702)) (node (lf 66526426882073) (lf 108858631045168) (lf 66526426882073) (lf 66526426882073)) (lf 3359031)) (node (node (lf 84628054252200188107194376) (lf 954846689523990552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953526441) (lf 90166933094412) (lf 12953526441) (lf 12953526441)) (lf 8634112179769926238370) (lf 702645114081869848)) (node (node (lf 122606218076303) (lf 1116978477548503068) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905906333) (lf 693635708623208468) (lf 139100905906333) (lf 139100905906333)) (lf 8389566549) (lf 963877533244899358))) (node (node (node (lf 10000343173) (lf 102263910301754) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 1117018059967332424) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916691) (lf 108858631045152) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 1220629) (lf 138547794247776) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 74774039298056) (lf 1466531) (lf 1466531)) (node (lf 136354006220952) (lf 103361475543100) (lf 136354006220952) (lf 136354006220952)) (lf 3293509)) (node (node (lf 6862900449933387776138) (lf 8412426952121298173980) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911211163) (lf 891816085010481164) (lf 105015911211163) (lf 105015911211163)) (lf 135255434215590) (lf 107212585041944)) (node (node (lf 53328528777241) (lf 9150620974244193681436) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 846758098370002964) (lf 12953575599) (lf 12953575599)) (lf 991351) (lf 92368305455144))) (node (node (node (lf 10134610055) (lf 1035933476740448320) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964965) (lf 12013043724) (lf 59926403964965) (lf 59926403964965)) (node (lf 134705007206549) (lf 90167201628196) (lf 134705007206549) (lf 134705007206549)) (lf 3195157)) (node (node (lf 117108257235077) (lf 1135043454868357240) (lf 117108257235077) (lf 117108257235077)) (node (lf 516153) (lf 81368424022028) (lf 516153) (lf 516153)) (node (lf 139103053766869) (lf 7382859844) (lf 139103053766869) (lf 139103053766869)) (lf 3457381)) (node (node (lf 18143888187405) (lf 6862963500321660567580) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 990910671452045324) (lf 68723570860061) (lf 68723570860061)) (lf 16846250155) (lf 878297595318222876)) (node (node (lf 55528894341157) (lf 9371720700947792756776) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568160) (lf 84669643358234) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1121531563521802424) (lf 864785695783780396))) (node (node (node (lf 92919001325701) (lf 126456924258376) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611226276) (lf 135804584968224) (lf 11611226276) (lf 11611226276)) (node (lf 122609976631447) (lf 891806189405896746) (lf 122609976631447) (lf 122609976631447)) (lf 3195173)) (node (node (lf 10268893331) (lf 6641602569237720039448) (lf 10268893331) (lf 10268893331)) (node (lf 2023575) (lf 93461307195404) (lf 2023575) (lf 2023575)) (lf 139652943757470) (lf 3473785)) (node (node (lf 120958896808090) (lf 6862999529118679597084) (lf 120958896808090) (lf 120958896808090)) (node (lf 106115557187757) (lf 6272631653468280750094) (lf 106115557187757) (lf 106115557187757)) (lf 2056437) (lf 1116999920441557020)) (node (node (lf 8412490009117514285188) (lf 9371729710346070769708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1468229558448218118) (lf 8117540254620284813338) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 14020088513050675347516) (lf 878300895061114926))))))
set_option maxRecDepth 524288 in
private def p19213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9400c80850742069c6bc8101034a0be417a861f078213e4177c635096e0bba1d0c723074203042fd8427010e021405281210e7213f427d862d096a1e4c27181c102fa1d4a39cc0c10f2e021405280810f0e022414e878b0bf6109c3ce87a918ea31dc28185570aa21ce463947a985262cec21b8cb08f3b03043cb8085014a02043c385fb084e2e345c785030aae15445c587398f4a1ea427185130d7d1c8e1d084270112021439184fd053a1e2c28f8505195631d41498b8c8e470e843cb8d6b0c521e2c3d585358956147a1d0c0c10bf6109c0dd81b516ee13f427d85350c5a0e8431488628a6b109c0438085096a18b4271876702fa048405243a1837635dc255862d109903061d080c11a6a14d224ecc77171e0a4c65740c1811202141d08723079e021c0d282fb05321ce440888a10e7a030428f849d10e91ce6044808507421c8c1e78087034a0bec14c80c10f3a1cac39c851f092a1cca3cec723074203040e1879d0a3e12bc24c88ab0c56214a28fc089010a147a3cec089010a0f3c04381a505f60a6431688028e470e8429ac62d0e5d0e860608427010e02141d084f9034e2ddc3ce87a10e461ecc24c84ed19410e861d080c1084e101c27e8b770f421c8c04480850c660a743d5878b095e147e6388b8905263292203c087010a0f0408481a4874303042fd8427010e009400c80850e5e069c6bc84f90b9a04240d282f50c6a0bbe2ef85830b02121429f8406818317ec2148427175a35f43978087010a069c27c8479034a0f1c2fc82f505de11dc23985cd004a008c0088019004218d42a185d909661644271851f15da029429a808303ea07cc07683a102fa03043b381c30e3d2eb66be872f1a6a18a425f472f8e5e215c6b2873c8e5f2eb46b3872e975b070c5d641ab884e021c04284fd035613e26bec427010e0224042862d0c660a7425f84c11afa13f40d5c479035535f62458087010a069c5bb87a10e461ecc3c587ab037e17042f183b90b2a0c542e987530dee1be438a870d0e261c2c30c85030c020d2c0bf845d02f535ee06d8128925300940118011003204144944d77810e02145c4818717cd2bb60438d7715da059c5f44333856e0cca6bcc087010a0bac17381a49aef05340a88b3497d71c543894b77810e02145bb8beb030e2e325bbc087010a06240c78b769aeb065c09b4d738d6a14ea6b8c0f71a4135be1e5829905f606926b6c6c30dea195a6b5c089010a0a7235dc6bb0d7a1c4234cc6fd0d31031606282c68d4f1c543534d69810a029404088bb03861d226b3c1bb0e4535960db81c30f411d3645f81c30e9920061d683af10010e1e0448087070e349a6b1c54d0aa6231a2a0c20f0a8135865d78adf029a2e8a6afcd51058d357619280810249355e22a85909a730224140416f82de2bda5d9cbb31a711a761e48d568c7718ec34e42c7856a0b1a364c70d0d912ece05f80871766021c0af814b02c62bda6adc06b0d3d356638a86f69aaf022404382bd0be60d226aac0830149354e35c8d418dfa1bea5d6c1b90f252e860448087057a3502341c6830dde1bfa5cfc2bb062e0b6a060c08702f620a439e8775107e03041ab8b9f15ba05345d04b9f810e2b5c5cf81591759354634b86f89a9f05ec6a6c45d09c5352e08083cf0349352608081ab878206920d3c1a705ee06aa5d9cbb302da34ee0ab8ae89a73021c69c8d3a9a6b0f3c69a4bc19742056c5e04d478c761aea69dc0871a8d34e669c8d3a9a8f34e45d34bb3810e2c2c5d9815317b9351621384e49a87144c29646698dfa19a26a0c3bd068134d60438085021234d234fc55107f22ad234bc70d0d2d18f631e869f05c51b8638a86e09a230b8c68886649a7f059c5cf4d3d8b720b7269dcb9f02ce2b5269ccd3715ae05445714d3782b605345d94d3589ee06ba62cc2bd0b9217cc2c842d985760b6216ec2bb05b92e0e03480a496ff02240428b8316fe0a3462c4b83850e0a245c14d2f811234bc699cd3118f209dc5914d3184ba097c59c4c6d84f231b2198c2b7066134be0448c5398be2c541328c528d9b10dc556429f8e2a1b3214ec29d05ea0a7a696c08903a2092a483c90f0946241a331c6e90cc534ae21e84649a5313240a042d785760b5a693c2bd0bde0d1a692c5cd020a10f42414d23857a0d02371c5c70dc534861d783e305c6344435a492d8b8e3482297c5cb0422146c29f412d8a5e160429a4127825a0bac09346e3864e16b42ef46bf8b6e14b231cc3250459156e23b840488e31afc2ad86390dc511a62e2847088c70fac203422f88c6160c234422b84560ba4117492b864e177a494c10101fe13ec213802c924f24a4493892b091a24b2690c3290bbd24a6491892909222492491c4970946248a3e6c54d0ab21f3243ec2150a2614fa3dfc7bf0a9e21f268ac4151a29347e38286849a3b061c02a80948d1318e434446818daa1a02343c7070d0d346e02a8d19851a025a68bc4cf0855345602780709a270a2411b46f18e1a1bc2360c7050d81344638a869e9a1f015404b4d0d8e0a194a685c7050cd9342626a859f0c011b6e36e86da887710ec2374d07819e035c0164d05879217cc1a24d03876206ec1f14d01864204aa67fc2150a8933f6107853e99f712042448105098133e618282b503be0d84162453b860a0d341ee45118a2214ea2e7c5bf0b9d) (ReplayFast.packedGroup 6 0xb12617c2e703511e3e0c481368247048c3c74c1f80be01841804bf1879217cc1a14bad88962eb25ebc0ab01952eb608880ca971f00fc22e812101d111ce2398442971b021c68b4093830e024a5bbc10f00dd2cee106829a960708341e282a095db0a1c04b492b8cc6193a491c1e90059237e23683fc8e0b073438248d78aa62552078c02703fd03ae078801301d5230e0a987a091770c642dd82da8f7f0f24369c5f30c411b1621e84828d830f1442b44f589ea1b4c362463f8d8218fa3d0c0ab026d1c562db85328e1b02f4016447788ee100a385c63f0d820ff2383c0491a311c1614982368d571aac38e43ff8a720ffa37ec04901291bd635d86008de7018c05046ef832e35d400380948dcb173467d46df84aa34c236ec1531a6d171625789228a23170c2884335856e0cd2237c5c508dd10ee2e2843a8ba716fc2e945d78b7e175a2e8c5bf0ba117562df85d48c33170430c46178b82185a162c2b505890b2615a82c88a770eb429d46bd857a1e82359c0890f7d1aae35e86aa8cd71af4335457b8dfa15ea171c6fd05c5196e359865a8cff1c1c33f46d18dba1b42365c6dd0d951b5637786de8d8f1bbc36346c38e1a1c2a33bc7150ced1ac636a86b0801b1bd400646a38dea1b0a31bc7050dc915ee379857a85c71a8c171400d8c6e003245bc087010a069a2a0c5cb0a811ce622087389157021c69448a18b8e24aa43ec5cb10f9050e0438142827f021c09f4145810e05120a3c087028d093e044824e84930224124440387d6100a050c08501410d2615e8348868f0af41a346218b9218821a1c2bd06850936044824c84a30224128424b8112092a0a0c0870281110e1f684428bbf171c2ef40bd858202f216dc2bb05b5225e2e58cfe8a8b172c2a2453d8b9614f2435c5a519f1161e2e58cfc8a7f172c29f440987d61022202c3eb0809075e15f81d68903173424044898b9a1222241c5cd0905121e2e6848685e3161c17846e9896a3492369c6e90da51bae263889680b71b54375405980b2016c18046f18062044c03746a1967a148c5a34205809e21aa0fec2e30af61bc43504015840a00540fe4897898a1642442c005001201b2400c6890ce91a9617186bd0d4919be383866e8cf7200433d4881840a1f14140487590ea2c0c5778151168521d643a814d02ce2fc243acc2f02b62f5a437c22100e5192e383864a90d70454209806e905300bc4144673810e19ca433c2bd1a09218e26184e490bf0a5c1804345857a0f1c1a2416990be05940a7816915ed217e42f817102ba2ba242fcb0b02b22f7242bc2bd068912162e684848cdb19b406587050cb9214e1ec82ae909b10f42c8483f88ba1392414c2211a29207608083cb0349200e00e81fe90031ba432247d184420454039465f8a0a04540e340758e0e197a039c075000201ca3e6c2f707d1190e32186f50d1d198637a86608db3350436c46cf8dfa1b3a3e2c1d104011efe1f7855d08551ee62af855d0b211ece0e2866d0e0a19e23d7c4c309cd1eae14089608f53043c01880ab01911e862f783428f3b0fbc2c841cb8a0a04540e5479783a207ea3c9c32107d11e3e16680ec8d5f1ba4357478b8dd219ea342c6850e0a1a2a3c3c4c309f91d3604380b31a5119ce05984cf028114062e685c90a01163e2e685c909f10bc6178858f0a7d183637486728c13182430685908e9309ec0e881fe8e8b0b0415f802c8d271b54349473d864a04aa39cc10709051cce193822c8e470aec06c831b05b51c4e043808906830af41a04653851e348229ac6530e0a18fa1a0c3c706810306060878a893b01c41d0c6f50c850dce1b9876306ba1d621b9c35f06e61f6a177c025160210c460f40c18f1208cc3c74025804a18c406041ab884e13f420384f8804b00940448085053a207417780c10742147c31681aa85df00940438085034e0bba1d0c025117e030431988df09562212060c025084e021c04280c1093a069c6bc86fb09f2173429a88bf103a0e8431a8885096e177c28f85ad0942226a2a1cd590e2514d60438085093a069c21380c109f214d423b8109034a0bd42e686fb0c5e150c39187390e66070c45d88750a9a22da39ccb37086e32b2399c085014a1ccc4408d690fa2154446b47338e721efc04087328e731f342a680810e891c8e435880310c6213442f85650a9a32ba29ac0c1093a35e40438085084e069c27c8109034a0f1c1d586fb09d618bc39187391006218c29a884c8e7312742138087010a069c06084f902121bec6bc81c103861ce4399872b0a6a1d2239cc085014a04a404087390a3e328c40388190ab21ee239cc7390efa220406d84a1112d1ce625584a30ed6036c437472390ae20fc40888bb118621d42f3851f0b7e12c425386190e7a2234389812901c21c546b988288df7021c04480851add12760608025084e0224042872f09fa2ddc3d7862f014a02043d5829d0f2e1e1c3c5855909390e863a6886685df2ddc3d740c1804a021c042862510ce22fc0dd874d1a961eba012c08501820e8439c8857004a1a746b580a5010220043e2887506161a7441f83530c520f7445d86b90b7e16542ac86fd0df61742012c739018217ec2138087004a00640428723034e35e408081a509f20be417a82ee8e73030404380850c5a3524391c3a1084e1e8427e8b76874303042fd8427010e)) (q (ReplayFast.packedGroup 6 0x1acc6d98462852f2d5464c808b19ba088415682591906114c5cb8297052a027c5478a8b05620f44129826918ce183c0178cdf1bb63334165806303a201a421284c3049e1b4c1c286350e66005443e84628597018c0e884e709d20ea421284c505960b3c168824b08ca11ec42f4453811e2e0a0e6c21b04d20aca04fc09f16a902b605680f5026d01360b98db68097012c026413b80c600b2045cb550116027e21a8cd681171a34343864b16aa326404f808b0ad2052401784c9187637540af8cbd179202cc0a2832b067237cc641409f8c6e114c64c8b550d1a192c3458d0d039a37c45cb866f005e01a45458a8f011a094c1368259197a320c0e8813b0abe157421184251bea027c5fd8339028a067412480bb10be16441658611074d027e0e88085118604e409b8bc90656029c0218249013e00b231bc45319322d54346864b0d1634340e68df1172e19bc01780691bd232f431b808d04a60964641813b1bd637d60bc81771792230c5fd4deb884a20a630784e68c6f052461d815f029a37ac5e4445396aa32643458d0d1be22e5c0c184530c6e20a4264856890530524042842b005205042b4463796aa022c64c802f0d1a192c0c18de9197a073434384250c6e320c4148df39b4a337a414c14903060cac098814317f518de21281490306074413d8637048e050c2b4463784920ce42b4cc3b029a2fea229cc9916aa00bc346864b030637a465e868b1a1a07346f88b970d1e0e8431b866f00d2023412982591906337c09d84530142018c4148cdc88a710940c18285048e15a430a84fd19b637cc0bb84529be7060c0a1845397f6062461d413b83a234b4229824f052a2fec195813b014e02ac5e482cf02f2010c073863903f537a61368de9011937c63838cde839b1a343258c9916aa00bc6338269011a10d466b8c3b02921a1c325802f1baa057c0a68cbd17922fec05984c9028a0cac19c8c83039a08ea6f7c115083a01ca6f6cd8d0559089e17d82268f43052c3d042d786360b5a6f1cde3012d37ae3a68bfa9bd305240ac816b02e22fec5e4874d19ad379e211802c9bcb16bc3914803801e200a6f1c65900b615a200ec01d0a5e118a6f0c5370a7233346efc05d08c5144e289853c9bbb10d45aa4ddb809e105468a863f07fd376616781fa9baf05cc33944f586720932236c1ff002a074c168859087fb104c027846d09ea0ff26eac1650119114e0e88339049d10ee0e8824881fb03f421d411f89aa167c2294117823e0b8408b4dd3887a12cc2414dd18612174a6e7c19f028d37362188a9e9b9710c45b84dc982d6057c6184dc78dca12ea026c04d0c79371611186830ba91f1614087c505052d2665e8431169136e61f5842a9ae7018c2024c79820a121246fc04f11bd0b266a882c8940f010c0768a03804e0802235c46b1b7128066628529196903ae0bc80ea92c312a42cc85d286db037c069802c86cf0d9c1b6835b14692576500835712ba0d344b0435794020d441ab8a029403257c5008363140d0986130826d18da31e2665cc6d165e284e1318b22941f09cc59c4a059996284c502834d141d332e6658a0706b2280a665c35306ca2802636c26518d9318e2178ae6950f038454341038832104c66540ff820603fc0164927885e249a62fc60f09d1316e294852516a51bbe6858d0d0ddd183601a860c962f10bc5644a95820e00b2306c8c302a61834327808c950f16ec16e427584ea2cba13cc27904ee316a139ca87192609cc62f4a8784da09a4631426784ce2c8252fcb1f0a522dc2527c4ed08751b5e5f586d6949709c4135826f162d291e2cd8d72948b2a1c2178a9480e30124038427584ea2c52493c43714bd171602180e6893f10dc56f4499886e2bc2249c927093e171424c84931495171652384a5149d127e25485c5093e29126e1c43708622a2a6e0c4370862334a6dfc059010536f65ae842f169520a66668c9910522ab22adc3eb1aea156c03180a49a6f0a3469b4dbb88da36e602a83fc9b6f02cc19c81449b6b165c2e74db3842a14fa6d8c4cf028536be21e84b5090917b62f585ed085536b604e81ac9b570ee430b4da98a8e14426d3c00f003a080a6d2c2890471368e2f383329b43178c30b4d9f8b3e0c341b280c49b3b0ecc1ef4a4187620f7a51fc491087528f61ce872293d3128c2e949e7827a0d122a5c54b13d2279c2a389e48a97152c2aa854f1479152e520854b147d366e1d88d99861e174c6cbcd5307bd3656261842a9b27130c27d4d918b1a15826c7c2ad01323636686868a9b17144c2314d898d260aca6c3c4cf035933e667c842a8ce7067c3394d7d8b7235f26c2c5ef10ad1c2e209870a81ab00b406a82029b07144c2c84d81899a157c2154d7f8d4a1c0a23dc47b080935f60fb82d89aef0a3404c423784b608da6bac05d1ad135ce18485d0975b02ac01d8bad0cba342c09b4d6f89ce13942d985eb0b2135a61f5855a9acf02ac3c74d65830604da6acc6c30bfd352633d81c696ef013c018841507fe18fc5bb4d37830e34c604c8d298ace349602d86588dfb061c37e4d2186360b6a68bc3f310b93416040820090bf0a5442f4cff8342068c1804cfd888212124ebc2a713ad33ee0ba80b302891c2e102804f08da1c2a67cc1450bea0d0a658c4c309c532be23f8442995b02d423e8442995707bc0164c758d2a) (ReplayFast.packedGroup 6 0x31ec04386510d620b0c21383d1097a0dec0bf86118bf6138a0f2c08903ca0a022bdc8b70e5d147e18e82da84fb021c0448cc5191a0cb460141e5811202141c783990ece09fc0f88755053a1d74153851e83c302240ec827f05860234328868103c2079413e87590abe1fe40608729062215ec1c887df0aba0eb41a586110fea18de18e85de8c2316746cc85d583861faa2bdc55d0bca16741a580870b5e0b4c3fa85550baa1be4361817d09a6180213ec08d0ca21a0416181e503c207642908087011209f42c387f50aaa15ec308864b0afe0d1c31b464b8c220764043808905b20b9c69186378fb60cb450046118112322a2bdc6510d12021c0448be50e0a15ea2c3c31d0b5e0b622bdc087180909f60ec808904f907f60fe804900a2344408d41fd801a02b405781fc8abf0e741cd87588abb0e641c287da86f30564196808d06f21abc3274521810a10c45c94133811207c413e409582660252262c2870ca512f62dd80e5173d114e1be8ba0866f021c2188bf68117022c45f84dd1119030606080d901c2021c0448085066e04042298b7915ea2f940d28bdb1a8a0f2c5ff81670a421d72229c453161212f422980c101b203840ad8d45188512f622980c101b203843b784c51a8a1e0462184d50ee9114e19b810101820364070831b010e02140d2812b07960f046a284bd029a1d743b3855d0a42114c5cc455d8112020463882a70ea9114e19b8087010a04040d280c101b20f2c0708d45097a05343ae852108a6022c3ba4521850e009225ec089010a2ca45668b5f02a21d741438b3288a7030406c8085070e1d8c1968b91059e0e6c25e8b80866f0cdc22944c58112306c58480c101b2131219bc0c101b20384213808909ca0cdc5848c1b1886056c3ba808b098b0e1c3b1832d185a0b3c1cd8c0f097b09743ac4337884e13940428337159a2d7c0c381510ea50cde21384e5010a053423d87750ea62e640dd808b066e10e2229c0c101b20384213808715ea2f6c2728bff02ce1dd43a985030376022c60083378ece189c27e42cb878a348a064c43517fd030606082cb06360434161812905ee0bec0808453066e0224042829901910cde0448085183611ec5c240c9810a0cdc5ba8b89006a02ac0a98259019224ac046433788f62ec46118153066d11ee0a681870ea5114e0438089010a2de45d28be517b6057c5f38299066f0a1c3ae40c18636021c044808508a60e141cc80c116f22f940948bdb05ee0bec08089291802063c19b4453810e05ea060c31b01120214060812905ee0bec14c40c187320e14165831b058605240868089010a04a40808929087203045dd8c89170a00d405586ef0cba032221cc43916fa06245cd4439832e061c62243ff84e23232165c31b010e02240428ae116522b3457a82cb02522c2417b82fb0202052c0c38753070a0e6419bc29901810b2e0438af501122ca4570831b05b62d042bf832d02aa0d1c0bd8762839b0a1c5768099001204c411a408b8116135c26d889a81171dbc26a878080fb0fac1f68c78802b30ec00a8aad01462e5c03e829d0596333402e84631b661acc0458187031e2fec2678cda8117005455680a300fa0a741658ccd003a01742318db30a3207341e2824f04a6337c64c8b97051a337461d8d8f011608741ec8c6704f632f2165c015155a028c66f8c99172e0a3466e8de1059501f666f8c99002a2ab40518b97051a33746f0807d199a0b2e6948d1a8563117425e407d99be326400a8aad01462e5c1468cdd1bc230ec03e855b052e336a03ec015155a0174202846307d6337c64c80a3172e0a345aa8cdd1bc230ec5458a8f19a601f4282850719b6335c23e84c31a6e159c5fd86e70dda021c325865b0856025c04c85190002060c6b78de902ee32f203eccd3002a2ab402e8405003a0fac66f8c9901462e5c1468cdd18762a3c40882b1145e18bc31986291462289451983d507b20b2c39c802d00fa01044f0821d18cd0b2e2f184eb08fa186438b86c30c0617fc26985930b3e118451542b1944e154c2538a2d1456362c35f4297831e34c20e6c2150541027e68d80551ada0ffa045c0991b1a0aba022ccbd04da2d5200ac08b19322d5466e8221002a32f413682b307b230ea00acc99052e0054641828919bd005604f860f19322d5466e8221005e00546668ddb19bd005604f8045056232645aa808b002a319c0e683d1052e02241f5842b09860a1464c8cdf003a0a341288b97066e0e24369806309d218d405084050212374a022c2b1002a022414b828519323374110809f16aa00bc0348423084a090466f8ddb051a33345cb84e709c6018c0bc817701421014022843d02121c32158cc9916aa00546338269025a01a41158297050a0d2c66e8221013e134c5458a8f151a2a244e989dd13b2107420a859d0aa614846698ccd13b618142ec86290e1e00744ef82490496178c19d855d0af610e42c84015852e0a1464c8cdd0442027c5aa802f03a209ec124824b084a157466f8ddb051a183c6668b9709ce138c031838500290a5e64c8cdd0442027c0458b55005e2a2c54782b1055a0f44129826904b2319c64181d108a62e5c66f8ddb0c1e333403182cb052e092c12484250aba0e1427180158d7e00542c38462852f022c64c8b5519ba088415682591906114c5cb802f19be376c6668063052e))) (q (q (ReplayFast.packedGroup 6 0x9c45c340f387721704049848b010e021415a83091ba21bdc5f586170c320a2c27584f10c7a1e9407983c1035d06560ca884283fb358c43c40c18df61e92049c0931086030434e88d3015e233c044828104fe0d2c1bf838303b2216c41683b3060a168416286970d6e0c441ef40c18126210c04380890fde03045d08d27032a216c467881506d20a940e6cb2f18da324a060c09310861fbc0118011039a080c06081fd0f920a8c6b5881483fb008c00887ef039a080c06080850412216c1c0877903fa02940408741037e22ca104c089010a079615282e2839b0224042845310b60bbc15482a50f92205410683c50531024e04281e510b6082404987ef014a0bbc6b58815054607343e440938112024a104c1e510b6109c0118011011200840428209050209fc1cb8395040202943bc808101ce139c5d942098046004404287ef040603040528d6b102a0a8c3e4808110f222cc5bf8741095a09a41358b6283cb22cc0f2882d05721fbc0fe81bb03861e94104874083fb1fbc044823503f908261d68087010a22dc2758209020220540d282a5079e14ec13e88d283cb0ae43f781e505a21f241548d2e85a307944598319000e21e425084ad11222a1c3a041e5800e0ae4011801103fe21e40f288b2839b0c64003808110f21d0425881cd11950ae61d68089050209fc1a582d10d720c441ef830506160ae2188c0230022021405288b30382070c3bc874107323412168c08904fe0764140834b010a1a6416888cb061e0a3c41681f10f920bbc15382e3853a2052168c08904fe0764140834b0c5e233c16887c903e20b8a168c08904fe0a04011801104320804168863685c720b418285a105890b2e2d082c685731f240f8882c85231aec2ff428f8b360b120fec0230022080c57e8023002202243f7820303f90a1e06c817a84fb1ad45f5811a846b08d413b823984ba307211ac08915fe097c5884209810e021440e41fd982a099460541e58956128446586e3112107862cd8dd0832b021c04482ca8323178c30c4117878a0d22060c0891a5e09fc3f740af810e02241c58d268153178c1d986950d2e18ec5f586b70e2218641ef85030c01001e0438089010a0b0c0038b29159a2bd405480af029203041968191050e045c356837507b22c220c8c0071665045e68f82388183001c58480c1015202bc0038b4107321ca41c885d50fbd02be0548087000e2bd40428acd01122ca45328a670182045c3ac871f03222d041c78767015e045c0548759000e299c532808916520214566808715ea030438f81950f0206445a0838f0ece0e0c3b183ad019201443be41cd8b5e177a0c8c08701120d2c19681330ec61d542298d230e260c443b383c50ea61d740c381910989065608b80a9010e001c57a808916520e1c2af8763065a2d0208bc0a9010e001c57a8085159a022459482c3022e17ec0ca83d107262d0419683770d5a343468f81cd1665065608b83870152021c0038af501122ca40ca834b065a34e43ed4195870e02a4043800715ea03045a0839b0e521fac3ef87db061a070409883ad07be1e2430786b90d6a2d7c3348beb02ae135c08c87e501e603dc3f48d35087a1ff424184eb023504de2e98601023b1b0c37c4117810e001c57a842709ce2d7c0a88b088153001c0448b2916c6096c59940078152001a064c5951b3102a619b814d086230ca003c0c1010e001c38f80a917b603240dc87748193021c054800701821c7c5ed87530192109c3ba84e703861d9c0438085034e109c203862709f102be0e18774815302a421b843519dd02a600385210152109c41440a98862022465a8c33190211ec19687130ec5001e00383991a71001e00380890152009408b4007810e001c1a5817f015e04743ed40af81821a7422987130f0e02ba003c521000e021c1c28c2d17de1c4c0c38788800f06540038391026d06561c38631000d047621b827c822f047460d40078182021c39487eb0fbe1f6c18681c3075a2f6c1ef80070d7200bc01a8669022d04de213808702f605fc07284e2823b0994623411b8bce1862057c087010a1ca43c487df087206dc5ed40ad8b7634aa003c0c10e52001c3ef40a984b20ffa04ac3190b7207d416e4093871e0a02029c399050100362f384f10c31001e290808d0c9234340038009001a082404b400d800e0ae4290808d0c92342c0058137030e02b40ca800c80a316bc31b400d861a021453d863d0cca2e0c08e4007811a19343248d0b1a1a148406081e103ca1ca43ac80930abe0e442ae87f90fbe0adc1d685e5061a0144056800d000e01240298095030e35943c440958fbe0c3408e866514f618f2006c55d0a4202540064051856e0d2c290808701122f9453b833317c21aa41678ba500a2003405482e3051e025a028c05100a60b8a049c1e50eb20304394808d0a420b0c04384bd02f605fc07287e5015e024c5f78bdb0baa194435882c3084e18441bd4093811a19240568092815f0c4418a87b70fea16bc45040ad9a1602b2049c08d0ca21a2405780870eb205fc269817b017e1924686809302321bf408d40af85220cbc11a40938cce1b24332808d0c92342c686864d015e15ac2b8859f0c7a0de41478053012630b2057c4510aee15cc2ba8579015e07f4029800c897b07943ac80c10e52023425e87df0112175460d44bd8112) (ReplayFast.packedGroup 6 0x105c5ac440b881a102c5b046ad82ce1ab2290c1670a4105c65e0815902e22e9a3d9c179171d1e960a6815f17511e765408a8306011e2608081a88ef333c42058ce88ecf183c37747638b02158236ec6dd17e605945ef47539b0e05123a6cdc9176e05945e1474188ba1b4a39cc05d08091cbe17d82e902510b4608982d08af712a42528a1e8623021c059857b02ea132418883368d5b0534603415b989a056c5ef44f5991e097463542398472305211dc2bb0d590136026842509e904d65f5861880170cb411d800b02691ca6394841b081a2a8a394caa5081e321a38fc3131b891c4e3898417081a3382389cced08163392386c70d0e26105c2068aae8e271c3455c840b15691c3620d8419081e338a382c5ad097224b237ec6570d4636ea37dc45b1aad1bbe264817709cd1b9e678852718d11b760ac814d18611b4e0bc8c5e8d830f1411e829a8247010c09146bb87de074c01646b18992051a357c6190dae142a356c31706011aae134825918ad09460e882508d5303cc16d85b509d11a762e384be8097012c63a468b83121ecc15c4457887a1212148c44b05210e7622b839c8d13117407546818bea0d1a1cec0b5073919b630584e28cd30e641004473831211ca333c2f705f60a6a1cac3c1072a0fa232ec5290a46304a104c3650411194e15d82bf0401192e22f859082e705cc0a2463785520a944f0437584de214a13dc1d104f60dd230bc17909c913de27b863481d70b3c07543cd879a0efc31a428b821e0ae433a86710d020e8414540ab821e0ae40a580ab0cd904e612b814f065a36944008138896b133c25a46119ade10aa2eec2890acd17561e083e88b83169430586ea8b4b139c274845b0dd515ee2648cfa8af31b742bc815f02da2f722bcc6dd1a7e2e9a2b9c1f9195503c600980f08ae3060425a817e8813172c2e68063081115ae259843d08c1157e625816d176904e60c481388abb0b0415e81448a4330440ad8bd2898b02cc0b98043059e03ba25ec24f0d82092a0fdc017005607ea25ac0b3028d0b662dc82d8890715fc2c4853088f71734084830086cf0c6c080812886af0d9c1ab44798b2a366a239c14b17590826184820881271674049408b8292022a081c41d0205114e2468a4e84c30d2c130427984e209e221cc27118d9101e2cc89e887ff0f2c6d64133891a04ca147c309051d0e7e1d9819082370ed408d439d899611ca1cdc31b150d0e5e2da8a3c871704146d743878b9a1ce21bdc4c91b710b4e169859086f316e42964377811236021bac0431bb10cde0ba874c838f04440e3432f81a200b2188c3c719f10c0e359859085c70fb43ce42d18896247a15cc14b1acd0a66087829182962f5a145c06d0012078a13ec3b50bce0cc4355861684130a3c6a88a4683fb02cc09f41e588f213ea0e6c105096a04a20d7c5e3052236720d3c5e50c0106562d282c680471674011416982d221d2099c4ef01f903ce2dd80e11a4102be18985d081270dbc0ef82c48047158c2f2835d0bfd004604380890126233c008834b1a4e210c01187ef069e02bc42d40c1862a2582011c011069634e2008c093119e03cc30780af10b60224042801110860eb401186b50d4e2fac06088d30bce368c1988617053a2054119829305121fbc5638b8b073e056c3bc40f3811202bc42d80851a721fbc0f28d390fde02240e640c18126189446740af812618c44674023875a22cc04988cf01e6008c1ef830f0c5e232a011c093119e07040608779102a0e7c15287ee8023024c46780870046004404480af070e17bc1a487ef04060f1469782a5102903ce04988cf075a14ec1f0882d11660e740e08778801b0ed4006409381e6024c316885a812703cc34e88430126122c1a983ad116606543a081c3019204cc4654195916603cc34e8843075a0d4c049848b010e021409988cb019206ec6a587a4826718a4079c0f310b604cc40a81a706960d4c0ca41a782662054079885b0bf6024c31a85dd034e0c2c18687c90e82083411a41a7835e22cc099881501e6216c4698d9d018306ec060413381e6216c0d381fd06d204cc3f741fd81e617ec31a88b310b6234c2f18093091607f4170830d0e8212e425b8891114a3424527829f0e1107f60d788b3034e03cc42d88d303fa36720d7c0f30bf618d445988d310b60ecc04986b5035e2fac4488191096613b445241fd810a070c05280810e8104ce1a58365026620b20d7c8d301e6216c1d985e30d6a1adc5f586c303223424278834b06a61e943898842834f03cc42d88d30b82024c21387c9054e081c18581a70ae216542cf88cb112212cc25c88a509f21d042bd8d70834f1f240fe877901e6216c153830b11a60ecc2fd8093010e02140d7834b07ba1ad45f5819109d6069c45984f10f4907f6079885b054e0c2c46983b30bc60dac1ee86b70d86180426d88b2835f109c0438d4f02fd03ce46985c10126122c6b58815077203cc181832306420c5c18f8d7911961d0441687c90f4a16542e982b5040e03d46bf40f391a60ee42f180930916021c04286331166232c2ca80f30f920c4c2e986f717d6186427584f109da1e9445283c1021206ba079c633119622cc049848b05de03cc41682091b561c646a085d30b9e0c543a08235041e07f211ac08104590826044808505120a342b28ac5118e083c11481f10fde)) (q (ReplayFast.packedGroup 6 0x34244b3423593062d24475843b0b0505760a1828702ae27dc4aa83bd02ba18cc4c180f306360b644bb8969054608d44a842d985b207d421d835b0b062d221adc96d12ca25bc4af895b12d6251c2cf83b50dee02ba0aec143050e055c1de89dd077a0c6c16c81f501e6055c0a1828706b627341e082f912aa05742748781096e13fc49d8b6d086a33ca3c0c0f3063616e416d82d903de110c095415d83b203cc1de815702860a1c4c289cd07820eac4fb89551336057411184a70f01088e4c689c106ba25aa0aec97b1296088c4e0895702ba25b2111c223129224c44b784f112cd25261ae82a3129125ee4b8897b06ba256a4a5c543129625c41ae897a933716642cf89c09297150c4a5898d06ba27024a5c5cf02ba1bdc4a4895917d6046a2a1c96d12de25ac0c885430b9d0576151815c92870c4c20348d78e321c6c6a086db0b9e142426a89a68d6326d44a184f113891aa64c489a11369095e4a586b082e3266c0b8855711ad05c64dc855912a1050e4e683c1077a03cc0b8842502860e5c06c84e3030109465a48b3904ae2cb20b8c0f304a20e5c4cf81708a8b15142a5425193ee0ef44e683c1063607f416d85b905ae094435482811339277e2e785430235266e4ef899a8d530c6c11a4157829227341e083bd01e6055c0fe81690c6213a22c1c27104b62c920b5c16b169114fe29f84d709b6293229fca4909ba2942221c07705ab0b5406880dd05760cbc35d8421084601f42214157939a0f041de831b05b616bc09285810b0604a407984bb02ae1b9429f8dde82af05243548db102ad27ee21084fc93f327ac26e89f493ef0c6c1df83e893d30f040d449e1863603444f049bf99b210c45b6476f8efa1dbc00349a186ba259a3b7c76f09461dd24cfc4c909c526760fe813f01e20b5a38fc1d504911b760e781fe82d71b740b5415d840e1c7a0abc15d133a10c40ab499d996e2cf40b68bbe930b25944c3835d135103f627980fc92a7233c5a9484987e63372111c84906ba26344b88223129121264a3895b12d6088e10382228ff330dc2188b0c8f0326844c2835d12c50dce1e0875286b70dcc3fc884906b61e024a5c94b0a9a15644a9494b9296153c4ce4443888617e42c849558b920f0c11d4215877e172c10a823a8ea71d4c0d246b1933e25542a889be82e303640c0416f83021ac40bd416b95f6053c588415d82d605bc56a815d15c505be0aa816e82d705ac0b849df929615544cf454b93be152a4f0c2db0b0602f24efc9df0a92155c2a989fa93bf277c2a6855113f1277e4fb855914a51d4e3a9813e93bb26ec4c5835d12d10ef61de89cd86360fa24d7c4dd09b6223a4d6c42f15351a0e2178b6a8447088c2ca86830b9d24ee49d89af135a13cc4db49af89e213bc4d7493b927a24ec2768944808b01141378271167919e64b3896d09aa2592197c0dd065d179e106809d0795089e1928d5d0102089a1dac5e70d4e2fac1da82891b55071e6858679038d260e4c18b2e939310bc5a44995831e35da4c1c43119211b9e2cd8a471ab21be232ecbd9065a306228dc65d0a36313a13cc2790dcd146e28d8c150a4e30ea28dc5230a4a3032200c387005a1004085848683af084428d81d69303155c0ee863e92ff00bc3854605891212fa301c55503ba082223dc20d08f50f96301856d0c090f860f8858685bf0f9416f83e092c30dbc1ae8a3492bb166c6af8a46925734cc62949299252286c4e584f3144524a649489c909da2732494c4ef09e2287248ec34f06d20d8451b48eb9692292c1398b2e9123086c110863e887314a431f426184c210e243ac35910e90dee043837a815700c405543b5876a224246fc4cb195915ae2d6856a87ff04041ff4653820e33f2236c65308d9035602180d4915710946b747a18822027a21cc43918fa096464941e384d6078a32ac7a10ca902de20d886e80cb019405b8405021222aa469c42f16b91aae13886aa8cd319a40ff477998b62c621d4c3a9047a0e8a13cc4170ef109ce13c8272889309a41388c6a888f111c5a7844915bd111e225844715c50f2e1e582a088f70f2c23d48cf8de2297a465c6f1116f00542928b188de3148c2938b20812f37b404b41c78a0a071a31fc8b7163d013e209804f11be18fc378406780ce214a463c45d02eb13240ba84e489a30854429417389a205ca2b8c5711b61230e2d685de917f067c27e48b788623192459c02f01190d5e4ae8357116625fc1a7898091670d841aa8982914b32e42188b4482af2d0c56e815715dd226e206809e8abf226c2af8b0e9137226c5b4815f179d226e0b1816715c922462f383308cbf062432f488d8882041c05e446380c6118a43ec5370bb904ee04282bf05820fac09d46859a260a2434282ac90f321e40dc81b1132921e648e81b511d50cf60bb833c90eb16840d3455d825e05f219ec4c90ab905960b2814d17d901ce6a4807282e702cc19e817290b7162c6c848538a3214fa421c5b90b2120b62188c3a903b10bc58246a986361aa240ac19f01412006267819f09f51ff65bb8ade8c1b062430647ef899e067c0a044b5833e12d23f4c0b302e51f7e21b8433169d088e18982228fb710b45af47a18cde1e823e4c43716a500e60828486806f00dc56f8039163100de01b803517711ede29c856684c710bc590400b84c6002a205c40b16b6) (ReplayFast.packedGroup 6 0x8ec1e084ff12522d9a01ac955058600d46268a7d184a09c411d83c109fe24a46244035806a057c06686630c9e023421882d881e300341c7804d01c235741cd831b024a01ec36e80f1039a0e441be813f01460dca09fc39106fa04fc21a895509fe0e440a8893b14da0b52026c171001a0e441c9815d009a00340ad82cf01ba075c068817103fa0e3c1c88393044a0e3c1be83e703aa05b20fec00d02b60b3c026822302e20e3c1c88393164208940ed822883af29cc52d852914c505c6026807916d610bc0268079169d05460a88d3b15ad05460b1815115a905b6495826b04d9059e2168b5482b700341c8838f00f201340ad816716222dac5aa8ae7089a058c4b241678636049403d8d5d001a0e3c0b683e702cd05b60ad804d00f200341c8837d07262c445b58b5515ce11340b189a506b6265a0adc00d07ce056c18d812500f635740268079001a0e3c1c8837d0726059c0b6854b0b96085411d86dd042209240b8815d0452158c2ab8555148505c60b88c7304be31720b8c26b04b631520b6c38f072229bc5b48ae516a6157c11d844d0dba254c4d2415b8636049403d8d5d001a0e3c1f3815b02cf171c2d782d70475056e00683e70636049403d8d5d009a01e41c783910726056c2a585cb044a08ec36e88cb166a2c7410e89d882b72da45728b530abe11344b2411d823a069a026c079001a18cc0b6804d1aba10dc1c78391072605c41128bd102be3132026c16d0c6601e4006838f07220df406e80d1059e088c21b817102b607f43f48373013a026c026821f03ae152c627816719e905c64b1896912ca05c4424415b8d5a056a111c081045505b621a863302da01e4006831b04723574092807b049a09c4111424d872205c467a423980f200341678287195209dc19a416d80f2003418d816d05ba09c413b8239059e0cd20eac1d5047508e66ae812500f6088a0b6c16d02ce01e4006838f07220df418d80dd01a20b3c1d581fd0fd20f041b984250472027413b8265049a302a11cc79d03aa08e20b6c16702da2eac1388bb68757059c290827702b50b7603c800d07220df462682dd029a057c1e08c0703fa2f421adc9a31352261c4d384ab0aa6008c08e8db4866b0a1c62e42dd80f200341c7837d1526313411d815f17a2037406882cf03aa13d216cccd704e2325a16bc6dd05b90b561f3823a856f233c45b8952844732a4132827718e61d2462e421396d610bc5a7415d8a7e05720eac22303aa084c12442258cf20adc1128a20856f137426d8a1484530adc11484db09aa253215bc9ef13ea135c4ab428788922dac1358b1c84db096c589422383aa088c127422993f2253a112c4d71431088e2148de6843f109c210802c840f1aac49541eb96e210bc5a94079801a0e441c9831b09d20384092800d07220e4c274839b071e010403c82250db901e60068391072613a41cd804101c20e3c18d81cd0252115425c81eb084e108426484c7017a01e4401846d0d7610142a28a4483d700341c8839309cd01e60208079124507a6585842d160906ae44680bd087e12ea0cdc5cd0975064e2188bc6831b2a6459b821f162906162188c3482bb26ec4d284d51361003618d800d05ea0fa20abc5e309e20eec357414389d6066a057c4f10776064203fc4a30b9e1b64285400d8c6600340a1828713c2055c057831b045218e403f807903ea07a408f80110aa61dfc3be802c80231dec008802c823f1dac3b6802c815f00340a1828702ae05c42dc800d02860a1c0ab8d4304ad003631880f3077a25544e683c102ae050c143831b02ba35f4319800d131624fc4de89a5137226c4278899b06b50036079815702860a1c31980af001a06aa057c5970b46269a006c0f3077a25544e683ab0782055c0a1828702ba27dc18d8d7d044618cc13681eb091603cc08f8185001a24e40c68940801b03cc0068987015e26a2006c0f3031a26344e088d7001906362e7835b0dee263c5f58190830b270c4d58991138a25144ac85bf0b9e0c4c26a82b70bca081c37b87010d4e18f436d850b030a0a041188334823f122c07984e90d620b54103811f09e2270c4d589910b7e173c18984d5056e1bdc31e818d03262f7208fc0f31272250449b84d50b9e0fcc37f86f90daa1b2408f844f017e15dc16b81d90a550b564ac84f1125d09b618d89a3131226d42d1826d03d707c411441ab8c660ef44aa89cd02ae050c0ae8d0103d606ac14140af934e02bc4a6426d927a26cc4a780af136d07ae18d8128835703cc17c81eb050e1dbc16a805d03d60a1c1e0826d035613fc4df41ab85f203cc01c81ab088509b627580391275088e4b9893312e225f44bb89750b4613c41ad863312f102be2f282b70b7e081c18980af0dee1a9c5f5863d032236840c6819317aa0a2419a415d82860a1c0ab89cd078227dc4aa83bd02ba0b6411180f3130a168c4bd84e90d5209b426a8be90a8624c44b7895f09e20cb41ad8c7312d610ec2c345438ac632a2136c98f138a1ac44b6835b046627042c3843b18ed088e1de89f702ae050c143895505b225ec0798985044609bc13682a309d21aa45b584d512ae020431c435b8946277a111c15d01e60ef40ab8143050e25544fb82d9130a168c4e683c1075624c4319822312ce25bc27884a30a850b660798983046a25b44b2896f12be256c2f283b50e12)))) (q (q (q (ReplayFast.packedGroup 6 0x15be1f684e108cd031e06387768adb0f0408087528abf10bc1f24553993a328c29c8ca48a9f13ac276853f1151152e55f8aa90bfa2aea03cc1f700f1151e2cd82c886bf0d7c3ea454591a220bc1b2885c8a870a3c6a8840680f30fbc03c44a9847a2fc215dc3ef07da0aec42144a58fc20d943ec43778a460dda133cb4904e6099c507446f81ee1994335829f0e0611bc2b78314860f0d6c18384a9094a22f2183c48b0e7e0c1c3a5448188420fb41f584810213121408484fc85930c2416481e08a7f0fb41f5810909110c5618a85d28a6b0c5418688648a6716842ca8832887f00d421f887f0aa62362298c5651b5514ae4328331108d0236119808c866317941d6835306610f2e10683ca89ef0fb41f5810909ee12221acc359047113be27788b08a470d941a988208a430eb41a983dc86bf1eec1b287bc86b7122c1af430789460d6a048c3b7012101c61f68070818b0c1c062451f84de160a1e2c36912c10b4626186168077044401d40f5878a03d2145c03105150a4620c82d0807700ec14841f582961a2a0acc159111d065e0cb81f483e707cc0964517913a0fcc46844ff911223541f9889e89eb1fc41f987e689d3205c1f9880c89bb1e9c1f9879a89af0fbc1f5887f0a821f020acc3f3116905561f685bb08cd031e41580c7111d054e0ac8153167a05545784159977e2e8c0ac8ade8923135c460437987de0de2236c3ef0b5614b2234c4210b5a04fa22ac3ef07d614f203dc07b00290efe1df829a88a30fbc1f58896871f0e3c443444f8922228a224c3ef07d621842a087bc8887155c2ac88cc887f0fbc1f588c90a821f2a21dc5c90bd20b8a0d5c30503550eae4688549110d00d61d5803510f50eae2a483aa887321c42a488928853153c2a88882884f13543bb442587d6326c29c8c9487270e4c3f1440587d62d2c29c8b5687cf0fac6598539197d0ef61f58c7f0a7232121d5c54711050e4e3fb854d0fe50e461968bfc871f01ac3a7400b8cde1a1c005438d871a12ac24a88ac871b220c24b887286fb1cd42578882828310840a0437790460d6441c435d9a2e21421a7c35d069e0d4c3fd435d8fc20d744344049844201221b9c4a5095227ca1afc88f11320d6e1f683eb095e125c39b8c7911150d062d8852c866b1da441c835f10d1050601481410712051a197c4e301ca139a181c6eb09c50bbe2b6861885bb020439e40598b2a178c02c42a185ce0ba404e82a085b317bc30942d7920e12942578a1685ab2bfc12d8b008423084461442c5899e22fa160c38113cd0a1e2ca85d284fb040409e809d034903c609e83c701e104761c4811c83330ebc1ee411d847a047207dcc1f0141024604880fb033104c609881b503e909de3ab876103ba1dea136cd6102a62c140a58af0801b170c105800c84c70ddc181425f83e634b212ec43716610966291843884af10dc00a420784c62c620b6c16d040e2cb436f8b20846b08d4130826f1425054607b815082db081c0b64255885e1f7a05ec4370179093e27e848882bf173434e415382be054c0fa424d8dd61842124c5cd0b96100a11dc4d510e908e6184895c84532dec2188ac2844b0bd4173822c82af12940ab42238d7a2fc431a421f875e032210ac09d0539084658881fd84e220b20fcc0b5008605e4167845901dd01c6265842a8093012403885351a3107d65ec843115d1055e26a81b902ad037626d83710946031c06e41378b2a04da0f7c1b31481075e0de80c883ab070426d86f51b39073618781c11b2e101a0a8c4ed073e054423441ab8b420d94162419b83860f7a0b8c1c30766046430c8beb0cc905762b6857508a1056e19280811aba0bec11641518da21c6a0a2c5af0a3d047609e83408217042c54a40f5847a0d22078c38d1b0903762cf82c70d3618ec365871108a215d430040d1857a0b042678dce817b10c400a408b924e29c203bc28d012d016626d8600809b249c6e18a70806b1534466400d876e03d431e40078636003401a85b90c66001c680812501c20b3c0cd80a5010a0f9c06e823b00c20cbc28b8530800f18cc01a800d071e0e441be8393000e0b3c0fa8077009a01640428089084e0bbc4148bb30eaa1d64151829d0eb901360fa82cf0b720d2c0148421105204fc0a2804d01e21dc43bf87830eca1d5c4cd894309aa047202cc077001a001c167803503f207bc0fa863307220e4c01680590b96161405e86ef011610d453a8a7d1522057c12b408b8b96295c5358a5914de058c12b4059806a001c03b81ef03f200b400683e706360df41c780350c66001c167812903de07d42dc81ab017614b42c4851500b2093c051829c80f701ec6378265166101ee12d8271164d001e0068633006a16e41c7839107260c6c69e839b0da6048406e800700ee0342003c0890ede001c045807b0fca1fac25187f481bb0fbc29840d1806a0c6c69e80d101ba00b428b807880b316e415d8d8300b104fe1f684e708cd03c63bb87750ae5016615d823b00b2085a066c40b16a502362b2827c80f701ec58e8b3504aa2caa03dc07b04d2096462a407b98ba097463940798b7214ca026c57902a22bdc571814b161500d602680e10736111403c800d071e0c6c0868d5d039a049403d86dd0e922554078808d006a2ef45e88a7504e208ec1e084ff12522f32046c955166a2cac5b58a6b04b6) (ReplayFast.packedGroup 6 0x13dc1c6811f08aa23641f783eb0d7e12ec2a9411f826a001c312807d03761eb427b88ad071a070c3a5810103821dfc1f5811f119a036c6ae87d30aae115446c83f9193d04d603e81c30376001c312830f095600d438087030db6351c09a815702ba0644275842d0a1106461f786bf000e03041e7800707d6328c64f84bf081e040455380a3035903062ac80c082bb0c3c31284210f6213ec29087bf0f21055e1f584f707161c9209ac007061e00d438086db095601f40dd862508420fb41f584e3026a12ec27b86e50f621e6c27584d50a1104d61f5842d0e25047e2108007009a1894271807d038606ec0e085c907de0fb41f584dd09ee12ec08f85bd0b22186c38985031941047e003813507e6160c08f877a826b1dc439b811f81b20d9a08ec5b10875046e45e830f07de0fb42b985b7118231642ca88410ba2354c29041198b920fbc1f685f318b20aec2dd858681fb13ac286407d80fa001a078c4430183115421f407d984e0fac2068c20806b189425582870bae153422a88da800f21dc003884f01fa00d4441830f00b20304312888701e2046435c8d41050e122c03e838c823300ac00b801f0052148416f8d0310760d2c1b587990be6279c08f40f1910e213c441830f084600ac00b801f005207040dd811f0f320f3c27b8101071a0a1c3818d470a4220ec2f98095827a279c1a481a5071202741254059909e21dc01a8883061e00ac00b801f005218d402c81c10376070c08f87990e6a0e5c0788825089e20ec6a9853a80b322241d9887711060c3c02683ef07da0f8c35c8d41080e21c402c80950b9a18244c140958d6a2fac35c8d41110621cc1c684ed05de174a02cc135023100d6427862911120ecc04a834b0c5e221c02c836906ca1c743f188251a8e0f8401a87c106160f8a07ec007015e18a400380af109e21dc1f58883061e189444380c101fa0e2c1c682870dee1c0c3538d47023a046c3cc8a4106960d940798824823721dc003884f015e220c3128887018203f418783eb07160e3414386f70d4e1be4361802b002e007c014811b023e136c1b5855e823b00ac00b801f005207040dd811f0f32046e06d81011aba1f0415482a70fc6202410a811d04620cc441d40fd9106221c2ca884f061e21dc210802b002e007c014887109c60c1c26a84070df21c0436486c30db603f40e081bb07b2047c3cc8d09034e057441d80bf027a05f207ec883060e21dc1f683eb0a1613ac37284bb1885030642788770c4a221c210873506fa070c060887109c6130426a8c428183213c312888707de0fb4060836506a6209441d85bb18b1030643b837d1106213c31288870b2a1cd418a87031a8e070c18783ef07da11e410f83df0f3220241d682151076179c62c823d0b6e076a057c04d109e21dc1f78889076602bc4418635061e03f408d873506fa03040e185b307be1ae46a083150b2e14b443d411b90ee222421083ef0056005c1f6801f00520fac08d88710aea0e2c08f84f910e6070427688a514fe182208dc30f076600ac00b801f0052101c0e686f70e06047c5f58d471b3a06ec3cc80f110760ed408d880909d60ffa07ec877111202bc441830f009a10841f683eb07b2046409a8871060e101c37b829f02ae0e5c412834d107603c427e87990dca03f44394157869610840158017003e00a408f84e506c60d44412883b0b6a0b6209ac34b0056005c00f80290aea03cc08f836310490466441830f10ee0fbc015801707da007c014873506fa03042d9811902be16442f7883b069a0d44412856f023d0466444887707da12042328873017e13b407b846f0231030639a8883111221dc43884c10182120437b8873053e13b407b8a3e815f00ac00b801f005218bc443809506960da41b5836506a61f8c08f882510760f846f281450f821cd407282a710e220240ab811d0f310256317888700b21c746a387170d86178c0158017003e00a46848871012a36740e081bb0386047c3cc873509720ca40808d7a812b0c34382873480b30e7c05784eb09da1e6429f8872806b00ac00b801f005207040e1811f1bca1cd2003c6310c5a221c43b8421002e007c44485e3000e1f0401a84f910e6016443f8633110610a41c685950b9e1bdc5f58531032220243cc83ff013a355202cc0350c66222443b887309da221c2f18883071a0c4c228828710121bdc1dc8134806b221c44485e310ee1204245803510fe18cc441831308a20a1c40486f707722fac30c80af09d614fc3cc40358c66120424588871112178c43b802b002e007c0148883085216542e786f70df22fac3618531015e20243cc83cd0a7e0a841f484eb0696046c02c883b0702047a003c8871112178c43b8219063e013431984d71106165401a84810916001c37b8beb0a6202bc404847b0f31001e0f08315104a1cd40828006806b220c2ca838d10e60eec38c8d410d9e0a1c2e781e1062a0b8401a88250e6a114c04a80e110e10eee2f18531032220242f3879883230eec279819083b7220c3e0887b0aaa00ac00b81ff0fc6076c31f45879132161644183f31199160e39a83f30e85113e2ba844f03c2174c2cc88268adf03942b74577906e039444f42c990ba208c16481d903be0a0c3f0444f8916113a183c48b060e113e1ad807d0946113a17cc2ed05f20fa22bac0db0b6615ba2b9c5b30875)) (q (ReplayFast.packedGroup 6 0x1f437c40c38842189427383eb117a1dfc41981c109b60c1404981ef07be1eb41d784f7103622b4228821511b20fe41d48cc0812b01e40298533001a17241f783ed018603d445e8833060a03f442385f318b20f242db88cd023e046c08e80950d721a640d5886b0a521fdc1f2838909a6060208fc8cd001a008c0158017075e0f5440d80c70406146a04ac42300560f7c06281bb0e961eb4080809481fb0eb42f280fd119a046c08e85ff034e14a426981ab0d2a1a9c2ae8332823b1c3c38886991a8e06ac06281d903ba1d2c11387d282370c1405f80db032a1d2c34b86b7018903f61d6804d07de0fb42db8591090607640d586970c761adc38880c5034e1d2c26980db08cd03d603c80530a66001c006830f01ea032407cc5d3082e291a07ac6f900f210b403e40c9905620cc18780348187001c006807900a60fc4299804d0c4a172444c835b104e0c3c2e986f90d2e1b0c0d581d9025a14cc1f783ed0b7a224c2c885290bc217fa029c079000e0134006802306f2030c064815901f222641ad830f0b2a174c37b86f90e061a9c3618d4700a603a42f980f481f3001c2c2859909420c3c2e986f70df21c0c35386c31a8e014c68480e90bc203d61c289e709ba06ec52040538bca0cc42ff823104b6014c27a40e9907a0fcc42240c98b920fbc1f685bb01ca31642c8815508ca178430e84d3091603241878136819303940aa84d30b7600ac00b88bd108e23341d6859d0c021c2438886a71a8e14ac11880c50e961c8c1cd83990cd21fdc59d82a51035031629a819a81870de403c800d0c4a108427380c3117a1dfc08c88470b0a23340e084db075a22642ce81a701921c443a58d470a6a0f7a061c421000e0134006862509ce0de403c85c9061e165406085d10df21c0438186c30db6351c07c80c50b76030c06e40c5809a17241f783ed18b216442f080c48187001c00b8029060e130407489af01ea2f2c39f80c3111d03e62ca830f0842139c00383ef07da0c6c06480dd03de137418389af020213dc30084bb0bc2330c169812881eb12ac070c1c109b6143a06ec77107e61dea064c0e102a9031606288410e7e1ddc1d684b103ad03162ca830f095600d437c86c30c02136c3b28721075a070c06440938d6e01f6361855e80f3001c00686250046172447088c1061e12ac01a86f70dfe1be438186a70d8e1a5c6a3807d08aa236c2a68079018a212c1d683df0376070c3d8874f079e13dc45783f901ba20d415d85e10c36024a06ec28f0472076405f82270faa086c20f40c58c4a17241f783ed0be6316415d85930b6e20d444e8239018a02fc3a7815b0faa0aa415387fb018e207a03cc6250b92108c1a58079109617cc1e48223057620d41b087fb018e207c14182a704be1f5203cc34d069e01e441a407d800e013431288e111820c3c01a87031a8e1be434b86f70d4e17241f783ed07d6030446883f3113a01f441a85bb18b2164442585e10c361874049834b06a203cc3c180e505b61194065c2eb0c09024e1d6833307be04bc0dd81c30f621e243a7407d861e189443587fb00fa0a3c11c81dd017e1f5404983df075e0eb440f80c71095024e0e1815b0e9d01f637083ef003e0fac1a583d906c60d343c1884b0be6031c4f3881f01420a9c3ea854111b6082c6d4828d045100360268007001a21a42b9811d06b9003642c800710ca12ac01185fb0b2a01f442e80c107e636d442886f70df21c0c34b86c3001a20e407a811f0235003642e83f310a212ac1f783ed0be631641e485bb10460c2404987e1018e0034147852909b20f92006c805104621741fa83f30b2a0d2c1b888570ed204f43ca83b70fc2208c18482b50b7e0fbc00b83eb05921f1410c854105662184346820b001a01d435280f9019501f642c85950bf612ac2df85c908420fbc1f6801f08aa21842a685cf0df21c0c34b86c301fa17cc62c83c9057616dc411885109c60ad418484d501ba1da403e834b06de0d0c4f387e1047a1e5440280a1076e082c3528c4b03162e7203ec28f07ca076413587e107120a0a011c04d000e10841f783ed00fa216443284ab00461154430854d023a21a42ca85cf0df21a5c36180fd18b216dc42884e309aa329a07ec8690b2a20e407e811b00f20d3a08dc5e51a12069c42884d309b60554072876881fb208c41c83ef06ee08ec147885103b21c52011c07d10b2001c43284ab10ba03041f988511b6a1be4361802310b212ac02683f310a215cc6da87010db61be4361869710d203d408d80fd0f7d008e026857310d221942cb885907de0fb42dd8c591072008c3f0811f034e260c26d83990ed1047e2dd83ed00520d2c19a80f301ca11940b784f7097d046e026857310d2216421083eb104603d42f983c90f7e046c1a5837110ae1da409e879509f606e41c5873082370c2404987e1051e260c294838907ca136c3b440f5904620e41bb85e5051e14a437340c78be612a411e80f5042a050203ec00707de0fb4312807d117a23041878595018e030445a85d107e61be4381888f0d2e351c290884118b216ec41583650c06024c0cc87c70fda204c10686c0818f22f431288c10b2a0c3c02685c908aa22e42a6811b0ba2223c37c87030d2e351c29088410be60f2415d882b06ca0b2c6cf83dd0332031c39f83b1102609f43d1407d8c4a01f40dd81350f5a) (ReplayFast.packedGroup 6 0x8e0488097018a108c210800d0c5201342e3806b0b5a0b8c2fc807900a204341f78017003e0fac2598007010614f406480cb00460e140a240cb87d61f5c4588d5b11b90326035800d000e024404b844500f218a406e802b002e039410080230fae23544c08576804700ac03c801701ba08041f783eb01920034035853d084218a425984f9000e038401187bd1302208a011c02b00f2005c06e820104b2167406280c900a20c340e181af06960a0c0114097809a00342e3806b0b5a0b8c2f08051018a0324314842107da139c23487690f0a15ac23080bf061a1dcc24580f709da05c2048c07900a204340628421002e007c1f5814909b606fc27380070106312c20d840d156101f61b581d480d70314064842109c601e4028810d01ba0fbc0158017003e0fac00380830a7a0d7428b81590122070c0748c4b0196135444987c300d62afc2a5866904b101e602880c50192037421083ef07d6150403c84e3000e0d740ac81c3012203a461f807901ba03140038517019200340ac83eb0842138c028835d03860fbc2a0809101d2312c26a88930c5213fc10c83fb081e2a8403e8c51184e028c2b182290aca025a074c0dd018a001c28b83eb081a10e426a8c3c8123037444a83f3119101e61f783eb0a82014406280c9001a18a406e86e3091612cc0038079081a020404888db10c222e40a888a88123001c2068051018a032406e83ab0a9222d442e8151114d020646a854911b901e6064800d0c521b8c259800707de0fac2a0805100f221b446e88b1118a0fe40e18c3e80f3003402685c70b5a0b8c2f086e30966122c1f783eb0a820144064807910c222e445483b3038613b430c86d70a1901e6062800d084218a437184b309f2108c02685c70b5a0b8c2fc800707d601e404685e7010233ac2b2880f09da204a040c05101920fe44518855101e070c2b28c5080f30fac67b8ce70aca103c1fc8abd101e028c5814051801a18a406e842107de0fac003853d00a201e438286e30e7e1d443a187470966152427c873b07f203c203cc09100a20fbc1f5853d000e003431480dd084213fc03c80810e1a1ccc25b820d09f213a4079840d156e03a455940f3884213e41f783eb0a7a2b0455e80e98aca01fc046409180a20fbc1f580c50a7a001c00686290b8e013406e8069081e106c386873319d6176410680910e0a145c18184ff02b213a4672856509aa2252048c0910ea10146003800d0c5210841f5805100d21c34207841b01d21c14259873f0ea21cec27c80f189da339a028c00d0c52037421083ef0056005c00f83eb000e14f4078848100a21c3427c820101061c1427f815901c2096413c40f187de0fac29e8007001a005c00f80e90e0a12cc04187270e8e1a7c39d40e987de0fac29e8007001a18a406e842109fe01e40ac84b709f203841f9888b0f8622541fc84ed0aae339a070c3eb0f96229c46483f909da154467340dd81ba0fbc00685d90a59037600b801f07d6001c006870d0b5624b445080828197032c44e84910f05032e4d784270ee10326319800c818f0bac3e640c58c5e0032061c42f16c502561f7834080ff153c45c4035885e2dba011c02310d200d44114023804620d41b087fa80470da4252400d87de02541a08053009a0254006842107de00ac00b83ed003e00a41f5807f0c6a14b409686bf0a7a0de42be81fb098212ec1908105049e0f041ca8793060203bc1bf8217013a0fb401483eb0ada008c4fd8dc680ff02540f983ef07d61504029848b001a001c21184210056005c1f6802906f204b429686bf03b215fc31a84c109760c840408105044a18e4092824f0f26083405f80ef05820d2c125807f0e52151c3ec87ff04662082029c00707d6014a060cae715b2096c56d4095800e03c42188093885e2dc2048c72d0aca1d1a046c08d118a13bc3da408d811a1e8c276879e811b13c427988a280ff2364471881b0fee0234423407d9882103462740798b061cda029c431081500d6161836f0949008e21080c4801b18b40068079006a0d941a98023106604644234023800e01e4006803506ca0d4c1b5805306d2008c1ec83d307ae0d2c31283ef07d601f429187d9019217cc1e4886713ce031c37b812f0f1a1ffc3708677054e02441af854110621534105807f0a2207cc2a2407f80ee050c310407d8b2a001c02685c907de0fb41f5807f0182174437b829f00fa16ec07280f30b22119416d861b019501fe2e482bb0be6120c0fb87dc80fb165400383ed07d6056406080e90be6279c26e807d07e6135403f813309d61b94453407d8fce031c40682a70f8607c414140538b920fbc1f687610eca17cc62c82bb0b76037201ac079000e003431280530a660254061830f006a1ddc415807d135e024c07086f901f1038621086970d8606ac16385ff0a5202fc45a80c58b6e04fa049c9af061e01342e483ef07da17842f28591108216dc06088b50ba2082411c81df0e06058c3f68d4707be031c1d7881280fb0c3c04981ef0f4613dc451849b00fa078201ac00d000e01e4029809501860c3c25580350e021b6c06280e10ec10316003800d00f2014c04a80c3061e00d43818d470df21a5c21086250a6606ac16381d9017e03d426d84d50ee204fc2db80c10ef609dc43585290eb61b9c2f28765018e1d7c1d780c5044e1c8207ac03500fb))) (q (q (ReplayFast.packedGroup 6 0x19c040400584420024002868480130a2411082ad0d0a1a3c004849c834f09bc159416382c6099a0d2c2531b11066e22e82d081f301a407c40538d02014c03c4199886e336a0abc43102ad021e1328c16807f021c01f40f5805623940cc893481c303d4070817116e5038621b80e0833304340e18184832f183c3d7413d827a1eaa0c7c41d10dd062e6e68aac830b23dc4e781bd1279051643181450f5d05c62178b5682df044408a8a96825310b434140f58252122c04780f5086204a62458129002a023c21b8000825310cc6ee40a988622aaa010c0210151042e129823481eb10b400040cd8916124c32980ec813f07fc45d8202812b10d40c2408990c61164006407783060cdc085405d830e01562188049886e30ea020c43719b9005e019841b0091000610981870002005c0524037868a219c3c340178082005c01b403f899201e201bcad1158e2954566803f0e72377c02e8ac9006e105c0448d6b100e0a24562403f95a62b1c5688acb085e05ba00bc041002e29a45998b4d007e2d845ac840b013d00fe39c8ddf00ba14dc01b8d37010e2bd201ec28d1a36009669287b6802f010400b87391bbe01741248037004a35ac01e828d1022128425684ab10161cac3828818806f14bc0168095088200da01ec0251ad60a344034037898614bc178807910a6146417482f5041e22ac6df806b0e5d005e00b8037098600f401f40379b7a00dc59b818f16d900fe59b805516b500f66de80378f4205cc0cb4017831610440664001814a061c0008b1715a5000600b8b6116662c6c5b1821d04d604a40008076802f06646de8ddf00ba007429b803703d600fc0968017051a00f410e8171082e233c21789e5145203d41e589d082e334dc578403d9a6e2baa01bc1eb002e081c01b8417007a05c4217844b15cd00de01b8b5502530874146826b025106660cb80930f4205ca0cbcb310f422d4a0cac28d05262c8a0c8c42f15bd063e37e8d1a80ab0a3402a8d1b1bc6195c30a86a308d613e20c6c42f15f5062e2058b4a825301dc156800902521a320c3c157160905ce2178b3882e3149c10e847107ed05be5a687a11591055e2178b108197032c0ab40f1810e03c2094c67f0251058e525827482bb116c336415782ae27f20adc65d18550566267807882af275c50841559812149c5f141518e822f220a2c5b31a55050e08a8ad6828317d42fb8078827f133c2b8413d8a3e0984128413784b21de209ac10f022a2f12099c409150904be1358271163103c605986bb01e104a610e852503c503be1c380ef0dd2039a054c0270151047e22f8459015d047616b811c81e30cf4078400d89860032054c013015103ce26380f28053173401440b9899602e465740cb8c6e032c4f140a9888202a424440ad89c60cbc056411d921615ec50a411b8862334207fc0ff140a0f1451c8355147503fe1e8891d140900fe01f80fe823332d45fb832d1901042e0c7819681ff021c059802c81fb111c5af8b4d089a2b8207cc891031903de2168b6a81eb060c0c3833715f503ce30384e281e307e426281730c9503a60098a0281c310c466f40dd898e01e205dc0bb028d035668e81870ca9032e1518a248193043c57040c5851208da003c00704c502be003824c8153001c0854097800e03fa04ac00708010246003836c811b001c3a24083800e17b2040c0071b2901fe00380d480fb001c5c64079800e10aa035c0071a0d00b6003802c80b316942e086070df61392029c5f7068d014667f80fa805721e40dd81b7036623c2014c5b71099008e0038310803f06a407d4017967200462178b30801b001c044842b0d66163c4554007800e0fbc1f58023002a14f40068059043210fc0f983930022109413884048023008c00683ef07d614f402c8219087e04b40ec81f307261afc1bc80951172236c46c8831112a0c241b78542801b008c1f783eb0a7a18cc314846d00a600342ab85511191003600386330c52014c23680150046003400f80170a92109400887cb069609bc1f087f0802f001c3178423084218a402685c7001a007c2d782e30bf200a423683ef07d614f400a87cf1192158c3f9838307c10046003862f084610843198629009a171c2d782e30bf2014c23680230a920f9c1c1833b00f61fc2006c0230c6611b43148053002e00a42e3804d06ca0c14008805105c615242ec800d0f9500a6236862f00460fbc1f5853d0756236a00fc6330c52014c236802307de0fac29e882f0a9220c2008c0230c6611b43148053002e0c1400840178892152442e40118b42001c319862900460fbc1f5853d00a611b404085e30c5e108c21085f9002a00ac00b801f005201442a4842507ce22d442e833b00fa0ef4008825b07121fc2028c5a1000e18cc314802307de0fac29e805308da020400a88b90892232405485250355003600386330c52008c1f783eb0a7a014c236808100a21204371800d19aa333c663808d0a7201fa02cc059004601ac2ac842911b101ae3e9854d0f9d016601183eb0f82220c214855510fe144c43d4053815e0162011c00700450146210848109f1008e3e48014801b0034250849511150036451848f111d001e06283ef002e007c1f5800d00a2043403c806b00a612cc00380830a7a024401188a30f8e356c45c4091802e007c04183eb0faa0e3c457869f11b5) (ReplayFast.packedGroup 6 0x19e03580810a3a0afc261858f0316019c2b080af0bd6036c65841f7801203d4261812700c601ac15f858f0102022406d8cb111be182c3dc4143848a0a6a05fc0f5001207cc0bd804d03ee050c05f831f07d217541e187868287130c19783170c4e050a0fbc3230c56050e2ea8786817f002406381b703e605ec04082f9018602fc0d7814303ee23ec4f584af13d907de071845908be1ee40ea81f102160a0444086f113b102fe00480c7036e07cc0bd8081018602fc02188810a2a061205fc17b017e0be40b18283023a116422f84e10f7207c40ab8115121e23fc1ac891083e718c43d741f1967a2bc41968b26801305fc0b480c302ce2cd40048b4316162d3c20c83d91326030c5858009022a2d3c20c80c711da06de190812a82cf10cc0b3413f832604fa061c0c3169903f60db876701f90496144825b055d01a60348124825701a4095412780d2049a0f7c06904590356034822a80af015c06a408f809a023a0cac19502e502a615f80a8819308740644005800a05ca0aac25902a907ae0a587a883cb1f440b941e3835e37ba0c7c18f02e504be09781cc808b01140e640b7816e05ca0f0c1af1bb5077e0d78d1482230bcc08840bb899e02ea0eec1931b6106be1108172813b027438f81ae83b7062c42d846483af146445540f1808603c20eac5150a5905ce0e6843102e5073e0bc8196839b097464c4171850a0282042c515068101ae042806a828302140a0400182e2000204cc099000102ee05d800082df05bc000415982b20002040c08100010426042810880e302140384053810a014a0e3c8150001047e042811e826704cc000405180a20002057c085015d03ee07d800081a303440004097810a025a0e1c463000104ee09d8000837312d400041b79bae00020d7ccff000106a66b9800083471bcc0004091810a0242046c0850119020e042808280ff021403f41a18ce600020cfc85f00010286050800080c30184000405f80be000203cc08500f1067614a800080af015c000402d810a00b20c9c19f000106060d1800082fb0684000409b8136000204ec09d0001018e031800082870dcc0d440c98a4a09ac4ec4095812a0324584411b82362d82089c1131865007e00f800082470bac61740dd810a18842f880dc8223000417582f7033a03ea073cc3b19b633344bf8b548147095c15b4095822a044c56b4025804a122c07e4025812a10d4051848b022e08bc073802481470004051848b0af205f40c981110246049c47641238002028c0c9811102fa15e42458127045e23bc25088f0822f200400040e78002018c07340258002133c09180d1033e194c3f7814703020ce4033818b004a121207ec1170fb6000408b80fd045e028c09380d50832247c1488142822f000411780a3169e049c58281171699042e130810b04a1032608a80c8810f084416a81fd010d06b648588f30376240a090c0010986018c02f809b0f0e13ec312812082c709cc0b1418586821afc6584067810a162c03340f58002028c06a4085810a0002035c06b01221392015c0f5005606140df81c111e900860a58020835323e425388fc814b16a42ef40118b1a16042324001814a000400841958442063c32181a6831715fc3b140bb833e02ea0b8c1a103c905be0d1861f09f9035606a818a82b3067c1628bf1027d048e04280788243115c658411789a6141c0b784471249039e231808502b2134440a40e18986163c431843d11550006218800081ab10bc06a40218312008206ac6cd153502e64858909092e243a054c027039e048c18040a5886e000204cc11706920f1c050403d8a0a2482002c41b0009000601e8000811f00fc26481ae807b10bc01e4081810a020203bc45908be1ee2000c001159100f60008ad2804b0bfc17d82f705d6014405c80070ccd00860e382b88033006c00780e6802300045cb4009800200240518acf08622e52004c0a915390006004842f032a000400880bd011e2d5c5a880a51aea2d2c01e8b52802f02f45824011801210bc0008017032a004400480bd00420a3438386590d2600643a08b3d06ea2c12010c0bd16ad005e0ca8001001202f44d68009017a05c400c801102420ac403b84eb051a35dc32c805b0ace14dc6ef80210f6606a2008c0e1013206b405e8011032a0a3400b8af3004a2be200bc0bd002e2c1406a8b4a802300643b38009017a004404c81ad03530a3405e81a9160e009458741a980120a3405e89950cb21a4c02d83750ace2d1c29c8b3e832b002405e80108133023c05281ad013200246ef8537017a06a40ca8d370021065605e801715e1042e28f8cca81330024000808f0032029439c84751bbe14dc0268249017a0dec28c88ab02ee06dc0ca8281053a15842b385f10bea1bb4085865b13fa27fc2788098836f13240268001035f05743dc4019803202f410941ad817a05c400441a98012064605e881c81c3002405e8190802f10bc0044001803202f4070808f0001002605e8b39017a2d545b9828d00122dbc0d48b5d16e2005c54f8ddf162214dc14b41ab8e8205aa0d4c0bd16aa2dc405e81a88013006405e8b6b16e603845b18b710012226c5ae41a991362dca000c00116c904262c584cd00e2042427c4071899a17c403c40678b1a15840384019886602f40b340099ad200640044025804a343a004c4771ad2)) (q (ReplayFast.packedGroup 6 0x1c13f80f503da02440318047003601ba004c00704fe0a046e0843101ea03ac086818f0081001e00980f5000e017400480110056014c08d81af128e015406a405381ea22cc327878b0c9a0e840f1843117f2197c0e78cd88057004c07a80c3005603d45a9841d12c50046004801301ea004406180530826258a029cdbd002303d4004805d000e004c01788b30c9a193c1d0878b1b8208142188bf50cbe073c6644009801210c4004805300ba001c46980f5018600cc385842f00222dba029c17300120174009805300ab018c0078007059e183c1d3405381ea04b444880d513b205540a688ce80130174003804d0012020426182d10b1e047c28c803983860042004c00909322fea004c0f5029a030c5a88b55164e062428283fd1696018c00483d1001e183c1d24009822a07340e4867d0d2604945ab4007800e00e40b5819100a6004c07a806700f6015400483e9030201c2033c0f5037a07040d9890b00ce272a03dc053002603d402a8009018e27a40384055942206d40df89c700ce240a01cc0f50026001c029895f00720154218815a80ab03d4009805312be00e44b380550862046202ac01301ea045421888e7039a0024033813d037624c201cc0c303e200ae20c8962800f014c00982e905ce00ac003829b007210c40b2895f12b6073402a84370512320a02accbf0722321201cc055000d00ae1748123007200ac18b8019077e0282038c071120223cc098890a80e306c40df89ca805700e409182e705d20bac009829b01ba068c243802b12521fe201cc12305ce0ba402980130f260c6c1ab88a5053603740d18039125101a621b80e680cf0404095406196a62d2c0f08b5680bf2d4c5a587fd16ad006e081811b0836006a02bc09705b9014603080571b4e200c18c81ee806f10c4061402985fe0bb4034815e804f0a24156868d0d1e1a1c1d08885018900960898bae80371054663401380f610c403d801b002603da00dc01b00f603d4019842f16722cb45b88b73016e07843238b5d00b621f40e1401b810e006c06180f5021605b4086810f0d12030200dc08701ea122c009801b16de1414539807b021605b40198419022a1c2c5ae8063004a2bec078812712410096245801300362dbc03d80330e162d74085816d08e6030402182cf02f203bc0d4401b80f603d45b8841b010e00cc0858b7303c22d742ad80c301fa079457d864100ea00ec0e780c08023020408485610c1e073c0088cb0802710bc03d400f82820262006c0f5000e133c0c9850101a2030c006813f037207740a380bb0f0e049c04a80130036009c0408117038e061c00784e10c161ee431180a4801f02043c38071196200440ed8029047e027c0b1862d03590036003800d02b2001c007824700f9003e00380d1099e064c280833f01f6030c01b8325001a00940d080d90142003c0d1807904861e5c0b1818a806f001c19f80c3001a009401b824300f900de00381930142003c06884cf0a0203ec08881a30166030c08b845701da0c7416681630239003600381930f0e2fc4040824702420282003c0f5000e07a40b380c3022a05fc0b48b3516862d3c1ec841911da264c004c0c7036d001e00380c3098603d4040858f001200340c38115006e036c22f845900be013403b810b0502240201bc00701ea030c0048187022a32c404180370102019c028808909860484035405183a209040b180508113030c48c8915091a128c48b891b015e0272033c10b0502014c028c90114162824065812b09460ca4506400d818603d40068115030d0036431800901020034028838b01a6037c031802d0276147407040518102130c2c7800910c6117c22c805f000e07cc028405f857a1ee43404051923223a448981c1030d00363d784c30c4a13e2004c0c301ea001c093817b012a1ebc0a280830116364c1a2891b1232125c48b40078012130c040858f00ce022402f82eb05e60bdc17d847f020e01443338143000e0034016860b02f6038c65840678012130c2c78081017e364c033808b19621ebc0bd80e501c602b403b809b011902b619581f1050203fc4e4408b8986188c27c40678012130c27c806701ea030c31284930102130c2c787af02f6022c0268076811707c4085828102ae045405c408980ce0024261808101ea02fc19580c30112022c0f8809d016a32c43d780ad02f6117c085828102ae03fc08a81d516921a8448640b58186002407a81f100ce02fc05284e102160a040ab81151216240c0e088e6814b042c140811c813b02944618cb08117002426186b3010202242c7832b0242022c0cf80e101420274141824102f6130c2c7808100ee32c430587b9008602d4016408980ce0024261808101ea0b9404486b301c205ec057c0810986163c17280771962030c057860b000e11f4066816305060472066c043059a0332057c4c30d660b942c7831d064e176c003818508b211f450381630506062a044c06701ea030c0f8841902160a040ab81151209019e004808101ea049c0578109019604ac16e808900ce364463c40679b26026c2618066819705f40828d928113002407a8127017e0b941948089019e036c06b8cb1019600b404d86250f0d032e0408173018609140e882410196058c0fb821b040d07de4ed84a313a9062e06180f90206274a057c00901ea049c0fb84c300c6) (q (ReplayFast.packedGroup 5 0x13400787411692231c22e855b0386018c07a8b3916de2dc457d83d9035e106c079801b003a2dcc0218139005a2cb405380070f1e214c33a81a50979003e002800d035211d40e185370ab6092421780f508622ce45b78ae716e22dcc08780b70c82191c337805b0572177457d808f165900265ae8b7101ea00cc004400d81ea10bc019843116e22d74004c1e116e500160b98009085e017407a8011001e0024002814900262d241ec8019001a2dc401a818f0cf6072a00cc4310011004e02e80f50022003c004800502f205dc0098641031e372a009c07508622b9c01d8afa802300dc004400f801203d402e8115006d002612b8b4d04ae017407a8005022a00240bc817715be2bc4018802116a2183c65884450532198c322818f16a5002602e80f5022a095c0e68b55167a0f640ca8b52800b00242188004800f0bec17e82e905ea067400f40058022003c07a8187018604540048419000a00644908999000e004c00d81d10086015c13d401b81ea233c07c812d01aa279200cc5050069004e217816a802303d4093800f030e030c08a8009083200f401a400984ae0024007c1970019002612b80f501862d440048af10992003c56f804f169606a403286c509c9003e002825716a20024578803f14c6013403b81748013095c06181870a0a06240108adf04ae2d5407a8187018604540028b53035e1074004807312420744021814f00ae09ec59e400981ea04dc09680d513e1001600280090ece008a004c005007e13240ed84e4800f05d419b809b007e132402680f5003601ac28e811e800b004c07a8005024e001c140800908620254061841912090026093815311ce04d40124007800a001c004818701862b7c5788021032e2d42004c007032e0124002826d01ea004c459864f0f16049c09a81990012183432f8bc480132fdc28288f0800f10c400281870186065c01a8c6300420632002c009000e03d4009800f085e2cb40028b72801f001c0498009800e030c07a8187022a004c0e68b55164e2d4c0d7802716ad001e00980f50862001c45984370ad1001e6e0843101ea00bc32683a1000e29e41028132800f001c13f8281059e03d4017864d0742002400885c5014e192468584310056003c10c81af01d2145461c8bf9010205343c78cd8801f19341d08009000e0a0413f82cf01ea00bc0088019001e171405886510d26004c6e08431039a010c0fc804d0082137c03c81d7007203d4077840300d101063d783a307a227a40b882aa8057013408f4011800e09fc02180f50022006c01581e700ad00ae003827f00860a04167804d0402074c08f401b85fe0bb40954011821a) (ReplayFast.packedGroup 4 0x80bd00062d52000c431000204a2001c2550003000c00081568007005c000c00700120764000800d00061f240e680f5035e10dc52e8a6115be2d44018810f000a2bc43b3803f167a0f640d381610d1e1a441d0878b03be07145a58183038613440d14005821e00c40fa82b901560f541ed83d90ce20e84330806d03d6169c0254003801a000400480070f9200143a08043118e073407a81af086e2cf45a88af107b2069c0a781890d1a002c3378b270f1e07440538003005a018c03040018012003c040800509863534042883f073a1174168858f000201340b7815d01521ee4140805100fd003e0068007000a156c07a843700bd003600380148013001c00a8437001a00142ad80f5000e0354004800f0336017a006c0f5000e004406a8009001e0734448800d0026006458c813716a21d9c1458af0803303d400380d50012003c008800d086e004e0038b5519b61d9c3068bfa802307340978b5504d2319a007c12d039a32ec1418b4901923182006c007000a054400380050e82127a004c34b008a0a0c0e680f51122035409680a313b1001e2178005000e052402680f5001a00a402c858d001e00fc3b381d70e9a070c004400f8f4a2b9c0a58afa801b001446381aa800f10c42178005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19213 : (runProg 6 (evenMask 217) (s19213,get4 s19213 0) p19213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h38 h70 h72 h80 h98 h104 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u128 (R u120 (R u104 Z2893 104) 120) 128)
  have u118 := (R u128 (R u120 (R u104 Z2899 104) 120) 128)
  have u116 := (R u128 (R u120 (R u104 Z2902 104) 120) 128)
  have u88 := (R u128 (R u120 (R u104 Z2905 104) 120) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s19213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4374,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,Z5431,Z933,Z933⟩,⟨Z1811,Z7378,Z1811,Z1811⟩,(R Z3181 u64 64)⟩,⟨⟨(R u72 Z184 72),(R Z4578 u100 100),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u118 118),(R (R Z6338 u80 80) u118 118),(R (R (R Z1145 u70 70) u88 88) u118 118),(R (R (R Z1145 u70 70) u88 88) u118 118)⟩,⟨Z2217,(R Z7590 u98 98),Z2217,Z2217⟩,Z3495⟩,⟨⟨(R u91 Z544 91),Z4954,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),(R (R (R Z6934 u70 70) u80 80) u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2434 u103 103),Z3863⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z5116,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1529,Z7088,Z1529,Z1529⟩,(R u121 Z2932 121),Z4182⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4424,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,(R Z5492 u112 112),Z1008,Z1008⟩,⟨(R u101 Z1898 101),(R (R Z7425 u80 80) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z3263 u119 119)⟩,⟨⟨(R Z352 u103 103),(R Z4622 u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1199 u88 88) u119 119),(R (R Z6789 u80 80) u116 116),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2234,(R Z7668 u88 88),Z2234,Z2234⟩,Z3574⟩,⟨⟨Z606,(R (R Z5014 u100 100) u112 112),Z606,Z606⟩,⟨(R u91 Z1426 91),(R (R Z6956 u70 70) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2545,Z4052⟩,⟨⟨Z768,(R Z5155 u100 100),Z768,Z768⟩,⟨Z1548,Z7177,Z1548,Z1548⟩,(R u57 Z2953 57),(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4488 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,(R Z5780 u100 100),Z1075,Z1075⟩,⟨(R u121 Z2106 121),(R (R Z7458 u80 80) u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3352⟩,⟨⟨Z471,(R Z4668 u112 112),Z471,Z471⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6879 u116 116) u119 119),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2275 u100 100) u112 112),Z7699,(R (R Z2275 u100 100) u112 112),(R (R Z2275 u100 100) u112 112)⟩,Z3642⟩,⟨⟨Z666,Z5070,Z666,Z666⟩,⟨Z1494,(R Z6985 u70 70),Z1494,Z1494⟩,(R Z2644 u116 116),Z4098⟩,⟨⟨Z793,Z5190,Z793,Z793⟩,⟨(R u91 Z1585 91),Z7242,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4276 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1103,(R (R Z6063 u70 70) u98 98),Z1103,Z1103⟩,⟨(R Z2164 u98 98),(R Z7512 u98 98),(R Z2164 u98 98),(R Z2164 u98 98)⟩,Z3415⟩,⟨⟨Z501,Z4724,Z501,Z501⟩,⟨(R u27 Z1365 27),(R Z6910 u70 70),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2374,Z7776,Z2374,Z2374⟩,Z3784⟩,⟨⟨Z683,Z5091,Z683,Z683⟩,⟨Z1511,(R (R Z7018 u70 70) u116 116),Z1511,Z1511⟩,(R (R Z2748 u118 118) u119 119),Z4140⟩,⟨⟨Z904,(R Z5333 u112 112),Z904,Z904⟩,⟨(R Z1630 u64 64),Z7313,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z3105,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4384 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z947 27),Z5445,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z1815 u100 100),(R (R Z7392 u116 116) u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R Z4588 u100 100),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1152,(R (R Z6557 u98 98) u118 118),Z1152,Z1152⟩,⟨Z2222,Z7613,Z2222,Z2222⟩,Z3524⟩,⟨⟨(R u91 Z557 91),Z4958,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),(R (R Z6939 u70 70) u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2456 u40 40) u64 64),Z3873⟩,⟨⟨Z728,(R Z5131 u112 112),Z728,Z728⟩,⟨Z1534,(R Z7111 u88 88),Z1534,Z1534⟩,(R u121 Z2939 121),Z4194⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4442 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z5545 u100 100),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1903 101),(R (R (R Z7431 u80 80) u88 88) u118 118),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u1 Z408 1),Z4632,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1212,(R Z6835 u116 116),Z1212,Z1212⟩,⟨Z2239,(R (R Z7675 u88 88) u118 118),Z2239,Z2239⟩,Z3593⟩,⟨⟨(R Z614 u80 80),(R Z5029 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u91 Z1430 91),(R Z6964 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2560,Z4062⟩,⟨⟨(R Z773 u80 80),Z5163,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1552,(R Z7185 u118 118),Z1552,Z1552⟩,(R u121 Z2973 121),Z4234⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4506,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1089,(R Z5796 u112 112),Z1089,Z1089⟩,⟨Z2130,(R Z7474 u80 80),Z2130,Z2130⟩,Z3372⟩,⟨⟨Z480,Z4676,Z480,Z480⟩,⟨Z1331,(R (R Z6891 u70 70) u98 98),Z1331,Z1331⟩,⟨(R u101 Z2311 101),(R Z7736 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3708⟩,⟨⟨Z671,Z5076,Z671,Z671⟩,⟨Z1499,(R (R Z6989 u70 70) u118 118),Z1499,Z1499⟩,Z2650,Z4110⟩,⟨⟨(R Z802 u8 8),Z5214,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1592 91),(R (R Z7254 u98 98) u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 (R u91 Z3038 91) 121),Z4290⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨Z1107,(R Z6076 u70 70),Z1107,Z1107⟩,⟨(R Z2169 u98 98),(R Z7549 u118 118),(R Z2169 u98 98),(R Z2169 u98 98)⟩,Z3434⟩,⟨⟨Z507,Z4909,Z507,Z507⟩,⟨(R u91 Z1380 91),(R (R Z6917 u70 70) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z7791 u116 116) u118 118),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3823⟩,⟨⟨Z687,Z5096,Z687,Z687⟩,⟨Z1515,(R (R Z7023 u70 70) u116 116),Z1515,Z1515⟩,(R (R (R Z2830 u39 39) u53 53) u56 56),Z4148⟩,⟨⟨Z911,(R Z5379 u100 100),Z911,Z911⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7337 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u121 Z3132 121),Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4394 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),(R Z5457 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1826,(R Z7405 u80 80),Z1826,Z1826⟩,Z3203⟩,⟨⟨Z317,Z4598,Z317,Z317⟩,⟨Z1162,(R Z6660 u116 116),Z1162,Z1162⟩,⟨Z2226,(R (R Z7633 u88 88) u98 98),Z2226,Z2226⟩,Z3548⟩,⟨⟨Z578,Z4964,Z578,Z578⟩,⟨(R u27 Z1402 27),(R (R (R Z6943 u70 70) u80 80) u118 118),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u57 Z2490 57),Z3879⟩,⟨⟨Z735,Z5137,Z735,Z735⟩,⟨Z1538,Z7121,Z1538,Z1538⟩,(R u121 Z2945 121),Z4208⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,(R Z5570 u112 112),Z1042,Z1042⟩,⟨(R u38 (R u37 Z1912 37) 38),(R (R Z7441 u80 80) u118 118),(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u65 Z434 65),Z4648,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6850,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2243,(R (R (R Z7685 u88 88) u118 118) u119 119),Z2243,Z2243⟩,Z3603⟩,⟨⟨Z621,Z5058,Z621,Z621⟩,⟨Z1469,(R (R (R Z6972 u70 70) u88 88) u98 98),Z1469,Z1469⟩,(R (R Z2591 u98 98) u116 116),Z4080⟩,⟨⟨Z778,(R Z5172 u112 112),Z778,Z778⟩,⟨(R u27 Z1559 27),(R Z7195 u80 80),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2977 121),Z4248⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4520,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1094,(R Z5841 u112 112),Z1094,Z1094⟩,⟨Z2140,(R (R (R Z7484 u80 80) u116 116) u119 119),Z2140,Z2140⟩,Z3378⟩,⟨⟨Z488,Z4688,Z488,Z488⟩,⟨Z1351,(R (R Z6897 u70 70) u116 116),Z1351,Z1351⟩,⟨(R u101 Z2322 101),(R (R Z7750 u98 98) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3722⟩,⟨⟨Z675,Z5082,Z675,Z675⟩,⟨Z1503,(R (R Z6996 u70 70) u98 98),Z1503,Z1503⟩,Z2657,Z4120⟩,⟨⟨(R u65 Z862 65),(R Z5271 u100 100),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1606,(R Z7280 u118 118),Z1606,Z1606⟩,(R Z3074 u64 64),Z4302⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4556 u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1111,(R (R Z6090 u70 70) u118 118),Z1111,Z1111⟩,⟨Z2195,(R Z7571 u88 88),Z2195,Z2195⟩,Z3445⟩,⟨⟨Z511,(R Z4914 u112 112),Z511,Z511⟩,⟨(R u91 Z1384 91),(R (R Z6922 u70 70) u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,(R (R Z7827 u116 116) u118 118),Z2392,Z2392⟩,Z3835⟩,⟨⟨Z691,Z5103,Z691,Z691⟩,⟨Z1519,(R (R (R Z7031 u70 70) u116 116) u118 118),Z1519,Z1519⟩,(R u57 Z2918 57),Z4156⟩,⟨⟨Z920,(R Z5397 u112 112),Z920,Z920⟩,⟨(R u38 Z1723 38),Z7347,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u121 Z3142 121),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4410,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5479,Z989,Z989⟩,⟨Z1833,(R (R Z7413 u80 80) u98 98),Z1833,Z1833⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4612,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1195 u88 88),(R (R Z6719 u70 70) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2230,(R (R (R Z7649 u88 88) u98 98) u118 118),Z2230,Z2230⟩,Z3566⟩,⟨⟨Z588,(R Z4995 u112 112),Z588,Z588⟩,⟨(R u91 Z1422 91),(R (R Z6949 u70 70) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2525 121),Z3883⟩,⟨⟨Z745,(R (R Z5150 u100 100) u112 112),Z745,Z745⟩,⟨Z1543,Z7152,Z1543,Z1543⟩,(R u57 Z2949 57),(R Z4216 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4472,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5606,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2064,(R (R (R Z7449 u80 80) u98 98) u116 116),Z2064,Z2064⟩,Z3326⟩,⟨⟨(R u65 Z447 65),(R Z4656 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6865 u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2265,(R Z7692 u98 98),Z2265,Z2265⟩,Z3616⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z5064,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1481,(R (R (R Z6979 u70 70) u88 88) u118 118),Z1481,Z1481⟩,Z2600,Z4090⟩,⟨⟨Z784,Z5180,Z784,Z784⟩,⟨(R u27 Z1571 27),(R Z7205 u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2981 121),Z4258⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4528 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1098,(R (R Z6044 u70 70) u80 80),Z1098,Z1098⟩,⟨Z2150,(R Z7499 u119 119),Z2150,Z2150⟩,Z3388⟩,⟨⟨Z497,Z4700,Z497,Z497⟩,⟨Z1355,(R Z6904 u70 70),Z1355,Z1355⟩,⟨(R u38 Z2343 38),(R (R Z7759 u98 98) u116 116),(R u38 Z2343 38),(R u38 Z2343 38)⟩,Z3760⟩,⟨⟨Z679,Z5087,Z679,Z679⟩,⟨Z1507,(R Z7002 u70 70),Z1507,Z1507⟩,Z2667,Z4130⟩,⟨⟨Z883,Z5321,Z883,Z883⟩,⟨Z1620,(R (R Z7297 u80 80) u98 98),Z1620,Z1620⟩,(R u128 Z3090 128),Z4320⟩⟩,⟨⟨⟨Z175,(R Z4566 u100 100),Z175,Z175⟩,⟨Z1115,(R (R Z6312 u80 80) u98 98),Z1115,Z1115⟩,⟨Z2203,(R (R Z7575 u88 88) u118 118),Z2203,Z2203⟩,Z3469⟩,⟨⟨(R u27 Z524 27),(R Z4942 u100 100),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1389 91),(R (R Z6928 u70 70) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2429 u103 103) u112 112),Z3859⟩,⟨⟨Z716,Z5112,Z716,Z716⟩,⟨Z1525,Z7061,Z1525,Z1525⟩,(R u57 Z2928 57),Z4166⟩,⟨⟨Z929,Z5405,Z929,Z929⟩,⟨Z1773,(R (R Z7358 u98 98) u116 116),Z1773,Z1773⟩,Z3155,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4378,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,Z5432,Z934,Z934⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z7380 u118 118),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z191 u100 100),(R Z4580 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u118 118),(R (R Z6340 u80 80) u118 118),(R (R (R Z1147 u70 70) u88 88) u118 118),(R (R (R Z1147 u70 70) u88 88) u118 118)⟩,⟨Z2219,(R (R Z7594 u98 98) u118 118),Z2219,Z2219⟩,Z3512⟩,⟨⟨(R u91 Z546 91),Z4955,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1394,(R (R Z6935 u70 70) u80 80),Z1394,Z1394⟩,Z2439,Z3864⟩,⟨⟨Z724,Z5127,Z724,Z724⟩,⟨Z1531,(R Z7093 u119 119),Z1531,Z1531⟩,(R u121 Z2933 121),Z4184⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4428,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1011,(R Z5493 u112 112),Z1011,Z1011⟩,⟨(R u101 Z1899 101),(R (R Z7427 u80 80) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u128 Z3291 128)⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4624 u112 112),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1202,Z6809,Z1202,Z1202⟩,⟨Z2235,(R (R Z7669 u88 88) u116 116),Z2235,Z2235⟩,Z3575⟩,⟨⟨Z607,Z5021,Z607,Z607⟩,⟨(R u91 Z1427 91),(R (R Z6959 u70 70) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2553,Z4054⟩,⟨⟨Z770,(R Z5158 u112 112),Z770,Z770⟩,⟨Z1549,(R Z7178 u98 98),Z1549,Z1549⟩,(R u57 Z2954 57),(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4490,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R Z5786 u100 100),Z1077,Z1077⟩,⟨Z2112,(R Z7468 u80 80),Z2112,Z2112⟩,Z3353⟩,⟨⟨Z472,(R Z4670 u112 112),Z472,Z472⟩,⟨Z1307,(R (R Z6886 u70 70) u80 80),Z1307,Z1307⟩,⟨(R u101 Z2304 101),Z7712,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3645⟩,⟨⟨Z668,Z5071,Z668,Z668⟩,⟨Z1495,(R Z6986 u70 70),Z1495,Z1495⟩,(R (R Z2645 u116 116) u119 119),Z4100⟩,⟨⟨Z796,Z5191,Z796,Z796⟩,⟨(R u91 Z1586 91),(R Z7245 u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 (R u27 Z3014 27) 57),Z4280⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4542,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1104,(R (R Z6064 u70 70) u98 98),Z1104,Z1104⟩,⟨(R Z2165 u98 98),(R Z7519 u118 118),(R Z2165 u98 98),(R Z2165 u98 98)⟩,Z3417⟩,⟨⟨Z503,Z4728,Z503,Z503⟩,⟨(R u27 Z1377 27),(R Z6911 u70 70),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2376 u102 102) u112 112),(R Z7778 u116 116),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,Z3799⟩,⟨⟨Z684,(R Z5092 u100 100),Z684,Z684⟩,⟨Z1512,(R (R Z7019 u70 70) u118 118),Z1512,Z1512⟩,Z2771,Z4142⟩,⟨⟨Z906,(R Z5366 u112 112),Z906,Z906⟩,⟨(R Z1631 u64 64),(R Z7317 u118 118),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u57 Z3106 57),(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4386,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),(R Z5447 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1820,(R Z7398 u80 80),Z1820,Z1820⟩,(R u128 Z3196 128)⟩,⟨⟨(R u38 Z267 38),Z4592,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1155,(R (R Z6558 u98 98) u118 118),Z1155,Z1155⟩,⟨Z2223,(R Z7614 u116 116),Z2223,Z2223⟩,Z3545⟩,⟨⟨(R u91 Z558 91),(R Z4959 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1399 27),(R (R Z6940 u70 70) u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2458 u64 64),Z3874⟩,⟨⟨Z729,Z5132,Z729,Z729⟩,⟨Z1535,(R Z7112 u88 88),Z1535,Z1535⟩,(R u121 Z2940 121),Z4198⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4444 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5552 u112 112),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z7434 u80 80) u98 98),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u128 Z3297 128)⟩,⟨⟨(R u1 Z411 1),Z4638,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1222 u8 8),(R Z6842 u98 98),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2240,(R (R Z7680 u88 88) u119 119),Z2240,Z2240⟩,Z3596⟩,⟨⟨(R Z616 u80 80),Z5033,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1447,(R Z6965 u70 70),Z1447,Z1447⟩,Z2565,Z4066⟩,⟨⟨(R Z774 u80 80),Z5164,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,(R (R Z7190 u80 80) u88 88),Z1553,Z1553⟩,(R u121 Z2974 121),Z4242⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4508,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1091,(R Z5799 u112 112),Z1091,Z1091⟩,⟨Z2132,(R (R Z7475 u80 80) u116 116),Z2132,Z2132⟩,Z3373⟩,⟨⟨Z481,Z4682,Z481,Z481⟩,⟨Z1344,(R Z6892 u70 70),Z1344,Z1344⟩,⟨(R u101 Z2313 101),(R (R Z7737 u98 98) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3713⟩,⟨⟨Z672,(R Z5078 u100 100),Z672,Z672⟩,⟨Z1500,(R (R Z6992 u70 70) u98 98),Z1500,Z1500⟩,Z2651,Z4112⟩,⟨⟨(R Z803 u8 8),(R Z5215 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1596 91),Z7272,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 (R u91 Z3040 91) 121),Z4292⟩⟩,⟨⟨⟨Z161,Z4550,Z161,Z161⟩,⟨Z1108,(R Z6080 u70 70),Z1108,Z1108⟩,⟨Z2170,(R Z7554 u118 118),Z2170,Z2170⟩,Z3439⟩,⟨⟨Z508,Z4910,Z508,Z508⟩,⟨(R u91 Z1381 91),(R Z6918 u70 70),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R (R Z7792 u116 116) u119 119),Z2382,Z2382⟩,Z3824⟩,⟨⟨Z688,Z5099,Z688,Z688⟩,⟨Z1516,(R (R Z7024 u70 70) u118 118),Z1516,Z1516⟩,(R u57 Z2914 57),(R Z4150 u100 100)⟩,⟨⟨Z914,(R Z5383 u112 112),Z914,Z914⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7338 u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z3136 121),(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4396 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),Z5462,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1827,(R (R Z7407 u80 80) u116 116),Z1827,Z1827⟩,(R Z3209 u118 118)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4600,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1164,(R Z6664 u118 118),Z1164,Z1164⟩,⟨Z2227,(R (R Z7640 u88 88) u118 118),Z2227,Z2227⟩,Z3550⟩,⟨⟨Z580,Z4991,Z580,Z580⟩,⟨(R u27 Z1403 27),(R Z6946 u70 70),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2516 121),Z3880⟩,⟨⟨Z737,(R Z5138 u100 100),Z737,Z737⟩,⟨Z1539,(R Z7130 u98 98),Z1539,Z1539⟩,Z2946,Z4210⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,(R Z5571 u112 112),Z1044,Z1044⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z7446 u80 80) u98 98),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R u65 Z437 65),(R Z4650 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6851,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2252,(R Z7688 u98 98),Z2252,Z2252⟩,Z3613⟩,⟨⟨Z630,Z5059,Z630,Z630⟩,⟨Z1470,(R (R Z6975 u70 70) u88 88),Z1470,Z1470⟩,(R (R Z2592 u98 98) u118 118),(R Z4082 u100 100)⟩,⟨⟨Z780,(R Z5175 u112 112),Z780,Z780⟩,⟨(R u27 Z1560 27),(R Z7196 u80 80),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2978 121),Z4250⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4522,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5854,Z1095,Z1095⟩,⟨Z2143,(R Z7489 u88 88),Z2143,Z2143⟩,Z3382⟩,⟨⟨Z489,Z4690,Z489,Z489⟩,⟨Z1352,(R (R Z6898 u70 70) u118 118),Z1352,Z1352⟩,⟨Z2329,(R (R Z7751 u98 98) u118 118),Z2329,Z2329⟩,Z3754⟩,⟨⟨Z676,Z5083,Z676,Z676⟩,⟨Z1504,(R (R (R Z6997 u70 70) u98 98) u116 116),Z1504,Z1504⟩,Z2661,Z4122⟩,⟨⟨(R u65 Z866 65),(R Z5317 u100 100),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1608,(R Z7293 u80 80),Z1608,Z1608⟩,(R Z3075 u64 64),Z4304⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4560 u100 100),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1112,(R (R Z6092 u70 70) u118 118),Z1112,Z1112⟩,⟨Z2197,(R Z7572 u88 88),Z2197,Z2197⟩,Z3446⟩,⟨⟨Z512,Z4922,Z512,Z512⟩,⟨(R u91 Z1385 91),(R Z6923 u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,(R Z7833 u116 116),Z2401,Z2401⟩,Z3837⟩,⟨⟨Z703,Z5106,Z703,Z703⟩,⟨Z1520,(R (R (R Z7034 u70 70) u118 118) u119 119),Z1520,Z1520⟩,(R u57 Z2921 57),Z4160⟩,⟨⟨Z922,(R Z5400 u112 112),Z922,Z922⟩,⟨Z1726,(R Z7350 u118 118),Z1726,Z1726⟩,(R u121 Z3144 121),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,(R Z5481 u112 112),Z1001,Z1001⟩,⟨Z1834,(R Z7416 u80 80),Z1834,Z1834⟩,(R u128 Z3240 128)⟩,⟨⟨(R u72 Z331 72),Z4614,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1196 u88 88) u119 119),(R (R Z6721 u70 70) u98 98),(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨Z2231,(R (R (R Z7650 u88 88) u98 98) u119 119),Z2231,Z2231⟩,Z3569⟩,⟨⟨Z589,Z4999,Z589,Z589⟩,⟨(R u91 Z1423 91),(R Z6952 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2529 121),Z3885⟩,⟨⟨Z748,(R Z5151 u100 100),Z748,Z748⟩,⟨Z1544,Z7153,Z1544,Z1544⟩,(R u57 Z2950 57),Z4220⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4476 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5661,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u57 Z2067 57),(R (R (R Z7450 u80 80) u98 98) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3339⟩,⟨⟨(R u65 Z450 65),(R Z4662 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6870 u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2270 u100 100) u112 112),(R (R Z7693 u98 98) u116 116),(R (R Z2270 u100 100) u112 112),(R (R Z2270 u100 100) u112 112)⟩,Z3619⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z5065,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1482,(R (R (R Z6980 u70 70) u88 88) u119 119),Z1482,Z1482⟩,Z2616,Z4092⟩,⟨⟨Z787,Z5181,Z787,Z787⟩,⟨(R u27 Z1572 27),Z7220,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2982 121),Z4264⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4530,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1099,(R Z6048 u70 70),Z1099,Z1099⟩,⟨Z2155,(R Z7501 u88 88),Z2155,Z2155⟩,Z3390⟩,⟨⟨Z498,Z4704,Z498,Z498⟩,⟨Z1356,(R (R Z6905 u70 70) u88 88),Z1356,Z1356⟩,⟨Z2345,(R (R Z7760 u98 98) u118 118),Z2345,Z2345⟩,Z3762⟩,⟨⟨Z680,Z5088,Z680,Z680⟩,⟨Z1508,(R (R Z7005 u70 70) u116 116),Z1508,Z1508⟩,(R Z2670 u56 56),Z4132⟩,⟨⟨Z896,Z5324,Z896,Z896⟩,⟨Z1623,(R Z7300 u80 80),Z1623,Z1623⟩,(R u128 Z3091 128),Z4322⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4568 u100 100),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1126,(R Z6323 u80 80),Z1126,Z1126⟩,⟨Z2205,Z7581,Z2205,Z2205⟩,Z3472⟩,⟨⟨(R u27 Z529 27),Z4943,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1390 91),(R (R Z6929 u70 70) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2430 u103 103) u112 112),Z3860⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z5113,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1526,(R (R Z7072 u80 80) u98 98),Z1526,Z1526⟩,(R u57 Z2929 57),Z4168⟩,⟨⟨Z930,Z5409,Z930,Z930⟩,⟨Z1775,(R (R Z7359 u98 98) u118 118),Z1775,Z1775⟩,Z3158,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4380,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z5441,Z935,Z935⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7381 u119 119),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4582 u100 100),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1148,(R Z6536 u98 98),Z1148,Z1148⟩,⟨Z2220,(R (R Z7595 u98 98) u119 119),Z2220,Z2220⟩,Z3517⟩,⟨⟨(R u91 Z548 91),(R Z4956 u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),(R (R (R Z6936 u70 70) u80 80) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2442,Z3866⟩,⟨⟨Z725,(R Z5128 u100 100),Z725,Z725⟩,⟨Z1532,Z7100,Z1532,Z1532⟩,(R u121 Z2937 121),Z4188⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4432 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R Z5535 u112 112),Z1018,Z1018⟩,⟨(R u101 Z1901 101),(R (R Z7428 u80 80) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),Z4626,(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨Z1203,(R Z6814 u116 116),Z1203,Z1203⟩,⟨Z2236,(R (R Z7671 u88 88) u119 119),Z2236,Z2236⟩,Z3579⟩,⟨⟨(R Z612 u80 80),(R Z5022 u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1428 91),(R Z6960 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2554,Z4056⟩,⟨⟨(R Z771 u80 80),Z5159,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1550,Z7181,Z1550,Z1550⟩,(R u57 Z2955 57),Z4230⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z4492,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1081,(R Z5789 u112 112),Z1081,Z1081⟩,⟨Z2117,(R Z7469 u80 80),Z2117,Z2117⟩,Z3355⟩,⟨⟨Z475,(R Z4672 u112 112),Z475,Z475⟩,⟨Z1329,(R Z6888 u70 70),Z1329,Z1329⟩,⟨(R u101 Z2307 101),(R Z7715 u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3647⟩,⟨⟨Z669,Z5072,Z669,Z669⟩,⟨Z1496,(R Z6987 u70 70),Z1496,Z1496⟩,(R Z2646 u119 119),Z4102⟩,⟨⟨(R Z798 u8 8),Z5192,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),(R Z7250 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4544,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1105,(R Z6073 u70 70),Z1105,Z1105⟩,⟨(R Z2167 u98 98),(R (R Z7527 u98 98) u116 116),(R Z2167 u98 98),(R Z2167 u98 98)⟩,Z3432⟩,⟨⟨Z504,Z4904,Z504,Z504⟩,⟨(R u91 Z1378 91),(R (R Z6913 u70 70) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2377 u102 102) u112 112),(R Z7783 u116 116),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,Z3818⟩,⟨⟨Z685,Z5093,Z685,Z685⟩,⟨Z1513,(R (R Z7020 u70 70) u119 119),Z1513,Z1513⟩,Z2824,Z4144⟩,⟨⟨Z908,(R Z5376 u100 100),Z908,Z908⟩,⟨(R Z1632 u64 64),Z7325,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u57 Z3112 57),Z4334⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4388,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u91 Z967 91),Z5451,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1821,(R (R Z7401 u80 80) u98 98),Z1821,Z1821⟩,(R u128 Z3197 128)⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R Z4594 u112 112),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1158,(R (R Z6559 u98 98) u118 118),Z1158,Z1158⟩,⟨Z2224,(R Z7615 u118 118),Z2224,Z2224⟩,Z3546⟩,⟨⟨Z565,Z4960,Z565,Z565⟩,⟨(R u27 Z1400 27),(R (R Z6941 u70 70) u80 80),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2460 u40 40) u64 64),Z3875⟩,⟨⟨Z731,Z5135,Z731,Z731⟩,⟨Z1536,(R Z7113 u88 88),Z1536,Z1536⟩,(R u121 Z2942 121),Z4204⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4446,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z5566 u112 112),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u38 (R u37 Z1910 37) 38),(R Z7437 u80 80),(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u1 Z417 1),Z4640,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6845 u98 98) u118 118),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2241,(R (R (R Z7682 u88 88) u116 116) u118 118),Z2241,Z2241⟩,Z3598⟩,⟨⟨(R Z617 u80 80),(R Z5039 u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1455,(R (R Z6968 u70 70) u118 118),Z1455,Z1455⟩,(R (R (R Z2588 u98 98) u116 116) u118 118),Z4068⟩,⟨⟨(R Z775 u80 80),(R Z5165 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1554 27),(R Z7191 u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2975 121),Z4244⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4514 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1092,Z5805,Z1092,Z1092⟩,⟨Z2135,(R (R Z7476 u80 80) u118 118),Z2135,Z2135⟩,Z3375⟩,⟨⟨Z485,Z4684,Z485,Z485⟩,⟨Z1347,(R Z6894 u70 70),Z1347,Z1347⟩,⟨(R u101 Z2316 101),(R (R Z7738 u98 98) u118 118),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3716⟩,⟨⟨Z673,Z5079,Z673,Z673⟩,⟨Z1501,(R (R Z6994 u70 70) u98 98),Z1501,Z1501⟩,Z2655,Z4114⟩,⟨⟨(R u1 Z836 1),Z5221,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1597 91),Z7278,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 (R u91 Z3041 91) 121),Z4294⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4552,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1109,(R Z6084 u70 70),Z1109,Z1109⟩,⟨Z2175,(R Z7567 u88 88),Z2175,Z2175⟩,Z3441⟩,⟨⟨Z509,(R Z4911 u100 100),Z509,Z509⟩,⟨(R u91 Z1382 91),(R (R Z6920 u70 70) u88 88),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R Z7819 u116 116),Z2388,Z2388⟩,Z3825⟩,⟨⟨Z689,Z5100,Z689,Z689⟩,⟨Z1517,(R (R Z7027 u70 70) u116 116),Z1517,Z1517⟩,(R u57 Z2915 57),(R Z4152 u100 100)⟩,⟨⟨Z916,Z5387,Z916,Z916⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7343 u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z3137 121),(R Z4344 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4398,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),(R Z5474 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1828,(R (R Z7408 u80 80) u118 118),Z1828,Z1828⟩,Z3211⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4604,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1186,(R (R Z6692 u116 116) u118 118),Z1186,Z1186⟩,⟨Z2228,(R (R Z7643 u88 88) u98 98),Z2228,Z2228⟩,Z3563⟩,⟨⟨Z583,Z4993,Z583,Z583⟩,⟨(R u27 Z1404 27),(R (R Z6947 u70 70) u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2519 121),Z3881⟩,⟨⟨Z738,(R Z5141 u112 112),Z738,Z738⟩,⟨Z1540,(R Z7131 u98 98),Z1540,Z1540⟩,(R u57 Z2947 57),Z4212⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1063 u5 5),Z5587,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z7447 u80 80) u98 98),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,(R u128 (R Z3313 u112 112) 128)⟩,⟨⟨(R u65 Z441 65),(R Z4652 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6852 u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2253,(R Z7690 u98 98),Z2253,Z2253⟩,Z3614⟩,⟨⟨(R Z639 u5 5),Z5062,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1473,(R (R Z6976 u70 70) u88 88),Z1473,Z1473⟩,(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z4084 u100 100)⟩,⟨⟨Z781,(R Z5176 u112 112),Z781,Z781⟩,⟨(R u27 Z1566 27),(R (R Z7198 u80 80) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2979 121),Z4252⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4524,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1096,(R Z6032 u70 70),Z1096,Z1096⟩,⟨Z2144,Z7495,Z2144,Z2144⟩,Z3384⟩,⟨⟨Z491,Z4692,Z491,Z491⟩,⟨Z1353,(R Z6901 u70 70),Z1353,Z1353⟩,⟨Z2341,(R (R Z7752 u98 98) u119 119),Z2341,Z2341⟩,Z3756⟩,⟨⟨Z677,Z5085,Z677,Z677⟩,⟨Z1505,(R (R (R Z6998 u70 70) u98 98) u118 118),Z1505,Z1505⟩,Z2662,Z4126⟩,⟨⟨(R u65 Z868 65),Z5318,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1614,(R (R Z7295 u80 80) u88 88),Z1614,Z1614⟩,Z3076,Z4308⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4562 u100 100) u112 112),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1113,Z6212,Z1113,Z1113⟩,⟨Z2198,(R Z7573 u88 88),Z2198,Z2198⟩,Z3447⟩,⟨⟨(R u27 Z518 27),Z4926,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),(R Z6925 u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z7837 u116 116) u118 118),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3854⟩,⟨⟨Z704,(R Z5108 u112 112),Z704,Z704⟩,⟨Z1521,Z7046,Z1521,Z1521⟩,(R u57 Z2924 57),(R Z4162 u112 112)⟩,⟨⟨Z924,(R Z5401 u112 112),Z924,Z924⟩,⟨Z1728,(R Z7353 u98 98),Z1728,Z1728⟩,(R u121 Z3149 121),Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4414,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z5487,Z1002,Z1002⟩,⟨Z1838,(R (R Z7420 u80 80) u118 118),Z1838,Z1838⟩,(R u128 Z3241 128)⟩,⟨⟨(R u72 Z334 72),Z4616,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1197 u88 88) u119 119),(R Z6725 u70 70),(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨Z2232,(R Z7653 u88 88),Z2232,Z2232⟩,Z3570⟩,⟨⟨Z590,(R Z5005 u112 112),Z590,Z590⟩,⟨(R u91 Z1424 91),(R Z6953 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2532 121),Z3886⟩,⟨⟨Z761,(R Z5152 u100 100),Z761,Z761⟩,⟨Z1545,(R Z7159 u116 116),Z1545,Z1545⟩,(R u57 Z2951 57),Z4222⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4480,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R Z5774 u100 100),Z1070,Z1070⟩,⟨(R u121 Z2093 121),(R Z7455 u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3341⟩,⟨⟨Z455,(R Z4664 u112 112),Z455,Z455⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6874 u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2271 u100 100) u112 112),(R (R Z7694 u98 98) u118 118),(R (R Z2271 u100 100) u112 112),(R (R Z2271 u100 100) u112 112)⟩,Z3620⟩,⟨⟨Z647,(R Z5066 u112 112),Z647,Z647⟩,⟨Z1483,(R (R Z6982 u70 70) u98 98),Z1483,Z1483⟩,(R (R Z2641 u116 116) u119 119),(R Z4094 u112 112)⟩,⟨⟨Z789,Z5182,Z789,Z789⟩,⟨(R u91 Z1580 91),(R Z7232 u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2998,Z4272⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4532,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,(R (R Z6061 u70 70) u98 98),Z1101,Z1101⟩,⟨Z2156,(R Z7506 u88 88),Z2156,Z2156⟩,Z3412⟩,⟨⟨Z499,Z4708,Z499,Z499⟩,⟨Z1357,(R Z6906 u70 70),Z1357,Z1357⟩,⟨Z2348,(R (R (R Z7763 u98 98) u116 116) u118 118),Z2348,Z2348⟩,Z3763⟩,⟨⟨Z681,Z5089,Z681,Z681⟩,⟨Z1509,(R (R Z7006 u70 70) u118 118),Z1509,Z1509⟩,(R u101 Z2745 101),Z4134⟩,⟨⟨Z898,Z5325,Z898,Z898⟩,⟨(R Z1628 u64 64),(R Z7301 u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u128 Z3097 128),Z4324⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4570 u100 100),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z6328 u80 80),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2207,(R Z7585 u118 118),Z2207,Z2207⟩,Z3473⟩,⟨⟨(R u27 Z531 27),Z4949,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),(R (R Z6932 u70 70) u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2432 u103 103) u112 112),Z3861⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z5114,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1527,(R Z7075 u80 80),Z1527,Z1527⟩,(R u121 Z2930 121),Z4178⟩,⟨⟨Z931,(R Z5424 u112 112),Z931,Z931⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7360 u98 98) u119 119),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z3178,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4382 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),Z5443,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z7385 u118 118),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4584 u100 100),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1151,(R (R Z6556 u98 98) u116 116),Z1151,Z1151⟩,⟨Z2221,(R Z7601 u116 116),Z2221,Z2221⟩,Z3519⟩,⟨⟨(R u91 Z554 91),Z4957,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),(R (R Z6937 u70 70) u80 80),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2448,Z3868⟩,⟨⟨Z726,Z5129,Z726,Z726⟩,⟨Z1533,(R Z7104 u118 118),Z1533,Z1533⟩,(R u121 Z2938 121),Z4190⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1036 u88 88),(R (R Z5544 u100 100) u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1902 101),(R (R (R Z7430 u80 80) u88 88) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u128 Z3294 128)⟩,⟨⟨Z406,Z4628,Z406,Z406⟩,⟨Z1206,(R (R Z6825 u88 88) u116 116),Z1206,Z1206⟩,⟨Z2237,(R (R Z7674 u88 88) u116 116),Z2237,Z2237⟩,Z3589⟩,⟨⟨(R Z613 u80 80),Z5026,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u91 Z1429 91),(R (R Z6961 u70 70) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2557,Z4060⟩,⟨⟨(R Z772 u80 80),Z5162,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1551,Z7182,Z1551,Z1551⟩,(R u57 Z2956 57),Z4232⟩⟩,⟨⟨⟨Z88,Z4504,Z88,Z88⟩,⟨Z1083,Z5793,Z1083,Z1083⟩,⟨Z2128,(R (R Z7471 u80 80) u118 118),Z2128,Z2128⟩,Z3357⟩,⟨⟨Z478,Z4674,Z478,Z478⟩,⟨Z1330,(R (R Z6889 u70 70) u88 88),Z1330,Z1330⟩,⟨(R u101 Z2310 101),(R Z7734 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3656⟩,⟨⟨Z670,Z5073,Z670,Z670⟩,⟨Z1498,(R (R Z6988 u70 70) u116 116),Z1498,Z1498⟩,Z2649,Z4104⟩,⟨⟨(R Z799 u8 8),Z5211,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),(R Z7251 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1106,(R Z6075 u70 70),Z1106,Z1106⟩,⟨(R Z2168 u98 98),(R (R Z7528 u98 98) u118 118),(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3433⟩,⟨⟨Z506,Z4906,Z506,Z506⟩,⟨(R u91 Z1379 91),(R (R Z6914 u70 70) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2379 u102 102) u112 112),(R Z7787 u116 116),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,Z3820⟩,⟨⟨Z686,(R Z5095 u112 112),Z686,Z686⟩,⟨Z1514,(R Z7022 u70 70),Z1514,Z1514⟩,(R (R (R Z2829 u39 39) u53 53) u56 56),Z4146⟩,⟨⟨Z910,(R Z5377 u100 100),Z910,Z910⟩,⟨(R u128 Z1636 128),(R Z7336 u88 88),(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u57 Z3118 57),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4392,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z5452,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1822,(R Z7404 u80 80),Z1822,Z1822⟩,(R u128 Z3200 128)⟩,⟨⟨Z300,(R Z4596 u112 112),Z300,Z300⟩,⟨Z1160,(R (R Z6560 u98 98) u118 118),Z1160,Z1160⟩,⟨Z2225,(R Z7620 u118 118),Z2225,Z2225⟩,Z3547⟩,⟨⟨Z576,Z4963,Z576,Z576⟩,⟨(R u27 Z1401 27),(R (R (R Z6942 u70 70) u80 80) u116 116),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2461 u40 40) u64 64),Z3876⟩,⟨⟨Z733,Z5136,Z733,Z733⟩,⟨Z1537,(R (R Z7114 u88 88) u116 116),Z1537,Z1537⟩,(R u121 Z2943 121),Z4206⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4448,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z5569 u112 112),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u38 (R u37 Z1911 37) 38),(R Z7438 u80 80),(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u1 Z424 1),Z4644,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6849,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2242,(R (R (R Z7683 u88 88) u116 116) u119 119),Z2242,Z2242⟩,Z3602⟩,⟨⟨Z618,Z5057,Z618,Z618⟩,⟨Z1461,(R (R Z6971 u70 70) u88 88),Z1461,Z1461⟩,(R (R (R Z2590 u98 98) u116 116) u118 118),Z4078⟩,⟨⟨Z776,Z5171,Z776,Z776⟩,⟨(R u27 Z1558 27),(R (R Z7192 u80 80) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2976 121),Z4246⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4516 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1093,(R Z5820 u112 112),Z1093,Z1093⟩,⟨Z2138,(R (R (R Z7483 u80 80) u116 116) u118 118),Z2138,Z2138⟩,Z3376⟩,⟨⟨Z486,Z4686,Z486,Z486⟩,⟨Z1350,(R Z6895 u70 70),Z1350,Z1350⟩,⟨(R u101 Z2317 101),(R Z7749 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3719⟩,⟨⟨Z674,(R Z5081 u112 112),Z674,Z674⟩,⟨Z1502,(R (R Z6995 u70 70) u98 98),Z1502,Z1502⟩,Z2656,Z4116⟩,⟨⟨(R u65 Z859 65),(R Z5261 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),(R Z7279 u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z3073 u64 64),Z4296⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4554 u100 100),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1110,(R (R Z6088 u70 70) u116 116),Z1110,Z1110⟩,⟨Z2193,(R (R Z7568 u88 88) u98 98),Z2193,Z2193⟩,Z3443⟩,⟨⟨Z510,Z4912,Z510,Z510⟩,⟨(R u91 Z1383 91),(R Z6921 u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R Z7820 u118 118),Z2389,Z2389⟩,Z3830⟩,⟨⟨Z690,Z5101,Z690,Z690⟩,⟨Z1518,(R (R Z7028 u70 70) u118 118),Z1518,Z1518⟩,(R u57 Z2917 57),Z4154⟩,⟨⟨Z918,Z5388,Z918,Z918⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7346,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z3138 121),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z5478,Z985,Z985⟩,⟨Z1832,(R (R Z7411 u80 80) u88 88),Z1832,Z1832⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4610,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1188,(R Z6714 u70 70),Z1188,Z1188⟩,⟨Z2229,(R (R Z7646 u88 88) u98 98),Z2229,Z2229⟩,Z3564⟩,⟨⟨Z587,Z4994,Z587,Z587⟩,⟨(R u91 Z1421 91),(R Z6948 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2523 121),Z3882⟩,⟨⟨Z739,(R Z5148 u100 100),Z739,Z739⟩,⟨Z1541,(R (R Z7134 u98 98) u118 118),Z1541,Z1541⟩,(R u57 Z2948 57),(R Z4214 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4468,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5596,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1915 37) 38),(R (R Z7448 u80 80) u98 98),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,Z3321⟩,⟨⟨(R u65 Z443 65),(R Z4654 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6854 u119 119),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2259,(R Z7691 u98 98),Z2259,Z2259⟩,Z3615⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z5063 u100 100),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1475,(R (R (R Z6978 u70 70) u88 88) u116 116),Z1475,Z1475⟩,Z2594,Z4088⟩,⟨⟨Z783,(R Z5177 u112 112),Z783,Z783⟩,⟨(R u27 Z1570 27),(R (R Z7199 u80 80) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2980 121),Z4254⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4526 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1097,(R Z6036 u70 70),Z1097,Z1097⟩,⟨Z2147,(R Z7498 u118 118),Z2147,Z2147⟩,Z3385⟩,⟨⟨Z496,Z4698,Z496,Z496⟩,⟨Z1354,(R (R Z6902 u70 70) u80 80),Z1354,Z1354⟩,⟨Z2342,(R (R Z7756 u98 98) u118 118),Z2342,Z2342⟩,Z3758⟩,⟨⟨Z678,Z5086,Z678,Z678⟩,⟨Z1506,(R (R (R Z6999 u70 70) u98 98) u119 119),Z1506,Z1506⟩,Z2663,Z4128⟩,⟨⟨Z878,(R Z5320 u112 112),Z878,Z878⟩,⟨Z1617,(R Z7296 u80 80),Z1617,Z1617⟩,(R Z3077 u64 64),Z4312⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4564 u100 100) u112 112),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1114,Z6267,Z1114,Z1114⟩,⟨Z2201,(R (R Z7574 u88 88) u116 116),Z2201,Z2201⟩,Z3460⟩,⟨⟨(R u27 Z522 27),(R Z4930 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),(R Z6926 u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2427,(R (R Z7844 u116 116) u119 119),Z2427,Z2427⟩,Z3858⟩,⟨⟨Z707,Z5109,Z707,Z707⟩,⟨Z1522,(R Z7056 u88 88),Z1522,Z1522⟩,(R u57 Z2926 57),(R Z4164 u112 112)⟩,⟨⟨Z927,Z5403,Z927,Z927⟩,⟨(R Z1736 u33 33),(R Z7355 u98 98),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u121 Z3150 121),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4416,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R Z5491 u112 112),Z1005,Z1005⟩,⟨(R Z1843 u40 40),(R (R (R Z7424 u80 80) u88 88) u98 98),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u128 Z3247 128)⟩,⟨⟨Z343,Z4620,Z343,Z343⟩,⟨(R (R Z1198 u88 88) u119 119),(R (R Z6728 u70 70) u118 118),(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨Z2233,(R (R Z7656 u88 88) u116 116),Z2233,Z2233⟩,Z3572⟩,⟨⟨Z591,(R Z5012 u100 100),Z591,Z591⟩,⟨(R u91 Z1425 91),(R (R Z6955 u70 70) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2537,Z4050⟩,⟨⟨Z765,(R Z5154 u100 100),Z765,Z765⟩,⟨Z1546,(R Z7173 u80 80),Z1546,Z1546⟩,(R u57 Z2952 57),Z4224⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4486 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R Z5776 u100 100),Z1072,Z1072⟩,⟨(R u121 Z2100 121),(R (R Z7457 u80 80) u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3351⟩,⟨⟨Z459,(R Z4666 u112 112),Z459,Z459⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6878 u116 116) u118 118),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2274 u100 100) u112 112),(R (R Z7695 u98 98) u119 119),(R (R Z2274 u100 100) u112 112),(R (R Z2274 u100 100) u112 112)⟩,Z3639⟩,⟨⟨Z665,Z5067,Z665,Z665⟩,⟨Z1487,(R Z6983 u70 70),Z1487,Z1487⟩,(R (R Z2642 u116 116) u119 119),(R Z4096 u112 112)⟩,⟨⟨Z790,Z5184,Z790,Z790⟩,⟨(R u91 Z1584 91),(R Z7238 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4274 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4534,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1102,(R (R Z6062 u70 70) u98 98),Z1102,Z1102⟩,⟨Z2162,(R (R Z7509 u88 88) u118 118),Z2162,Z2162⟩,Z3413⟩,⟨⟨Z500,Z4722,Z500,Z500⟩,⟨(R u27 Z1363 27),(R (R Z6907 u70 70) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2361,(R (R (R Z7766 u98 98) u118 118) u119 119),Z2361,Z2361⟩,Z3780⟩,⟨⟨Z682,Z5090,Z682,Z682⟩,⟨Z1510,(R Z7016 u70 70),Z1510,Z1510⟩,(R u101 Z2746 101),Z4136⟩,⟨⟨Z901,Z5326,Z901,Z901⟩,⟨(R Z1629 u64 64),(R (R Z7304 u80 80) u118 118),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R Z3102 u116 116),Z4326⟩⟩,⟨⟨⟨Z181,(R Z4572 u100 100),Z181,Z181⟩,⟨(R (R (R Z1144 u70 70) u88 88) u118 118),(R Z6332 u80 80),(R (R (R Z1144 u70 70) u88 88) u118 118),(R (R (R Z1144 u70 70) u88 88) u118 118)⟩,⟨Z2209,(R Z7588 u98 98),Z2209,Z2209⟩,Z3489⟩,⟨⟨(R u91 Z541 91),Z4953,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1392 91),(R (R Z6933 u70 70) u80 80),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2433 u103 103) u112 112),Z3862⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z5115,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1528,Z7082,Z1528,Z1528⟩,(R u121 Z2931 121),Z4180⟩,⟨⟨Z932,Z5430,Z932,Z932⟩,⟨(R (R Z1788 u33 33) u39 39),Z7377,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R Z3180 u64 64),Z4372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19213 ok19213)
