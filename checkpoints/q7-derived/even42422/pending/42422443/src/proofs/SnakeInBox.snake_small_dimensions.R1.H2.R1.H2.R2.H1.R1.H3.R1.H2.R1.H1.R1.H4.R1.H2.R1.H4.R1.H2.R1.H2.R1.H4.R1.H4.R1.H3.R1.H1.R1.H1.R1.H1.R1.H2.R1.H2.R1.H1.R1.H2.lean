import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s13271 : Store4 := (node (node (node (node (node (lf 57349) (lf 139100905906333) (lf 16980598973) (lf 107762474844186)) (node (lf 114361021612172) (lf 6375989263) (lf 3547567) (lf 1949806)) (node (lf 105014032031887) (lf 123709958095056) (lf 3416479) (lf 105014032031887)) (node (lf 59927477723173) (lf 1135039063399366828) (lf 103363488743436) (lf 59927477723173))) (node (node (lf 303109) (lf 12953559225) (lf 1144052859925168320) (lf 130852219371546)) (node (lf 7822230220957885309060) (lf 51132995625029) (lf 3244369) (lf 8781532987974186729532)) (node (lf 11208532131) (lf 130307766132901) (lf 8855446045267516456984) (lf 11208532131)) (node (lf 131403384938639) (lf 62129856946225) (lf 6936669404126758780942) (lf 131403384938639))) (node (node (lf 319495) (lf 12027736550504384708614) (lf 3326221) (lf 108862657576996)) (node (lf 85232590831888008332066826) (lf 122609976533143) (lf 3211615) (lf 8707863109667572662340)) (node (lf 8412526040113757855876) (lf 131407143297191) (lf 8855446054063609479208) (lf 8412526040113757855876)) (node (lf 8855301943827497320616) (lf 16175177905) (lf 8707854072781503954958) (lf 8855301943827497320616))) (node (node (lf 1155085) (lf 1712269) (lf 3309861) (lf 108864805060676)) (node (lf 51129237020685) (lf 12839492374438441861148) (lf 3244397) (lf 8560289170271767347292)) (node (lf 97318121824421) (lf 9150666052579048063144) (lf 81373255860236) (lf 97318121824421)) (node (lf 12953526425) (lf 7852433461) (lf 107762072190996) (lf 12953526425)))) (node (node (node (lf 286727) (lf 4228243487) (lf 16980484285) (lf 127553684439066)) (node (lf 10109185061857406386195) (lf 184724396580942) (lf 3260741) (lf 130856782774366)) (node (lf 999903581552459926) (lf 126459139874978) (lf 7822122132363240767512) (lf 999903581552459926)) (node (lf 103915728511141) (lf 69826572574767) (lf 108861046964236) (lf 103915728511141))) (node (node (lf 4630618117) (lf 565315) (lf 3252619) (lf 103365099356196)) (node (lf 5838725143) (lf 12544308438262509879316) (lf 3391829) (lf 122058407919676)) (node (lf 55528357404707) (lf 9003074085041038983332) (lf 8855446047466539712540) (lf 55528357404707)) (node (lf 62126769446959) (lf 62129722695729) (lf 107761669537806) (lf 62126769446959))) (node (node (lf 11208351879) (lf 128106595147973) (lf 3260687) (lf 130852890460196)) (node (lf 102265185853586) (lf 8255152219) (lf 3375461) (lf 129755660517446)) (node (lf 6912598055) (lf 62129454243941) (lf 1080973873409556526) (lf 6912598055)) (node (lf 101716973625493) (lf 16174948529) (lf 90169885884436) (lf 101716973625493))) (node (node (lf 1171471) (lf 1941725) (lf 3506473) (lf 129755526299716)) (node (lf 121508719730843) (lf 105785658228184424664121374) (lf 3309935) (lf 121508719730843)) (node (lf 128104984289445) (lf 8255299691) (lf 90169349013516) (lf 128104984289445)) (node (lf 67624193450011) (lf 16712114409) (lf 120956211920916) (lf 67624193450011)))) (node (node (node (lf 1204357) (lf 12819325103) (lf 17114816751) (lf 7231970438291049119770)) (node (lf 46731190542357) (lf 15101206729) (lf 3211591) (lf 107763951239216)) (node (lf 6509813785) (lf 59930430971941) (lf 7822194189957278826520) (lf 6509813785)) (node (lf 1062952877965025420) (lf 140203907735727) (lf 127552744914956) (lf 1062952877965025420))) (node (node (lf 10000375941) (lf 1459221259480481796) (lf 3211529) (lf 1343524)) (node (lf 14429708439) (lf 134705007206549) (lf 3359063) (lf 108864805060676)) (node (lf 88255274378863047984037892) (lf 61029808136231) (lf 900815594260381736) (lf 88255274378863047984037892)) (node (lf 11216124835161333678124) (lf 132507192107241) (lf 129751902421006) (lf 11216124835161333678124))) (node (node (lf 1188972293469028356) (lf 127557309112516) (lf 3227925) (lf 120958090969136)) (node (lf 6241361947) (lf 6376087579) (lf 3359079) (lf 122060555403356)) (node (lf 1384489) (lf 66527500754985) (lf 1080987069293920352) (lf 1384489)) (node (lf 1515671) (lf 2007267) (lf 1212436) (lf 1515671))) (node (node (lf 11745353871) (lf 5436465223) (lf 3211569) (lf 127556637229126)) (node (lf 990895282651873420) (lf 139653010940062) (lf 3391859) (lf 990895282651873420)) (node (lf 1044936280432255140) (lf 59930565189677) (lf 8117306059743079727116) (lf 1044936280432255140)) (node (lf 1548349) (lf 8389615707) (lf 130851816718356) (lf 1548349)))) (node (node (node (lf 1335443) (lf 1581121) (lf 17114833121) (lf 8781532969282489057306)) (node (lf 7822122132367603810436) (lf 6107619411) (lf 3195211) (lf 122057602613296)) (node (lf 6510092313) (lf 64328208785445) (lf 1135017067461705752) (lf 6510092313)) (node (lf 11142112670088899641358) (lf 139654084812974) (lf 8707854071681992327180) (lf 11142112670088899641358))) (node (node (lf 882795696851353733) (lf 1026937276696404100) (lf 3195149) (lf 130852890460196)) (node (lf 466969) (lf 1761367) (lf 3195229) (lf 129755526299716)) (node (lf 8412526040113757855906) (lf 131407277777095) (lf 1026930677478359080) (lf 8412526040113757855906)) (node (lf 12953460911) (lf 16175194321) (lf 120955809267726) (lf 12953460911))) (node (node (lf 145138219417604) (lf 12175328519692063621130) (lf 3277083) (lf 120958896275516)) (node (lf 6241361941) (lf 68725718605909) (lf 3539303) (lf 129757271130206)) (node (lf 7046766629) (lf 132506789404901) (lf 9298240000213807661152) (lf 7046766629)) (node (lf 3825541145) (lf 137455329886418) (lf 7231916391796985692180) (lf 3825541145))) (node (node (lf 14027202703) (lf 6375989319) (lf 3473719) (lf 1802332)) (node (lf 2080563215) (lf 6510338129) (lf 3449251) (lf 2080563215)) (node (lf 33538393350157) (lf 13429788193594314408036) (lf 1146892) (lf 33538393350157)) (node (lf 95509714830349899516968988) (lf 2072701) (lf 90170288537626) (lf 95509714830349899516968988))))) (node (node (node (node (lf 90117) (lf 9298023808193998979228) (lf 139105067049149) (lf 114359544709146)) (node (lf 13960085644) (lf 7449731087) (lf 3178821) (lf 122060555403356)) (node (lf 122606218076303) (lf 6913040483) (lf 3383707) (lf 122606218076303)) (node (lf 59926403915789) (lf 1957999) (lf 8191201122429109239820) (lf 59926403915789))) (node (node (lf 565253) (lf 12953559217) (lf 1144050660901912768) (lf 8707854079378573721626)) (node (lf 2080579607) (lf 46734814781461) (lf 3293521) (lf 108864268189756)) (node (lf 15235063971) (lf 128108474179749) (lf 6862963500321660567580) (lf 15235063971)) (node (lf 1450033) (lf 62129856913489) (lf 84671925010446) (lf 1450033))) (node (node (lf 581639) (lf 117661167575174) (lf 3162383) (lf 120957285662756)) (node (lf 85232590957989897477251082) (lf 122060220809366) (lf 3318163) (lf 8781713136357328388164)) (node (lf 2751782947) (lf 1071984270166999206) (lf 1008916279237279788) (lf 2751782947)) (node (lf 1482805) (lf 16175145169) (lf 8781713106670514438158) (lf 1482805))) (node (node (lf 1206980094170578948) (lf 1810629) (lf 3375401) (lf 1605700)) (node (lf 86322065875085) (lf 1135030266232471708) (lf 3309933) (lf 8707863122861712195676)) (node (lf 128104447402149) (lf 8855486620552901755048) (lf 8707529812508821061644) (lf 128104447402149)) (node (lf 12416524441) (lf 16712114389) (lf 8707745989688981749780) (lf 12416524441)))) (node (node (node (lf 548883) (lf 8523341871) (lf 16980353213) (lf 130852219371546)) (node (lf 10134659219) (lf 184725470322766) (lf 3293509) (lf 129757942218856)) (node (lf 2080612377) (lf 1876069) (lf 7822131139562495524888) (lf 2080612377)) (node (lf 130304007577765) (lf 110621361578709332567834702) (lf 114358605185036) (lf 130304007577765))) (node (node (lf 2483200005) (lf 581699) (lf 3318163) (lf 107763145932836)) (node (lf 10671562903) (lf 12544308434414017740820) (lf 3424597) (lf 127555966140476)) (node (lf 29140078370853) (lf 1892455) (lf 8264898036627138740254) (lf 29140078370853)) (node (lf 35737416605737) (lf 62129722499121) (lf 1163278) (lf 35737416605737))) (node (node (lf 13355835527) (lf 128107132035271) (lf 3326223) (lf 103365904662576)) (node (lf 1286173) (lf 6241869851) (lf 3391845) (lf 130855172161606)) (node (lf 11745419427) (lf 66527500755045) (lf 8855446057362144362542) (lf 11745419427)) (node (lf 103915996881045) (lf 811091) (lf 107762072190996) (lf 103915996881045))) (node (node (lf 9961593097067773902854) (lf 1810573) (lf 3440941) (lf 130855037943876)) (node (lf 103914386137229) (lf 140202699579551) (lf 3441009) (lf 103914386137229)) (node (lf 128105521160357) (lf 1941613) (lf 6936714439023520940044) (lf 128105521160357)) (node (lf 138001394393243) (lf 16712016057) (lf 122055723565076) (lf 138001394393243)))) (node (node (node (lf 1335429) (lf 17114325179) (lf 17114718431) (lf 8117414153830718210074)) (node (lf 83417800140907063963435012) (lf 16175079633) (lf 3227975) (lf 8707746005082144538672)) (node (lf 6510092319) (lf 57731139018789) (lf 8855211858086892765208) (lf 6510092319)) (node (lf 1433647) (lf 140203773452463) (lf 129751768203276) (lf 1433647))) (node (node (lf 11074117765) (lf 11953940565910645915652) (lf 3227913) (lf 122056797306916)) (node (lf 1253401) (lf 1098999269653364932) (lf 3408215) (lf 8781587035567761784900)) (node (lf 95119098552483) (lf 13208364209916567371814) (lf 8264925063722461151272) (lf 95119098552483)) (node (lf 11216124835161333661736) (lf 16175194349) (lf 130851414065166) (lf 11216124835161333661736))) (node (node (lf 145137145528324) (lf 745551) (lf 3277077) (lf 107764756545596)) (node (lf 51129237069837) (lf 6107586587) (lf 3408231) (lf 129757136912476)) (node (lf 3288670247) (lf 62129454227497) (lf 1035953272043389028) (lf 3288670247)) (node (lf 104465954029718) (lf 2007251) (lf 120956211920916) (lf 104465954029718))) (node (node (lf 95668115988614) (lf 6376005711) (lf 3309873) (lf 130855172161606)) (node (lf 1302559) (lf 1843297) (lf 3473779) (lf 1302559)) (node (lf 1417261) (lf 68727060930661) (lf 8191093036038052151308) (lf 1417261)) (node (lf 35738221977645) (lf 8523833403) (lf 8707854076080038838292) (lf 35738221977645)))) (node (node (node (lf 89070240841860) (lf 4362575929) (lf 17114833089) (lf 108861986488346)) (node (lf 7822230220957885309074) (lf 14430150867) (lf 3342667) (lf 129754184122416)) (node (lf 1297071879068287000) (lf 107598678076773038304280612) (lf 8265096191712208519192) (lf 1297071879068287000)) (node (lf 97318524477583) (lf 1144046262788341934) (lf 8707908114877520871436) (lf 97318524477583))) (node (node (lf 1105927) (lf 1630279) (lf 3244301) (lf 7231916400593078714404)) (node (lf 10268885140) (lf 1540282755446358038) (lf 3277149) (lf 130855037943876)) (node (lf 8412490009117514285188) (lf 131407277777063) (lf 1035937876733116456) (lf 8412490009117514285188)) (node (lf 16174686383) (lf 16175177961) (lf 127552879132686) (lf 16174686383))) (node (node (lf 106507) (lf 1712325) (lf 3211553) (lf 122058407919676)) (node (lf 4093878285) (lf 51133398294557) (lf 3309929) (lf 130856782774366)) (node (lf 3825606697) (lf 128108608659657) (lf 78074720927756) (lf 3825606697)) (node (lf 12953526453) (lf 8389566565) (lf 96766955749396) (lf 12953526453))) (node (node (lf 14027202701) (lf 7449731143) (lf 3522871) (lf 1818718)) (node (lf 4228112399) (lf 6510321745) (lf 3187075) (lf 4228112399)) (node (lf 59927477755949) (lf 13429734148749317144620) (lf 120955675049996) (lf 59927477755949)) (node (lf 106115557187765) (lf 68727732019293) (lf 7231862351899992031258) (lf 106115557187765))))) (node (node (node (node (lf 90119) (lf 4362592287) (lf 16980549869) (lf 1261594)) (node (lf 1204243) (lf 1712209) (lf 3195205) (lf 127558113624156)) (node (lf 122606218043535) (lf 7181475939) (lf 3408255) (lf 122606218043535)) (node (lf 59927477723149) (lf 69826572574827) (lf 107761535320076) (lf 59927477723149))) (node (node (lf 1409392645) (lf 12953526449) (lf 1135043461647171776) (lf 8707863086577828479002)) (node (lf 5838675991) (lf 64327672045637) (lf 3342673) (lf 114361826410556)) (node (lf 124255955353763) (lf 9003074085041039229124) (lf 9371720694350722990108) (lf 124255955353763)) (node (lf 35737416622121) (lf 62129856716849) (lf 90169483231246) (lf 35737416622121))) (node (node (lf 1543626759) (lf 126457260597382) (lf 3211535) (lf 122056797306916)) (node (lf 86871888846994) (lf 6376104027) (lf 3342687) (lf 120959567364166)) (node (lf 3154452519) (lf 1071983720075411622) (lf 1080973873275338796) (lf 3154452519)) (node (lf 11363716799950966136868) (lf 16175145137) (lf 84672327663636) (lf 11363716799950966136868))) (node (node (lf 1206988890263601156) (lf 1941701) (lf 3408169) (lf 120959433146436)) (node (lf 103914386186389) (lf 1826911) (lf 3342701) (lf 8781695135152958406748)) (node (lf 128104984289447) (lf 9150666052578913616040) (lf 84671790792716) (lf 128104984289447)) (node (lf 16711622825) (lf 16712114357) (lf 8781532965983954173972) (lf 16711622825)))) (node (node (node (lf 77978150488493595035746308) (lf 8523341855) (lf 139104664395965) (lf 7231916395095520575514)) (node (lf 10403094675) (lf 1513271053890756686) (lf 3342661) (lf 130857453863016)) (node (lf 4362330141) (lf 59930162520133) (lf 8855148807692109463576) (lf 4362330141)) (node (lf 103915460010125) (lf 110620845065368920025317422) (lf 120955675049996) (lf 103915460010125))) (node (node (lf 4630683653) (lf 1613893) (lf 3383707) (lf 108862657576996)) (node (lf 14429659287) (lf 121510330785941) (lf 3473749) (lf 130854501072956)) (node (lf 55528357437477) (lf 61029942616135) (lf 1080973872335814686) (lf 55528357437477)) (node (lf 62126769446953) (lf 62129454063665) (lf 120955809267726) (lf 62126769446953))) (node (node (lf 13355901063) (lf 114362699792580) (lf 3358995) (lf 107763951239216)) (node (lf 1946378261) (lf 6376087635) (lf 3424613) (lf 120960238452816)) (node (lf 15503515811) (lf 57731273498665) (lf 1080973874617516096) (lf 15503515811)) (node (lf 1396149973103722518) (lf 1666398940121808978) (lf 108861583835156) (lf 1396149973103722518))) (node (node (lf 9961593105863866925062) (lf 1941645) (lf 3408175) (lf 1622086)) (node (lf 121508719730837) (lf 139653010940118) (lf 3482023) (lf 121508719730837)) (node (lf 128105521225897) (lf 68727060930667) (lf 7231862344203410636812) (lf 128105521225897)) (node (lf 104466222637210) (lf 136905574121656) (lf 127553281785876) (lf 104466222637210)))) (node (node (node (lf 1204359) (lf 17114325167) (lf 17114587327) (lf 107762474844186)) (node (lf 83418980732527781374738436) (lf 5839167571) (lf 3342663) (lf 8781532981377116962864)) (node (lf 4362313753) (lf 64328745918533) (lf 7822284261949826400280) (lf 4362313753)) (node (lf 61026184060943) (lf 139654084813030) (lf 8191345237617185357836) (lf 61026184060943))) (node (node (lf 11074183301) (lf 14295834821) (lf 3326217) (lf 127554355527716)) (node (lf 204823) (lf 990909030104334484) (lf 3473751) (lf 120959433146436)) (node (lf 95119098552453) (lf 13208337187768711561254) (lf 900825489865179176) (lf 95119098552453)) (node (lf 11879702701) (lf 132507192107185) (lf 107761669537806) (lf 11879702701))) (node (node (lf 145138219270148) (lf 876623) (lf 3326229) (lf 108864268189756)) (node (lf 1946329101) (lf 8255135771) (lf 3457383) (lf 130856648556636)) (node (lf 3288670245) (lf 66527500738601) (lf 1117018065336205412) (lf 3288670245)) (node (lf 3825639465) (lf 2056403) (lf 122055723565076) (lf 3825639465))) (node (node (lf 11879440525) (lf 7449747535) (lf 3375413) (lf 1704016)) (node (lf 2080595983) (lf 53332690051153) (lf 3506547) (lf 2080595983)) (node (lf 26941055082509) (lf 62129722662957) (lf 8560027917512914272268) (lf 26941055082509)) (node (lf 95509714830349899919622172) (lf 16980598971) (lf 8707863083279293595668) (lf 95509714830349899919622172)))) (node (node (node (lf 106501) (lf 4362575921) (lf 16712081633) (lf 120956614574106)) (node (lf 7822230218758660702340) (lf 14430134419) (lf 3178833) (lf 130853695766576)) (node (lf 1297089471254331416) (lf 128108474425509) (lf 8855392002071987912728) (lf 1297089471254331416)) (node (lf 105015240155279) (lf 1974385) (lf 81373390077966) (lf 105015240155279))) (node (node (lf 122887) (lf 12027664488512300269574) (lf 3260685) (lf 8191237164420267802660)) (node (lf 12349284502) (lf 122609976631495) (lf 3342685) (lf 8707854102468317904964)) (node (lf 8412526037914533249156) (lf 128108608413863) (lf 1080973873006903336) (lf 8412526037914533249156)) (node (lf 11879686313) (lf 132507057856689) (lf 129751902421006) (lf 11879686313))) (node (node (lf 122891) (lf 1810641) (lf 3277089) (lf 127555966140476)) (node (lf 6241361933) (lf 68725987057749) (lf 3178861) (lf 129757942218856)) (node (lf 7046832169) (lf 132506789404873) (lf 6051198665889813790732) (lf 7046832169)) (node (lf 12416622745) (lf 8389566549) (lf 103364025614356) (lf 12416622745))) (node (node (lf 11812323468) (lf 5302181903) (lf 3309885) (lf 1900648)) (node (lf 6375596047) (lf 15101321437) (lf 3219847) (lf 6375596047)) (node (lf 59926672416781) (lf 13429788193594314407980) (lf 127552744914956) (lf 59926672416781)) (node (lf 139100906021045) (lf 68726792364093) (lf 8117306067439661121562) (lf 139100906021045))))) (node (node (node (node (lf 155655) (lf 8523341883) (lf 16980549821) (lf 120956614574106)) (node (lf 1812111379) (lf 1513271053890756686) (lf 3227973) (lf 127558247841886)) (node (lf 122608365592719) (lf 15504007331) (lf 1080969471201927232) (lf 122608365592719)) (node (lf 11068532865974057410596) (lf 62129856929839) (lf 8560172032700990390284) (lf 11068532865974057410596))) (node (node (lf 2483134469) (lf 869299194305118384) (lf 3162371) (lf 8781713113267584204826)) (node (lf 5838659603) (lf 51132995510293) (lf 3375445) (lf 120958896275516)) (node (lf 1351717) (lf 8707908163813707907236) (lf 1080973872201596956) (lf 1351717)) (node (lf 62125695688745) (lf 62129722695761) (lf 103363622961166) (lf 62125695688745))) (node (node (lf 4764852231) (lf 126458200121478) (lf 3244303) (lf 129753378816036)) (node (lf 102265051635858) (lf 6241869907) (lf 3514795) (lf 122059079008326)) (node (lf 6912548903) (lf 1908841) (lf 900825490267832366) (lf 6912548903)) (node (lf 103916265447589) (lf 132506789224625) (lf 90169885884436) (lf 103916265447589))) (node (node (lf 1206988891270258698) (lf 1613965) (lf 3457321) (lf 122058944790596)) (node (lf 121506572230805) (lf 105784551419033653416149022) (lf 3285391) (lf 8781713149551467921500)) (node (lf 101716705222821) (lf 7449976939) (lf 8117261023746805940236) (lf 101716705222821)) (node (lf 1531963) (lf 16443547861) (lf 108861583835156) (lf 1531963)))) (node (node (node (lf 1106053) (lf 12953575583) (lf 1720444884831944766) (lf 96767358402586)) (node (lf 1220629) (lf 184725470445649) (lf 3162439) (lf 7674728336952530599984)) (node (lf 4362330137) (lf 59930430971973) (lf 900814493674995736) (lf 4362330137)) (node (lf 130304812884133) (lf 110621361578709332567638062) (lf 122055186694156) (lf 130304812884133))) (node (node (lf 4630814725) (lf 1459212463387459588) (lf 3178761) (lf 114360215797796)) (node (lf 14429642899) (lf 117112149942421) (lf 3490133) (lf 8191345264005464424508)) (node (lf 55528894308389) (lf 61029808365639) (lf 8855446048566051340318) (lf 55528894308389)) (node (lf 11216124826914795126824) (lf 13577312605488510992432) (lf 127552879132686) (lf 11216124826914795126824))) (node (node (lf 13356032135) (lf 1044949476249747652) (lf 3195157) (lf 1441840)) (node (lf 1946378253) (lf 8255168603) (lf 3457381) (lf 127557308317776)) (node (lf 8486285992611741450374) (lf 62129454243881) (lf 8855446067257749012544) (lf 8486285992611741450374)) (node (lf 1515687) (lf 2056437) (lf 114359142055956) (lf 1515687))) (node (node (lf 9961593105864873598986) (lf 1062970472298741900) (lf 3178801) (lf 120959567364166)) (node (lf 990878240020267148) (lf 123160269340830) (lf 3359091) (lf 990878240020267148)) (node (lf 1044931881915957412) (lf 68726792478821) (lf 90169349013516) (lf 1044931881915957412)) (node (lf 137451705696443) (lf 8389615723) (lf 129752305074196) (lf 137451705696443)))) (node (node (node (lf 1335431) (lf 17114325151) (lf 17114833145) (lf 8707745992987516633114)) (node (lf 6641530511650192507012) (lf 6107603027) (lf 3162443) (lf 120958090969136)) (node (lf 6509797401) (lf 59930162274341) (lf 8855301930079440338968) (lf 6509797401)) (node (lf 61026049777679) (lf 131957436235950) (lf 8560280119092047478796) (lf 61026049777679))) (node (node (lf 13221666949) (lf 15369576645) (lf 3178765) (lf 129753378816036)) (node (lf 204821) (lf 1098999269653250196) (lf 3539287) (lf 122058944790596)) (node (lf 6641602578041397330052) (lf 128108608643271) (lf 1008916278968844328) (lf 6641602578041397330052)) (node (lf 11879702697) (lf 132507192074417) (lf 8707745986390446866446) (lf 11879702697))) (node (node (lf 145138219417606) (lf 876635) (lf 3162395) (lf 1540156)) (node (lf 4093878293) (lf 1810525) (lf 3506535) (lf 127558247841886)) (node (lf 3825541157) (lf 13282160193960349040680) (lf 1117019164847833190) (lf 3825541157)) (node (lf 4362543145) (lf 1859795) (lf 127553281785876) (lf 4362543145))) (node (node (lf 14026924173) (lf 5436465167) (lf 3359031) (lf 130855843250256)) (node (lf 6375596059) (lf 6510338141) (lf 3252619) (lf 6375596059)) (node (lf 59926672416805) (lf 68726792429613) (lf 103363488743436) (lf 59926672416805)) (node (lf 95509714816837451367415836) (lf 17114816699) (lf 8781713109969049321492) (lf 95509714816837451367415836)))) (node (node (node (lf 172037) (lf 12953575601) (lf 1144052860462170336) (lf 129752707727386)) (node (lf 7822230220957683957892) (lf 1744981) (lf 3211601) (lf 8191237177614407335996)) (node (lf 1297089473536032792) (lf 130307497681061) (lf 9298113859841822457880) (lf 1297089473536032792)) (node (lf 131403519221903) (lf 62129856946257) (lf 84671925010446) (lf 131403519221903))) (node (node (lf 188423) (lf 12027736546106338197510) (lf 3293453) (lf 8707745998485074772004)) (node (lf 12349284500) (lf 118211661586583) (lf 3162463) (lf 8560289157077627813956)) (node (lf 8412526040113556504708) (lf 131407143526599) (lf 1117002670025932840) (lf 8412526040113556504708)) (node (lf 12953460905) (lf 16175177937) (lf 8560280120191559106574) (lf 12953460905))) (node (node (lf 221195) (lf 1941713) (lf 3326241) (lf 129754989428796)) (node (lf 6241624093) (lf 12839366271999406669852) (lf 3195245) (lf 130857453863016)) (node (lf 89464347826477860678582308) (lf 136904835915977) (lf 6936642381429482881036) (lf 89464347826477860678582308)) (node (lf 16711622837) (lf 7852564565) (lf 8117414150532183326740) (lf 16711622837))) (node (node (lf 13959807116) (lf 7449862223) (lf 3350935) (lf 1933420)) (node (lf 87421577519247) (lf 15101321425) (lf 3375485) (lf 87421577519247)) (node (lf 33538124849165) (lf 13429788191944845590572) (lf 129751768203276) (lf 33538124849165)) (node (lf 106115557073053) (lf 14020088513050675216444) (lf 103364428267546) (lf 106115557073053))))))
set_option maxRecDepth 524288 in
private def p13271 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1923c1c01d098e1e0626f80648eff0b2c12c46f9869a1be2237c6ed08dd1df6242822e8ef7008c13e84f509a31344118477982061c52045c08b03a5002600480548dfb008c37e446181660272098c46102611bf637e83170de11dde00380508eeb011c13e806a8e3f008c117871f00a50b1e16482c7004608f402980a50ee91c7e14f871e8eeb08bc118823d047e0a9418186f48dff0654037448985061bfa183c489091a0c1c21a8773812a001c0294745805a1d123b8c31708eb0d9c23a476f88721bca3b6c0ff05851dae13f8426820f01cc082c105020e074a39dc2f70e751da6073808d018d1d9e218843909f11d2e059811c890303dc16880c0879b03543a58758865b09ec19642d582021202169c2d305aa0aa425783cc897f0a5418182a9063612fc2564329828e0ca409a44b3852a0aec154847709651d9623d84b705760d2416382de88930b2c07a844901811d8e05c847b096d1d8602781d285030a0407e806a8ebf056437c475d807a014a3adc029061e12a625480628eb302dc029475782ea0192189c02902ea0c4c03284a9895208c23aac43900c91d4e11f819306560e5a3a8c30b046113de1d884f68e9f006409d474782ea0554223c7470281028611f84470539026e050801101351d36269849706351d2e39680628e9305d437e87478e5a1c4a386c70d0e25101620283d88e8b0a9c1174743863612fc22641cd885a0732281c2830a051cee16282de8e730c4c118470d80520504096823085db104c17644598dda01aa224c459089201aa378c7410461140e01e86fe86a70d4c02a45018096064c03944fd8242006a12bc37d04ae0b8227dc6eb059603040058426865b0cb411f44f9803a018a27bc339072d13d601e806a89e705f438943f7807a1bda109c04b00e507be1fb821303dd13c60ca829c89db006404b438f86ce06541c744cf86720912266c04b0e19121e01e84370dda1bda05ec01d090d02ae05580bc8963016c258408780be021a214c0290851132e1388738898f09c4145444f8452113a261c2290e7508be114822e846708a41194231845208c2061c05f018509061158240847f08ac11f40c180be0302037c05d00dd01ae02e806a847b08ac11e406380b6018a033c05b00cd12ae27c84cc88ff13e4255445588fe1152225c47f0895096627e8258895f131c25744bf89da133a24cc50109e1125e28084ca8113140c044447d898611f2249c4f70925109e27d8426801b13ec006447989f612fa1e6c4f50799113627983cc84b3126412c4427892e09620e6c479039902262268088801b109c006429d84fa017437840af853a02ba3a0c48508611cfe0cd814e89d3130c274473d83260e32036c04700ba08ac21884450922014c02a806b00da08f40528209028a121a39dc02903060c5c214473980b61ce2243c4b500a6076424343298652057a1e7c3cf06f51ce600e8738886b11fc21a47398516127c21c80628e6f094c39ac3fd05c1050602184b4827305ac0e940138282004c09c448181fe074a23dc1cd090211ea399c01901391cc612683628c27033c06e86128e5f057402b472d886210e627e843888e300740ae806508e206ca22bc01d08ad139e17f84e68e57068c03e472985360f62393c3eb03a51c96280830d09e313c41e64723802e04ea227c029061e10a2149c2930522153202cc4fd089d015e02c800100ad078605581e088a313dc228445f88fe117a390c1c903a51c7e05980988e3b104c1cc44e788260bc21fac3f503dd110623f844088bb139c22e44b989fa12e238bc2850e2d1c6e20982fd05e11c6606f82e08e2f068c0414715811a0312389c01d00c91c461db839688af018c21b843909f613f422b84310182001c02a44b5803a0152043c0cf0de6021c25a445989ce1162203c2fb0b191006200840707b11c3e03286e906f91c3619c8249048911ce26184728e17129425e828904a60b7a258c02909611bce02d802501aa018a09ac1470269192e17d828e89c7130c27141e383c602f2057c0af0585110e22184fb085d126e24d825889df121424f44e180ca0a2426fc44108fe1292219c4f70865136e27e84de89ab12a403244d1888a121627e8484896b030437584368963018c11784a9888211fc2464447892613dc2234215842a0e5a243c15f039a1bcc23144778a0212a2233c4ed08cd114e25a842d89da1352215c42d09de0f321eac42d08ee07321a1c1850c950ca6268850308c50c9e28184b0829f04840a7430789ce114a0e8c0ad05360b0a0a6c14d060e0d0a05fc32707a20ca205dc0bf03a202ea192c3e70649087e112821f03a50f4e21584da879f138415bc4f7090d0ad615a83d3056d073e1e783d5056505c605680bc82df05bc0e781708e1306bc238c43909fa11c2383c229061e008c118442980ca10ec214848704611c1621e84bb89ce12ea381c229062e08c2380c229062e00bc11844618916130c23046ff832a1bda1bfc3fd06fd019602d80648dfb00bc37dc1550df3010c02a46f780ba01b237ac2bb079a12cc28084f0891f13ec247447587420dea0e2c1c5039a11d4379c50308ed1bc6023806c8ddf10dc376c4fb08851bae27d84568dd3138c261843e86930a5415d416d87be0dd40b641e183c202f20b6c34906060c6a0b2c16d02ca074a09ac303066504ce09981350035) (ReplayFast.packedGroup 6 0x8c380831702ee05542468131086a002237ac2a505421bd2183c023016e1d1415380d9060d00ce0e580eb0066026c04f80b30032015c0a884fa903b014c02a813d8166054409e47a7806a04020c6c18d01051156011859a88a7008c24f848504621284219849d091e010c3e587f9092e01521e7c193073506360c6864e8487090c123833904a107761a48453026905c6057809f013207740b8418d831a19fc1e78630831b19fc1d5826b031a192c33c418d84d60eac011849f0972136c24287cf04620a7c1858455031a19e417d80df0cad115633c825788aa17420bdc29f0279037e0bd83fd01be095a0c6c033031a03ac0e5813f813e006409f474d86061d3419943cf87560f3a24cc49909a604d226bc4af09ad118608e808508c1089e10781ff044d00b6016859a879f1c04017831702ee0adc3d383ce8e7b09d41b3873d04251c860d8850181e61402080c0e70ff6023404f80ff02021c8240dc0af00350b7e16580d105bd206602f82cb051a205e3d6849c89f7063409b413982c604e2173c28d09f612720a7c33b029d0b4607b82d105cd1d3e04680e301311abe04680e50f610046008874e8c27059c0e480128bbf032c06d80d50c261abc3bc85de85370a6c15947818f020a2a39dc0dd0e75205613d85528df3010c37c43c18782067c38e44ef89de1dba399c27305a2109a1a6c1cb0e66004c059815100ad024e05b8759000e024a13cc43b086610dc247827902820d343e543bd877a1f120e3c167038d1a0e17d82f90d05204e01a8013027e054400c87b1013e02cc14f80570e821f3a408c103036a01ca406c08d01ca2032407c08d101b00d40e5809e8fb70be43ed41c7838e004a405c08d0191202605881d2900f0ce41cb4805805213bc26348038396004a400c4df051904c601781308893034422444fb80be13ea3c3c2710f191ce600e878686ab060c1aa438f87420e3a1a1c17d06850e5e0cf8396881f008439c4207840e103a3ecc34d0fb104d61a68134879f0f3c11847ff851613be2778230874708c427783a287130e241744215842a0e5209bc035026d166e1d3859a8ffb08a425847fb81ce1c523fcc0430f7d1fde13887ca8ee305dc3b8402585ee0b1401242f584e60bd4144476f84e61dba390c04f0e4113fe16282e087ff10ac27f83fe8feb05f4227471f80761c7a22ac2fb00460a9c05b80d90e1610d422a87728fe7038c3bc47f184ea0e7c14547ef84560b1413c84268f1f09dc3c7878c826304c4118476f85f20a223b5c2770f1913f6162876a809f013c27e462f830618ba108c2110731116622c84f88ecf1dbc24f440f87e6103a1f6c01d007a1d9c02a41798c9e05e432b43e5861612a20efc3e503be0fb23a9c27d0ea5187606780dd0c3913160be867e8897112c26247ed81ba019a0d7c1af03ae06c23abc0270ead1fae19e814e881b10341ec47e982aa05d40d9446f88de06ba146c2fb05191f8e02187e3098d1f9e092801a8e47011407c806a801f003c3914017802e0534122475f80421d7a3f2c27b0f951f8e3c480548fc3131c3c48140826f072c09b44cf8096133a3efc0e50ef11f760a8830b00251f6e139828c88cb09c423247d9828e0cd618183348e23067c38847d781f613d237cc023093e12742508485091e10cc37c82308fab09d41cf828c8fa70eb414747d184ea0a2a2cdc7b70b351d4e02386ed091e1d4c37b473581be0bdc16287348f9f008c11747cd805208ba3e5c043047d1f260be80648f8f02c416147c586420e023d5c40907011d863d58066815302a41a4404d809a1d823cac79500a51cce01a8733027d1f0e14a82a8888700f413b84f508861efa3e0c04b04851a2e1d2828a827b00d404e80190279155613e85548cbb1a2c0c2865c8de3008c37887bf8046014a3dec02900c9102e13b86f685c7102c17147bb862e0c442c347b98872127c145459b861e08c2254c029095115d62ba83170b351ede277828a8f6b00a426a822e8f6700f402a47b1806a025a045c035011602623d7c3ad098d1eb61b38275084d116601e8459086d03860be83a106f9030606982cb0181009607080250f571c1416f47a98f1a127c24287448e6f0bec39b4785858a09cc12c455780521e5a2aac0470479009601280e100c5154e021823c8a7f13bc117453b81a614e601480628853119c226414b8036052c0e94355804e0c443c24351845210a21a5c3510a7e14ec1a5853886a315541aa83510aa515562ab834d0aa91e9e12a84a105151e7e13b828b0f221bda381c43b08720adc381879f04611e96013818300c90e5e1da8396874709d41d1828a8f47104c1cd432d80860cb41d187a18926131a3cfc043086212440298055047e125e0ec8328858f010c16282c685fb057c17e831a88cb010c1e68023045210c4248849f00a608f414480b505f2045c03184b1087612cc15b83df04610bf624b846485db0bf41764759803e1d623cec0e30e291e6e3cc84df0f191e6600e879781ba018a3cac78905111e4e17d80f504ee1e3c1444791889612923c7c49d0dda13d23c6c2fb05111e2e1d380210ebe131c3c4c43509491be637c823e8f0f09c43c484ca8f07010c1e6c01d07991d56138801d0f061d543c34493892612823c3c043086212443c347898086018c21b843b091e10cc3c3c23f069e05023c2c37b0dd2)) (q (ReplayFast.packedGroup 6 0x175a07fc0cb019e037406a86090d0a175c26587fb01fe078c0b240ab86d6090c0a7865d02e616bc01e83cd0bae02ac14b815107d902ae01e83cd0bae032c06780dd049a18243428167099602ac3fd414f802a090c03c8169030a05cc014814f00c612a421d830b086611440f585d1052f12a4185818509fa195a0a7c17301aa174406e80cf019605a40a7828f8cae093601484fd039604dc185801904621ec424680b3086a1d720a7c1690b4e167c2d686af0ed2053c4074243898618c201dc42902bd00561218707091a10d4220803b002a0dac116875b089e032c0b981850d4a1bcc067862f0b9e05940a880570166132c301424380760054367420b83120d320f5c0b7056100ee00a803b089e19f2096c04b02c20d0439f403b802a0dac014822d02e606140f5820b049a090c16d812d061e0e9c383875b09de123415b80cb019e10d4250828f022e1bc402b803b02a201cc14b85c50206175214bc1650cb61de42ff4165806a072c27e81370032048c192809e825b05cc0c282db049a090c0d181650bae0e0c14b812d042619c216dc02901aa02dc37984a908760c2c21984510563015c2408092852f05cc0c2824d048600a414b84a909de032c06786870ef2182214bc36b0cba072c0b9805b04520c2c1b881c709fa204c0b080cb01ca041427c86090d0e1ccc21b41658d1a05943f887670bad093601482770b3619f2105c1a3032611a4121819f02ca082c2eb80890d1905960148165061e1d6c1d184ef0196033c34487790c1505960b2868c848700a42d385af061e0e9c383859b0eb6122c12a80cb01aa138c2ce837903960fe41118202841700a4187875b074603542f841eb802a07ac26186350b8e03543ad41eb83d6130c0148635061e1d6c27780cb019e18cc3bc85f883d7130c01486350b4a09dc2cd4199831203a400880c4829f0ab4158831d03d60f6200ac0150ce9050e40a8091891e10da044c275073e1ee437940158f6e0d1c0d18029011212b403283930122050c0cf8015029e01cc01d83cd0bcd053e3db808906a20c2c0d18347005212b403283930122130c32081690286067c1db804902d208b4126814f06c90056044835106161edc2618029095a068c1a3806507260244320816902860edc0cf84fd06a20c2c01a80490052019421c849f0ede10f425d843b056e10cc116824d06ca053c039801501961a8c363871b0d8a1cdc3cd414f8052019421c849f0ede1b1c1f58104828700a403281a3068e12b41c986ca809301240a7409181120d4418587b7045a012c048816902861fac1098199076e0ce4121839b06c202c410b8726833300a42568680828700a4256819f0d010246014808900ca10e424f876f0f6e012c25684c3045a02441098649076e0ce4121839b05d61912048c19f0c9102263db8347034605cc0c2814302d202241058091025a19cc0cc8654841706140d1819f012204b43394091834600a43f88091093e195421c84850de608c43be85cc83330edc0cc40918fe2127c21c84f904521c240148485045e0b6c14b8231062a1284219849d091e0e7c26180908113050c0b481730f6e08b4025820b0fd6084c04483b70382090c058821e8417067c044c681047601a41a381a30111050e26187b700d20d1c0d18143033e059431c41438f6e01a41a381a302860594105812d898609c40218453072604b414484f906ea045c378420b898618b20b2c4c3005208a413a839f0e121fc43cd849f093a128421c8485091e10cc27c8231045e0c5414b80910111050e0c284c30c521edc025821302e608b40a183b70672090c1cd80b1042e05940ccc2230381050e0d183470f6e01a411d8089098618e2044c02900b608a413a87090fe21e6c24f84a3093a128421c848509d210cc27c86f3046208bc0678315052e0224020819908ee0aa2044c05500a602d415484a708ee02240cc8143001906661cf827506ce134c236833503ba0e2c10581988ea313f424287508f6f018403f4469805209dc234848700c9071e0c481c68efb0c2c27e44d789c6135a38fc0bd00c51c2602d88170fe11c0e0e0836103260cac0ee41fd83fa031a29fc0290a7d1abe27e85a68a7f09f438144ff817a1c4a27ec189100513ee24f84db09ad02f6141803d086e10ec376843300d61bdc05e805289af0d9c1cf837c86f70d9c1cf837a89a314fc14542d985b2109a234c03d005209dc3cf83f706ea1342230c29f0ef902f60518209032e02f21c9c029072503de23480f708c1132e0e586ae82f70c2c0bd44af873e09d43db44ad873e09d43c04015802a1c7a241c2f709fd039e0738778890305440e1801285c703b417142d385960b4a233c4ad0172119c0af42cf86d20b3c2134469819e1202194c7090f91077613a84d6825b130c014805b045209c42658043100a131c2cd81dd062a04b41b8849f093a12843f787cd04b2123c2198297012104b6241848d091e10d43fb81410ff20764096832881231f843fb87f903b2051c048815f055212bc234439384e21c0a110c22108450e461c8839306c1135e1b3838c83bb008c263849f093a1284242848f08661f3c0ee82308137072404d41dd8046077402a41358f86135c09a4317814a0d220eec553047e1fe405281dc831b063433a417786ce13f2075c0eb039613ec00c87b082630d9c13d84268013) (q (ReplayFast.packedGroup 6 0x1614073839f04ea023c11480230516127c24e84850f9e08c4186831500e6159204bc0050cea00643f880ab0602161406b84a508be128c274849f090a023c01187cf066a08c414f830b0ade025c2b2804b006a05a41cf808d009e027c10980130a5e06e40ce81b50a9e15443818613021e0d7c0e98521015a091a04fc08d006a03cc16a81c9013e0274065874a81571fc42c2849f090a023c3e78335053e15bc01a81010aca025e24f8485004608c418a830d0f9e08a424e807380be0b4c3d6401980e60e7c13a8041002a1ad404b87df002a0e7c3e8849f087213e43d280cf003217ea04bc015073e09d402086b501ce1f4424f843909f2036c067861080e70e7c13a8041002a01cc1a6849f087213e43d280cf0cca18ac06c860080e700541cf834d093e10e427c80db0ca5003e0c4804b00e604dc00b814d048e01cc1608237001d01ce025816102ce01ca00cc0ed006a05a427e8189039602ac18e8137055a00641878097040607840dc821281b3132c40681d1027d01ce0828072819b088c049c40100b102260258249048a0cdc19e87c1058200dc04681031022006c03981250646003a02cc42508420fac20a81d2800b004400286750b1202242f3404190021e62009c1bb042500162e88675073e001405b8089008202ec131840700260364066803f0206159a020c675011202ec0a5801301b216341318004807f084c0dd81b90a1a043428b4013873e1f54252845f094210cc24f805909b6007c05b811d023e03cc1028213037606d43ac877300ae024c2898041007e075c1f0801303e607120a5c2f90b1d04ae1cf87d50946129422f84e9023a14040ee40d785f60be42ca403b8856129c1554005800a172c002803b0ce9001633a800504ea008c00a859b0b21001633a80050bc200ee0448584802704bc095837a800b00542b08023073e09d4145849f090a08c418683150f9e1284219849d066a005411483670eb20a8c0028427064a15bc2508433016e015c0a8830b093e016401d817306ee07ac06580d7019a160405d8565002607f428c403b816e0d9c2508433093e016426d834703460df41f8803b01ae03342c0818901761594009850e80771d6402080b700ae00ec049413f809606243e0824706b6004a031c43300c504ee00e84ac802301d413d86750af21e6c008812184c619e2083c1830959031e04680f08023004433140ab806a06240b481cb013e006409b4063803a072c01a80430282014c0a880b309da04da017c169064613f2008c0750046066c04781a300c607c41b8832d00220dac2bc80bd005e06dc2328187090a11ac3e78231095611fc1ef831b07960aa2008c011015600bc00a8636815700442b483350afd004619681890156041c2be80bd002102ae011827b01561e6c3c6814b0afd018e011819b06e2031c2bc80bd005e119421c806301b618a2063c32d004608b411d8035027e031c05e84650872018c06d82690cb1031e0c583830afa05a4190813b024604841a280c6827f008c09f80bd002a119421c806301b6197a09fc127011e09ec0d1857f0fe204fc24f849d09420b5c17d84b9090a123c219857706c60b1c38c413f865a008c1cf87f10fc6127c24e84a1090a123c21987cf04621fdc198881481570624008832d004602ac09f401180861194242801082970e7c24f87e3090a05443be8230827f16642cb87f102d21d4424f40ab80460b5c05582b7090a12842328374820f05a40f140118396008c118822f027e0c2c14f80cb103a1cb429c400f806a184c09d800f002204840a58106836f008c032843908c9066e03a81b683330e7c17d83fd09f60a1a074c043098e1e243ac40c7878a1cc2009c1690022004c00780e90332031c39f819b03f60d740e0403b83aa00ea0ccc1c705aa0662198c7f907be0cc423387c285df040c177402f817a016c017822b00861e0c2328439090a019438687cf046210bc21983190252123c250800d102a1dbc053c0a709650dd63f88592836f15e43c185d080e706dc039437180f219d21b1c57707fa15ea188c31106f50d363ed86b6829706740a54335895e1c02192c5610e8a1632121c0dd048502f605e8786861f100c206413f839600d409f42db854e1b4a0fec013002207f209fc231045e0c2c14f813e856309c4144429785920b82147c0cb07c90936105825f0f6d090e06786228417005433f41e3864213f20efc32b079d05960728714817b137c2ab40ab846208bc185829f006a06240e580ed027d005600a80ab00f21c1c246843508820d1c1b5822d0eb6113c0658173030a090c37980cf017a00f425a8151051e174205ec5a70b3a05940a880570166132c2d140ab802a01e405e80ab0b7600f41e685ec815702ac12180bd002a00a4032843b08661ed414f83510616082c21b86ed087e11f426181a307921aac2dd80db007a13fc140881d0dbe1b5c0e181df08260bfc211841f04320fe40fc40bd802a01e405e85ab01ff00f41e685d0817b090c05580150052019426181a301fe02f20a7c0a5096503fe0148065087610cc3da829f06a20c2c1058169078e03fc1b184c303460ce42d580290d02195c06d871e81ff092c01480650986068c05ec5ab005219b405e853e81570dac014822d045205cc121814f0cba02ac07f8063095212c421d830b053e10cc228820b03d6) (ReplayFast.packedGroup 6 0xcca098c64304720a1409884330942080c263413182621a5a11fc043004603843fb8055092e08c20ccc77b02220662051c0470fe20e7c24e879f0dda028c3ba423980ea16e211bc6e700221702054c02301c21f3c3b180a8846b09b42bc4233816e17a20a7c023008609c424f849d0942121424784330f9e08c42a987f90eb20c640a7422d8172193a02fc0b701c100ee165805f05be0b841b483dd052a00ea05cc7870f1204c2053c04301c21fdc02a80b90606051c3a683a505f9017e02f877e801b029c0064223873201c4178421f87561e020efc27709e21e4434540178922005c24a40e780861bb4247840b03be1fda051c08902921f8c07381d90145075e13887ff09a2131c0ee80890fc60c0c1ef84a1028e10cc17e81d90ff1029613884c70ffe1344044849d09420f7c1818147091e10cc18d874d102a1fe426480a503ad08261f38728826f0e9c32540fd875211c2048c7f701221c4a037c047026e03f4037420584e20ac4249823e84071b4c34b83ab0d9907f616d85ee83f702dc2f741f3834606320ebc327069105a61d2818d02d21a4a0a2c1d70289039614280e483e300a4118403180621d3a024c1a1009107ae12982c681ef033c07b406d803a01b2050c27d0141078e1cf8818806f01a401b40e586d60392083c027020d078613f82ce83bb09c437c828a83ab0b2c08e415f8ea6127207ac50302fa1bbc38940d7874e0222000c3a102fa035c0ca80010651028e051815e809b0134123406f858a09dc02e82fb01ea1e141c3838500de112c17441d187620e520e4c1cb031e080a0e3c7410e5d05c62048170828b05140d2815e80d709dc03587910ed507160be847509ba13943768441091200043e440ab87b602aa0ddc2510f8106e618083b30e39026604c809d039603c20dbc3670506126a0dac01d0e1d0676243871283371c4c374847481af065414180d68147118c10480a307a9066601e86f0831300a426a8232830f037406a85d2830305f432840e784ee039a0b8c3bb070105a60b48695073e1a3a0b4c3ab07421aca066c0cd097903d607e82c504ee0bec222849f098201bc1c4828c803709e4254400b84ee03d4224806b00161114376849d0035058e1eb83d1056505863ba879105610536023813e81c3010c0704025854e00920a5c431090a103a09fc76f0f220a0209bc2810f221f6a098c0210df501260b1804882570a0c1c7410d863e0432076c07701d904961f1829a8247062c1de406d84fa01b2071c05f08ad031605e8464811b023407180f301890286023841307320e540c9832b0141047e3778798823b08ac098410d82460cfc1844101811e06da076c0750319039e14587890eb9039600a818c81c309c43ca40df86ce038206dc2830dfd03663488697054e176a06bc46f0ded0336220879681930bec1d5828d093e12e426d80de815b1ba43f640ab860a0dbc1f78742813f03d43ba409786061262047c2710f3502263d087f680e70e9c013818306aa09543c0404f80960912020c285010500fe13887a8806f018400c401b897209dc02e82fb01a20b2c146825906da0b8200cc28500fd005e21c8485086a1c32009c439093e1dba007c04b0f820914057833d0fcd00160028675002216241cf82750082003c131866e801f005433040058af2004c00c8675000a005c13182e5073e09d41c18041003a0a2c083849f087213e406580cf0bbe1de400785fc802f0dac1378015073e09d4073808f0515004e00c80050cea01cc04482630602163c0098263002e052c02582470656163404b8564802f004c0a587d5093a11e413a82b905a21592009c2630706052c3ea84a508be00dc025839f011a006c00b814d048e00fc027809f01ca05c429482af0eda004a04fc14b0faa127c26d84b904ea027c2b985950b0606040cc409f813e160439a81810622165a04fc5710e6a15aa027c235006e0234027880d013e084c00980c9033a0fd41b1855881130e7c13a83830fe2127c251848507a6012c1288089048a00d419580ab0ada161c3dd815906ad02ae1b580230b3615d41184073870601cc01b804b073e09d402082630d060c043ea849f087213e4067803f048e053400d808d0c0d00fe065803702e20abc0e882c30162004c01f810b0a5d022602582510f82005c40d4073873e09d402080150cca0054025839f00e60ab4128834d0f82091425182c3065613a4058873c80e700541cf836700e602243ea808f893e10e427c80cf0c01022617982f905c61a7c0c2813a80e700543d380730fb6127c21c87a50c5501ce35f83550c79006633a8005003209241318073011e0224055409781a20e7c13a8367012e206409580f3021e084c00981b90a0d02ae0258407048a0cac1cf827506ce1f5425184e903ba064c10980f30aca163404bc0d105cd023e0028675003201cc13180d700960924122832b0f82098c01b839f0faa128c27481dd0326084c058830105860abc11c83590aa101ce0258249048a0cf419b87c104c601cc04482c1057a0b941cf82750082023c24f843909f21e9406785df005e17f2047c39f04ea01043ea82f30c3a0f1410f80cd09f20164353843f07f2061426b407380960924122832b0f82098c01b839f0d061f5424f84a3087213a427c81dd0196064c0b88213055e1f1a00cc675000a006404b836b04de)))) (q (q (ReplayFast.packedGroup 6 0xce016801d000609c41458781094205cc0314021805a010c001812704e210dc21d84390dda123c219849f053a1f2c25a828b034e0d3c036400d8cc600b4072800c8027063c0094017831e1eaa009c32102e1004606e80d50be5003633f82690cc600b405e8678800700b4318808f001a1d7c2178285065a01cc001808304e2123c3e5832b006e19fc3408269072e16e2006c02d0066068c138828500260054014824d001a010c0eb80170a721ef42ab8011018a055c24281170f9a07c41d787bf09d610bc255848f02da1f2a00bc271086e10ec2478433056e1f2c0a087f90f9a07c40a381d906060f7c17e400d8066004c126802900b609c4142822b017a00440218101002e03140108783047a10e424282f90f9a07c43868319025200342174013802618c201dc0650872127c21b848f04e20a142df828b0f9600443b7839d06561b94370819f0f45004e009808f0cf1009e0cf839b08261a0a009c0130306009c132867e804f09a435c401384d2098c013827100ca10dc2478013007e1adc01d85528027004c032403f8d72041c35d40338c9e02843a3803304d2002c323403384e21e6c321400b84e20074005402d800615e2005c17d043d000e135867904ce000c020800b006609b42f1400384ce0184001800b04e2011c016803e808f0e9c00580a8807f11542e5403b85720bb2019c01f05f6017a005c26b0016022401d82670269002e13380890cca0224045800b04ce193413687af094210cc24f84b904e20bec01f80c90ca605740198057053e02cc16f84cb0c01002e0458089001609b41338047013618ea023c2850476093c0b780bf075a0bec05c863f02ba035c29e8537065610741a5403b808e01ac01d83a700dd00ee023803a80d70234023c08904ce011c03580f30f261e74300409b8f161a4a046c00b0d09022e030800281130184138800308aa0104030800304da09c437c832d0ede1b9c3718413011203b42e0408984e21be415881dd073a008c021819901ce10bc1a940558136022a020c061000609c437c878c801701841a380038142000c0058041050a01a403f40418142000c005857d00aa1e1c05080030016156c001849d091e0104388832b0fed010605080030016010202ac0a100061634005c67900aa0224023800b011a18243c3878f094203cc21987590f3a175a046c08d076e19e4044815f0f0d022633c808d04ce01d4093838303460bec2d480890f0d0236133805506d60a140c6866280df09c4145849d0dda027c3ba808d0c0d0156133826d00de00ec093804700d204fc138878d094210cc17d80a50eb20152037c06f04da16f2037c26700ea09b401fc285031a1ae2001c0a1000601bc00c8267007e029c0518662815303a42e540a7807e029c023800b008e02a430c87870f1e128407984330eb21e742f240a985f6011c3c3820502c204fc24f849d01f203ec24286ed091e0a742aa81490151029e01f86d50146199201fc5b90b6616a413882fb0faa1284219849d091e127c24284b90456078c01f859d05f6010c3e787bf053e02cc01980310b4207ac101406f8142000c00c8267014e0384115826d01a203ac360806f0b6d03ae01f85b1008e1e4c035813f0c4a03cc3ce85f481c3029c13686e3029a1702068c10b0b85029e1728127008600ec17d8787014a1284219875904da015609885b6807709b43694003814200ec2bc8679014e099c1b582fb04560a140218787093e128425c84330eb203441cf836700aa199c39a8785000603843f180b302a2172c075865281a31e1c2508433093a123c24f848506d60bec093866b050a053c0c640a784ce029c142826d00aa19a2053c075050a09b40c686c28113127c24e84a1090a123c219823e807702842bc804304ce00ec1b5812704e20a1404482fb0f0e127c24e84a10972121424784330eb2029c064820305960344008823f0bca1fcc30c40d1831a17643f9860c814f01d43c38043094210cc3ac826706d60a140c685e106d60a140c68787094210cc24f84b905f6099c3f980a700660a7c16f8600814f09c4115861103c61a82044c07504ce0dac142818d0cc900ee053803b05f609b413386bc807709c41158285008609b413382890d861af424f849d094200440b484b9091e10cc04485530eb20cbc2f187f30c2e034401d40a785ca049c142826d014e0bec05240a780d208dc0c640a585621284219849d091e127c242802302ae02943e78231054a029a0efc0b70ac1053e0d1823e814302842bc413580ea16d2052c023014a1f8a050c26b0141028e0ef83350046028a02ac01103190086010804304e2038410282b1016e127c24e84a1029e1214247843309de1f3c2a98055063204d20abc04304e2008c158820501c2127c24e80b7090a123c3e78231047a0f7c25f40a1846a02842bc41318f2601ac079822c82170bec361803f02c21e4c2fb80f30f3a189a050c0a1026218c43c3849d0dda0a7424787f7029209c42a984a10866127c25c878f01f203ec023813f05f600843d9875d02ae042c3b2422d8bc61e7430b413182620282101c3fd0e3104c6318822d00ea16aa050c1310c86011c369813f0406131c3f8839d0daa02843684203808e04fc010805d04e2127425086ed091e10cc14e87230fae1fdc2a987b30292055c23d84d9096e0aec1e58299023a) (q (ReplayFast.packedGroup 6 0x18c0a040ad80ba19e2041c053010501f61b3807c815705f407e40a9866e013a053c0cf0185029600c825b0c29028e00c825b0d6d028612d866281130544059817a80eb014c03a4029805205043ee823080eb001c03a817d00e501d604484c5000d0126039817d0e2610ec21981410d9500c6018804900ea1532024c1a7035214d2008c7f50021001e02480068037037400d404d82c60132033c0dd00cd01ae035807280a30144039400187720002046c72f00e5012e0ae80728007000c12d86ba807f07ec0ef817d089e00fa00dc799087a12ec21b805b0036012c3f7406f84960232030c14b0e5d00060308000805b00b4000404180de010204fc2ef0001027603780d8809f013c000400f801e000204dc105000102663e08000812301bc113408f84260002046c4cf0001022e0378178811301bc34d408780de1a62042c1a10001020e03781908103040c000407180e2000203fc06f0d2d00ce11980b7006617aa03ec00102fa14e421e845d087e11cc27184370452016c13f8475074200340f08427061a0c5401682cd043a0ffa021c043048101ee285851b02261452034c00100d2006203cc447027a1fe203bc17d033501d60d2853c803700743cb80dd0035018617f806080e7000400c80790c9d01be00c8079000101b6114843b056e10dc00e805b04f60b64117406b8a721cb439740698206139a033c7ed0e0a120a031c72d0aad0186209822280bf0b1408e402b80ee000200fc02b02aa02dc3bb801e80a3071c383404d839e049410483648077033439d401f803e00ea000c0010b5500360be800c807b0f0c1f58364807702dc04a4021802a198a000c01904c215e400c825f0002098c010805f0c9d00860268283032a19fc0be819c801b019c37480de80030064026825b01fe018400086d301ea1a5a000c04d000200ec34d4001809a003434880010f31003602680dd050600a42ab843f086e10ec23e86ed08660adc391803d08b2140c1fb87d70e0e03cc0068197101605940f38657068600841fe805080c3096c02fc20b0cc501460fa81f70436043c1ea805108c604bc0a24021830a02b41b3818506fd0036006869b0c1e1a4434b80210d390136026868080bb097400c404d8032096c006401584b60062006c663001a005433f404984c215e200ac06900920184395864f002a012600c8261009a068c02440558af2014e1308018809b193c00c807b0af1012e0558482809301a403e403b823e140a006c25f001900c62a48531035a151a001c0030ced00660018674800f162c001c00700061c5c1338663000f006414281f3000d00be05b85d0805b1c8408d4019800e09b438b40078c9e006403a802d04d2001c33f4019803209ac016c02d00ea16ac0018679005a095c017827700461e74079844309ea02cc2228461006100be3c98604805b0a14001802d0af20034105402d8af219e434082750f35001e00180150af1001605b85c88007198c090864f0cc6013403a86630006013400382850009001e13282750f3615fa001c6810cc60154001803b000e01d42bc4007899a1e6421c849f026e19f2001c285001a01d42c9819f0006084c3cc8049005a017417d8285001a0b5c121819f00ea1e6421d8433086e1bac220801d042603cc025870b0596021c060829f010a001c02980b3005e17ba016c21301e6133402f8285001a012c01686dd02b2191a02fc21300bb0a1400681030db1012621c849f05e9000e001828500910156331804d84ce0062025c285001a187a024c00d0d91011e0be8188800310fc0008436808b0a9c2e84021845214ec16584410041010605b85da807f02dc2f0400188e613a437680008077000c3364033858a037417b8760800305f41d08367032a0a0c0e28001091204ac27880db035e0e340a387d9008a08340e6402f806a0262010c05d036d00360068021005e00ec1d88339042a074419084f7021a106420b841b072200cc0b58139057e013201dc02f06720744209802f0762008419087c506720744091821504da043420880810672012c0248247015e04cc1b083eb07d2074c15f83d8805f09b4017403783de08440f64033884a1044202402f810601fc13283b5033e084c1cc8217006e00cc1da819f0732084c132802e806f00841da819f042604b40c582d502ce08940e0402184da19d413480208067042405881ba804318c40108678805f0bac0dd40218af2008413b879a804316ac01082730f3615e2010c00d0042020c40383c10dad008617d8020805b034c013c2cb01c500862bc800d004e0084327402784ca067c1da83990426085c1cb834102b20d1c12881b90f8214dc1758809037e06f40f284250a8610240bf86a880431d5c26f87d2801b19b40018674801700d404e80c700a9000e001800d005a00fc020800b0042098c3898037004e06040178046804f0034016800b0042098c019871280170034131800b008200fc01b800d005a000c013803b005e011c09d86d4804f002c020800d005a00fc01b801d000609c401d83b7005e011c04884e10b720cac0134047830a196201dc00b006e00b400e80330eaa00ea019c041007e00dc01681850d0a196439c83a7019600ca005c00d04c6002a020c5d100860f34016400b805a00fc00580370d2d00fe0068263007e00dc369403f84ca003201bc08f0059) (ReplayFast.packedGroup 5 0xfc3404005800a003a00cc00f008219f2000c00f06ce0e8400f804f067a026401284f300ee06d421f830b07f211cc013802b02a2064c01e808f1012085c1078421003200041494041800202aa00ac01500ba013201ec03d003100fe0378018805b0004016400b80ba002a01dc0010fd100e602e80f0806b00040fc403380021532018c0150d6100ae00081b0804f00040d940258786006200fc24b0031005e17f8018801f006412f867e8003000400c4005875219f2000c07304b6198c002804b0cfa000410e8656800b087432b802b000e001400f80310f7a10ec21980250c62000433e80570fea043c08a805d0da61ff414f880d004e187a000c05d0cf200ac003801f001e009431880310f7a10f422e84370dd608a402d8219000219fc3368681002e05dc33d4001800a00ac003801d00de00cc00086c68067072c01a82f700760a7c40680f70c3500960158007003e18c420480050432063c0e4828f004900c602e8031061619e406e84a88063022c0b98075004b0efc3d5400f80ba00ac003800f00c619e2007c02b000e08640a8804b035a06ac33e87bd078610ec21987f90232043c0078291006201c4296401f803e0282011c06706de1fba00fc02b000e1d24336802b000e05d43de843b056e103c33e806f0d0200ac00381750f7a10fc271825f0ee219fa00bc24b009e0cf404c80a9057a100402c4013803a018c11887f9011208ba007c00f002606b4038852e802701c4295400f801e06b40d48532801f152c0d28540800b0174015825b04320ad405d800f05fe1744017800701aa001403d8509010203ba002c05d014200ac00780070ba21e0c17f80050786096c10c809d054e087435386c5049602a404c804f057a0b0419e8092801f017412d82b50142008c00283c30056001c0078013013a07f40be8065087610cc01787f9008a01742f486d10d8a0354037807d0da9004e02e8013008207ec0be8032802702ec28e801300ba1b4c2f4807f02fa011c1b980d5043a144428f850904021a9a009c0230aae037401d843b0ba2021c2198451012a06b43bb400f814200140078073043a174403985570876114421980dd054e009400f86a900261912007c05d000a00ac007821d00fd003e02e825b0bd21a9c3c180130d8a00e412580a9001d001600280a080230fec14b40058cfa00ac039821d000a077c00883bf00e6008c0468431090a00fc18380610462157c2ae830b002d00fe02e857a802301740ef80510b320c1c2b1400580ba01cc015825b000a004401f806a800b0174039821d030e0efc039831300d612a418580b7000a005c2ee405987860bfc160805880c7))) (q (ReplayFast.packedGroup 4 0x4039800f09e610dc02d80ad0012000c018805f01450026039800f09e610ec15b817d015a08a438087b506a20a84004800100e6003c279843700b602b436581770d8d0026056800900361b6a004c073001e13cc21f84e3015a0d9c03680de800b0004039800f015a0b9402980170012027c003805b09e605f406e8437002a054c0ad800b000a1ed41a8830d0cda016c039800f09e610dc005843d097610ec21986eb015a1fe405a83170dea12dc1fd82c9002211ec00681110c4207a4053400b8002003c05680a50006075401840098572002c15c8005800201cc056800f00120c1c00385d109e605f406e87b5000a10fc21d8351053e0a94150847d08660c2c00a801f05ba0034365864900f2070c0e580350d59007e039800f09e610f425d8437091e0c0c05680dd0022113404b842d102a1f6200ac00100e6003c279843f08e605f402483a1004d00160008073001e13cc21b848f000a1f94336400b800e0004039800f09e6000c0a18030800b000402186ca800301cc007800108b610e4279805480030004007836b00e9000601e801f009e0cf404c803f000a02b4007805300aa13cc06e843f08e600ec013802b005a05440c980b3011e00bc01280010a4e151401980150c9207fc048820f03b6002a01ec01900a90016002800f0742) (q (ReplayFast.packedGroup 3 0x1c010800300e6003c279843b056e10cc00e80ad000a000437e87f9046200bc00486450396004a004c073001e13cc21b817d00b6008c0564001800219b2002c00f06d6020c05680dd000201cc00784f3087a12ec21b817d00b6130c1a8800500ce1cd41b787ef0d4500160008073001e13cc21d82b7086610fc23e817d015a1b1c354864500520ff40e1803480070084007836b0006014c00380ad01ba01cc279843b056e05f401282e500d2104c0028039010600dc2928523040e0fcc28287cd06a20a941508724800b009400184130012005c002809b05e1002619d80850735001601283eb0441000e0028053000e) (ReplayFast.packedGroup 0 0x100aa0064039400180a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13271 : (runProg 6 (evenMask 217) (s13271,get4 s13271 0) p13271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h68 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u4 := (R (R (R (R (R Z6811 u21 21) u44 44) u68 68) u85 85) u108 108)
  have u16 := (R (R (R (R (R Z7416 u21 21) u44 44) u80 80) u85 85) u108 108)
  have good : Claims4 f s13271 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1546,(R u128 Z3188 128),(R (R Z7322 u21 21) u85 85)⟩,⟨(R u72 (R Z402 u68 68) 72),(R u37 Z1973 37),Z3620,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z764,(R (R Z2483 u80 80) u108 108),Z3875,Z764⟩,⟨Z1113,(R Z2801 u117 117),(R (R Z6985 u44 44) u108 108),Z1113⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),(R u128 Z1645 128),(R u128 Z3314 128),(R (R Z7381 u44 44) u108 108)⟩,⟨Z511,Z2122,Z3691,Z7695⟩,⟨(R u65 Z859 65),Z2580,Z5038,(R u65 Z859 65)⟩,⟨Z1193,Z2863,Z7057,Z1193⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R Z1789 u36 36),Z3380,(R (R Z7532 u44 44) u108 108)⟩,⟨Z640,Z2214,Z3752,Z7760⟩,⟨Z935,Z2639,Z5399,Z935⟩,⟨Z1249,(R u128 Z2900 128),Z7160,Z1249⟩⟩,⟨⟨Z247,(R u102 (R u101 Z1935 101) 102),Z3495,(R (R Z7588 u21 21) u85 85)⟩,⟨Z689,(R Z2353 u38 38),Z3813,Z7833⟩,⟨Z1016,Z2695,(R (R Z6910 u44 44) u108 108),Z1016⟩,⟨(R u91 Z1426 91),(R u57 Z2956 57),(R (R Z7250 u44 44) u108 108),(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u27 Z1570 27),(R u128 Z3199 128),(R (R Z7328 u21 21) u85 85)⟩,⟨(R Z429 u25 25),(R (R (R Z2033 u8 8) u36 36) u38 38),Z3637,(R (R Z7625 u21 21) u85 85)⟩,⟨(R Z773 u80 80),(R (R Z2537 u97 97) u117 117),Z4912,(R Z773 u80 80)⟩,⟨Z1132,Z2815,(R (R Z7002 u44 44) u108 108),Z1132⟩⟩,⟨⟨(R u1 Z42 1),(R u37 (R u1 Z1666 1) 37),Z3322,(R (R Z7490 u21 21) u85 85)⟩,⟨(R u27 Z531 27),(R Z2140 u44 44),Z3708,(R (R Z7713 u44 44) u108 108)⟩,⟨Z890,Z2593,Z5174,Z890⟩,⟨Z1210,Z2872,(R (R Z7097 u21 21) u85 85),Z1210⟩⟩,⟨⟨(R u65 Z126 65),Z1847,Z3386,(R (R Z7550 u44 44) u108 108)⟩,⟨(R (R Z670 u69 69) u109 109),(R u37 Z2284 37),Z3775,(R (R Z7779 u44 44) u108 108)⟩,⟨(R u27 Z954 27),Z2648,(R Z5547 u36 36),(R u27 Z954 27)⟩,⟨Z1347,(R u128 Z2905 128),(R (R Z7208 u44 44) u108 108),Z1347⟩⟩,⟨⟨Z300,(R u102 (R u101 Z1939 101) 102),Z3514,(R (R Z7594 u21 21) u85 85)⟩,⟨Z707,Z2406,Z3824,Z707⟩,⟨Z1028,(R u37 Z2714 37),(R (R Z6946 u21 21) u85 85),Z1028⟩,⟨Z1463,(R u128 Z3089 128),(R (R Z7272 u44 44) u108 108),Z1463⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1590 91),(R u128 Z3239 128),Z7343⟩,⟨Z472,(R u72 Z2055 72),Z3644,(R (R Z7645 u44 44) u108 108)⟩,⟨(R u16 Z784 16),Z2554,Z4957,(R u16 Z784 16)⟩,⟨(R Z1145 u85 85),Z2841,(R (R Z7018 u44 44) u108 108),(R Z1145 u85 85)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1735 u36 36) u38 38),Z3352,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R u91 Z557 91),Z2162,Z3716,(R (R Z7734 u44 44) u108 108)⟩,⟨Z906,Z2613,(R Z5330 u36 36),Z906⟩,⟨(R Z1225 u8 8),Z2886,(R (R Z7104 u21 21) u85 85),(R Z1225 u8 8)⟩⟩,⟨⟨(R (R u4 Z162 4) u8 8),(R (R Z1870 u68 68) u108 108),Z3415,(R (R Z7572 u21 21) u85 85)⟩,⟨(R u16 Z675 16),(R u37 Z2291 37),Z3784,(R (R Z7818 u44 44) u108 108)⟩,⟨Z989,Z2656,(R Z5770 u36 36),Z989⟩,⟨(R u91 Z1381 91),(R u121 Z2932 121),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R u91 Z1381 91)⟩⟩,⟨⟨(R u72 Z334 72),(R u37 Z1959 37),Z3546,(R (R Z7601 u21 21) u85 85)⟩,⟨(R Z721 u80 80),(R (R Z2432 u103 103) u109 109),Z3835,(R Z721 u80 80)⟩,⟨(R Z1041 u68 68),Z2760,Z6953,(R Z1041 u68 68)⟩,⟨Z1500,(R u57 Z3111 57),(R (R Z7276 u44 44) u108 108),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1606,(R u128 Z3293 128),Z7360⟩,⟨Z507,(R u57 Z2076 57),Z3663,(R (R Z7668 u44 44) u108 108)⟩,⟨(R u16 Z796 16),Z2561,(R Z5019 u36 36),(R u16 Z796 16)⟩,⟨(R Z1169 u21 21),(R (R Z2856 u103 103) u117 117),Z7024,(R Z1169 u21 21)⟩⟩,⟨⟨(R Z87 u68 68),(R Z1762 u97 97),Z3373,(R (R Z7499 u21 21) u85 85)⟩,⟨(R u16 (R u4 Z582 4) 16),Z2170,Z3743,(R (R Z7751 u44 44) u108 108)⟩,⟨Z931,Z2626,(R Z5376 u36 36),Z931⟩,⟨(R u72 Z1235 72),(R u128 Z2893 128),(R (R Z7152 u44 44) u108 108),(R u72 Z1235 72)⟩⟩,⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),(R (R u37 Z1888 37) u38 38),Z3446,(R (R Z7582 u21 21) u85 85)⟩,⟨(R u16 Z684 16),Z2335,Z3792,(R (R Z7824 u44 44) u108 108)⟩,⟨(R u4 Z1005 4),Z2674,Z5848,(R u4 Z1005 4)⟩,⟨(R u27 Z1402 27),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7228,(R u27 Z1402 27)⟩⟩,⟨⟨(R u72 Z389 72),(R u37 Z1969 37),Z3577,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R u16 Z729 16),(R u16 Z2444 16),Z3861,(R u16 Z729 16)⟩,⟨Z1109,(R Z2774 u38 38),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z1109⟩,⟨Z1526,Z3158,(R (R Z7307 u21 21) u85 85),Z1526⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1552,Z3194,(R (R Z7324 u21 21) u85 85)⟩,⟨(R (R u72 (R Z405 u68 68) 72) u80 80),(R u37 Z1974 37),Z3632,(R (R Z7618 u21 21) u85 85)⟩,⟨Z765,(R u57 Z2490 57),Z3881,Z765⟩,⟨Z1114,Z2806,Z6987,Z1114⟩⟩,⟨⟨(R u4 (R u1 Z39 1) 4),(R u128 Z1647 128),(R u128 Z3315 128),Z7385⟩,⟨(R u27 Z518 27),Z2126,Z3694,(R (R Z7698 u44 44) u108 108)⟩,⟨(R u65 Z866 65),Z2583,Z5090,(R u65 Z866 65)⟩,⟨Z1201,Z2865,(R (R Z7061 u44 44) u108 108),Z1201⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z1813 u97 97) u103 103),Z3382,(R (R Z7546 u44 44) u108 108)⟩,⟨Z642,(R (R Z2219 u108 108) u123 123),Z3756,Z7766⟩,⟨(R u27 Z938 27),(R Z2642 u123 123),(R Z5466 u36 36),(R u27 Z938 27)⟩,⟨Z1307,(R u128 Z2902 128),Z7170,Z1307⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u102 (R u101 Z1936 101) 102),Z3508,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z702,(R Z2378 u109 109),Z3816,Z7834⟩,⟨Z1019,Z2696,Z6914,Z1019⟩,⟨(R u91 Z1428 91),(R u121 Z2975 121),Z7254,(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u27 Z1571 27),(R u128 Z3200 128),(R (R Z7330 u21 21) u85 85)⟩,⟨(R u65 Z434 65),(R (R (R Z2034 u8 8) u36 36) u38 38),Z3639,(R (R Z7627 u21 21) u85 85)⟩,⟨(R u16 Z778 16),Z2541,Z4928,(R u16 Z778 16)⟩,⟨Z1134,Z2827,(R (R Z7009 u44 44) u108 108),Z1134⟩⟩,⟨⟨(R u1 Z43 1),(R u37 (R u1 Z1672 1) 37),Z3326,(R (R Z7491 u21 21) u85 85)⟩,⟨(R u91 Z544 91),(R Z2141 u44 44),Z3710,(R (R Z7714 u44 44) u108 108)⟩,⟨Z894,Z2594,Z5201,Z894⟩,⟨Z1212,Z2875,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z1212⟩⟩,⟨⟨(R u65 Z127 65),Z1850,Z3390,(R (R Z7567 u21 21) u85 85)⟩,⟨Z671,(R u37 Z2285 37),Z3776,(R (R Z7780 u44 44) u108 108)⟩,⟨(R u91 Z973 91),Z2649,Z5568,(R u91 Z973 91)⟩,⟨Z1350,(R u57 Z2926 57),(R (R Z7217 u21 21) u85 85),Z1350⟩⟩,⟨⟨(R Z322 u8 8),(R u102 (R u101 Z1940 101) 102),Z3530,(R (R Z7595 u21 21) u85 85)⟩,⟨Z714,Z2427,Z3828,Z714⟩,⟨Z1030,Z2753,Z6948,Z1030⟩,⟨Z1483,(R u128 Z3096 128),(R (R Z7273 u44 44) u108 108),Z1483⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1592 91),(R u128 Z3245 128),Z7347⟩,⟨Z480,(R u72 Z2057 72),Z3645,Z7649⟩,⟨(R u16 Z787 16),Z2557,Z4962,(R u16 Z787 16)⟩,⟨Z1148,Z2850,(R (R Z7019 u44 44) u108 108),Z1148⟩⟩,⟨⟨(R u65 Z67 65),(R Z1737 u38 38),Z3353,(R (R Z7496 u21 21) u85 85)⟩,⟨Z565,(R Z2164 u108 108),Z3718,Z7746⟩,⟨Z910,(R Z2616 u59 59),Z5333,Z910⟩,⟨(R Z1227 u8 8),(R u128 Z2887 128),(R (R Z7105 u21 21) u85 85),(R Z1227 u8 8)⟩⟩,⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),(R u37 Z1879 37),Z3417,(R (R Z7578 u21 21) u85 85)⟩,⟨Z680,(R u37 Z2294 37),Z3786,(R (R Z7820 u44 44) u108 108)⟩,⟨(R u4 Z995 4),Z2660,(R Z5774 u36 36),(R u4 Z995 4)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u121 Z2933 121),(R (R Z7221 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R u37 Z1960 37),Z3550,(R (R Z7603 u21 21) u85 85)⟩,⟨Z724,Z2435,Z3839,Z724⟩,⟨Z1095,Z2764,Z6954,Z1095⟩,⟨Z1511,(R u57 Z3118 57),Z7280,Z1511⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u16 Z1618 16),(R u128 Z3294 128),(R (R Z7363 u44 44) u108 108)⟩,⟨Z508,(R u121 Z2093 121),Z3670,(R (R Z7670 u44 44) u108 108)⟩,⟨(R u16 (R Z798 u8 8) 16),Z2563,Z5022,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1180,(R Z2857 u103 103),Z7031,Z1180⟩⟩,⟨⟨Z88,Z1765,Z3375,Z7502⟩,⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z2193 u44 44) u59 59),Z3746,(R (R Z7752 u44 44) u108 108)⟩,⟨Z932,Z2627,(R Z5377 u36 36),Z932⟩,⟨(R u72 Z1237 72),(R u128 Z2896 128),(R (R Z7154 u44 44) u108 108),(R u72 Z1237 72)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u102 (R u101 Z1932 101) 102),Z3470,(R (R Z7583 u21 21) u85 85)⟩,⟨(R u16 Z685 16),Z2336,Z3799,(R (R Z7825 u44 44) u108 108)⟩,⟨(R u4 Z1006 4),Z2676,(R (R Z6894 u44 44) u108 108),(R u4 Z1006 4)⟩,⟨(R u91 Z1421 91),(R u57 Z2951 57),(R (R Z7231 u44 44) u108 108),(R u91 Z1421 91)⟩⟩,⟨⟨(R u72 Z395 72),(R u37 Z1970 37),Z3579,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R u16 Z732 16),(R u16 Z2450 16),Z3866,(R u16 Z732 16)⟩,⟨Z1110,(R Z2776 u38 38),(R (R Z6965 u21 21) u85 85),Z1110⟩,⟨Z1527,Z3166,Z7310,Z1527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u27 Z1559 27),(R u128 Z3195 128),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z406,Z2011,Z3633,(R (R Z7619 u21 21) u85 85)⟩,⟨Z768,(R u57 Z2493 57),Z3882,Z768⟩,⟨Z1115,Z2808,(R (R Z6994 u44 44) u108 108),Z1115⟩⟩,⟨⟨(R u1 Z40 1),(R u128 Z1650 128),(R u128 Z3316 128),Z7389⟩,⟨(R u27 Z522 27),Z2134,Z3696,(R (R Z7705 u44 44) u108 108)⟩,⟨(R (R Z878 u85 85) u89 89),Z2588,Z5101,(R (R Z878 u85 85) u89 89)⟩,⟨Z1206,Z2869,(R (R Z7082 u21 21) u85 85),Z1206⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1814 u97 97) u103 103),Z3384,(R (R Z7547 u44 44) u108 108)⟩,⟨(R (R Z666 u69 69) u109 109),(R u37 Z2278 37),Z3757,(R (R Z7776 u44 44) u108 108)⟩,⟨(R u27 Z941 27),(R Z2646 u123 123),(R Z5469 u36 36),(R u27 Z941 27)⟩,⟨(R Z1329 u25 25),(R u128 Z2903 128),(R (R Z7175 u21 21) u85 85),(R Z1329 u25 25)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R u102 (R u101 Z1937 101) 102),Z3509,(R (R Z7591 u21 21) u85 85)⟩,⟨Z703,Z2382,Z3817,Z7838⟩,⟨Z1022,Z2699,(R (R Z6925 u44 44) u108 108),Z1022⟩,⟨(R u91 Z1429 91),(R u121 Z2976 121),Z7255,(R u91 Z1429 91)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u27 Z1572 27),Z3203,Z7333⟩,⟨(R u65 Z437 65),(R (R Z2035 u8 8) u38 38),Z3641,(R (R Z7628 u21 21) u85 85)⟩,⟨(R u16 Z780 16),Z2547,Z4933,(R u16 Z780 16)⟩,⟨Z1138,Z2829,(R (R Z7016 u44 44) u108 108),Z1138⟩⟩,⟨⟨(R u1 Z44 1),Z1712,Z3341,(R (R Z7492 u21 21) u85 85)⟩,⟨(R u91 Z548 91),Z2150,Z3712,(R (R Z7716 u44 44) u108 108)⟩,⟨Z896,Z2600,(R Z5273 u36 36),Z896⟩,⟨Z1219,Z2878,(R (R Z7101 u21 21) u85 85),Z1219⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1866 u68 68) u108 108),Z3401,(R (R Z7568 u21 21) u85 85)⟩,⟨(R u16 Z672 16),(R u37 Z2287 37),Z3778,(R (R Z7797 u44 44) u108 108)⟩,⟨(R u91 Z977 91),Z2651,(R Z5713 u36 36),(R u91 Z977 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7218 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩⟩,⟨⟨(R Z323 u8 8),(R u102 (R u101 Z1941 101) 102),Z3538,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z716,(R (R Z2429 u103 103) u109 109),Z3830,Z716⟩,⟨Z1033,Z2755,Z6949,Z1033⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z3102 u108 108) u123 123),(R (R Z7274 u44 44) u108 108),(R (R Z1494 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1597 91),(R u128 Z3247 128),(R (R Z7355 u44 44) u108 108)⟩,⟨Z481,(R u57 Z2067 57),Z3651,Z7650⟩,⟨(R u16 Z789 16),Z2558,Z5003,(R u16 Z789 16)⟩,⟨Z1158,(R (R Z2853 u103 103) u117 117),Z7022,Z1158⟩⟩,⟨⟨(R u65 Z69 65),(R u102 Z1749 102),Z3359,(R (R Z7497 u21 21) u85 85)⟩,⟨(R u16 (R u4 Z570 4) 16),(R Z2165 u108 108),Z3721,(R (R Z7748 u44 44) u108 108)⟩,⟨Z921,(R Z2618 u59 59),(R Z5363 u36 36),Z921⟩,⟨(R u72 Z1230 72),Z2889,(R (R Z7130 u44 44) u108 108),(R u72 Z1230 72)⟩⟩,⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),(R u37 Z1880 37),Z3420,(R (R Z7579 u21 21) u85 85)⟩,⟨(R u16 Z682 16),(R u37 Z2296 37),Z3789,(R (R Z7821 u44 44) u108 108)⟩,⟨(R u4 Z1001 4),Z2662,(R Z5776 u36 36),(R u4 Z1001 4)⟩,⟨(R u27 Z1396 27),(R u121 Z2940 121),(R (R Z7222 u21 21) u85 85),(R u27 Z1396 27)⟩⟩,⟨⟨(R u72 Z382 72),(R u37 Z1961 37),Z3563,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R u16 Z726 16),Z2437,Z3840,(R u16 Z726 16)⟩,⟨Z1107,Z2766,Z6955,Z1107⟩,⟨Z1524,(R u121 Z3138 121),Z7284,Z1524⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u16 Z1620 16),(R u128 Z3307 128),(R (R Z7377 u44 44) u108 108)⟩,⟨Z509,(R u121 Z2106 121),Z3689,(R (R Z7671 u44 44) u108 108)⟩,⟨(R u16 (R Z799 u8 8) 16),Z2571,Z5025,(R u16 (R Z799 u8 8) 16)⟩,⟨Z1182,Z2859,(R (R Z7040 u21 21) u85 85),Z1182⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R Z1787 u36 36),Z3376,Z7526⟩,⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z2207,Z3749,Z7756⟩,⟨Z933,Z2630,(R Z5378 u36 36),Z933⟩,⟨(R u72 Z1239 72),Z2898,(R (R Z7155 u44 44) u108 108),(R u72 Z1239 72)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u102 (R u101 Z1933 101) 102),Z3472,(R (R Z7584 u21 21) u85 85)⟩,⟨(R u16 Z686 16),Z2341,Z3810,(R (R Z7827 u44 44) u108 108)⟩,⟨(R u4 Z1008 4),Z2679,Z6903,(R u4 Z1008 4)⟩,⟨(R u91 Z1423 91),(R u57 Z2952 57),(R (R Z7241 u44 44) u108 108),(R u91 Z1423 91)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),(R u37 Z1971 37),Z3603,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R u16 Z733 16),(R u128 Z2464 128),Z3868,(R u16 Z733 16)⟩,⟨Z1111,(R Z2777 u38 38),(R (R Z6967 u21 21) u85 85),Z1111⟩,⟨Z1533,Z3178,Z7314,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u27 Z1566 27),(R u128 Z3197 128),(R (R Z7326 u21 21) u85 85)⟩,⟨(R u1 Z411 1),(R (R Z2032 u36 36) u38 38),Z3635,(R (R Z7623 u21 21) u85 85)⟩,⟨Z770,(R u121 Z2529 121),Z4539,Z770⟩,⟨(R Z1117 u21 21),Z2810,Z6997,(R Z1117 u21 21)⟩⟩,⟨⟨(R u1 Z41 1),(R Z1653 u80 80),Z3317,Z7395⟩,⟨(R u27 Z528 27),Z2135,Z3707,(R (R Z7712 u44 44) u108 108)⟩,⟨Z883,Z2590,(R Z5153 u36 36),Z883⟩,⟨Z1208,Z2871,(R (R Z7096 u21 21) u85 85),Z1208⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1817 u97 97) u103 103),Z3385,(R (R Z7549 u44 44) u108 108)⟩,⟨(R (R Z669 u69 69) u109 109),(R u37 Z2281 37),Z3763,(R (R Z7777 u44 44) u108 108)⟩,⟨(R u27 Z945 27),Z2647,(R Z5532 u36 36),(R u27 Z945 27)⟩,⟨Z1344,Z2904,(R (R Z7202 u21 21) u85 85),Z1344⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R u102 (R u101 Z1938 101) 102),Z3512,(R (R Z7592 u21 21) u85 85)⟩,⟨Z704,Z2404,Z3823,Z7840⟩,⟨Z1026,(R u37 Z2703 37),Z6926,Z1026⟩,⟨Z1447,(R u121 Z2980 121),(R (R Z7258 u44 44) u108 108),Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1585 91),(R (R Z3234 u59 59) u64 64),(R (R Z7336 u44 44) u108 108)⟩,⟨Z459,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3642,Z7644⟩,⟨(R u16 Z783 16),Z2553,(R Z4956 u36 36),(R u16 Z783 16)⟩,⟨Z1139,Z2830,(R (R Z7017 u44 44) u108 108),Z1139⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1734 u36 36) u38 38),Z3351,(R (R Z7493 u21 21) u85 85)⟩,⟨(R u91 Z554 91),Z2152,Z3713,Z7718⟩,⟨Z898,Z2606,Z5294,Z898⟩,⟨(R Z1224 u8 8),(R Z2881 u64 64),(R (R Z7103 u21 21) u85 85),(R Z1224 u8 8)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1867 u68 68),Z3413,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R u16 Z673 16),(R u37 Z2290 37),Z3780,(R (R Z7799 u44 44) u108 108)⟩,⟨Z985,Z2654,Z5734,Z985⟩,⟨(R u91 Z1380 91),(R u121 Z2931 121),(R (R Z7219 u21 21) u85 85),(R u91 Z1380 91)⟩⟩,⟨⟨(R Z324 u8 8),(R u102 Z1957 102),Z3545,(R (R Z7599 u21 21) u85 85)⟩,⟨(R Z719 u80 80),(R (R Z2430 u103 103) u109 109),Z3833,(R Z719 u80 80)⟩,⟨(R Z1038 u68 68),Z2758,(R (R Z6952 u44 44) u108 108),(R Z1038 u68 68)⟩,⟨(R (R Z1495 u85 85) u89 89),(R u57 Z3110 57),(R (R Z7275 u44 44) u108 108),(R (R Z1495 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1598 91),(R u128 Z3291 128),Z7359⟩,⟨Z506,(R u57 Z2070 57),Z3661,(R (R Z7667 u44 44) u108 108)⟩,⟨(R u16 Z790 16),Z2560,Z5008,(R u16 Z790 16)⟩,⟨Z1167,(R (R Z2855 u103 103) u117 117),Z7023,Z1167⟩⟩,⟨⟨(R u65 Z70 65),(R u102 Z1750 102),Z3372,(R (R Z7498 u21 21) u85 85)⟩,⟨(R u16 (R u4 Z576 4) 16),(R Z2169 u108 108),Z3724,(R (R Z7749 u44 44) u108 108)⟩,⟨Z930,Z2623,(R Z5375 u36 36),Z930⟩,⟨(R u72 Z1233 72),Z2892,Z7134,(R u72 Z1233 72)⟩⟩,⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),(R u37 Z1885 37),Z3441,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108)⟩,⟨(R u16 Z683 16),Z2329,Z3791,(R (R Z7823 u44 44) u108 108)⟩,⟨(R u4 Z1003 4),(R Z2670 u36 36),(R Z5780 u36 36),(R u4 Z1003 4)⟩,⟨(R u27 Z1399 27),(R u121 Z2942 121),(R (R Z7223 u21 21) u85 85),(R u27 Z1399 27)⟩⟩,⟨⟨(R u72 Z383 72),(R u37 Z1962 37),Z3572,(R (R Z7610 u21 21) u85 85)⟩,⟨(R u16 Z728 16),(R u16 Z2439 16),Z3854,(R u16 Z728 16)⟩,⟨Z1108,Z2771,(R (R Z6960 u21 21) u85 85),Z1108⟩,⟨Z1525,(R u121 Z3144 121),Z7290,Z1525⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u128 Z1641 128),(R u128 Z3311 128),(R (R Z7380 u44 44) u108 108)⟩,⟨Z510,Z2117,Z3690,Z7692⟩,⟨(R u16 (R Z803 u8 8) 16),Z2574,Z5027,(R u16 (R Z803 u8 8) 16)⟩,⟨Z1184,Z2862,(R (R Z7055 u21 21) u85 85),Z1184⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R Z1788 u36 36),Z3378,Z7528⟩,⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z2211,Z3750,Z7759⟩,⟨Z934,Z2632,(R Z5379 u36 36),Z934⟩,⟨(R u72 Z1244 72),(R u128 Z2899 128),Z7159,(R u72 Z1244 72)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u102 (R u101 Z1934 101) 102),Z3475,(R (R Z7585 u21 21) u85 85)⟩,⟨(R u16 Z687 16),(R Z2351 u38 38),Z3811,(R (R Z7828 u44 44) u108 108)⟩,⟨Z1011,Z2681,Z6906,Z1011⟩,⟨(R u91 Z1424 91),(R u57 Z2954 57),Z7242,(R u91 Z1424 91)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R u37 Z1972 37),Z3613,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108)⟩,⟨Z761,(R u128 Z2469 128),Z3873,Z761⟩,⟨Z1112,(R Z2778 u38 38),(R (R Z6968 u21 21) u85 85),Z1112⟩,⟨Z1540,(R Z3181 u64 64),(R (R Z7321 u21 21) u85 85),Z1540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13271 ok13271)
