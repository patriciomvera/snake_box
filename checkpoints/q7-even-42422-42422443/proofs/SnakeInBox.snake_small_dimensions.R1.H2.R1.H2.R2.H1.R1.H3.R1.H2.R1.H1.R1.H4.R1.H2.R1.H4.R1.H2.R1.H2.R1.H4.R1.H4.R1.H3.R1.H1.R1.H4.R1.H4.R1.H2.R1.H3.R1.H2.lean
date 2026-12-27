import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s26206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 8412426952121298173980) (lf 128104447385737) (lf 128104447385737)) (node (lf 745549) (lf 135805256401000) (lf 745549) (lf 745549)) (node (lf 16712016101) (lf 1062934183985119258) (lf 16712016101) (lf 16712016101))) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447589) (lf 8486511165991677591580) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 1044942877702815812) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753462198504) (lf 9445804912619148918820) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 85232590957988797898440714) (lf 878296495940796446) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311931) (lf 9371846801737359360040) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057749) (lf 1044919785072951322) (lf 68725987057749) (lf 68725987057749)) (lf 8523849851)) (node (node (lf 6510092319) (lf 1144021520219095098) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 8265096203806836424750) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 999880490532716564) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023808577))) (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 128655344124066) (lf 9371702679952213475356) (lf 128655344124066) (lf 128655344124066)) (node (lf 1053962173398220994) (lf 122057804316766) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1925347) (lf 1044938477173276732) (lf 1925347) (lf 1925347))) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2023609) (lf 7895981169550786134046) (lf 2023609) (lf 2023609)) (node (lf 14967038163) (lf 1112516666208354398) (lf 14967038163) (lf 14967038163)) (node (lf 2056403) (lf 9445795942803289505896) (lf 2056403) (lf 2056403))) (node (node (lf 4093878299) (lf 900827139132686376) (lf 4093878299) (lf 4093878299)) (node (lf 95509714830349899919622172) (lf 9372080988917983051816) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103053717661) (lf 1044938476770623548) (lf 139103053717661) (lf 139103053717661)) (lf 70926889558125)) (node (node (lf 1368227) (lf 1026930679290298440) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 9371846814931498893376) (lf 1630403) (lf 1630403)) (node (lf 130307497681061) (lf 1044925282899525668) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751809))) (node (node (node (lf 11074183301) (lf 3244381) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763625100) (lf 8264925057125391384604) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 130851414065203) (lf 7449731143) (lf 7449731143)) (node (lf 15906726061) (lf 1044956069359321180) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957683957892) (lf 878288798956634136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543145) (lf 6862963506918730334248) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 127552745177192) (lf 15101239497) (lf 15101239497)) (lf 7852433461)) (node (node (lf 121506572181645) (lf 1116999921515298860) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472877) (lf 9150485875051465343020) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862875) (lf 1153030365385850950) (lf 140202833862875) (lf 140202833862875)) (lf 141304224653501)) (node (node (lf 99517413531813) (lf 1144030866671910996) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 9371954905720602493000) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041038983332) (lf 999920072951316572) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490073))) (node (node (node (lf 92919001325701) (lf 3408231) (lf 92919001325701) (lf 92919001325701)) (node (lf 368681) (lf 9150449837458353291292) (lf 368681) (lf 368681)) (node (lf 1843401) (lf 1062947929356861476) (lf 1843401) (lf 1843401)) (node (lf 17114718439) (lf 8560136008302017871892) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 878296495806578716) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 8412526037910170271784) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 693635715602530324) (lf 1794139) (lf 1794139)) (lf 2089207)) (node (node (lf 122608365592731) (lf 900827139937992756) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 9298185928430976794668) (lf 4228341807) (lf 4228341807)) (node (lf 8657838175) (lf 84671925944346) (lf 8657838175) (lf 8657838175)) (lf 70927023595583)) (node (node (lf 11745435815) (lf 1135033563021803622) (lf 11745435815) (lf 11745435815)) (node (lf 110514274869385) (lf 9372081019704308629600) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498665) (lf 846758103336058900) (lf 57731273498665) (lf 57731273498665)) (lf 3375413)))) (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 1044928033423917192) (lf 6346436651858344083484) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 745483) (lf 12013650060) (lf 745483) (lf 745483)) (node (lf 16712016073) (lf 882795696448110628) (lf 16712016073) (lf 16712016073))) (node (node (lf 113261375897743) (lf 3391859) (lf 113261375897743) (lf 113261375897743)) (node (lf 134702859460773) (lf 8486529180390187106332) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804037) (lf 1112519962998456388) (lf 14832804037) (lf 14832804037)) (node (lf 811091) (lf 8781532987974186729532) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 954870333990141982) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064438813) (lf 8412724196293774934056) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556701) (lf 846766899026427940) (lf 68725718556701) (lf 68725718556701)) (lf 17114833147)) (node (node (lf 532509) (lf 963877535526600768) (lf 532509) (lf 532509)) (node (lf 1056833) (lf 8486367063997741006900) (lf 1056833) (lf 1056833)) (node (lf 59930162520101) (lf 1153002877863591956) (lf 59930162520101) (lf 59930162520101)) (lf 70926889394241))) (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7315365933) (lf 7379472334386467536924) (lf 7315365933) (lf 7315365933)) (node (lf 1679557) (lf 135805524869228) (lf 1679557) (lf 1679557)) (node (lf 59930565189677) (lf 891820487888912452) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 86321931657363) (lf 3539325) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564839) (lf 9297933719155262193694) (lf 1564839) (lf 1564839)) (node (lf 14430036119) (lf 1153057309192093790) (lf 14430036119) (lf 14430036119)) (lf 1728691)) (node (node (lf 51131384569883) (lf 1026927928699289640) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187741) (lf 7822257251347178405932) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811278492) (lf 891820487486259268) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 68726792364093)) (node (node (lf 29140078370853) (lf 1135017065582231563) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 9298185939426093072448) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132901) (lf 882808890453426236) (lf 130307766132901) (lf 130307766132901)) (lf 17249018049))) (node (node (node (lf 9597689991) (lf 3162463) (lf 9597689991) (lf 9597689991)) (node (lf 12819226767) (lf 9371729701549977747484) (lf 12819226767) (lf 12819226767)) (node (lf 1958095) (lf 806234503185203220) (lf 1958095) (lf 1958095)) (node (lf 16980484325) (lf 1044957168870948958) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838725143) (lf 878307490654584856) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 8412490009113151242280) (lf 8120639529) (lf 8120639529)) (node (lf 14295834777) (lf 81373391028244) (lf 14295834777) (lf 14295834777)) (lf 16712114357)) (node (node (lf 990878240020267148) (lf 878307492130979886) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139100905971869) (lf 8265096202707324796972) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862815) (lf 1071977666720940124) (lf 140202833862815) (lf 140202833862815)) (lf 139104664395965)) (node (node (lf 125906229436549) (lf 1117010368419266646) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 9371972920119112007752) (lf 118210990497927) (lf 118210990497927)) (node (lf 108203214782563847118798886) (lf 1153042460282191964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277083))) (node (node (node (lf 900803497552822404) (lf 3309929) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 434227) (lf 8412616103305648078876) (lf 434227) (lf 434227)) (node (lf 14698586323) (lf 990895284127760444) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994799) (lf 8560280123490093989908) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893321) (lf 864776894657298443) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558541550665754) (lf 9297996775047603634216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967087323) (lf 891794099207192596) (lf 14967087323) (lf 14967087323)) (lf 13872528070710259515496)) (node (node (lf 999886538786652302) (lf 1035935128759353396) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 108861181755462) (lf 1843423) (lf 1843423)) (lf 140204578824415)) (node (node (lf 15503515811) (lf 1144052856904466556) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 16577036424) (lf 13490512009) (lf 13490512009)) (node (lf 66527500738633) (lf 999880490666934292) (lf 66527500738633) (lf 66527500738633)) (lf 3506485)))) (node (node (node (node (lf 548899) (lf 3260741) (lf 548899) (lf 548899)) (node (lf 12550791341) (lf 7084306414808068325404) (lf 12550791341) (lf 12550791341)) (node (lf 1794253) (lf 135800021942298) (lf 1794253) (lf 1794253)) (node (lf 1925227) (lf 1044925283033743396) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 3408249) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 9150620974244193681436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 1112510067527876678) (lf 14295802005) (lf 14295802005)) (node (lf 2007267) (lf 8707755023276515573828) (lf 2007267) (lf 2007267))) (node (node (lf 120409073901723) (lf 1116999920575774750) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221977629) (lf 9371954888128416448552) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121531399715726917660) (lf 999889286357303332) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 17114816747)) (node (node (lf 6510092313) (lf 1116999922857476160) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620231151800) (lf 8486511179185817124916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731139018789) (lf 990876589812842522) (lf 57731139018789) (lf 57731139018789)) (lf 141304359002361))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 15906218149) (lf 8486276978811053899804) (lf 15906218149) (lf 15906218149)) (node (lf 14832738501) (lf 98417297702948) (lf 14832738501) (lf 14832738501)) (node (lf 13429788191944845590604) (lf 1062957273729302596) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023591) (lf 7084360459103108497438) (lf 2023591) (lf 2023591)) (node (lf 16711868629) (lf 81373256810516) (lf 16711868629) (lf 16711868629)) (lf 8121131109)) (node (node (lf 51131384569877) (lf 1144021519011135528) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021045) (lf 7822284272944942678060) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701915) (lf 1062957273326649412) (lf 69825498701915) (lf 69825498701915)) (lf 141304224768189)) (node (node (lf 55528894275589) (lf 1144024269602144328) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115943859833552900) (lf 9372062987713613070400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134706081079461) (lf 1153024868096147516) (lf 134706081079461) (lf 134706081079461)) (lf 3326211))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 7822257242551085383708) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 846775147242684452) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 1062977064938602600) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 1008913529116033048) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 6641611585233067819048) (lf 12416622745) (lf 12416622745)) (node (lf 16711950489) (lf 107761670094916) (lf 16711950489) (lf 16711950489)) (lf 16443547861)) (node (node (lf 1302559) (lf 1008913530592428078) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401632412) (lf 8265105209906579554348) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918371161194702) (lf 1153043559525384286) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513900345000124)) (node (node (lf 8412526037914533249156) (lf 1117015865977405536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 9298276015816687157320) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 1153043559793819742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178789))) (node (node (node (lf 900812294652502148) (lf 3244397) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1466531) (lf 8265096193911231774748) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 1062952878165819452) (lf 1744981) (lf 1744981)) (node (lf 1958125) (lf 8117450182627737239578) (lf 1958125) (lf 1958125))) (node (node (lf 12416393353) (lf 954870333855924252) (lf 12416393353) (lf 12416393353)) (node (lf 16845873339) (lf 8486367057400671240232) (lf 16845873339) (lf 16845873339)) (node (lf 14967070931) (lf 1071938084302340116) (lf 14967070931) (lf 14967070931)) (lf 13872528070710259417144)) (node (node (lf 2080612377) (lf 878307492936286266) (lf 2080612377) (lf 2080612377)) (node (lf 12953575583) (lf 7379562416274619760686) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 129751902683244) (lf 17248821469) (lf 17248821469)) (lf 9445881521099733975230)) (node (node (lf 1384489) (lf 9371846792941266337816) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 103366106611772) (lf 15638012101) (lf 15638012101)) (node (lf 13282196222757368004680) (lf 1153002877997809684) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 102266259734690) (lf 8412471988117571960860) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925327) (lf 135802840514628) (lf 1925327) (lf 1925327)) (node (lf 1941739) (lf 882808890587643964) (lf 1941739) (lf 1941739))) (node (node (lf 29139004497941) (lf 3506553) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515699) (lf 9372080982320913285148) (lf 1515699) (lf 1515699)) (node (lf 52232641470535) (lf 1112511168515915868) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023651) (lf 8707908145663846449220) (lf 2023651) (lf 2023651))) (node (node (lf 981886983818403986) (lf 878297596123529256) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570810925) (lf 9371972902526925963304) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766813) (lf 1153011673688178724) (lf 139103053766813) (lf 139103053766813)) (lf 16846119099)) (node (node (lf 6644080675) (lf 1144021520621748288) (lf 6644080675) (lf 6644080675)) (node (lf 1597507) (lf 9298185936127558189114) (lf 1597507) (lf 1597507)) (node (lf 107598382910851810972958756) (lf 846766899294863396) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 17249067233))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 6862972507520915324956) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738445) (lf 135804451143772) (lf 14832738445) (lf 14832738445)) (node (lf 110016824868412175078228012) (lf 999907978457628742) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 6641530511650192507012) (lf 3277185) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 9371954882630858309662) (lf 4362543157) (lf 4362543157)) (node (lf 15101255833) (lf 107761535877188) (lf 15101255833) (lf 15101255833)) (lf 8389566549)) (node (node (lf 103914386186381) (lf 900814488306286603) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138605) (lf 9150449846254446313516) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364418591) (lf 999907978054975558) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719085)) (node (node (lf 95119098552483) (lf 1035944475614822484) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412670170696942895236) (lf 9371909869724328706120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229092) (lf 1062957273595084868) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227925))) (node (node (node (lf 13356032135) (lf 3391845) (lf 13356032135) (lf 13356032135)) (node (lf 4362461225) (lf 9150422815860589019164) (lf 4362461225) (lf 4362461225)) (node (lf 1695945) (lf 990890335318802468) (lf 1695945) (lf 1695945)) (node (lf 13503584176538449985582) (lf 1153051256509431916) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429708439) (lf 1135014318682636312) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 9297942731852075089960) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227672) (lf 127552879394920) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1040503)) (node (node (lf 87421577519247) (lf 1135014320159031342) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 9150593961442522431532) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 1071986462813962348) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2089087)) (node (node (lf 3154452519) (lf 1117018065000661092) (lf 3154452519) (lf 3154452519)) (node (lf 57729259987013) (lf 9150621006130030886998) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 1071986463082397804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457321))) (node (node (node (lf 112160656171140) (lf 3162479) (lf 112160656171140) (lf 112160656171140)) (node (lf 33538661720085) (lf 9371900838335818137628) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 1153057306910392380) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248919785) (lf 8781532974780047196196) (lf 17248919785) (lf 17248919785))) (node (node (lf 32437673615379) (lf 1134992876326060043) (lf 32437673615379) (lf 32437673615379)) (node (lf 1548349) (lf 8412616109902717845544) (lf 1548349) (lf 1548349)) (node (lf 16846119067) (lf 882790198487318554) (lf 16846119067) (lf 16846119067)) (lf 17249018089)) (node (node (lf 4362330137) (lf 1026927929907249210) (lf 4362330137) (lf 4362330137)) (node (lf 17114325179) (lf 9150449847353957941294) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 738671712144752660) (lf 15504023779) (lf 15504023779)) (lf 70927023841401)) (node (node (lf 128104447402149) (lf 7379409283991684235292) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646729) (lf 108863664750662) (lf 1646729) (lf 1646729)) (node (lf 128108608659625) (lf 891797398144729114) (lf 128108608659625) (lf 128108608659625)) (lf 3359035))))) (node (node (node (node (node (lf 90117) (lf 3309885) (lf 90117) (lf 90117)) (node (lf 128105521160329) (lf 9150296715071022415900) (lf 128105521160329) (lf 128105521160329)) (node (lf 876621) (lf 129754385678444) (lf 876621) (lf 876621)) (node (lf 15638241481) (lf 1071941383239876634) (lf 15638241481) (lf 15638241481))) (node (node (lf 95668115988614) (lf 3309935) (lf 95668115988614) (lf 95668115988614)) (node (lf 103916265447573) (lf 9150593952646429409308) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509764628) (lf 1112516664463523908) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 958563) (lf 7305793462074738245692) (lf 958563) (lf 958563))) (node (node (lf 87421711769747) (lf 878297595452440606) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064504365) (lf 8265096200508301541416) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555767837) (lf 1062934183582466074) (lf 53332555767837) (lf 53332555767837)) (lf 8389615723)) (node (node (lf 237593) (lf 900825483422728203) (lf 237593) (lf 237593)) (node (lf 532541) (lf 9298113871936450363438) (lf 532541) (lf 532541)) (node (lf 1876069) (lf 1044916486806503444) (lf 1876069) (lf 1876069)) (lf 70927023611969))) (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 6420241642551826022428) (lf 1417261) (lf 1417261)) (node (lf 6241755205) (lf 127555362455656) (lf 6241755205) (lf 6241755205)) (node (lf 2056427) (lf 1062952875682791484) (lf 2056427) (lf 2056427))) (node (node (lf 83418980732527781374738436) (lf 3391869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564851) (lf 8264916051025648255006) (lf 1564851) (lf 1564851)) (node (lf 14430134471) (lf 1112518865231642718) (lf 14430134471) (lf 14430134471)) (lf 2056371)) (node (node (lf 6241361947) (lf 954870334661230632) (lf 6241361947) (lf 6241361947)) (node (lf 95509714830349899516968988) (lf 9150368781461153497132) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976811344076) (lf 1062952875280138300) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889492573)) (node (node (lf 1859747) (lf 1035937872303685643) (lf 1859747) (lf 1859747)) (node (lf 1728707) (lf 9150593972437638709312) (lf 1728707) (lf 1728707)) (node (lf 125909316706469) (lf 1062939681409040420) (lf 125909316706469) (lf 125909316706469)) (lf 17249050849))) (node (node (node (lf 13221666949) (lf 3277149) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 8412499009715336232988) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 130853897355374) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639781) (lf 1062970467868835932) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230220957885309060) (lf 878294296514854936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543129) (lf 7084324435803647606824) (lf 4362543129) (lf 4362543129)) (node (lf 16711950549) (lf 129751768432748) (lf 16711950549) (lf 16711950549)) (lf 16980582645)) (node (node (lf 121508719730837) (lf 1135014320024813612) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472861) (lf 9298059827641410191404) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025195679) (lf 999920072682881116) (lf 123710025195679) (lf 123710025195679)) (lf 141304224522429)) (node (node (lf 125905692598437) (lf 1008923977362178134) (lf 125905692598437) (lf 125905692598437)) (node (lf 56629748359175) (lf 8486529204579442917448) (lf 56629748359175) (lf 56629748359175)) (node (lf 1892455) (lf 1044956069225103452) (lf 1892455) (lf 1892455)) (lf 3162395))) (node (node (node (lf 110511187370117) (lf 3457383) (lf 110511187370117) (lf 110511187370117)) (node (lf 532525) (lf 9298023790048298139676) (lf 532525) (lf 532525)) (node (lf 123159128408264) (lf 1153019921904435236) (lf 123159128408264) (lf 123159128408264)) (node (lf 16040911023) (lf 8117450179329202356244) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410069) (lf 878297595318222876) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399003) (lf 8486313014205142695976) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376104027) (lf 738671711876317204) (lf 6376104027) (lf 6376104027)) (lf 2023655)) (node (node (lf 122606218043535) (lf 954870335466537012) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 9150620983040286703660) (lf 4228341791) (lf 4228341791)) (node (lf 8657838173) (lf 90169484083236) (lf 8657838173) (lf 8657838173)) (lf 115457138711704186634747998)) (node (node (lf 11342766215) (lf 1144040762276560998) (lf 11342766215) (lf 11342766215)) (node (lf 1646791) (lf 9150621013826612281444) (lf 1646791) (lf 1646791)) (node (lf 66527500755017) (lf 882786900355088404) (lf 66527500755017) (lf 66527500755017)) (lf 3391797)))) (node (node (node (node (lf 286731) (lf 3178821) (lf 286731) (lf 286731)) (node (lf 1044936279962468488) (lf 6420223628153316507676) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99740291233317385855844362) (lf 16577052812) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16712016041) (lf 891802895702868004) (lf 16712016041) (lf 16712016041))) (node (node (lf 927837191354310790) (lf 3539315) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134702859460757) (lf 9150611967044938924060) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443482325) (lf 1153029268759904324) (lf 16443482325) (lf 16443482325)) (node (lf 111830139851395718072385586) (lf 9445615774628938547260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073885339) (lf 1008913529518686238) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570860077) (lf 8486511172588747358248) (lf 68723570860077) (lf 68723570860077)) (node (lf 105181121531399715726983244) (lf 882795696045457444) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 16980599019)) (node (node (lf 794653) (lf 1008913531800387648) (lf 794653) (lf 794653)) (node (lf 141300197744829) (lf 9298023803242437673012) (lf 141300197744829) (lf 141300197744829)) (node (lf 55531981545509) (lf 738675010679635994) (lf 55531981545509) (lf 55531981545509)) (lf 70926620958785))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 7822194192156302082076) (lf 59927477723173) (lf 59927477723173)) (node (lf 1810637) (lf 130853897338990) (lf 1810637) (lf 1810637)) (node (lf 68726792478765) (lf 990899679691243588) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564823) (lf 9371720695450234617886) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 1062977067421630568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9224480056518695862450)) (node (node (lf 4093878293) (lf 1035935127954047016) (lf 4093878293) (lf 4093878293)) (node (lf 139101174472891) (lf 9297996777246626889772) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298154428528259072156) (lf 990899679288590404) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 114852675792889672658419772)) (node (node (lf 55528357437477) (lf 1135017070347386952) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681115943860034904130) (lf 9371972915721065496640) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 134705812644005) (lf 990895281510514748) (lf 134705812644005) (lf 134705812644005)) (lf 17248821441))) (node (node (node (lf 10134560903) (lf 3211615) (lf 10134560903) (lf 10134560903)) (node (lf 16040583343) (lf 7084360458003596869660) (lf 16040583343) (lf 16040583343)) (node (lf 1695887) (lf 882803943187972116) (lf 1695887) (lf 1695887)) (node (lf 15906676909) (lf 1062971567380463710) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893331) (lf 900827138058944536) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 8486276985408123666472) (lf 8120639513) (lf 8120639513)) (node (lf 16711852185) (lf 84671925911578) (lf 16711852185) (lf 16711852185)) (lf 16980549861)) (node (node (lf 990895282651873428) (lf 900827139535339566) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100905906333) (lf 9150539918246993887276) (lf 139100905906333) (lf 139100905906333)) (node (lf 122610245099679) (lf 1153042460013756508) (lf 122610245099679) (lf 122610245099679)) (lf 139104127525053)) (node (node (lf 6641602578041397330052) (lf 1135024766928781398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007083520135) (lf 9150620998433449492552) (lf 127007083520135) (lf 127007083520135)) (node (lf 108203214755541699262988326) (lf 1044957168736731230) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293467))) (node (node (node (lf 900812293645844612) (lf 3342697) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 483379) (lf 8486403079600620503068) (lf 483379) (lf 483379)) (node (lf 14295916691) (lf 1112510066856788028) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 8560289130689348747284) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715094446217) (lf 878307490923020316) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957909018) (lf 7379562412976084877352) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853203) (lf 999880490264281108) (lf 14832853203) (lf 14832853203)) (lf 113643749955258445950943288)) (node (node (lf 999903581552459926) (lf 1116999922052169780) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341855) (lf 7084360467899201519662) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 120955809661020) (lf 17248821471) (lf 17248821471)) (lf 140203773386943)) (node (node (lf 11745419399) (lf 8412417942723020161048) (lf 11745419399) (lf 11745419399)) (node (lf 1646789) (lf 12013650056) (lf 1646789) (lf 1646789)) (node (lf 66527500738601) (lf 1044916486940721172) (lf 66527500738601) (lf 66527500738601)) (lf 3522869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016813) (lf 7379454319987958022172) (lf 15772016813) (lf 15772016813)) (node (lf 1925325) (lf 98417297686564) (lf 1925325) (lf 1925325)) (node (lf 7449976939) (lf 1062939681543258148) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 9298194926834138529820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 1112511167039520838) (lf 16443416725) (lf 16443416725)) (node (lf 2007251) (lf 8560280149878373056580) (lf 2007251) (lf 2007251))) (node (node (lf 837756402579759250) (lf 1135014319085289502) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311925) (lf 8486529186987256873000) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121517887267174711324) (lf 1044925282631090212) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 17114816731)) (node (node (lf 794689) (lf 1135012667535654923) (lf 794689) (lf 794689)) (node (lf 140750441922748) (lf 9298185932829023305780) (lf 140750441922748) (lf 140750441922748)) (node (lf 59930162274341) (lf 999883789067599898) (lf 59930162274341) (lf 59930162274341)) (lf 17249067261))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 12684992653) (lf 9150359765465805717532) (lf 12684992653) (lf 12684992653)) (node (lf 15906480325) (lf 103366106660924) (lf 15906480325) (lf 15906480325)) (node (lf 13429788191944845590572) (lf 1071964472984059972) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516071190661) (lf 3506559) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023575) (lf 9298023791147809767454) (lf 2023575) (lf 2023575)) (node (lf 14430150809) (lf 84671791693850) (lf 14430150809) (lf 14430150809)) (lf 8121131093)) (node (node (lf 86322065875085) (lf 878297596391964716) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399599773) (lf 8265006130714777223212) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701911) (lf 1071964472581406788) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180253)) (node (node (lf 88255274378863047984037892) (lf 963886881576763476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 9372081002112122585152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 891820487754694724) (lf 130307497435301) (lf 130307497435301)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 3342687) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 8264979100320919928860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845519) (lf 882795691481915428) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 1071984264193359976) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 1026927927625547800) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 7084333443002902364200) (lf 16711622837) (lf 16711622837)) (node (lf 16711753881) (lf 108861181722694) (lf 16711753881) (lf 16711753881)) (lf 16443547829)) (node (node (lf 2080595991) (lf 1026927929101942830) (lf 2080595991) (lf 2080595991)) (node (lf 9298010295745849426076) (lf 9298122878036193493036) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8265145767599913156766) (lf 1062977064535949416) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872513899808129212)) (node (node (lf 8412526040113556504708) (lf 1135030264486920288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 9372081006510169096264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 1062977064804384872) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227941))) (node (node (node (lf 221195) (lf 3260781) (lf 221195) (lf 221195)) (node (lf 1466515) (lf 8412670146501176623132) (lf 1466515) (lf 1466515)) (node (lf 51132995624981) (lf 1112518862949941308) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248936169) (lf 7231970443788607258660) (lf 17248936169) (lf 17248936169))) (node (node (lf 828746454143238280) (lf 1008913529384468508) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001394393243) (lf 9150449844055423057960) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846151899) (lf 1153002877595156500) (lf 16846151899) (lf 16846151899)) (lf 17249018101)) (node (node (lf 253981) (lf 900827140340645946) (lf 253981) (lf 253981)) (node (lf 17114341567) (lf 7896071250339426730030) (lf 17114341567) (lf 17114341567)) (node (lf 2105569) (lf 130851414311022) (lf 2105569) (lf 2105569)) (lf 9445881518900173848766)) (node (node (lf 7046766629) (lf 6198817663272125448220) (lf 7046766629) (lf 7046766629)) (node (lf 13490495625) (lf 107764153122884) (lf 13490495625) (lf 13490495625)) (node (lf 13282128667113555558440) (lf 738675010813853722) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473719)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 128654538801314) (lf 8486258964412544385052) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794243) (lf 108863664783430) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 891816089842401340) (lf 16040943843) (lf 16040943843))) (node (node (lf 46731190542357) (lf 3539321) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564857) (lf 6346436652957855711262) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672278) (lf 1062970470351863900) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023635) (lf 8781695121958818873412) (lf 2023635) (lf 2023635))) (node (node (lf 981886983952621714) (lf 878300894658461736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570810909) (lf 9150620980841263448104) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218709) (lf 882808890184990780) (lf 139103322218709) (lf 139103322218709)) (lf 9372081034554964132026)) (node (node (lf 11208532131) (lf 954873085252239432) (lf 11208532131) (lf 11208532131)) (node (lf 565315) (lf 8265042170506912530496) (lf 565315) (lf 565315)) (node (lf 107598678058756990325784612) (lf 882795696313892900) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 17249067201))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 7379481341585722294300) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 135804585361502) (lf 15906480269) (lf 15906480269)) (node (lf 13429788191944442740780) (lf 1062958373240930374) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7822122132367603810436) (lf 3309953) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639465) (lf 9150611968144450551838) (lf 3825639465) (lf 3825639465)) (node (lf 16711868617) (lf 108861047504966) (lf 16711868617) (lf 16711868617)) (lf 8389566517)) (node (node (lf 121506572230797) (lf 1008913530458210348) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557138589) (lf 9298023798844391161900) (lf 106115557138589) (lf 106115557138589)) (node (lf 105785658228184424664186958) (lf 1044943974328762438) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719069)) (node (node (lf 99517145063587) (lf 1117009268907638868) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670172895966150788) (lf 8412724213885960978504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8707908163813707907236) (lf 1071964472849842244) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277077))) (node (node (node (lf 7305658333200028598407) (lf 3457381) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 385065) (lf 9297996768450533867548) (lf 385065) (lf 385065)) (node (lf 1843407) (lf 1112510065246175268) (lf 1843407) (lf 1843407)) (node (lf 13503584176538181550126) (lf 1153052356021059694) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429642887) (lf 1144021517937393688) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 9371729708147047514152) (lf 12416524441) (lf 12416524441)) (node (lf 1117010369560772760) (lf 129751902650476) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 974951)) (node (node (lf 122606218076311) (lf 1144021519413788718) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 9298167914032467279916) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1153051256106778732) (lf 1843297) (lf 1843297)) (lf 70927023825007)) (node (node (lf 6912548903) (lf 1135032463510175844) (lf 6912548903) (lf 6912548903)) (node (lf 180326886875204) (lf 9298185957018279116896) (lf 180326886875204) (lf 180326886875204)) (node (lf 1908841) (lf 1153051256375214188) (lf 1908841) (lf 1908841)) (lf 3506473))) (node (node (node (lf 112161729912964) (lf 3211631) (lf 112161729912964) (lf 112161729912964)) (node (lf 93091568025198314593337380) (lf 8265105201110486532124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879364) (lf 1112497972765573188) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1941737) (lf 9445624768634053771300) (lf 1941737) (lf 1941737))) (node (node (lf 50031738740763) (lf 1135014318951071772) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738222026805) (lf 8486403086197690269736) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675162) (lf 891797397742075930) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249018041)) (node (node (lf 6509813785) (lf 1035935129162006586) (lf 6509813785) (lf 6509813785)) (node (lf 12819226783) (lf 9298023799943902789678) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 846758103201841172) (lf 15772459235) (lf 15772459235)) (lf 70927023841377)) (node (node (lf 128104447402121) (lf 7822131141761518780444) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012041) (lf 120958292656220) (lf 15638012041) (lf 15638012041)) (node (lf 16712016103) (lf 990876589947060250) (lf 16712016103) (lf 16712016103)) (lf 3391803))))) (node (node (node (node (node (lf 548869) (lf 3326269) (lf 548869) (lf 548869)) (node (lf 828755251310133384) (lf 9297870667660967264284) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876611) (lf 130853897306222) (lf 876611) (lf 876611)) (node (lf 15638241449) (lf 1153006176532693018) (lf 15638241449) (lf 15638241449))) (node (node (lf 113260302033030) (lf 3482023) (lf 113260302033030) (lf 113260302033030)) (node (lf 101716973625493) (lf 9298167905236374257692) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804051) (lf 1062957276212330564) (lf 14832804051) (lf 14832804051)) (node (lf 958547) (lf 8117450201319434911804) (lf 958547) (lf 958547))) (node (node (lf 102815008792731) (lf 878300893987373086) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504349) (lf 8412670153098246389800) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057693) (lf 1071941382837223450) (lf 68725987057693) (lf 68725987057693)) (lf 8389615675)) (node (node (lf 4362313753) (lf 900827140743299136) (lf 4362313753) (lf 4362313753)) (node (lf 8657575997) (lf 9298167915131978907694) (lf 8657575997) (lf 8657575997)) (node (lf 57731139264581) (lf 1062930885316018196) (lf 57731139264581) (lf 57731139264581)) (lf 70926889590881))) (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 4094009381) (lf 6862963500321660567580) (lf 4094009381) (lf 4094009381)) (node (lf 7315497029) (lf 135805256433768) (lf 7315497029) (lf 7315497029)) (node (lf 1941613) (lf 1071960074937548860) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371454885892) (lf 3416479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466535) (lf 8412490003615593103390) (lf 1466535) (lf 1466535)) (node (lf 14967038151) (lf 1112519964743286878) (lf 14967038151) (lf 14967038151)) (lf 1859795)) (node (node (lf 33537051025429) (lf 963877533915988008) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557187765) (lf 7084360466799689891884) (lf 106115557187765) (lf 106115557187765)) (node (lf 8265136760400524181660) (lf 1071960074534895676) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889492541)) (node (node (lf 1351717) (lf 1035937878545055816) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 9298167925027583557696) (lf 1859779) (lf 1859779)) (node (lf 134706081112293) (lf 1071946880663797796) (lf 134706081112293) (lf 134706081112293)) (lf 17249050817))) (node (node (node (lf 13221798021) (lf 3293533) (lf 13221798021) (lf 13221798021)) (node (lf 11745419407) (lf 9150368772665060474908) (lf 11745419407) (lf 11745419407)) (node (lf 1695943) (lf 130851414138990) (lf 1695943) (lf 1695943)) (node (lf 130307900350637) (lf 1071977667123593308) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 2080579607) (lf 878297595049787416) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 7822194198753371848744) (lf 8120705081) (lf 8120705081)) (node (lf 15101239449) (lf 130851280060526) (lf 15101239449) (lf 15101239449)) (lf 16712114405)) (node (node (lf 121508719730829) (lf 1144021519279570988) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 9371846803936382615596) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202833862871) (lf 1044956068956667996) (lf 140202833862871) (lf 140202833862871)) (lf 139104664527069)) (node (node (lf 125906229469349) (lf 1026938375871692886) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768226848834) (lf 9150611991234194735176) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 57731273482279) (lf 1062970467734618204) (lf 57731273482279) (lf 57731273482279)) (lf 3195163))) (node (node (node (lf 110512261243017) (lf 3539303) (lf 110512261243017) (lf 110512261243017)) (node (lf 532521) (lf 9371810766343270563868) (lf 532521) (lf 532521)) (node (lf 5839167571) (lf 882808885621522483) (lf 5839167571) (lf 5839167571)) (node (lf 17114718415) (lf 8560181044298291658772) (lf 17114718415) (lf 17114718415))) (node (node (lf 1261038683667218452) (lf 878300893853155356) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 67624059232283) (lf 9297969753449839362088) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869851) (lf 846758102933405716) (lf 6241869851) (lf 6241869851)) (lf 2023639)) (node (node (lf 122608365592719) (lf 1008913530995081268) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 9298276000423524368428) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 103363623616572) (lf 15101321437) (lf 15101321437)) (lf 115457138711704186634747966)) (node (node (lf 15503532199) (lf 1135043458626453624) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 9372081032898448162936) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 891794099609845780) (lf 66527500754985) (lf 66527500754985)) (lf 3424565)))) (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 1044936279962452104) (lf 6641584557038233780252) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1695949) (lf 135799619289108) (lf 1695949) (lf 1695949)) (node (lf 15638012073) (lf 990882087505199140) (lf 15638012073) (lf 15638012073))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 9298185919634883772444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 1153057307447263300) (lf 14832803989) (lf 14832803989)) (node (lf 2023669) (lf 8117459212916736180292) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 1026927928028200990) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860061) (lf 9150593959243499175976) (lf 68723570860061) (lf 68723570860061)) (node (lf 105180088500219139439820828) (lf 891802895300214820) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16980599003)) (node (node (lf 532505) (lf 1026927930309902400) (lf 532505) (lf 532505)) (node (lf 106115624304824) (lf 9371810779537410097204) (lf 106115624304824) (lf 106115624304824)) (node (lf 59930430971973) (lf 846761401736724506) (lf 59930430971973) (lf 59930430971973)) (lf 14167680482238421270592))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 12684992677) (lf 8264916049926136627228) (lf 12684992677) (lf 12684992677)) (node (lf 1941709) (lf 140749501988992) (lf 1941709) (lf 1941709)) (node (lf 68726792429645) (lf 999906878946000964) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023615) (lf 7084333437505344225310) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 1153051258992459884) (lf 15101255893) (lf 15101255893)) (lf 2007157)) (node (node (lf 6241361941) (lf 1116999921246863400) (lf 6241361941) (lf 6241361941)) (node (lf 103916399665325) (lf 9371783753541599313964) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976408625308) (lf 999906878543347780) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 114852675792889672658288700)) (node (node (lf 55528894308389) (lf 1144024264971190283) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 9371981922920320254016) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 999902480765272124) (lf 128108474179749) (lf 128108474179749)) (lf 9482770506747171569856))) (node (node (node (lf 11208302727) (lf 3277151) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 8486313007608072929308) (lf 16040452239) (lf 16040452239)) (node (lf 14966972615) (lf 1112496870032703508) (lf 14966972615) (lf 14966972615)) (node (lf 16980484269) (lf 1071978766635221086) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671562903) (lf 954870333587488792) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 9150359772062875484200) (lf 12953526453) (lf 12953526453)) (node (lf 16711950537) (lf 90169484050468) (lf 16711950537) (lf 16711950537)) (lf 16980549845)) (node (node (lf 990895282651873420) (lf 954870335063883822) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697964) (lf 9298113870836938735660) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699612319) (lf 1044957168468295774) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345131228)) (node (node (lf 8412526040113757855906) (lf 1026943873429831776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044231) (lf 9298194951023394340936) (lf 127008023044231) (lf 127008023044231)) (node (lf 108203214782563847118569510) (lf 1062971567246245982) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3326235))) (node (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482931) (lf 9150485866255372320796) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 999902483382517820) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 8707908119275567382548) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268876937) (lf 900805692213133323) (lf 10268876937) (lf 10268876937)) (node (lf 12819341499) (lf 8265006128515753967656) (lf 12819341499) (lf 12819341499)) (node (lf 16846135515) (lf 1044916486538067988) (lf 16846135515) (lf 16846135515)) (lf 13872528070710259515448)) (node (node (lf 999903581552459918) (lf 1135014320561684532) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575611) (lf 7084387489496965791790) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 122055321288798) (lf 1843421) (lf 1843421)) (lf 9445881521099734106334)) (node (node (lf 15503581351) (lf 9297870665461944008728) (lf 15503581351) (lf 15503581351)) (node (lf 15638012101) (lf 98416223911956) (lf 15638012101) (lf 15638012101)) (node (lf 57731139051561) (lf 1062930885450235924) (lf 57731139051561) (lf 57731139051561)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 15772115117) (lf 7822176177757792567324) (lf 15772115117) (lf 15772115117)) (node (lf 1695939) (lf 135800693030948) (lf 1695939) (lf 1695939)) (node (lf 15906726115) (lf 1071946880798015524) (lf 15906726115) (lf 15906726115))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 9298275991627431346204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 1153030368271532102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007219) (lf 8707854102468317904964) (lf 2007219) (lf 2007219))) (node (node (lf 981871590655615122) (lf 1144021518340046878) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311917) (lf 9150611973642008690728) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121531399715324264476) (lf 1062939681140604964) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 17114816699)) (node (node (lf 10625756967207314882584) (lf 1135012667535679552) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 140750441922744) (lf 9298023806540972556346) (lf 140750441922744) (lf 140750441922744)) (node (lf 107598678076773038304280644) (lf 1062934183850901530) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304359002337))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (node (lf 15906349229) (lf 9297933718055750565916) (lf 15906349229) (lf 15906349229)) (node (lf 13758931085) (lf 107764153172036) (lf 13758931085) (lf 13758931085)) (node (lf 13429720636300764741676) (lf 1153029266276876356) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117110136316053) (lf 3178881) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361316282518) (lf 9371846796239801221150) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255881) (lf 90169349832740) (lf 15101255881) (lf 15101255881)) (lf 8121131061)) (node (node (lf 103914386186389) (lf 878300894926897196) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021037) (lf 8412580083304722071596) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001951) (lf 1153029265874223172) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180221)) (node (node (lf 88255274414894044026257412) (lf 1008922877850550356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 9298113886230101524552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134705543946405) (lf 990899679557025860) (lf 134705543946405) (lf 134705543946405)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 3154485289) (lf 8412553052910864777244) (lf 3154485289) (lf 3154485289)) (node (lf 14966972559) (lf 882803944261713956) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538450182222) (lf 1153049057486176360) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429642899) (lf 1035935126880305176) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 8412499016312405999656) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253227720) (lf 120955809628252) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16443416757)) (node (node (lf 6375596059) (lf 1035935128356700206) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808193998979228) (lf 9371909854331165917228) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161194654) (lf 1071984263790706792) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9335178535360133824700)) (node (node (lf 8412526040113757855876) (lf 1144037463741677664) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 8412724220483030745172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076843046387410583718) (lf 1071984264059142248) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309861))) (node (node (node (lf 95118293049477) (lf 3309933) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 9150539909450900865052) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1071960077420576828) (lf 46734814781461) (lf 46734814781461)) (node (lf 1958121) (lf 8117450188125295378468) (lf 1958121) (lf 1958121))) (node (node (lf 1269787) (lf 1026927927893983260) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 9298023796645367906344) (lf 12819325083) (lf 12819325083)) (node (lf 14967070875) (lf 738675010411200538) (lf 14967070875) (lf 14967070875)) (lf 16712114409)) (node (node (lf 6509813789) (lf 954870335869190202) (lf 6509813789) (lf 6509813789)) (node (lf 12819325103) (lf 8265006131814288850990) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 140747018961024) (lf 6913040483) (lf 6913040483)) (lf 9408965512754617893054)) (node (node (lf 10920940896786378440740) (lf 6346391615862070296604) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128106595131529) (lf 135802840481860) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257893) (lf 846761401870942234) (lf 15638257893) (lf 15638257893)) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 128655344124076) (lf 9150341751067296202780) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925315) (lf 120958292688988) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 990895281644732476) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515687) (lf 9371702681051725103134) (lf 1515687) (lf 1515687)) (node (lf 12618104419007622332438) (lf 1112518865097424988) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023603) (lf 9445777908613570691140) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 878304193193394216) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 9371981909726180720680) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890928797) (lf 990895281242079292) (lf 123709890928797) (lf 123709890928797)) (lf 2072701)) (node (node (lf 1351843) (lf 963880284506996808) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 8486403099391829803072) (lf 581699) (lf 581699)) (node (lf 107598678076773038304034852) (lf 990882087370981412) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 141304358772929))) (node (node (node (lf 11074117765) (lf 3178845) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 7822203199355556839452) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 127555362472040) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 1071965572495687750) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822230220957885309074) (lf 107215269134347) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 9298185920734395400222) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 120955675410524) (lf 14430052505) (lf 14430052505)) (lf 7852564565)) (node (node (lf 121508719730843) (lf 1026927928967725100) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472885) (lf 9371810775139363586092) (lf 139101174472885) (lf 139101174472885)) (node (lf 105784551419033653416149022) (lf 1062958372838277190) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224719037)) (node (node (lf 99517413499043) (lf 1135023667417153620) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 8486511190180933402696) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 1153029266142658628) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375385))) (node (node (node (lf 92919001325703) (lf 3539301) (lf 92919001325703) (lf 92919001325703)) (node (lf 532527) (lf 9371783744745506291740) (lf 532527) (lf 532527)) (node (lf 1679561) (lf 1044933530847346724) (lf 1679561) (lf 1679561)) (node (lf 17114718443) (lf 7231862348601457147924) (lf 17114718443) (lf 17114718443))) (node (node (lf 7895918115861830975622) (lf 878288799225069596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 6862999535715749363752) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253129368) (lf 130851414278254) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 974935)) (node (node (lf 105014032031887) (lf 878304193998700596) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 9371954890327439704108) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329693) (lf 1153052355618406510) (lf 70925010329693) (lf 70925010329693)) (lf 70927023726687)) (node (node (lf 6912598055) (lf 1144039662764933220) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 9298276029010826690656) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 693635716005183508) (lf 66527500755045) (lf 66527500755045)) (lf 3522857))) (node (node (node (lf 112161730035853) (lf 3244399) (lf 112161730035853) (lf 112161730035853)) (node (lf 93091568025198314593337364) (lf 9371909845535072895004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544200348022960848916) (lf 1112510067393658948) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2105581) (lf 9445777891021384646692) (lf 2105581) (lf 2105581))) (node (node (lf 85232590831888008332066826) (lf 1144021518205829148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738222026797) (lf 9150485872852442087464) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 990876589544407066) (lf 1810525) (lf 1810525)) (lf 9445854497302812360888)) (node (node (lf 532511) (lf 1116999922454822970) (lf 532511) (lf 532511)) (node (lf 17114325167) (lf 9371810776238875213870) (lf 17114325167) (lf 17114325167)) (node (lf 15772475619) (lf 882786900220870676) (lf 15772475619) (lf 15772475619)) (lf 70927023841345)) (node (node (lf 101716168319113) (lf 7895918118056491204636) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012041) (lf 122057804283998) (lf 15638012041) (lf 15638012041)) (node (lf 15638257865) (lf 999883789201817626) (lf 15638257865) (lf 15638257865)) (lf 3440955))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 1044936279962468516) (lf 9371657643955939688476) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876635) (lf 140749501956224) (lf 876635) (lf 876635)) (node (lf 136904835899561) (lf 846766899429081124) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113261375774854) (lf 3359091) (lf 113261375774854) (lf 113261375774854)) (node (lf 103915996881045) (lf 9371954881531346681884) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916741) (lf 1112518863486812228) (lf 14295916741) (lf 14295916741)) (node (lf 1007699) (lf 8560172059089269456956) (lf 1007699) (lf 1007699))) (node (node (lf 120407194837147) (lf 878307491057238046) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860085) (lf 9298113868637915480104) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556749) (lf 1153006176130039834) (lf 68725718556749) (lf 68725718556749)) (lf 8523833403)) (node (node (lf 6509797401) (lf 954870336271843392) (lf 6509797401) (lf 6509797401)) (node (lf 8657575997) (lf 8265006135112823734324) (lf 8657575997) (lf 8657575997)) (node (lf 59930162520133) (lf 1071938084570775572) (lf 59930162520133) (lf 59930162520133)) (lf 70926889590849))) (node (node (node (lf 1597603) (lf 3293515) (lf 1597603) (lf 1597603)) (node (lf 7315234853) (lf 7084324429206577840156) (lf 7315234853) (lf 7315234853)) (node (lf 7315628109) (lf 129754385711212) (lf 7315628109) (lf 7315628109)) (node (lf 68726792478821) (lf 1153024868230365244) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980840616371656237060) (lf 3441021) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466519) (lf 9150359766565317345310) (lf 1466519) (lf 1466519)) (node (lf 14967038103) (lf 1153043562411065438) (lf 14967038103) (lf 14967038103)) (lf 1859763)) (node (node (lf 51129237069845) (lf 1008913530189774888) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557187757) (lf 8412526040109193527340) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298167940976811344028) (lf 1153024867827712060) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889361469)) (node (node (lf 55528894275619) (lf 1117002671837872200) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 9371954901322555981888) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 1153011673956614180) (lf 130307766132933) (lf 130307766132933)) (lf 17249018081))) (node (node (node (lf 1105927) (lf 3342685) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 9297942725255005323292) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 140749502005376) (lf 1827023) (lf 1827023)) (node (lf 139104127639725) (lf 1153042460416409692) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838675991) (lf 878300893584719896) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 8264916056523206393896) (lf 3825541145) (lf 3825541145)) (node (lf 16711852233) (lf 140746884710528) (lf 16711852233) (lf 16711852233)) (lf 16712114389)) (node (node (lf 846763051944411276) (lf 878300895061114926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100905971885) (lf 7896161321232462676012) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025162911) (lf 1062970467466182748) (lf 123710025162911) (lf 123710025162911)) (lf 139104664527037)) (node (node (lf 125906229502117) (lf 1035945575126450262) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 9298185943824139583560) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 1071977666989375580) (lf 61029942616135) (lf 61029942616135)) (lf 3244315))) (node (node (node (lf 756688309476966532) (lf 3178857) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369129474180087848) (lf 7822320292945868685340) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14430150867) (lf 882808889044140092) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 8191345242015231868948) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268893333) (lf 878304192388087836) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751533025091634) (lf 7084387486198430908456) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376087579) (lf 882786899952435220) (lf 6376087579) (lf 6376087579)) (lf 2039929)) (node (node (lf 855771350710796430) (lf 1026927929504596020) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 9372062976718496792620) (lf 4228243487) (lf 4228243487)) (node (lf 15101321437) (lf 107761670127684) (lf 15101321437) (lf 15101321437)) (lf 115457138711704186634616894)) (node (node (lf 11745419427) (lf 1144050657881211000) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 12013633672) (lf 13490512009) (lf 13490512009)) (node (lf 57731273269289) (lf 990873291412176916) (lf 57731273269289) (lf 57731273269289)) (lf 3473717)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 11745468579) (lf 6862945485923151052828) (lf 11745468579) (lf 11745468579)) (node (lf 1679555) (lf 98416626597914) (lf 1679555) (lf 1679555)) (node (lf 9150634525732254580904) (lf 999889286759956516) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 9371972895929856196636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 990900781685899334) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 8560181070686570725444) (lf 2056437) (lf 2056437))) (node (node (lf 120407194820755) (lf 1035935127282958366) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738221977645) (lf 9298167911833444024360) (lf 35738221977645) (lf 35738221977645)) (node (lf 105181121531399715726983196) (lf 990882087102545956) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 16980598971)) (node (node (lf 794649) (lf 1035935129564659776) (lf 794649) (lf 794649)) (node (lf 1153027620231151800) (lf 9371846808334429126708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930430971941) (lf 882790198755754010) (lf 59930430971941) (lf 59930430971941)) (lf 14167680481138641207360))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 11611185293) (lf 8412490002516081475612) (lf 11611185293) (lf 11611185293)) (node (lf 1679501) (lf 140754065391744) (lf 1679501) (lf 1679501)) (node (lf 68726792429613) (lf 1044942875219787844) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339658901) (lf 3408255) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368215) (lf 9297942726354516951070) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 9530605704) (lf 14430150857) (lf 14430150857)) (lf 8389599349)) (node (node (lf 6241624093) (lf 1135014319756378152) (lf 6241624093) (lf 6241624093)) (node (lf 103916399665309) (lf 7379562415175108132908) (lf 103916399665309) (lf 103916399665309)) (node (lf 1826911) (lf 1044942874817134660) (lf 1826911) (lf 1826911)) (lf 141304224768221)) (node (node (lf 55528894341157) (lf 1144024264971190339) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 9298276011418640646208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134706081079493) (lf 1062952875548573756) (lf 134706081079493) (lf 134706081079493)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3293535) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 7084387479601361141788) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714439) (lf 1112510064172433428) (lf 16040714439) (lf 16040714439)) (node (lf 9298226494919463764140) (lf 1153043559928037470) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893319) (lf 963877532842246168) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 9297933724652820332584) (lf 12416622761) (lf 12416622761)) (node (lf 15101141145) (lf 103363623583804) (lf 15101141145) (lf 15101141145)) (lf 16980549813)) (node (node (lf 990895282651824268) (lf 963877534318641198) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9298023808194401697948) (lf 9371900847131911159852) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699579551) (lf 1062971566977810526) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345131196)) (node (node (lf 8412490009117514285188) (lf 1035951072684589152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093634) (lf 9371981927318366765128) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407277777095) (lf 1071978766501003358) (lf 131407277777095) (lf 131407277777095)) (lf 3244321))) (node (node (node (lf 900812294652502150) (lf 3195245) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1532083) (lf 9371846795140289593372) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 1112511166368432188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040960233) (lf 7231970438291049119770) (lf 16040960233) (lf 16040960233))) (node (node (lf 12416393365) (lf 900827138327379996) (lf 12416393365) (lf 12416393365)) (node (lf 12685107355) (lf 8412580081105698816040) (lf 12685107355) (lf 12685107355)) (node (lf 14832853147) (lf 1062930885047582740) (lf 14832853147) (lf 14832853147)) (lf 13872496543863466164280)) (node (node (lf 999903581552427150) (lf 1144021519816441908) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575599) (lf 9150422825756193669166) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 127552879427688) (lf 17248821469) (lf 17248821469)) (lf 9445881521099734106302)) (node (node (lf 15503515783) (lf 9298023787849274884120) (lf 15503515783) (lf 15503515783)) (node (lf 13490495625) (lf 98417297653796) (lf 13490495625) (lf 13490495625)) (node (lf 66527500509225) (lf 1071938084704993300) (lf 66527500509225) (lf 66527500509225)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 15772115119) (lf 8264898035527627112476) (lf 15772115119) (lf 15772115119)) (node (lf 1794255) (lf 107764153155652) (lf 1794255) (lf 1794255)) (node (lf 16846266603) (lf 1153011674090831908) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123072213014) (lf 9372062967922403770396) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 999920075568562268) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 8560289157077627813956) (lf 2056439) (lf 2056439))) (node (node (lf 981886983952629915) (lf 878296496611885096) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311901) (lf 9298185926231953539112) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890978005) (lf 1071946880395362340) (lf 123709890978005) (lf 123709890978005)) (lf 16846250171)) (node (node (lf 2617548835) (lf 1135014321366990912) (lf 2617548835) (lf 2617548835)) (node (lf 140750441906360) (lf 9371846811632964010042) (lf 140750441906360) (lf 140750441906360)) (node (lf 107598678076773038304280612) (lf 1153006176398475290) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304358969537))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 15906218125) (lf 9371720694350722990108) (lf 15906218125) (lf 15906218125)) (node (lf 15906611405) (lf 108863664799814) (lf 15906611405) (lf 15906611405)) (node (lf 13429788191944845393964) (lf 990900779202871366) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 117110136348821) (lf 3211649) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 8412724190796216795166) (lf 1515577) (lf 1515577)) (node (lf 16711950551) (lf 103363489366076) (lf 16711950551) (lf 16711950551)) (lf 8389566565)) (node (node (lf 121506572230805) (lf 878307491996762156) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021021) (lf 8486367059599694495788) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701855) (lf 990900778800218182) (lf 69825498701855) (lf 69825498701855)) (lf 139105067049149)) (node (node (lf 88255274414894044227608580) (lf 1026937276360065108) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412634141899923931268) (lf 9371900862525073948744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 1044942875085570116) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 3375461) (lf 13355901063) (lf 13355901063)) (node (lf 385069) (lf 8486340029205837201436) (lf 385069) (lf 385069)) (node (lf 16040714383) (lf 1112496871106445348) (lf 16040714383) (lf 16040714383)) (node (lf 13503516619794991923246) (lf 1071986463216615532) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546503) (lf 1116999920173121560) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 9150368779262130241576) (lf 12953526425) (lf 12953526425)) (node (lf 1008923978503880856) (lf 122055321256030) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 991351)) (node (node (lf 6375596055) (lf 1116999921649516590) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 8412724198492798189612) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 1153049057083523176) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872510601273245884)) (node (node (lf 1368103) (lf 1035953271707844708) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9298185950421209350228) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1153049057351958632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326245))) (node (node (node (lf 94568470126724) (lf 3342701) (lf 94568470126724) (lf 94568470126724)) (node (lf 33538930286613) (lf 9298113862040845713436) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 1153024870713393212) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105583) (lf 8707745998485074772004) (lf 2105583) (lf 2105583))) (node (node (lf 32437673631771) (lf 1116999920441557020) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 9371810772940340330536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 846761401468289050) (lf 14698569883) (lf 14698569883)) (lf 16712114361)) (node (node (lf 253977) (lf 1008913531397734458) (lf 253977) (lf 253977)) (node (lf 12819325087) (lf 8486367060699206123566) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 693635715870965780) (lf 7181475939) (lf 7181475939)) (lf 2105473)) (node (node (lf 92919941079177) (lf 6420178592157042720796) (lf 92919941079177) (lf 92919941079177)) (node (lf 1908937) (lf 108860778528819) (lf 1908937) (lf 1908937)) (node (lf 136904835916005) (lf 882790198889971738) (lf 136904835916005) (lf 136904835916005)) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 128655344107682) (lf 9297915703657241051164) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925339) (lf 135804451127388) (lf 1925339) (lf 1925339)) (node (lf 1958123) (lf 999902480899489852) (lf 1958123) (lf 1958123))) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515671) (lf 7822194193255813709854) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248573974) (lf 1153057309057876060) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056419) (lf 8707854103567829532742) (lf 2056419) (lf 2056419))) (node (node (lf 1946378261) (lf 878307491728326696) (lf 1946378261) (lf 1946378261)) (node (lf 95507501207548606221221916) (lf 9298275998224501112872) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103322218653) (lf 999902480496836668) (lf 139103322218653) (lf 139103322218653)) (lf 70926889607277)) (node (node (lf 15235063971) (lf 1008916280780783688) (lf 15235063971) (lf 15235063971)) (node (lf 1614019) (lf 9298059838636526469184) (lf 1614019) (lf 1614019)) (node (lf 130307497681093) (lf 999889286625738788) (lf 130307497681093) (lf 130307497681093)) (lf 17249050873))) (node (node (node (lf 13221601413) (lf 3195229) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884109) (lf 7895990175650529263644) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 129754385727596) (lf 6375989319) (lf 6375989319)) (node (lf 16980484331) (lf 999920073085534300) (lf 16980484331) (lf 16980484331))) (node (node (lf 7822230218758660702340) (lf 878287699444989976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639541) (lf 9371972897029367824414) (lf 8120639541) (lf 8120639541)) (node (lf 16711868569) (lf 122055187038302) (lf 16711868569) (lf 16711868569)) (lf 7852564533)) (node (node (lf 103914386137229) (lf 1035935128222482476) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557073053) (lf 7896107278036934131756) (lf 106115557073053) (lf 106115557073053)) (node (lf 105785658228184424664121374) (lf 1071965572093034566) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224653533)) (node (node (lf 125906229436579) (lf 1144030862041055243) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151028807) (lf 9298167929425630068808) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 990900779068653638) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408153))) (node (node (node (lf 110511187370119) (lf 3359079) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362444841) (lf 8265006121918684200988) (lf 4362444841) (lf 4362444841)) (node (lf 1843405) (lf 1112516662316040228) (lf 1843405) (lf 1843405)) (node (lf 16040943791) (lf 7231970434992514236436) (lf 16040943791) (lf 16040943791))) (node (node (lf 1253401) (lf 878294296783290396) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 7084360464600666636328) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867118911640) (lf 140747018928256) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 2040055)) (node (node (lf 122606218076303) (lf 878307492533633076) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 9150611975841031946284) (lf 8523358271) (lf 8523358271)) (node (lf 6510338141) (lf 81373391061012) (lf 6510338141) (lf 6510338141)) (lf 70927023726655)) (node (node (lf 11342766243) (lf 1117019164512288870) (lf 11342766243) (lf 11342766243)) (node (lf 13490512069) (lf 9372063005305799114848) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 738671712278970388) (lf 57731273498697) (lf 57731273498697)) (lf 3326257))) (node (node (node (lf 918828892453707908) (lf 3260783) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568007182266614972436) (lf 8412724189696705167388) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308438262509879316) (lf 1112511166905303108) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105577) (lf 9445795905419894161444) (lf 2105577) (lf 2105577))) (node (node (lf 85232590957989897477251082) (lf 878294296917508126) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738222026781) (lf 9298059825442386935848) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 999883788799164442) (lf 68725718605909) (lf 68725718605909)) (lf 2056315)) (node (node (lf 794655) (lf 1135014320964337722) (lf 794655) (lf 794655)) (node (lf 17114325151) (lf 9371846805035894243374) (lf 17114325151) (lf 17114325151)) (node (lf 15504007331) (lf 990873291277959188) (lf 15504007331) (lf 15504007331)) (lf 70927023808609)) (node (node (lf 128105521160357) (lf 8264852999531353325596) (lf 128105521160357) (lf 128105521160357)) (node (lf 630851) (lf 127555362422888) (lf 630851) (lf 630851)) (node (lf 15638257833) (lf 1044919785475604506) (lf 15638257833) (lf 15638257833)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p26206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf461d083d08b030e942c043b3873e0eca1ddc39f07750ee61cf83b8876f0e7c1db44ab8dca12aa127c457049d3db634e8f6c9fd3112c7bb4f358f3e3cd23ddc2310f752f6636b8bd89d530e7c7544fe790fe2136440884c9fbb13b47ee488390a2220a32cc75d0cb110c601c8431073e12241f983b48097012c02682b48be3171c2f84fe5875e3f8e76f863480e300cc03c406f80de00540384fe1873e10c4244804507693b0e394851083ab0a5c3458ec30fdd07360ea80190399093e029824f010d11a623484fa9fbf056415a4fdd89d61aaa1fec3fd00d13f6e7b086389fb3080c15a47f7852e20243fb47c5913e1f127cec6211f393f5e1cf842907693ed627a815f1f6931ae6c681231b5531a66348c6b05693f562b1872317493f4e1d184209d170e7c02283b69d0b3a143918e8a9d5b09bc7564fd1931626643bf89909087210c44088109f9f3e0c7064fb59f6a04526c9cdc10252364a74cc7130ee12c863948636963f2c7c587877f164139b673684771d313f3612482b49f5b0b5c7d680f285ef09bc1bb82f69f9704840978d908c3b1a7c30e85d50cd93f262b185109f8f09bc17b4fc5849a187c10d4fc38e4a1ca47234fc18c461aaa7dfc19d043d1f7e40387de9f7b119c3554fbb8c3e3da2444c8890d153ee600f81ce9f6f046c7dac01d010927be559817713dd3ece7d486aa9f63093475b4faf804210827b9c15f1ee53eb6155838c9f570f5c23147b9911a1ee23e1c7c3113a202a41bc895106d3ea61d2862108413e9e31186210d553e96024803300d53e8e210882b8c3a186c35547bf8f7e20aa7d0c02508413e7e27a81169f3b068c1104f9b807a08bc03f4f99874a1aaa7cbc61f08413e560ce81ca9f2710bc03c4f9187ee1a02572cae905f62b927c7c049010d3e361fc806a9f170b5c1c64f8987ee118a7c3c55d0a213e160248eb69f0708bc7734801910220027c0c01f010d20fe44f883e9eff3b442884f7d849a3dee30f87569ef304bc2884f77809202127bac61f04413dce04884f502293dc6208840d1edf1b9437085509edb0a9435385d290d321a41d747c991021f227b5c19d04813da60ce82208e631cc439e86aa9ecf08b47b2c19d039d3d8e31b8f618ab221127afc27304e200a27aec4370c32108243ac1db1d45156642888748aab156420b85549eb7106420f85528a831c4c37087990a821db2332c6650cba1082780c6e106f23c023b8c6e10ee13d6601c83f307713c8e13680af05a20a42414c829081522ae79188aa90df227c4374f578c163d427aac3730f360e52174c26b01ee0ba27a9c26b05d122b645688aa9ea31b7c16e86fc9e9f0aac1ca480d913e20327a6c0ed00d11f9644a87e49e97027413e47f9915a1fe27a4c6051e253d1e2ff81e583ca17527a2c0c908ca12727a1c16d04f93bee36f82dd1df53d0637085450ee20aac25546078dbe181c37e4f3f8dbe3bea79ec3f908c53cee24286aa9e731b2c324874c9e6f0dc41ca4f158dae0afc78a4f358dbe0b74361860b0df93cce30588869e331b2c78c4f3185aa0dcc1c74f2f816a1492796c6d70d663ac437788339e4620ca795c6cf05251fae0988d908f6b1ed43f5427d84d209f2794c6e10e121db2793c8a510553c7e78f80e49e4b1b8c2fa8f049e4722b444747d9910a1f62790c64d0b81224e44a88929e3f1ecc44c429584da0a5278ec7d9110a225a78dc26d059a0a4278cc6490e9d3c5e16486d704d21ad40d48f158dde09ec0b6c7e3112105a60b482ab02d93c4e36586490b6e1a7c3a64f118d9e1d42787c56d0a493c362b685229e1715e42db4863910a218a784c6df0d8a3c1414e86fc910f1b7c36482d30df91efe45287be8f6f1edc443868a8f7b3bc43de4f07813a06b46714f058af21752781c5e71a770f0469d47e3914a1f8a780c7150ee11fb63db87ed052d217e456885e9dff33b467383d919d13bf60f686630bad3bee36186fc8f831b4c14947b38f661f0277cc26f0dc21c54355428f84da0a3a149c26d05253bde076806c9deb0d8438282e784d60b9a779c3c11a513bc6456883294231c243b747bb8c321d5e0ce821a8ea7028c40888810f750a36136828c8b831d5c34787528b77284456f830515cd15fe34f85b883d31b8c0f4857f0ba50e5e2dd86910b810e4e1cb829b07253bbe01f80789ddb1b442db4eeb96661e045ae479d8f3a0dcc3b84ee985b6082a773c03d1d713b9601d80789dc712941e84869902617cc3d7c7af10d13b8611e843b007a01ea76fc871101f22344074edd85520e3a24fc6dd093d3b6e21c803b028201e2754c03f1d510f4e1d083d29db300fc21a807a841b07942eb420984120a741064ed783da15e42e94ed58a8e05aa769c4250b1a18d2768c88110853b3e1cd84250b2600c41d74ecd90261f5642887d49d970064764c2371d713b1e03580691d8b0b6c1034ec3914a222240ac89d10293b0614b87e1115a1fb275dc02700323aea75fc20100d53abe1bf87091d5d3af644e87c29d7710a41db4eb9885e01ea3e9c88d0fa53ade22580869d6b104c20c84629d67140435c872c9d63119424d4eaf8dc215243ca87709d5b0de438a82f69d57115c0454ea9886a0eda335c6e10cd63a9e0f685d89d4b07942e940d18956034426f4bd98db61b745ec4b6f86b20d6c5b74ea38aea1722374c6d70dd1) (q (ReplayFast.packedGroup 6 0x14b602a88808a4f149c208852c9a27107c088822081af035c066806898bf01a403581e11d89317662f8c5d1a26368470890c380663e3e22580491f1e3ddc1fc90c180d201ac0f080e8a17f3b4428a50bd88963cf285dc44b08c542e63ae853e9feb13947fa50b78c32087a85ac2371db142ce4218512a1630f9c2314847900a211a857c7cd108d42b61d688430a1942ae119807ca15310ec77250a7885e3b92075c0eb050602e2852c41308220bbc08c8023043d428e2b68462a143024484fc2ef023142760e581cf0c02221a3b2c6b10dd11c3633181ed0ba5079e0148f5f03ce0ad2385c70b0e1a10821b4c3690ec9426e2ee88548f2b1c243ca874ca1331ad437750978e0e3d4a84ac36d1f8d424e35c85090e59424619d8390a02f015480b508f8e021d92846c6b905860c4c7a5508b809e0f4425c8068a1131e4c1be86671421421e367870f1f8e0a6c1ba87bb051d421633087728ccb19943b74bc588523d625e1c3491e452bf608282f695f72f0c57e8afb0bba2be25e1cbc50bd617945e14bc5979617845e24f8789c63e1a841c4e908a61082410c39d10414206387821ea0ff1fcc43686369eb73d6c2a8837f0edd41f63ec87e6a0f713bc2925079883e1492285ced10a1541de3eb88769043228c3098820a0eb139440f4829811a20a27d1c3a11f453f961cd858d1fc941ce00e806ca0e313d40b750298da640a280ec61f203941be3e981b2a0db03b41fe506b8e1e3f1a834c22720d10fc624883f1076941a630987f520913ffe7ff83ae82c7058c042506789e6188c21047f58ab21fd2832c0310b260ec2410c8191041418e01d813300f140a60e3828e87eb0fd48144f779eee0dec7c74fa3889e3e8a830c04f07420fa4440505f806604ec03c505d884611dc80788432001416e39185630a29416615f86eaa0af03c47e65055904620f2829c08d206d414638a83790edd403e017900ea09f3d84800504d89f213dc825c59f0b5e1aaa205ced1081541262c99044a08f159429150458c2618d27ecc1fb1fb103a607880e90569410e22187f2a0830b44148503f833a08c40e74fcd848a3f3281ec16302ca0ad2800c55f200140ee09b8091023106fe0df8028a0730a6c0b5503782aa139c07e50358ade148a451c44111453f7e0ae8fde905b216c416449b88ca126c23f8f27106940ce2fa866ca06303bc07382b49def00d477b502f894211ba2c0c1a30b0140b610d821f03c20dd4129502b8aba142a814c4330b4e3d62813c1bb00510f1622085c7078940963698294a047068c2de50218396073c2d88290a03f17a450e501d849a088280dc81f10950f1e1cf84330841030e22083c6817b030c00b80bc9fa713b42778fc68e8b13dc35547338e8a1ccc7ee8fd30d55406621d8033046e01ea807c423201d405e2288086a02b0f64808501387e601a2808c591075d403e23b83aca01b0b3c36a8290a01701142d983ba8eeb0de438a8774a01315e42e95007806601ea3e4c7c9081520a627388290f9a03f2802c6170c2a400e243848f0d554006271850c878f16441ec83c69fff205440543c7875e171c4058815078d3ff61ba8fc69ff71b343a84fed9fda3fd2771c02f1dc53fe623580949fef013c0344ff5811a049c07e4ff38e320bda7f8c2b51fdf034c06b80288c57109c391863a8c5311dc01784270c5618a4289884311753fb63e188ba9fd700740344fb58b1e17ca7b5c6d10b713d161f983b49e2b013c0144eef894a0f3a009c01310513b8e31a8edf11753ac621a8eee9d47168c2da86aa917711dc1d848b99106195a007cebd09ca03f400787f2914b1394080c08d0201228e2e383c6913f0f1c32b88831035227622b8088912b114402a808a911b187c7ba8f6b0439222e2288055010921a61cd88688c3b1a5c30e40d18dca0342444c6b51e29221636e8f4490eb1b6c43a4881889a3b8a42ac6db1d45172e36d85ca8b9b1b6c2e645c98db617221d6c39b07590ec61cd83b087570e6c1d543af87360eba175c26b05d5126e36e849a90131b7475846ed8dae1bb2378c6d70de11bae36b86ea8ddf1b5c377449d8dba12723b3c6d90ecd1d8e36c87628ecb1b643b2410180e6040207fc07301fd0f161ce83c4878f0e741e340fd80e603f213dc26904f509fe134827e900f11547da47ff90121ffa3eec8090fb91fbe44a87ee8027201c0094805900e20123ebc8070fad1f3640387cc903f227c40f483990aa20e2417c855105d216e442885a903b221440e4879914a222242cc8a51145214645288588ff722943fd484990a222ea401c8511005209e44088b89033223440c47f3913a1fca412c89d10f1208e44e88488d17222c345440b904a102a410c8230815207e410840a8feb209c20547f3903e102a14bc7f5052d1fc63f982968fdf1fc414b47b18fde0a5a009c7b100253f962128fe49eb300e41db4f47873e3d620f2c6e303c93c263718f4694231b84508460785ba181a77ec6e31df917de2fb8f089e0b1b8c7824f318f363cc23cec6e10f393b5e3718ed6841b1b8c10643d587420f521e7c3a1079d1db6370876c8eeb1b843ba476f8dc21dba237c3a308dd1bf636f86fc876b0e7c1da47738dc21dca04ac27301290a4613682908bab1b8c2ea4ea78dc63a9a2ecc6e30bb1174637185d09d4b1b8c75245d38dc6174a2ebc6e30bad) (ReplayFast.packedGroup 6 0x184c83f4805900a21da006c00d01494736091850ca29710e48a55069873641a28e5c091026a02ea8c3d187107a3b0a8e4c19d239141de0188593209241dc0d951c985de08b410c51c78ab218e229ec15509ce14f23e4c07309ce1f248294f639d861ca47b150a5846642928e2c7fb0f61470e09691c2a18f024409a90c6a38711dc80051b980e646e28e0c593044e18d2086c377021a05aa7eed0cf0a4a1d247ee50cf8a52433c293503b89de40ea2a5c049006e3d7a0dfc1c9037d0f562a583d4a35b053c8d6814c82c701440b151bf803a046a8dec6e30dca01541ea51bba01e1f0c7fa51b989ce1fca07fc4e702aa03fa8dbc27304de04628dac19d236146ce27c8744a363087c7fe821aa10f074c843864ea1e3010414390f0a35f006c01381caa35b024408d51ab8da60a3a8d4c68f0d3e16f28d3c6e501b20ad28d2c34d020a0d52811c619043e44648114659888619620dbc02d036d3fb60178fec9dc7109c771400f80e6003a8b9c6c122e5030e01880c28c53101c314416d857e05b28b5c6b722d543be35890ee81d700d40755091859a424280ac031202941262129048917700bc45d488984d222228c7c235231d443e21d910ea2c70afc8b15123806e448a8abc36522ad172e2f085caa23f1ad488f5111845a44421f8c04307e141962129064a10f0cc48435099857e426284bc365212d40be278902e914b049c45248758bc221d27f1c4251fc60eba8a6c43922993c6e19d8f1aa233186488c50f7807e43da1ddc4350775160631085808c770b4431d4bc38d9e2f0a303c6c50c0d468e30c864ea3430f64451519f86de094a8cec2cd0729466e100806ea333138c29e50b98aba42e28cbc6d30b6d22061d088808bf315e42fc8ea49def0fa477b51278082449a8cac3e11eb12f161f78bc4a3271f4c4388634a32310ac2b690baa093089c824504789d2411a82ec12d20b9463e30c82ed0439443e11f807a9b6310ac8874c7798ee36c2836c035009241b275fc0371d7d16a62d481ce9a4f171c4344c7798ee0fe4693518d888a0f4263bcc771a4d462e44987fca31302ac0144f9987463e6210ac13b09de10bc2258f9300fa005c00d8119042a1082829c11f20a516b61f685ad1d15461e1ce84e3087e1fca8c2c5490ee1460e2c1918187d63aa28bfc6190435402e219900aa2fb00e41f083b4a0f710e483d4ff382223fca821c03f091243da713c03b00fd31e6271904298ef31dc63c80331c4e45ee0248fe91fce3e120b6d16302da41628bcc0910225154e2de84330b71129e2538552a2ef1c143964fcb8d7e09f2395c6b70e5531ae7e58c6aa2eb14d487f5173813e140c87651718daa02d4820516f8d6217ac8b6c2c90dd545ae18c81af04f51cae317870506161caa8b4c48d052145561b29154a2cf132c05c51658d7609f28b1c6b504f54586367828e828f02bc0a350f98d6a43e28afc7051ea545761be8772a2b71c043b3515990b222428abc7070ecd455638385370ecd43061698290a17b0b4c364828e9e371b5405b8f1a9fcf0dec8604f4d891a135a643c0351e9932160f682528cb7196c7f3853a88b736e422d8d31085e42f4718445b9a6200cc6428c8708c2116c7188049010a3e147bb8fa500d2035c0f082db0569454e19f8392a2a30e14393878ca29f00dc14081fd039545360a2913ea29704ec03f51498e921aaa8a3c2b51f9a0bb410c50a1826a42828a2c0550051429609c90a500f944fe01e913ea28700f411c807aa2831074336513f847201fa296c3a10a5944f601e822f00f544ee21790b0a2730b441464eef889a3bba89bc413043d44d630183969f7300547dc5133803e07a41e95131888a0f9c897c04f07a544b62bc85d08d0b1114342512b80663ae282fc43920bd44a6167828ca24f0a1c0e55125845a1d5a891c1f70336072a890c23b0c3244422d0c5b10b421aaa88fc2bf04fd447613583630fed172e0ed85750b95446e177821c9f4313e41798fa0a23308c47df4e8b88523a2a874c43b047e01f2858c56921d1422e1fc8033088a422c8584f45806610d47a24ec3825e157c27184271d85445e019911584663ae2889c42907ba0eca888c19d05de087a887c4450ada1a12886c56708c5442e0ce8218a213204c2ac8630a20f1a4424a51059d824232881c42907ba0ed2858c42f2161440620884628d0b0f8c231448389d23d7223ec4830d0a11f287fc0c9101143f628086b9090543ee3808762a1f30afc3764071885e01c287bc435076941ee09d907aa1eb226c37743bb807e0eea879c3f901da137a878c19d03a543be2f486eea1db119423f41d58aea0752875c05508a20f427d0cfa1023143a62238462a1cf05b413f50e58c1a0822871c039077543860a180bca1bf146c366874ca1bb152486dc37f0ee5384686d8e091c22163470950dba1b616442c98e50a1b738c42c78e2ea1a710e40a2807e893714d424d463b816a434a065c0cf019600a2319c633080618ea86cc66307a5091e123824b056906de0f98279036d3b3676681b6a1af07cc67644d98dca1b7c26c40d581aa00a286ac27103463f72869c6d50525374e1128da29b4336842c98dd2a1a30dec1bb8f74a19f122c7ee50cd8f6a1a2a865c1f31a29366611382291b31416635a9058a193006410f405780ae0f4a863c041017143162c6858f18a9))) (q (q (ReplayFast.packedGroup 6 0x184c2218656a4230e74908452d87c614b27f9c39f08523e5a70fc2370c3201ec21080191fe6087a6d6d0810c9d347e21387f58c261fd48224c6f8d4a16e2636cd1f18de31b470f90c31b594b0e11381b2a5830e2463b45a38b46400a248c04309214afe21592bd88963ec430f824d003e008421080891fe63dd295dc3f72321410e1f78462a0270fac821481f895a0f3a406c039202513fe2c68613084a0e6c437880d103e13fc9214feb802e3faa7dfc22d1f7d4ae62e386130882195a95bc329043d22e645c81cea56b199c1be876ea5670aec7fc52b1802e007403552af86ea087a956c37b04a54aae1bd91a6a5531de43bf8ba49b470b5490b4da19b463682953cda32387116c2c78d9a9b4716342c88da289230fac2488fd68afb108c8e1405980b215f209bc4ef026e1492334c66903da15f28f0c4f923c14a7e01c8f59076a1b4494f52a5a35a3e7a951c01500b240241db52a18c324a7e31085b8a53b04fc7724b218c26109c590510d888e443294dc15f0aad47d603d801923614656019910ea2fb46547b5917c8a8f222c85d854721d5476e0ce91daa1eb031488e90f4a3db1ea430086fca0fb1e1c8f64ff984f641f40fa427f857a027413f4d8d8db615d48fa410380820a1c0e940cf819a033c04240d39b5635ec0938d8c815b034c08180ad1ff14a66043837b01094a5e6e1812d1b054a5638382e687a7015422883d2a52709c4136803d047a072a8a2c27104e60e848a25291844642da947c61924a9293e138826f2039292e137826d149e292a946c235216f09c413790b6a51700cc353869504e209b411c81d3039608042db528986222b72943c22f25054a161198ed8a5070a94151827104de086410f861f04a54a0630c827104de08dc10f527f873e00fc7af527d892243da0dac02d03693c560198f14a0e30a8c153826f04e6044c83891b6a4f71894353869504da069413c822b0b2616fc5934f1584e209cc1d08f149f6f13d47db486b809221aa527ca63060e293a939c7271715498635d9176a43702ec16880c0a3c3024417991e0a3bb04bc939457d8afa174a88dc12d1b69024e2518092841b3f9491b800123ba21b20f4c20d225a07a40e743f1886a0fc2049c09324c118de39286370f1a209c4394f5b85a2486a2b2c4190aca12847ad47c582aa414c27387c4900b04ac13c822b0e4a20127c0c2ef2236086420c8f80a05f411c8178736a4f319fc63b527781224782928c42724a1495e3919242900b495c4028632a4eb0bbc0a752738e521452938c455090521ae1cf80391ebd214e1fc8c868faf17cc3eb886a8f9b1f34429487d80720fbc8bd487b926a06b449e40a1805a04ac13c80a0836b09e40da44ff89fe0eaa40cc87b10fa203440c83af24df0004451416388aa058a608c6990b79303e6088c0f05691f163e2884b0a7d49b622187c89a4f1644693526b898a01ba808d13900dd3b3680885911d9949a6066816aa4cf1d2c91f514983e201ba39bc7372291493636f86e30d1a1a649264ef7809e3bda932d0710231498e1a280bea4c312142374f0f891a3c3a8c6c04f07ce46321f4c04f07d201b47a884dea10342048d847518d861d4292fc7271f0d49760d08220886f1d2c21b864ea4b709b413881caa4b30fe4858522984da48a20b6c77902d9495e392838706454956137827104413f963098fe4a4a70f8c1e946378e4a18da31cc5930c7139f62c9858d1cf949463918636a49f221c0e8524d8b7e183a925ced10a2549261d49242a48f1a843a64c018662087a5ffcc0117fe0ad2922c42b0a51490e3098630a483164c2c68c5ca3e3164c8f88ece9e77122c79d4fc98e463f2291fc4ef027a14a291eccf108ee3522863c287218d32468de8c909f8308847ce8fc0a47710ac82352398286149a81dc2ef207548de3098ed2a46b012475f419f874a067c014523385de0902918c1ed0bad48be25584d488cf119c255522d81da123426f522b8c46086a914c2cd05693fb62728feca373110c8dc5227888641fa912cf610c65466624b81512331488e2728477024e1432905c07309ca482a910c6e50dc2155290fc2290e5218ca90ec7290252144290dd17105221b3c293521983c2081a90bc36f071d485636f84dc8c7310941d78edf0c71484e3098c78a423184c22087f2a41f1eac1c9520d8452482e394907ea4130dcc3b951ff8ac647fa903c2331d59481601d813f046601da85fd00f08ee04b485f8810a4071284355520182aa139c29f51ff87121c8c3c751fda23a20ea8fdc73b0a4547e61c4875d0f1918de30986369ecb00f41178f64a3ef218c44b51f590f2218443a4281833a08b414081d290d31104434453d80e6139c80d853c90d3171c43448b9868a0742434c58d0c2610941d78fe310d2204c12a88b8a3e7184c8f551f190261564319482980e620a28f7c371067e0e328f6c31302d947ae0188593044e3f8a8f4c6eb1e3a07d28f3c26d04e207428f2c7c320a5478e26784c90a454046018901083fb07f40fb82b4a3c304d408c51df819a0ad28ebc19d23ad477640a88a2a3b700a40478fcca3b3021c20a841908aa00a41108083021b034c08651d7845a449a8eac22d1ef9474e01181caa1e308b487851d186fa0dbc3d651bd88a246f2590c22916413ede22a815f1f6d473627291cca39f21142ac862aa0ff) (ReplayFast.packedGroup 6 0xe4c0a981c1040e19e4120415382ae054c0bf8a030dd222ac4478a5b115a456a0a9ca9714ba2a645038a210dae1ba4164826b0e0a076444787f90fda054c1754157940a27f425e8a2d03b227e429b8a9714ba1b5c37482c904d6223c0ab87ec93f345c44fd8a0313f2140437483a9112e224442d8f2721fa11ec04b8689227206942cd4a2d944214dc4f94a2585a229c45418a85150e1af4374888f115a423c3298a81144a096c50b4a25838217fc10349f79532281454288ab152927d690782d101a206f40a380d313fe0dc46c986c9052248bc1c948a1947a27dc51c8a49148e290c52086bd0a6e1dec8ad88ab1162291441b9175097e28fa0f1ca7b2612034c06881bd028e364c4508bd704ae078a455c77f1629078e983917114f6034c06881bd028e364c98488a126061af44ff837106ae27d40f18a591156483c51648ab946a28dc3bc8537115522868b8930b24ae28d45158a37144a28cc382877918ee4bb44508eb3208d495e96e910b24ad078e85e82d10d920a444708a2304b628240dd81e300ba182c105530781a206f40a380d3261229ec983530ba21642f2983c2d1260e290c12b8a2ea60f442c8d5522f81da1be425f855513fa353252cca59152a0c2c51950478f5628b25ebca39148e0c2c5114aa18d661ae454a48ab946a28dc519915b11561ba20dec0d1163645c4550843917ae2f0c79180af17c60e4c34986c9227200dc2b79047206a106c9179307037a01ea78ecf1d25f30b240ec81f4a45f013c02f922e97af2a8421c8edb17ad407e3c2877b152d2a8698580d101662a847c94a05950a281429b8a9894f329e453783a9151d29b697c8a6c8bdb4c342f6901ea61b2a2c2f78a18a617034455082d100e203ca5ebcf9b22712a86057814a81a327fc1b88a7b22e22f5c209841f022e046c5e180af17c6005c1c99139206a2a8498792b1099e03425ebc9ff06e24c2453d8bd708224c2c08d4bd793fe0dc453d8bd7261a2f8a988d08b07f2429a987c1c100f54c361c9857301a302bc89c80371e461b243498bc322e23da4550807b03820fe426a92b100d6046c02784f501a1429e2ed85d515f53da62778522962b1ba4455915694d32c545344bdb950629fc2f58a1697af4c2453d89ff06e245e47b4913881a7483c08e89ff06e24c2453d917105a2034c8bc90a718d6149c83c8f6922c12f565ea85030a0a2f5a5eacbd50a122f6a853c11d214e034e08e89ff06e24c2453d82d101e601c408e80d30226045c20f930b80460882581cb030a122c3a2abc40d0822155a984c2d106de0e32983c2d103c600a489c803701e54c161b8816a96370b440558b1a9eb71de45434be385a22f8a069c11d1eb6034a0cdc19b039d1fae207841b0a49034e3f580d2a60728ac528830b14ed43fe29c90fea60336846db52ffa5fe3a1463852ff8e4e1c9474a43cd879a11ba97ec7a9110d059e1b88166a5f715544fe8c6ca5f34be42f185ef14354be650985e514d511be237871b0d554bde1cf8f478c9216da6c9c6e106e648a244ec05f0796016c44e85d682cf49940b34a6d94da28742f38a9097c702bc0794ae99e8e03ca550c0af029d1fae3f58d77025235fa3f5c1250fd50c763bc8b1086130c245078a1f06162822184c5551b262a8418e830915d12c5650985eb14d92bee58a8afa96370a443498094962b2c542ef85ed0bd22c6a58acbe30bc6179c58a4be3962617bc5f152f59522178450e4a5394a629643bf8a5ca4cb499408952f3883a009c11051d98a1214144da4a7d8342014c8ec4a7b86da27fe168838c93fb27f44ff8a7b0a722a1a4ffc5370a6a29f24fec9ff13fa14cc50352f180a6020a977c4271b6920864108d28a31328b451a8501145506fe0df91aa83c702cc8c441df83c6077a976c7f91b5d416e213905aa5d70f5c858456b8ad61a02974c7231f0d4b9e1f190b0a1b3015422290d9202d4b9621692588c53088c314811d00f94b8e03282db0c1a082a0efc1df00513f2e18280991f954b86388876c90a7013c42952df83c2094a83cc41320f14b7630c821ca5b71c648d852d99a1e4b5e0f98d44a5ab164c2c78e928d0b15cc342457f8d1e15fa925c6a50d3e13ea7bfd24b10e518e62128ecf0c7220442038f7e8c7300c431c49ef8d1e1a7c2df49ed93de05f40c689eca5a703342a4816a9f5f112c7d78eb6a5a30e842228420a59f17b4955c1ad18b9389e09f8e26a5530aa414d8204a52b00ec7645261885e118a8dad29d257944ee1f590b0a15f0fe489d4101820242bc8864eab87f2348a750c61923693a76037806b009a03a2128c2511d55389e21d823f1c4d39f67508e7d1d3945a60f092aa9e870b4c8b44b5584da0b3c15a4b5186e205ba551c6b51e864162550caa116a22a8c29c8b5c95432d54550853315552d5629a853716a9495e6cc8c709c3f10ec70f51f5846e47d21f0c03907c2013c03650438852410a91ac7812551488e1839260a3db109c92b420d87b20832886c42324453fb62118fec9fe711247f94e2385b247b213fc6c104fd36be1b292949a4710ac886409389ee024a43ec86b10f931ce1fd92349177108c45d465b8886196a410c441104131c66388c731c46348c02483f91f0a3fa47f380331b5d4b363888420a59743748ae80889fc30fac7f04f4d8ada3d32964c56b21754b1e2b58c6ca58b)) (q (ReplayFast.packedGroup 6 0xa1c03180b307720ce419d8077032a0c9416881f70ae60b4402d833d064a0cec19c830900c6020c14380b30772037c03b8195037606fc0fb826d01560ba4268839506e60dbc1b58d9b1b1e36e46de8123044e1c8c51a436b86d6048c6ca85931b150dae53c836b14520ea4515436b8e56095c3178a450ef2376a0fbceb5254e4c0433f81f6837f09b4168805b064a0cec05980ab05d20dc40b3844b24524c140298395037e103c96441bb985230542c98c18832b020c059805b06720cec03b80df06120c9419e82d1037615a42b98f3722f206546ca8d970e462af40b98a8c832b048c5468a0102aa37343918dd081bf018c04180b300b60a1c055809506120ce419d832505a209b406f8077183e0654174d17924ee059c7ef841708360daa0cac077183e36440ca930502ce40f4858844700a6103c0df4195879a0ba42b48dc102aa227455240df80c6020c05983b900b60a1c04a830906720cec03b80a79b8a36d42c98d9c8107018c04a805b06720cec16880a701e62ba43b280831b6a06542c6859301be370a0cac19500b60cec19c82d101e61d9404a80831afe2ba46da806313ee0c9419e83cd05d219e40b98a8b151a1eac6e487791eaa29e233ccabb14022af408f8d91022e3e7c3d584f90f3a37243bc8abe879b05fc0c58a0085d329fc0b98ab6832b065402d833b06720b440798765012a020c60f8063061209b41b889f51139065604a805b06760ce416880f301062ba40538063032a28bc174818b16ad0ba602d833b0672025403180a705a203cc5748083032a28bc0b98aa506e206f20cac7651b6a16342c9868901bf0f346ce408380c60b44079805b06760ce43b28ae9014e0cf406f846f01061c8c51a8b43169a2d841d482e8810703cc3b2808281bf0b44053805b06760cf40ca837101be18bc0de81ba81bf018c16880f3032a0dc44fb805b06760cf40de84d50dca037a0cac06305a203cc4fb805b06760ce43b280a7067a065433c81bd06de1cae12b8a4702e62aba33cc723010706f41c580831ae9140e09681231aed065619d833d09aa06ec372862f01bf098412b855701be0dbc0f0922881bf140c52340a780c60254184805b06720cec192833d07020b4406f827501e62ba44fb87651b8a36e46c2872b005e11dc0968a7314ce029c33c87b90ab61f3c42081950afa44340a88dcd1f3e36523b2c03300ed1cae6e28db91b0a11dc0968a2a8d13370c6c18db7252e11dc515408386e20dbc04143b388520eca33cca7714a229d433c85e90e5645643b2447b912e224442d8f270b361a2423d49f785a21b2407682930dbe016c19c826d11de1034443838b03f927d60fe840c91eb0b441ca48ef85a203b41e68292915736848e193008a0722ac5c28503170522ae28485051701018e267809500b60ce419d833d05a2018c03b83f901e60a1c65e846f04c243942ab406385a202cc03180f283772f540dd446fa31222ac2378b5a915714242828b488aaf22ac2ab85050a022852455cb07161e140c50f489d9b8a089c6ce4745a4ee47843a245579606285a237c5031699116620d802883ef0e541b7821c812b15b402d833b067a0b4429380b5012a03ca0cdc1f70335025602d833b067a149c31d80b506721214264846f083613bc04a8459081911be02d833b067a491222ec40f08b300dc02e9026881b00dc7dc806a879b08047dc8ebe879310b479e430980b60cf419c830886d7014c0df4309885a468a0dfc2a9056206fa174c12d1af9078e207841d0c9d06fe0f38086837b1eac1ca41bb951a29cc2808a7e80b70b4402d82a90719054e07a9096828f0d8c17440d38a6e0dac8ad40d1861a45da02dc1530bb64bf40a980d1037a051c58d80d313fe0dc49848d9322e20b440ab81bb00b6103420783c9037e022c907852717b6155c0f18309143e285451685011c7d0f26168917114f6364c4ff82ad01a6034458d81bd028e054c0ab81bb00b6103c20884130792176c1b89309079a067c44e8a68879b0b448b88a7b1b2627fc15680d301a22c6c0de814702a6055c0dd805b081e104420983c9261240a422e8a131476095451443c98bb609b41eb85ed14da1b4c0df8f050af20f320ddc5db05a2081c774806100ba01940e281bb07920f2c2f488f700510f2e47a8028879323bc014405b82a603440de814701a627fc1b89309241e016c5ed81e3061205fc4f943098bd6096c52141e3948a096c50e419f833e4bd4545419f833e28642ee8a1a833f17942f58a8880b703440de814702ae45c4907852702a6176c58d80d313fe0dc415693091b2629ec168902903c60f2c0cf805f08b2022402d83c925f6296418485e514ae2a4c1858a30833f0b4436991ab039245c413681bf033e106c20e84bd08dd228620a914087973c141d083cb037d078e16886d3235607240a985db01a206f40a380d322e20ed45368f0b0ce240220a9c15302af1e941c940838092020a0a9c0d1037a051c06989ff06e2364c53d917105a2078c814920f13ea054c52a8a01151e29cc5458a7f0a6e2a84455415393ea483c06881bd028e034c4ff83711b2629ec8b8815702a6294c4fb901f1eb62a0a33cca710f0a29d20a9d17101a603440de814713ea054c0abc6b10d7a29d20a9d17114f6364c4ff835706e2034c06881bd028e078c907930905a240a445089f5144a) (ReplayFast.packedGroup 6 0xa8c03182530d4e3db42fe85d917d61114138826f009e0f44110806f09723ad20b6cbeb00ee0a94151806304a61a8c138826f02da117461e83fb0cfe1dbc1108c4700de104c1fd8eb50cf619fc1fd91310d4e1a8c34a84d10c1e16fc01c83b50966437c237825d04b62bdc579877915e911be2a7846f04ca1df456d446f96ee2df45b88b7916e61de41e08c9488bb0a8c14c8c3d0cfe0e520b6c07700c600dc22e925b0c9611bc61e82a30d461a5414c867f0c021dbc1c7874f034a0a94151825302da096c12e8af7250e30ac3298af082db09bc136854f0aa62df45b58b6d16f20c1c0b6455384ca2b4483e8ad68a9f2b641328b7a88df01dc01b925b0472302203bc299054a01dc103826f223201dc14c82a5040e11bc0e1928288df018c03b8299054a082c103846f226230f45e2854f250e30aa2a7cc3f186a083461b40778c0a19fc33d807704022faa281c42f228501de6048c31054a0a641028bc50a0630fc6238c350b2601da281d117186511be2ff8f6c88d719343bc899688bb00dc8f343cd84de09b422e83cd0b751176137826d08ba0bfc944445d84de09b450682fb141d1036282872c879b0be4151829907190ee6137826d15be0c1c573438b84de09b4572826f04da0c041898adc85a31c945258b95060a2e2a0e4c5931901059e2c182a505460a641538bff0b1e16345f78bf3008a479a031c1c90ce2309c33881c900c619d4168816684e70f647f1416782ce293c61e41678d2a19dc22486a7149e09cc6098037045a059c2db81c308520fbc1da926b08c5059e5e28c4702ce30d2168c67505321a5433b86fd0ce2018c35382a504e209bc0d282070b723dd45278663187a0fe457d4273949e4a0a0f3d241218a32020e4c67100c619d40e484490cee079c0fbc1f72085079e65682990d2a1bf478a8cab0d4e0a942ea803305461a7415382730b6e0e541c48c3f1f0a01240f3898d132217744c741c980c619d43538695054a0a642248677085e1bf452783f908c607dc2db81c92516081c9888c3c83ef0fe489586a70d2a2f147a285b9038649aa0e4c6950d4e16dc61a8c47187a059e619858d00ed03461fc90a2816b178c4ec40778d461a54151829904de09b417c8725071e1d3c5d48b9305f62e62031c67717ce018c3388c0280c719d414c82a5041601dc03180ab05460a9c5ff8bef0b1e2b241198c070c4a1a8c34a874f17e21c9458b40b384662b22055c2a505460a641538bff03e62fba03bc299054a082c34a86fd0d4e1a8c15182a700ee16dc2dc842f22861d3c1c78c0317e2301c5ff8725070a2ebc57a85ef07d62e7a03bc6a70d2a4a4c3258ed90b79018e01e91e680bf153c1bf80d90ee21a84255405b86ce03143f6404d80b60ce419d804d05a203cc0598077050e02d402f80d100c60cf465e846f04c2155c3028208812b462c377405f809a034402d833b067a0b4429380b501e501361fc8063077201340e481c500d50136168805b07720a1c03181c9038a1034055838b01a2025419c833b064a0cf4136801d009a017c024804b1b26059c93286e50dc648840fb8a6d13fa328433982530799103602d833906761d92055c05b07720ce419280ab11e907de06f8527099201ac74e804d03ed0f361e68a0904ae282a1e6c25b04c2288a1dcc06305a203b43e0436b837e3d5434084490cd90d5e38d8f9885d30aa41ca40d185a2018c2b980d1038a066e302839502270aa410340d185a2133c06880b300b613142b981bf050e018c3698325072a3f5c8c7819a81a30b442b980d100b60ce419d832501e61d94267856d022507de607811f1819044e06f8f372562044a068c57305a206fc02d833b01a2282c0fb84cf147507de02d833d0676291c1928a390e0a025452286af0ae60be41688309111e1fe41ca835705cd034612b805b06760ce40688a090ae60b440df825b144506fe1b7839481a315cc02d8339067a0b440688acf1e6e016c19e8339012a2d942628b4d064a2cac13586b30dae0b245548363099e12e45a18b530bde0c24064888f1e5a1fb429c81d71b262da2068c0d1012a016c19c82d10ae63cdc0b98aa681a306fc02d8339064a0b440688ac103ee3d5459641f780b6131419e82f90ef21c040fb40d1837e15cc02d833905a2034479b817315350346382826b0dae1ae4284805b06720be416482e906c6051c3fe87ff112622a4068877906120dac6c984b903ae1fbc06484cf167d0dae02d8339099e2d12184c2c90bde1bba174c573098a016c19c833d05f20b441b582e906110dae2b982d106e60e52184cf3715550ba6382877903ef07dc84941bf898a025402d8339064a0cf417c8ac516962ca4164870506122d3c3bc82e9037e048c84b41bf837e1ff2184c4c500b60c9419c8b2904d602545a586d70ae60be41688d9309723cdc0eb8b47153e0d8c0a380c923890ba6262805b064a0ce4594809516961abc19e80d103ef229c0dfc8930592133c37686f10d661abc2f78bb4837716f42a983b483373e742df4195a23635f206fc5031b22047c6bf409580c61b4c71140839b1e36d40938d7c80c7018c05a82d101e6016c19c80630c76020c05a86d5012a0c2426284c911de103406f9229071602d436a863b178a1254340846b0892117423140df8d362f1424a40ab86de442a041c0370335018e184805b0106)))) (q (q (ReplayFast.packedGroup 6 0x16a2e4d1f70b912866062911c942b0b3419c838e856b1b8c0f682b4942704b40978d7a941f419c7d94a0d89be135c37a920294170fac21490ba94130334982475788563c3a341ce9525aa39d22dcc6750ce216e22cec1c30ead16662cc86830b39281e019804918be3e12502c2230435280e01c8fd6940310ac81a48a79152229a4ffc6e52429144620b910082531394094822b244a14424fec1e1054d13b6276870b0a5527ee21580d093f307cc69341ef8bae3bf40f78eb693ef433c7ee84850e6d27d61168f7a932b1b9437183ce93272f7c5f08787174d23d614f829b02dd23be04f827c91670b6c16e84dc915322a459d8779167122a63c0877d16c9229e5b48b3d0f0e2d9a452d263017521ae11990d28fff0b3416a81d08f9f0dbc110479d84721e723e1c2370f391f06207801b0f7b08cc03d479d881e006c03d47978e8e08ec0f14765857e2a8a3a3c7350e8e3e62396c4e30e4640aa395c14521551c0e0d0824522fd1aa636782908a9f1864888854e8d4f0aa414d820a8bff17fc75246a383ba194c42a40af815e44e234ec333234515de35b87030aee1a2a34ac4270e46489497446898c2649b2343c133215119e630c843b084119ce3cb876e8c77086c10e81a305e2400a308c8a50f8622ea047d1d7011e07f22ddc62305e23efa2d1c44709e210822abc2ef043e068c3a245539d52168c87b454f8c3210cc88c819d0b6601148434519a53205aa285c29b04a511fe11b917e88df138c213862b0e4615742858872883310a45e2857922f90ff602091da86370c6c04f8166879b1acc87f88330dd90ee616c86fc87171acc232887885a30dec7f842a786f6477a152c6bb062609ea14cc839116509c636490c084df1b24169829281b71ac437740d581b603520f3c0af06761b2482040e5818e03920e6c0c708ca027424e87bd01c9072619b906a82cf1ae413e87e90f6a20bc454847f0d0e1cb2055c14521d101de3ae87c480c7018c11190b700ee059c031822304e209bc0e482270452304c62e8c51043e104c03182230d461a54151829904de09b433f80aa839301dc0b3806304461a8c34a82a3053209bc1368cab18c2309c33f842f044a31c4055c07d028a1d341ca834c80ef018c11190b7015601dc031822304e209b40e686050392074a0e6c0ab00c6088c138826d0396072601e8be680ef018c11182a50532082c03b40ab834a059c0318223006e496c10081c9195602ac61141678bb6018c11182a5053209c41378167039207340558c132506087c03b841d0a96082a055c0630452088c3538695054a0a64354842f2256082c03b80ab18a216e403e8ed9253a051462a81e7092a312462c8477160907360318223054a0a646308c2700ee44ac10541c9a522018a0b3c063044642dc031822302ce309c8958c0282cf089c03140778d4e1a54138826d0396073402285b680eb17849554063853201d433e867b0d2a1bf40318f6d054a09bc9409119216e081c3258c2315f60fe45f3407580ea309c03a816700c619fc7b680771856072460d913117cd0726611820d182e21ac5f3416780ea0a8c03181c918561a0403b844b05320e54153845f08c2464461683890c26112c351869502ce30743a692510e4621b44c98995132e2cec63c821318422f9c21085431fd10a9e61683890d461a541538463085630743a68fd4854f0fec5f341c980ea01dc7c28be682cf109c60e407580c601dc0e4842f08960a8c13882a704de3e0c03a8233214a3ae476c821f002a1844042816b17de300c5f992eb23d501d6031807703923e0c03a8eb91db200ec5f88c0317de2fb493d8bf280eb018c03b81c91f0601d4601806300ee07245f88695054a0a6410286a3054609bc13683cd015619fc3a7838f180e0e14168407580c601dc14c8f83085e112c1518075228a0ff401081670112084c210838d08de018c03b81c907162fc4152806300ee072414c820508320ee457a441980ee018c0e486a3054602ac6028bf90cfe0e74220876f09c2300c60387251766264c3ae907f17fa109c2748bfa871711bc152806300ee072414c8205083209941c5446f8d461a5428c87548833018c03b81c917e1059e03180771f060ff415286a700ea45142ec81c9053208143518695054602048f781670cfe1dbc3a7841904ca0e2c960441984de09b420c8bf104b62dac5b683070a9d1066137826d15a62b9c5788adf15ee2bd4329830718e9059e35386950b7202ac601816715de46040f34167815609740b38ad487fb01d415281c90532081422586a70d2a09bc136927f010a3d7c2df91ef08320ff433f80ab1236247c48e81e705f631c21fec3fd17e6164c60143fd8d2a1a8c3a78c6118a2318c1c28725132d0726217844b0d4e1a8c34a82a305323fa44358049200e00cc03891ef1ebe08bc11985bf0832072463090c518ba19fc1fd83fd0ede318c3a7846309a211ba0e4c553039232ac2c8845a839343140e445538d461a54151867f07f60ff43b7874f08c613442378cad0b26322a237c3891322265c22ec7791331106635182a505460a64137826d12f226344b3826505f624a4103860b0cfe27643b78c770f0227720fbc3e307a505b61ee83d280ef01dc5f5913102da176c15282a300c6094c138826f188630dc9478221187e10641068c3503ee302203bc077054a) (q (ReplayFast.packedGroup 6 0x276a522c9410bba24f24d7c41d081e26ba503ca39083a103c1c28a07135f1d1c11a864e8cdb107420a850705aa06fc33640b5935e02d44d049af8bbe26ba521c5db04be082451d82a305ba081c1fc82e9071226342ef89848eab0af40bc425f9476176c013801b04be19343aa85e10bca179c4ec89a1110e131c0e885e1136e179c4d089db0836103c1cf8461139a148c0f985011ce91d562ed8027003624a42ef85dd124224b4263888703a2246c491892f0836103c1cf801b004a13342698523124e1d544618501013a398a12fca3b00c6176c1cf80270036078c0e78a4304be24a42ee892d0dbe221c79f874712360b640d7891f061f0c3c739425f8bb617842f289d91e7e0b6412f898c948724f42f0891682f302740bc49a78bca179c4d34a3b8ce228ea520c07b147f36a41128d9a947b269c4d58779136128ee3258a3494730e7c1d08c7b0b8e322224dc49b129128d600d8eb914210c561d283a3062a25fc4cb830f0f0225b451a89e8862b0e941d18319062a1de44af8971133228d63698ef8942724d44974a11873e0e846d985c71b75281e1cf83a11d06171c74449f1874a0e7c013801b213a1b142de49af8bba269a3e1c7c313c124d648f878712591f0e4ef8787131d1f064c289a70f0e26aa151c2a31aea0a8c6178c2d00363e3c663411b8836046a3cec6cf03a10c2e207801b00f6454c03c42a38f8624d418582a313e21f043ce8c77045208bc49b479d8f3a0c2a151c41d0836103c013801b072644fc11c833b06520d0c8d781d305aa0e5415682a306e61a9c38d85ab1f310c2e1858935135e176c4f887c1081e0e941cf801b00f601e48a98d190b2626342df86cb0da61b44362899712be261c4c890591122216450382bf05f20ccc551897108ee488a503c40f003601e403d91530f8227c418589351a32164c4c6839f074a16fc369895f0d96265c20e841b18ee0c1c4b882111f5e337a4f8c9351ab51f063e0838318ed26be1cf83970412355c4f889af125127c60f98d18926b24d488b8c76935f49044d74935a25601c41859153126a19ec11e838313e239541fc8a0693e30e941d086710c9617444c6898f0b2239ec2e38e80926b44ac11780712256454c185840f0036008420a8383126a0fec034806b08c62614302898d075213144c34935873e0e5c4c6924113e10c2e1cf8e35073e0c2c6468c8b00363e3a185c39f1a690bf618582fd0602250a185c9370616265a181c935126e0c0c4af493585fa0bec49a49fd881e006c03d833f00f127c673e89af8b2239fa452c40f082a3e2244fc40f082a3eaa417c6cb0b6d0c364758971061a265a3f4c29f1e9d104e209929e8237009408a833302351efe21190be887f10fc097812b1afd1e863d083b88f2313cc2d044d58dbe1352322c4130c8a4a7c1cb4755817e229485e4513884e43dc75484710b064894289424b8496187c110821b05da090237bc64d0f3e170237ac441113d15de16d89fc8aab1c2436187910e9d10363578701081914fe2908ffa8a6b0274510450785aa3d5226bc19d045a453a25fc70f0ea9127636285b6893725643c3895689031e4c508443f942636aa1c8c80306410c4e27a8455253509de1948afc83cf0dc41b7808883931acc377417988ca03943df848082eb1abc3c286ec82cf0b643d48167037e2dfa0b3c17902ce1ea41dc817513e20b640e48b01058e388c2fd8bc9179e0e4c1ca9153064e0ce41b88a6f172e2e3c55a826b1f96286c3f0417982ce060416c87a9168a2c040df825516fd05d62688bc102f22e3c0f3804d14de03340ba8ab482f31ea413b81c916020aec0bc84d117820b642658391097e2edc17c8bb90d8209f43f4882f22e643b4537850106862f4a13bc1c916020aec2688bc106de0dc41b68b7f156a2e5c0ec84cb097e28ec5db8bb922ea1b748fe417989962edc04f8a6f02f21e841a1839282f32f4c0bc82bb160207260b381818f523d5a0bcc1791792059c7114179976e059c0bc87a9077105e60bc860b160105e62ed86c102f2076c2fd8bce82f306b47fc82f9060e2e5c1b68f8a82cf1b245c786c7176e1b0c5e986f30dee06040b38ba1093a0be41838b9706da0e420b3c6c9171e06044f882bd0d8e2edc04e82690d8a2f243618bd302f20c4c84687e10fd21ed4778882f087e12dc5e085010f12059a0c0c4d11782072455a827703022e8213bc6c7176e1b245c781c9156a1b0c5e986f309a22f0428084bf17721ab451d849b013e29bc8ba88350ff61f8c29a85550d8a2f2451c8b7f04ee45ac8a98b4484ef09dc26b8c6c83931bcc37b81c91e6e2e820e4c4d10391135e1948a34893b28e45bf86c9171e2f4c35c82d913e2027415e827d0fc21bd479b8ab4887f27c435c8471135a26bc5dc84d70dba11940638809093a43b42ad8577087e138c29f850720351bd677886c9171e0af437a82690d22286c0bd8bcf178212dc5dc86dd110a016c1de81d70ba928ee06280c913e212fc5dc4a3986de0b641ca47a38696147c3d18f208393064c5e04105820a0ddc0e44a359dea2e5a519c2d5071d28c616a838c945f0be41c94a2d859a0ce41c64a2b8d8a388a514c1db0bce07d2512c4e90a51288e36e82971072127a332d2cd0cc9288615e91648137027c04d88c6943b28746be4a1f8d7e06b47fc4a1d823e363a50dc6db03ba) (ReplayFast.packedGroup 6 0x3be439186c71cc6027447848dd8aaa134447b45558d0e23ac15187870f161e0447d88f311fa3abc0be88dc81171a1c47582a308360e941cf83a3004210540128a4b0aaa23dc3c5878111e623f437090891d5e1c24031808b022a1cdc7cc8ead0d9e239c47282fb1c31155634388eb149605e415183a507461b7c2b688f30f0623f403187370aa9292e151841b081e14a447d852b0f0e130c47b4a4998961cda3cec02700361b2c3ce41e3883a009c0f14a45881e006c03c4a4188c227bc30748578cce08823dbc8fb11ee1e14479475b80d2082a3a8c2d71ea91a1e1c989fd00c60e7c60c801b1ace3e3c65c45a98a923c022d2c39f1b6d166620e8027043d16561cf8a1c8a7f0e7c50e84738036009405c84c5018111761d283a11481079649789ab13b64b3c4b6417983ca0e7c33d8179061636da1b1c36308ba27543bc89d288bb1dfc3c289e886c727944f3877b13a10c663668494862b241c02f898882f30c5411a875102f2098449b4315881e0c6400d839f0ea224dc0bc81f1062a0d8c51f807f0cde09544a48663131e1b6c03181e50c4a0a8c20e8027043e11744c6864f035615d42cc908921021c3c1958c531cf2215c4cc8687229614fc4c8875b1cba39d44c386b108e61eda22ec3a50746180432485a51322265c77c845c86c7009c00d85a8862b1d440bc8319126e07c40f282a3083a0e7c013801b1d0e089462e909d039e087c4c8864905c20c5218cca450c9a08c485e8a490ea20a8c4cb89910f0a262c357817905921b5c325898d0632079431282110cc60df43338971131e1dcc11e826b03b615d42a289070b2a26241b1885b01921fc2524c75102f2291e12d89488cc70e941d086631d4d29163a8895f02f207c4013801b148a192c0e84a458ea205e40f2864b131a06b433d8c5c948703dc737487b90f606a40d58966946b0f0425b89889423180c30087c0935f22844f4878313a522863c4877d13a9214651a89e50f16274a3a8c26502f11d1e1a38c008ce7027472f40db8596036a2fbc3c1131111ae4f3877d13c905e633d817886571b7c20e840f074a105438787330ea10c664c8846b13310c3e1518a350f0e1df486e89e6847b0a8c4cb89910ef21e144cc90dd1315078e1958341043d05e60f2839f1902320c151867302f21d1c32686491d0e17dc1c2893682f319cc11e81e302f2181c4f84179854607941cf830f10a2078c15b83a50746284c16782db142222844c8895f126e1abc3bc8785063226644c58e87069a3c0477c85450da226240bc898691431e1c131894090a3265c1318942847b19cc187823d03ca1894151864b11420b7416787c3135e27944ed896d0d6a15d44284a3b8f0a262a51ac7870f122742508c8d70f0e23224d7c2a30ce608f4187864b11420b743e182cf03ca189419e898d0aea257c4c886bb10a3165442888912131228618782b7047a079431282a31256284c48f892f1252221c16f83850f1215d435b891b1186249c2ca84c310ba248c3da8f4a8ce70c3c0f2839f0036008416a82d700ce34ba187c23d03ca0e7c6408c8305460c3c3a38e87070a193432485f7122e24dc49f88a11b463cc474d89330ca625122fbc1e5073e320464187471d0e105420783a5083a1ccc013801b044a31740e991190e1e3c42187c30f0ce207941cf8e9b0bee07941cf8c8119060a8c20e841b07460e243398393072a0aa41b682070eab1c6c2d087968ce70a8c1cf8999132e1dec3ae898b0ad23a5a2fbc1e5073e17dc71787bb1f0a08222fbd2b524321c5488c45d586da0882187c2a30712247c1c98395037e463a11ec23d07420c3c0f2839f1902320c15187550bee26ba11ec3a507421754154829d0b8607941cf82a31d0e0e3c11e430f8b8607941cf8c8119060a8c3a38a431d0e08f61c28a3883cb0e941d085db047a0c3c339864d1476284451a85eb0bd226940f2892094770e941d089df128217440f28663125a09544ab4a358ce619243268063047a176c20e840f074a009c00d8415074228442f58a350dc21c2439987471e22074c51d8a418cc2174251dc40f073e006c520893e946b018c1518a3b0f021dfc51c8a3514870e941d086e30baa1d1c14e8edc94770e941d089e303ca24c251cc3a50742263c0f2891e9423192403182a3074a0e844eb86e30ba217543308747053a0aa44ee838f0f022632339c30f047a176c1d283a1142219cc15189df13c217bc3c289a5146b11844e74a11861e08f42ed82a30eaa277c3e189e112561de416a8f5513c51d561d283a10eaa17423d0c3a50742275c0f289288eab0e941d081e50cc224b4497877912610c3e2ed83a507420c3c339c6710ba10c3e2ed88870dbe018c11e839f004e006c4b486730c9a192477d86c30e8e073c49f892b0f4206a4187898e8ce7176c443823d12d20a8c4f086bb0ce6278c3bd89cf09a2130c25b88d513721d544e34673847a176c19e898f07720dcc34786710ce50cf61c482a284bf1b843848f98847b28ec12f85db047a078c77d833d140e098c5224a07932217744c6433d947608f412f81e3140e009c00d81d30b860cf44508a34854b0ae415248a19b463cc4450423d940e08f43388a10940f097c51d806305460e7c00d8a43016a11843388a39140e3b244d78a3f148a193452389d113ca26443bd8f3113cd291e2ee89cd0f0a))) (q (q (ReplayFast.packedGroup 6 0xe64370808a8733270404f896e86930e941cf83a3189a2922199c2a30d0e0e244c8432f8d9e1c3c198874e862b0d1c10f41c1937605e42e08013023a0e7c013801b004a1d3479c86cf13b225ac060809f03820cd40e98941047306bc72e41c1873e047420d840f0036009408c81ab80f2020a0d3c09f1cc5046e1d2839f232d03ee1d2839f0f29004e1518389002502be05789d50f022742057c78b0f06279a045c0630e6d004e343817905460e941cf80fb002616fc4f783970d821b2c4c889970ef218144cc891f256a291a009c0fb002613f4045868702f20a8c1d283a30742263403180af132e147c290898b130e1af40d3891f1e123cd44c78991140e1dfc4cc86e121121cdc4a4811b03ba257c84c888f08f6217c0d78855126e19442408f29048242bc95441a78d0e2634057899702f20e7c22d806301f6004c04583a50746069c1a581ab0e6e21ec62b41a78d0e022c00980af132e14844c386bd0a3e262c07d84fd0236257c0d681c1132217ac0d341c181f61a1c05789970116004c28f898b0236257c0d68179083a103c01384150d861d3c38782210cc6263c2f08c5d0c12118a08dc68702f20a8c36790bd0e9e264438480d18efe2662057c179073e116c07d801301161a1c15183a10d6e1c9438f862f126e03444c886d70ef21e144cc898b0a3a261c0e0891f11ba17ac164894903b2046c7398c650b1206b44af80af11921bbc447889100b60e2c18a41c18116107401381c10666088445f837d0cce4b7a0e0c39f117e3862068c68702f20e7c22d82a30e4a03ec009808b081e10540e0891f0c16034410441c182360e7c73990bd035a257a08dc39f08b605145348d9a81f7022c01380fb0036046c45c82f90d0e263400981790836103c1cf845b0356257c0e986bf069606c44c88f570d8e3c320d5c349068a265c317893682371a1c07d898d034a004c27e808b02f20a8c1cf811b132e1adc22d87250c5e24dc0d589910f0a262c28e89870362070448f85eb1d0e08e44c785fd130a11ec18442398b86118430741b1931a06941d2802700360e844af81d122c63c243f3898f10b617742ba859a8357046c07d80130836103c013801b0356148c3638f431eae07420d5c39f07420a8c343811b132e05e422d87251d06004c045801b004a14744c381ab110e13444af88c9017e19ca0d5c5fb0c12263c51a8984823703ec00984fd01161a1c28f85211316261c343898d034a009c00d811b0356264477d924e83571af4343817905461dfc4cc870908ba1d3c4c786cf0bba257c0d3c47b2131046e343898d0d7a06940bc82a30bb6046c4c8877f133211ec38490990e9e1b3c4af411b8bb6263435e81a5004e006c79a85fb03a2263c1388575012e166c416847c81f7004c045868702f20a8c1d2839f01f6046c28f86cb0e9e262c2db870913321dfc300899082371a1c4cb817905460e941cf83a30742116c39287211d06319c08d85db0b56284430286010bea247c4c8898f0ef21e1416481db078226644c589891df2017c25c8a6712e1046e1cf841b081e0e947768f0c81f70694009808b0d0e05e4151841b081e0e941cf82f901f60d2c1a281c3132e257c48f86bb057609ec3f18891023616dc77686c50a4611844c883091309046e5088a590612264207dc08b0d0e107407d811b065e3efa08dc99705461074013801b0396181c4c887791332239c2ce40fb883a0cdc7df401381160cf420e8687002629444cb40f9804e1552009c68702f20a8c1cf823900260e5c4c686830e46116a009c39f054605e411c8a5725fe1a1c00986c1131a182c48f81ad03562972009c39f054605e411c8a5714aa4bfc34388bd074a0e641d089910ef2116c4cc8723126a3c243068605131e26144c683c1077e0f0c31786270c5a262449b805f068a0ccc08d890712be25c473881b1034e03e407d8012926b1a1c15189910f0a262c3bc899902f20e7c38e845b126a29a44c68a110bea296c4c74a698c5e06b452ec937068a257a52dc3d70d0e05e41cf83a30742170c1e0860f131227bc7a04239854605e452a839f25fe1c7434383a5004e006c1d183a10472264436b87790d5e1e1422d899913161c8c52d85db14ba22e449a8a110b5617d41648ef9131e25c40ed83c11312017c25c8a67920e43d44644a5d881e08048a18cbc94b70a8c0bc839f0d0e116c39189910f0a262c3bc89991d2611744c785e3093b11844c24239873e0a8c0bc92ff074a296424e82a302f20e7c22d872325fe296444380270036074c11c8db494b3009c00d86010c1622e252bce770e4639d252ac39f07423a443918e8c94a70f0425b89c494a305e42e08a4f8696009c19b821e949743744894a418da616fa473c41d004e4ad438a821e91bb0e7c3318667256a290434048bf8042105404280870cce4372360c3a5073e1b023cac6c50c0216da360c6c50b7d15561a5821e81171a1c0bc82a311d6022c2aa88f70d821e243c188fb11fa1b0c384874c8d831b04472855511ee23cc26880250036130c05d82710dbe09b43648f990b7609ba360c8f30aaa23dc045868711d605e41cf801b0746009413a82b911ba22fc05c8a4b11f6170436182f9092a1d343ca88f10e1e23f43608f4b11ce4bb43f04a4b84ea155447b808b0d0e23ac0bc82a3074a0e7c1d1871d0efa4bfc47e834f08b6) (ReplayFast.packedGroup 6 0x5e20d8c64b01f506562688194835724341d48908832b05f40c688c082f305e4151878702fa24420bcc2a308d621441c0878707420dfc18785a90a92017c842866712fa27243e18bd909362dbc135830103ba05e446b82c3018e1fbc3fe915f01ea061645f816882f30a8c428846b0a920dfc06688bf02dd03de1bf92d281a30dfc8c240b588c21f0204dc013136a18041d489cc81171b5424a40838136258c04c88cc80270a8c1cf81790d0e004c08e808301ee02d40c2808b032a069c22d80d113d21c8c73184c307310346151808b0356004c3be80d101060a8c07b808b0d0e13440d341ab80260474041808b030a065405a868702f20a8c1cf899712be116c3918e630132027c46484cb130d069e4d78999132e1dec4c5408b834e020c36f83a50746022c04186c3030a004c08e81790836103c1cf801b004a1d3c387811900f235f46d481251b1d069e04186c3030a004c08e8179083a103c1cf801b082a17043a68fa10355061605a80830026047400d8025038102d60bc841d004e02d41978185062a17020c2c0b501061b2413686df0026047420d840f074a006c1d180250e6e09c47a180bb09a2149205ac08301ee004c08e82a30836103c0d381b11142061405a41b1854603dc0d380831e66221c2fd8609073e006c01083a113d226ac4f0878313a6134425b806d1de6272a05ac179073e0a8c07b81a708b6107420d80830dbe09b43648f990e36004c18b88a11d0a0bcc05a41a781061b7c13686c91f3203dc009811d0d0e05e4151841d0836103c1cf84151332265c3bd898b016a130c22d8fa10a561c9474240f78106004c08e868702f20a8c20d840f074a0e7c1d18025074206c419e8997034e1b244438ef9023225c405a898b0a52141452a8e7101ee18242fd8907130a263c02f85f6834f020c009811d003600940d381c1a2ce03020d3c68703620cf44af89970106004c08e817905460e941cf83a3032a4bfc1a78ef90d8e261c28481a68363020c36183c2832b106c2078529030b130c29540d1830a236205ac08300260474207801b004a134426180bb04de09c489f85948107004c0c48083004a004c08e841b016a0464102868702f20a8c1d2839f074226444b886d704d603444cb845b08ba1abc38f87230f0a1f0c4c582ff120e08f41bf805f0a92194433389890ee2126c34781dd0b6e2634503857510aa3a3c74b8861093221e2068c6871322020c102806304be1b2c367898d077e17ac2ee8a3881070094009811d083602d408c868705460e7c0ca899113321de44cb81b1038208e4068808284731a1c0ca81c112be264415189990ef2265c0578013023a006c012851b01820c120e0c2a30d0e06540d8899113321de44cb847308f506c623e8012832b0a8c34380af08d60ccc2b6819501a20e1a0cac0250026047420d80b502320e7c23e8473010502d6009811d0d0e05e4151839f0036009405a80af032a11ac387832f21be03041c389bb12d6027c18881c10692397a0cac2a30d0e02d40578013023a05e41cf801b004a26444cc8779132e1c3c19790df12be03044c386b5060a027c2e08f3905f20cd40d8898d047224da057c0af1fa102d634382a3074a0e8c77c80b5032a21444c88a3b132d0656009811d02f2106c207839f0036009419786cd018214942e0833500fe065205ac3a3074a3be438a8013023a05e4207839f0036009428f8ead016a0cc486f8749066a030403f8082816b004c08e851f1d5a10740138715040a1a1c0bc82a3073e117495a87c3224a086c2308397240e02d42d242058d0e0a8c24082051322265c3bc89990a7e0de438a86750edd14fe009811d0d0e08141518481132e26443c2898b0ef2266428f8179073e116c391841d004e0bfc483885704790bfe4b8811d0836103c1cf80f71ce214ac0b884c511910816009811d081e006c03c8013023a0a8c240885108d6147c29f8013023a0a8c240885108d6147c0bc85950aaa0bfc14382830b1243742cd88dd06fa07841298fe90409166e23585950aaa4bca2c4c41d004e215a17fc013023a0a8c240885108d6147c17f867521b90bfe1cf85890f0e25f417f89108b130e7c4bf82ff122515561d283a31d5a0a2c77c451f8836009408c85a9022911ae23587870f0227a2240c5db002604740bc841b073e009419983bf065e04642398a1d08fb0474522447b804a004c08e841b02f20cbc08c859488e705e41978013004a047420d8119083a009c18a811d081e3b941cf84730242363a239c39f1b510efe009811d003600941df80c1091a03421e1c6e10e12018c7cc40d18026047400d802501821b34343817905461d342398709015e03444c543bf80261a1c0bc839f07460e1c4af82bf0d6a0c142e082f9213222443f188ef0632261a182c2a30d0e004c031811d081e0e7c00d830513321dfc4c5851b130e027c03c8d7c860b1c24370811d0836103c1d2839f0746009439b8f990d9a261c292809f1d5e397c08a83051d5a25c21c3c2a3074a0e7c1d18781070e1b3424a851b015e1b8438480631e750e1e1c38013023a103c1cf801b035605e42e08013023a106c012909e870f004c08e82a30836103c1cf8525077e0f0c1c38e5e8787047420d839f004a0e6475781151d5a0f0c17f895d013e25d217fc2ff14850f0e482809f12110efe1d283a30692)) (q (ReplayFast.packedGroup 6 0x1d7c2e64075810625b4151875906c606044f08075013e24bc0d386030175069e49789e5057e1ad42ed86ef11221f8c4ed860f035a133c13f88d8813f0a8c04187590026181430689db075228f203ac1810136265c03a81a7035501d60c089e112da020c4f2839f125e01d42f2809f034a06a41cb864b1285027e4b682bf0d6a1bbc44887e318ba447c04f91ae8357026c4cb875900c6107420d83a305aa081c1b5839507260ab41b68754834f0a741744181874a0e847848663125e05e612d8958817728f404189e50d6a0c2444887e3112e1f6415f809b132e28a40d48943013e28bc13e409f8136265c04f915311f5020e3ac82a30836103c00d8415004a02ec04184d3099a182426388d90976274c44389bd0a46272c2a8896d017e14cc04e85631ccd020e0d880bb13b61d64009841b0036008420a83a113560ea40bc89bd010617ec30584cb0962274c4f0806d1396154429983c11a7102ee0d88063034e1d64151877b0302273426180bb09a206c44b384cd1342130c4db801b004200941d088d3017e02740d585fb0c16275c0368a5319d106ae26189b711a6027415e89a1096e27140d587a1078207320d5c39f003600841d081f100da3bfa0c0c70105461dec0d881a705b21d6436c8013083a106c207839f0036105401286b70302134c2668609098e234425d8887136a148c4e1855112ca02fc232809d035639ac734853923b21c8c736890b11e647bc327418185461dec0d387590db2106c00d8021082a0e840f28239010626d426586c7096223441dc8181138615442fd892700da031c4e782c70782076c2e58bf71a7221943b087f68107018c0d38759098602ec26884c312c6006c0108083034a06b4491860b00d20822041c4c3096e26cc00d8025017e06c41d2802707420964491860b1e1226e42ef83c118ba39940e9808322a623c212cc963004e006c01083a103e207440368d0d259e0f042fd89b88473267c261899a83cb1c04151877b00c6069c16c87590db2004c23883a9133e07942ed85fb0c16269449080bb12c208e425b899c847306b415d82a30ef6004c1d4899f0d6e1c0423282390f6a09ec17c920e81771b7c20e841b0036009426886c91f321c6c1b68325212202ec13842398aea1b64432868b0d4609a4135894b12c225cc192921683cb004c1d484710d6e06c403186df05460e7c00d802509a2221c25b88cb12c202fc4ce8269013a11940d581e510621a2c876858b0b0e1c9c7368c5d0f2e39820f2c7b5145e14d20d5c2690b221614866827e834f1d6404d80130546069c2618987032b06c4266898d03230ea44c2409b80260a8c1c0809b0eb21df40d3846b099a130c0d889ab137a0ea44ed409b813627a4151819110a20e044f282c5032a276c05a89e500260a8c2f483a9137a43bc447889b10be3bc40d590dd122641444bf81e5095a272a0f2c6d7019244740eac2a3074a0e840eb85d90f8607741e0849b093e14bc8ae41ab8ca2199c330849b0f86077442a419583aa0a8c1c08191013627a40e487c310a2279416281950356284c0e087c106fa199c95a877321ba1c542978545122625fc4e5835d04d60f040648a2283ab0a8c1c08191013627a442889e5058a06540d58a1304b2126a0e4c5f508b907060ed81d90f86198c24d41ab85460e941d086051e121f0c0d581dd0936199c473864b0d0106ae4f282a30f820e941d08f090f86178c0e081c9035626f20e4c5e30d661bbc447885f1de212e44e583c10b9a22143288a4a8383279415187c1074a0e8478487c30bc61b5c46c81ab137a072444d84db0742151402f8f01122628644bf41ab8c0a0e941cf83a30da23bb477c85bd0c9625fc0d281c505fa22244b6419583220a8c2308850832306c404d89db002606444e984cd13560ea426189bc8323026c4ed8013032a18244d583a9137a132c0c84195813605e44d584d30323064446c407592da276c013801b125e074403a4179910e276c009802700360f5c1d489bd0d8e3d5c0e881e4818b1b1c0d5888681370a8c1d283a10f1206240bc80c5032a23cc4d7866b256a06c44e7868f0e2a27347ab8977124e070418082c103b61784304899f0136287c4b281ab85a602dc1488a590525065606281790026130c0d884cd0cc6081425b837d0cce4ad486e87730d1e1bfc38a852f09a23d5c0ca81ab06ba08e449189b9119a26cc0ea897484730ea449489d711a627144bc81d58582076c06383c104d6288a0cac92113362684465899d12e6269416081db0d72031c36e846504d60d640ea40c582f2004c0628195098608e417984cd03620812179c013096e16a486e80d10dfe13340d8865105e624844cd89a1133a25cc33086b908ca09ac6c689a485e70bcc1d4895304b224a2179c94d04b2248a11cc0130c0e133410280d10d1e3d5a102c9b113ba0ea44e0419585461e2400983a5074226bc4a8805f06b6270c36e82050c0e3ccc3058f511e1227344b286c7139e09a415c89b503ba0ea44cf84d311a2031c88240c582f20a8c3c4819512a2242c062820584b2249a0e0c205139a06c60d881c0840b160c49380270036221c22e81d112ca01d44e740c586b60a8c3c48013074a0e843038f330c163d4478489cd12ca1b1c4e78269057226d436d81dd0752267c26988d1211a031476041c18c0e18044f84195832a) (ReplayFast.packedGroup 6 0x3c5c44889450fc60cfc510809911f9032603a825b126102de031805f059a1b4c0a3406d80c6025402f807500260a8c03689e7040a277451e8931016e06fc4ad80c912de1b540a3c0bb072903260d680c901ef131446d40c98bd23c7406d40b793ba279c2f48931004e006c16b82cd0ffe236c4b780db259e06b444b860f0fb2198c97c895a80db017c04a839305f2006c0108f5505ae01b41d283a1053a429c01387ff059a0c2c05b892d1252246c46180db112232d43f181af1442245c04c833f11bd02de1c9801b004a32d405b887b067e147c05c88e50ada037a05bc027003600840128cb510f606b419f88d303060f2a04ac05f00ea004c16c8095098606c42668f550409027e43d8929123606bc48b409580be01d4151841b081e006c20a8025113e025413a809f13aa059c26984c711b612ec29189c1017e02742a885010ac2399a04fc2d91ea9025602f82d91eaa01d44b780950c12221a04ac1b100c61b7c02f80750026107420d820512de1b1c04f835680bf026c02f8095131605e405ac18f1191025602f809b0117130c4c381950025017e04d808b12be1aec134807513320a8c1d183a113221e1415f898b016a3c044b88307012a262402f84ab0972241c25682ab1192261c3b990851e96199c3e187e11436126a04ac2a3013601d44cc808b12be1aec4c882bf0f0a262c05a8f0112e20c1c23087c10e0a02dc064823d01ee199c33080f509361f0c1b085e3012a3d4a064c0b70136264415180751332022c4af86bb057e1e144c584610f82004c48384c5130e0ea44c681c90f860f042f1888510661bba05bc2a3013601d44cc89910f0a262c05a84610f82006c01088c9117e01a405b8177120d02de1518075013626641d0823d06fe23d40b786610cea0abc3e1820b1e06284a05ac09b054626443c2898b0116257c15f86bb04d201d44cc852f0a8a15244c48907019202dc4b88705060e02d446481470f8205cc404817082e7026c4c882bf106a1f8c7a581718982261a0a3c09b132209a415f80b712e2032436b82a3028e20ec41c911d1132070484c85db0bc628e20a3c09b1322032436b80751332004c24f83c107b2263c87a866103a902de064809b13221b5c151807513320e941d187151df2414495a86510cc2126c3e1836703ba1fc414b88631072426c404898d0da2261a05ac09b00ea266415189910f0a262c2a289890a92241c064852f0116257c15f86d704d213144c388091e5a20d441d85db0716447422e85c50f85022e03a809b13321b8415183a5074609b40c089910d5e1e144c5808b11d602d47cc8ef90dfe25c418680b7131205cc2978549120e051c06481710ffa232441b84c51012261a0b9c09b00ea26640c089910d5e0a8c3c2898b0116147c0b98185120d05ce04d818113221abc15187851316022c0b988ea816f01d404d89990302264435782a30f0a262c04588eb0742017c25c890702e2232205ac09b0302264415187851316004c36a86d3130e26341d480b481170a8c05a809b0116261c15180751332004c1d2801b07ae0ea40c3898d0da606ec0e381c5126e284c12a894906fa199c2b4877281170e7c1d180b70a3a022a0c3c09b13220a8c136807513321b84009841d074a009c1d183a9131a1b4c3028f991df2284c4b88309112e1f640c388c91e460d1410f41878546181450981c10136264416485db0dae0e7c87a81f5120e069411e866f13dd060604d8187018b221c00981b10c1203140c0898c830f026c4438609130a026c4758013036205e44c688c90752261c2618187131506060c8898682f306c44c680130996261c1d484d31309020e302864b03860e5a03fc41d004e1c5419392b5043501d604d82a30eb2020c1b180750ef226440bc82a30ef206041b6896b081e009c00d802507260e54193832905aa0b5c4a0807f11ee24b40e588d7017206a404c8d7883030a8c3bc896b0e021b6420e841b004e00944be83650726166419f88f70232060449682d5037e08820c0c7e9060e1aec13482bb034e255c0ec8181072a0dc448881470ffa1f943f7817111de032446b89bb096627220c0c26905360b5c46b809922ca1f8402d81810fd9069e15d830704d20dbc33181bf13be0b5c0ed88d7013245943f087f90fda051c0c0c0c712223b544e441798106026c15180750ef2264420e8027059a06fc110809f859a027a03ac2a301061d641b1846102f226f404d899700ea0b3415180830eb2018c1b18013147a0ea44ed86d3017606f20bcc7590546020c031809b132e01d436a80bb06c6130426282cd083a106c207801b00420e3c50a832500f601a438d8be91f3102ee20e841b055a0db41ab409f86da0c941c740758106279404d899705461d641d283a112da0afc05d82d51e12278403a85db0c0a18344ed8a3d21de223c42f86a3037e256203ac08313ca0a8c3ac83a5074202ec78489e106c601d44de84c1147a178c04d899705aa25b435a82bf04d2006c01084c5013e075c3ad40bb80ea26f404182a30eb20d8c00d8021074224bc05d84c1147a1314256806d13963c0c0bc89e0817724bc03a89bd01060a8c3ac836301761304497860f02f3198c0bc40bb8bb601d44de808313ca25b435a82bf04d20a8c3ac83630bea180c4f08a3d03b6027e36c84c5095a1bbc46c89cb111e031c1e0885f0fda))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc2998239129d06b63bb83a5074243ec328867f0ba106a63bb8663131e24fc3cd87a913c6277c357916d111e22b4069890f0352455c108897a835314bc2998239138d060e0d48958816b02d413289970f52279416487770de2225c3ec87ab036e076c207839f082a19dc33f846307ae355469791f303e902d6132840f082a060c3cc879b131619fc23181ad0a02261c26480b4835b106c20781bf23c635120c1c1830ae6103c20a87ad035706f4231418383b608f4026841b074a0e7c013801b0f52060c0d581cd035a0be433f8c5d038e07447768a00836f08f433f8d52835b1ea43bb92b312d60b248f441ab8f521eac12d82610eee08f40268027003606b40d581b7039e0ce43d5823d0836103c00d81c100f23c6c291867f038f354c69087291a89070633f8cc0835b08f433f811a8357254c49e91d11459060e3d487ab04c21ddc11e81a5035a06ac0c18259127906ae3bb87ab0f5206b40d2823d081e0e7c20a81ab10f644d423141ab834a1ea43d58777047a106c20783a5073e00940d582f913fa0c9c19f8529023232f40e081c70a0a14042df86d111e106ae0d287ab047a09040d5827b04ea273213dc7ab034a1ea41d2839f226a16fc36884de84eb063c46941ad834a096c130823d009a160c0d681b7013e251c4b7896512d645bc448885904ea09040c6818f118d09d617c833f081a23920dbc259127625044a2916f111e2244456885901a624040db82f9067610344704259859a1074207802706720a3c120828d0d1e418c51690950f9d08f633e8625009a016c04d81b1125e0dcc130825b1286256450a864b0cc625b44ed89e1057606b435f85e10aea076c2cb885d0fba07d20bac5db074a0e7c4ef89e1139e0b2435785eb02ea275c448811b1dda1f8c4b489b9223e09fc13d82a5012e235417c8fad131d07161d083a50bb619dc2e8840f082a118c3d389a7134a17bc4ef41bd89a606fa0dbc371059a0e320d5c41d004e3e2c2ea818d86de07120c1c3a5073e290203acdd318e101360de804d030601d40c688d905b6019426786a713a606ac1ca809a83571e6c0d5418d809a06dc0c689968417450c0a541b78a0e01d602681b71396060c03183a5074627a403a87770416265c1af823d13ca1b7c26684c709a61bcc4e989bd11b21aac29980c70dfe202414c8766847b27a403a86e708c21eb2105c04d13d201d40db89cb03060e941d08f0913c206f420d84150f56274c2a88533031e23640b880650cee25643538653038a373a0dbc183009a12f425a88d9031e274a0c1c40f082a118c02683a507423c242b9856900ea026c336920913d1013602d8573009a016c0de83a507423c240318021082a06fc16a87a90f3608f4353820b071a078404381b70306063c19f895104ae24ea11ec40f082a3cf20c1c18f030623ca026c40f082a118c02d867d0eee06f420d82db09a6019410286a704123ba40d291e309920abc0798097009a064c11e826913a108f60c4819312ca2f8c479404d80b61ddc11e826904b201345f1826b9316062e0c588ea847b26444e8823d137509a615f90e721f109664af896512c608f60e28501197908e61d183a101b212aa102c3a5073e1ab435786b70b6e27620f2c39f0742328c6528ca118fe083464941d993ce14cc4e841b791aa236c46881b711ad075616582c31321073635d86af12d507261ba9118838b27f47c541b78d5e016c3bb83a5073e06dc45888930dd243e42ee88c711a6071436985bc836f1c0402d877701a623040e488c5036e45a432888cf0a661d8a0e4c65306d106fe0df818d031e262a0dfc8c9032623420dec1bd05aa06fa0e0c0270036008401289d912ce07041e541c793a2259447981c18eca025c06f41bf8cfe016c03a8f5513d106f633f809a83771c141ac830105cd06de0f092ac8137026c02d89968363016c03a89e88357064c4cb41a98cc6278207bc4eb01ed069e213872c83370e8c2d14195848a29f20c8c42725d1036e2f480da81a71dec06941878476153a0c2c4390e550606222925282ef1acc1844173884a4bba0b8c1e125c5059e214913a828f0fbc501405b8e3a016a07bc6a10ac903460188ecc8177108c85640b9884e3d8a05bc42520d1026621391dc812b109c7e4407f884a4702036c22720ed017e11281b680b7017c1c9806d083a009c95b82a3012a016c02f806d06c63d54166839300fe0d4a036c05f0546025402d836306e6106c207801b004a454c50a8f5507261edc294830b05ae0c9c05c811901bd016e230809500be01d400982a3083a0e941d0806300b60b542838f09037e0e544f38a3d13c6256c1b8836d01761b5c35785e303ba24544c0806d040a1b544b782bf21ea03da036c2d5033618142d8836a80b7025402f806d016e07240a3892d124224ac2f186af0dae0dcc1cf83a31eaa1fa41c980c9056e0b5c16682f91232230c48d81dd04d21bbc447889100b61f8c47f8a211e96152406880970132248c0b5868f11be04f424a4147828e032412d894a828f1d440a3841d004e0e4c064895704aa25041938220828f096c2f782c90d5e3d541c982cd05f203244a388c50dde3c5c44889330fc60cfc510809911c503267aa829d0cce22fc8cf40b780da025402f80750546279c51e89310d5e0b242f780b712de03244ad81bf07260b5c17c88db0dde) (q (ReplayFast.packedGroup 6 0x18144c683a9130e146c24a84ad098a025c4c488c9018e075478f80da804f02740108985004e263c012801b01162644026839f074607c4164860f013e069451487db0fba1ecc44d8177130e146c24a84ad098a025c4c480e51191009e04e83a50742198c784894904b6247a010c01b0136118404e8027131a016c0128013003601341cf83a300420e844c283a9130e146c24a84ad190e34ec4c4409b813a263c51c8663148d016e04e80250036022c02683a5073e176c02d86cb1e8d016e2ed8991140e26342f58a38804f01341d292f6804b15cc00dc09d009a03e400d82a30f3e264404e80f900360a8c05a895f0d6a0afc026805b0e5e1cec4c5841b074a0e8c20a83a100c61e4c35589990dca1b8c7b7898901a6263c64980f50dda0f044478985115a132406687eb019225c200dc105013a03e402d804d074a0e8c3bb809b0026018c39b801b015e1c2412f90891e321b343678949131a261c4af83a9130a26344c883a50742096c48f8f090c1a263c3408a070aea077432885c92131006e3bb801b013a03e4135401b813a03e40268f35123e05e4464801b0042019c08280fb131a016c01380250a4203144c3895f03a202fc783410580b60274026841d081e0e9420a873f0546026c031873281f30e2402d804d074a0e8c151873b0e5e018c35580f90a42062408d40f980b61fac15180b5009a106c20a86e505660ab436f86e11ede064c4b289b513aa270c4e882b921f20f34447890b0ff204144bb816b05f6054a07ac09d037d02d6026805b0e5e1cec3a183a5074609b435582a10d5202d424684d8816b106c2078bc31e5d016e04e804d081e006c02d8079016a2f0c0df40b58036016c764809d016a013400d840f00b601ec03c834b01ea26643c985c081eb006c207805b00f60134326809d016a03d44b8895f1316013400d840f00b601ec03c834b0b821ddc06688b11126013400d840f00b601ec03c834b21f21bdc4c840cd8e0e0d943ac91550ece033448340f5813a262c026801b081e016c03c80c9820a05fc48340b5809a006c207805b00f601e41a5819312ca0ae406482a30dee1e4c4e889d50d6a1bb444787f901ea25dc08280b481eb0bec6d740c9809a006c207805b00f601e43bb8064816b05f4485409f874a0e7c05a406586963c8202dc09d009a103c20a805b00ca018c12f81ab015d0196032809f02de013204fc2a300b6013407c8065029a03d4151809f013a013420d91ad0f3e1e4c4c8897d13ce0d6438382eb0ff622bc3b3852f03b208e44e4409f80b6032404f82a282df107452740f98cfa12fa066c52f0472034a064c6e702dd027e0268065013a06fc0648bc30eee03340c9898712be05fc35982bf21f2241c44881050fc625c407c814f012e09a413e81a5013e0c0a07cc04d083a03e2066c04d013a06fc5e1898b12ca05f487c890b112204143f1897705f6098c8b1893b034a0d2c04fc64d0481016e032809d009a1ab436586c30d9e033404f87770e7a1ce40a7809702e2064c4e6896500b606940d78241127505c64c6895f04d206940d78241126d033604e89910326274204fc04d0d86027415180af013e0e244c5409f809a008420a85632112021c6b54065813a06fc04e804d013e019439e86c3054602bc066818b0f16422412e8956819b02740664065813a0194066c98b031223ca032c09f013a013420d83a5074610541d08065019a018c398825f0dca1b8c7b780d3131e19fc33b8c931942171c65240cd813a013415180cd081e10540b84065881e105403282a302de05c6269846282df027402680cd878602ba04dc6df0dc202ba032c09f009a106c20783a5074610543a080630e62097c1588f6f08c619fc33b809b00ca3ba204dc26504c6026c0f2409f804a106c0ba8119236e013404e841d004e027c15185c11e420cac10d9089015d027e207841508c601343c9841b004a05d408a80cd02320bd40108415097a13242a8816f010e198c0b882110f3e006c01283f70cfa12fc36586cf0f3a027c0608c5d087e067a0bac09d18d623ac08dc19311e5034e4c485331331026e04d8930813b02740ab804c819302c4366839f0746148424a40b58c9216fa04ec1e30099026e0c1853711fd016e4e689d112ca1ac4134404d809a006c0108f8d009a027402d809b036224bc12d89590192027411e81b100b60134497825b12b2199c4528680813b02d42ed823d074a0e8433b85d1013a09940f981c508c2034c4c787a902e9034e2ed841b081e0e941cf83a10bc2179406989e513a2276477685231376140469b85c71a91034e3d480fb1319027605a804d013a247c06983a1074a176c33b85d112561e9c230892d0bc62482069c193124d027602683a1074a176c33b85d1125624bc3bb823d081e0e7c013801b082a1eac3d4892708c624b410285dd12523bb489a811b1246069448d81cb0a020afc18d826911be025c04e833f1f5a230a05ac0b50cfe336205ac04d016a24bc069867f082a0084043804d0326063c660891f031a230a0c1c52f0a6608e449240d38eee249c3d387ab125a247c357825d04c60b143758919122e223c3fc82110376247205ac26504b602d406981830cc6263c3d589ce830725443d5894881a7096c05a818304c209943bb81a912aa25243cd87a912b6255c357916d111e22b40698903035a) (ReplayFast.packedGroup 6 0x402098c38502610da62b091f881f70ffc07d434587b20d1219bc56f066d0d9e1188ea0815f27fc0574299a0760a62146c427241906f6219828c826304c40de4365884e461a1b1c1750e990d860e7900d03a50d7e2b5846286bb089c23740fb800a03ea1adcf6123d90bce214844507ba440c23183b705e6207a061c42301850abe28a84010a1d015e15785d300ad0d662b38a2486af2f047948bbe869b113427481288693111c0bc4347888e154212bc345041a095c95c43458b1a109440c43419bce414c6fd433fa2660a3a18ec22b08ee04c418e433d832231da0d4c037033a091426b81a882f711dc0bd433b8e461efa19cc2291ac90cde24591fa866706cc17883030342467c1a64103820617e4893428184be07cc58440b1808602c41da4195833a06541168281228d0c4627a812885a30c44810423d887608f20a9d1190f76054c1ba8fd2837708c488c87bb207e0b44381837516a904860dd8d1d024233f2198c22b23e10a6614c828585de43220c1c0410f760b441428182865f4294638427d830a4af205ac03f086a113c1ef827d1d52265405a417789d205da196c75d0cb502d675185b501690c7e38b831e8657068c10d427d87be09f2110c72304410c9e875845100aa12a425282c0864b4444191c41f21410c7e38c812882f7023401784e502460afc45d8fed02f61d4a18ec7290846164c832831d1026101c8e3431d884642cc832431989ea4a92173ced90446144a172c58f00bd0b8e7e18e1c81b70f6406d428b8c3208d481642478b1e18aa0dac24713e9066621291091175065e18c86cd248d028e0468ff502f6028a071c28b05cd03861138d9a814305546654031811a047c2c98279036a028418f81970332038c07082e505c600c43d8431b8c26006a165c12d059503fe09192010f9a03fa0d5c19d03550c5e0e68f61243d0c5666c858f19990c4614e8252861f07cc2c792c2861b43ac8cc8894831b1a4c63740ad87e63aa47a28ed91d6200fc0248fa5101a070c7628c5f031a02b497840d588ae05da011c02301a90bce2bc8f6a8557130c26690f6822f4b843b687130251029641f88b6806300c413c808d0556029208ac115022e0cc4179430b83924b7a184c7730eda0a6c34786fc81f3108c07c427588a609d20e6c4270399035600b80d484db109c13640f5883e03d20d9c6230365055e1a08156860f123491c430589b22832181d2550c750276213809c84b309647e34301883244c217fc36d14650bf65ae8b330efa2d6a06ac46d01aa12aa17dc4f10f210bd60178cb085e7005c8e942ed94ca298c3bc8a6085d72c7c18e8b0c85d30dfc04d42e7892602f2169c993246a2f743be8ba285a3067411881d28597164415f42c9887647d2163c12d057d0b1600c83b4858704c492f42c18a32021215fc423057d0a3e01a828e857f22ec42180f8857b11dc01780ba85430a8466042bb8d1a304215cc433052a1b542d790e2836708d40d942b7831a081a068c1f3044a09e406842b182620e143938f87108e06f2155c47508f221e214cd0a10aae478427a849305310a96350868f09290a8e8d4924b09f61a4c2de42a183e632d214cc693051613ec048813501810a5e9258128851f0244014428da09a04a213fcccd044a333a0efc1df1c8109f624383b484f713ac2d040dd847610da047c2870082067430f822d1f7e135c892912305da091c0d4804b011e032c06a80dc84eb1da430e426d89ca487211cc6170471025609184e5012909ae6b584311acd09461bf825084d3497c6384261844e08a4684425f9a16163c6984259866e1a7211ec2370c323b2c6d6423989e604a2110c72918ed071e0e38cf8840b0bbc7db41f599ce414c67c41e5872606fc5cd41e389d2115409441df99b210c471741dd88721d2c0a28a2483b70b3414641d9a14a381a006c02d044a00320eac729007e10d487b83b708e2160c7ed809883a3332c8528cce839b1ca47bc41c7a14a346a095c22b001b04ac00641c5802e41ca0dfc383258106f611282790e4e0c8a0ddc12f024633da0dbc07320e906ce178821e836305d427d4013802613b20d7c013141d06b600986648357004c7f741a980260b4206ac01301a9067e0098678831b004c0ef40cb8026032a0c5c0131c3d060e00983fc82fb004c2a541798026120a0bbc0131f2d05d6009870a82e3004c841416f8026419a0a9c0131eb904a600984208053004c014411b85da092410e411384f22932082d129202103ee0088405232606ca07cc4770a1903d696d821e81cb07cc7da40db806227e2069c233257903361268ecb08fd03260099270815f137c05784dc818f1b541678292818b0d1c8b040b589f23e8a057c6d11f79027e8c69131178a051c2fc84b307c102763948128801b09e400681b48137004c74c92cd0ee1025e6aa81f31a2d022e222842907ba0f4495183ce80b70884196821a809b1b9426a40279c4204fc6f5402585aa28c40e1811280430aec50f401ba0ca3b7c03f40138026009419e4013804a004c00d809d009a008436686cb130e26341d4849c80430274012801b0116264401080270c062634358860d123e0b242fe898f00c6013412f899900b60a8c26084b5099e1bbc4c389891192223c063885f1e5a1d7443a402780420274012801b01162644009804d073e0e8c4c28027123e))) (q (q (ReplayFast.packedGroup 6 0x15a46a1875d0886156c0538d4710fe2134413920106d233f439290a51a3903a6328802519aa112c06b85690ae632f421781171a960e246a1875d014e351c1ba82431d6e00547c98eb900ca454c11981a91765035e0128cd5141634ac06b8d4507ee42ec2178cbc81af00940538d470512184c66a820d1da634dc4368055202e060429688250486170c9628d42816316343fa40a7804a10b466a844b0ca232f477080a71a6e19ec056c0552532222c80b8ec90c3208dc0cf8ecb048a062c01f821f00fa041c0d9825920120f5415140a7804a335465e8ee1085a112c32883bd0cf6351496c82090b8e3b2430c8237033e3b2c00a8703043e01f404285d70e3209dc565826315e1009601280ad014e3a7c8458dc4814f02b40538f85048610b4058908b07ce44c48c685472176170c24b82b301d2156c270832d0cfa3722058cc91191e430c6df40ad8162035c03180ac81af406460f40ad81ae02c40538f85004a02b432883bd24620124225929910fa430c6e185c707f23e3c6438019006e05cc03780cf20ad05ce2168f851fd2112c90c8619053e0b74094816b020e044410f8235010610fc5448a910bd229aa074cc971932430c6e040d7a5ca02c60538025193632748618dc4815b0fec33d8c9b193a45ec0198dc4814f009472190191ad501fe1ec8256804b184c312807f004a35ac60f8dc31f0a05f443e8243089e36d48988ed30b8621b441292c520c23702012c07f2256422c1118025014e39042288e36814f0fe47c2804900663e940f08f831d8d009603f80ad00fe3904328908b1c6e171c5e2912d07de44ac7c192851c1a38740f9838324fa379c082827915c600945c4407f80c60fec33f80a700e210bc03f8bc50b5a160c302806f1f4a02c47238e0d1bce201488b8e1c80ff42bc06b8e2b1c7e3f3c723861300fe21cc413911705c60da206bc03307f6112c7f48c731eee3e948bd906d01ae080c0fd8c5b18fa313c64f91170b26201463440a787f6184c3128d6b183e3724024844b1f0a05f4639887d07124a6412180a702e618d443b82450fbe03a48a4826688a30834715444f9b7e307c6e1820d10fa36d2226c03907de3b1a0d4c7251a3905f6111912b113a05f47c28fe91b8a307c11481a91b550a261118227197a3b9c6874109806e08041448f9480bb01743028ec7056e4864084925c886b10940178434886f00bc1b543458c26171c1a28654886b46842c683d91ffd10861068c5c86e32ab40bf8b7486c302ac11b86191d9601f423f821f02760dc47fe419b82821d5a07bc0f70335074e2b6819d03fe18140e983610d52148a20ec69f0c4246c2011c3f900460a2a20dcdb119750bc679d82f088331d742b08ba6882b07cc561440f885e3e44858435b86b6416a206c3930b822e92202d019222e31c2200c4f30e2204a2191c3d9064646821e5c5630e460f2a1ffc12d07bd0ff6252808a87e710a434243e9884e13942058094861308241508b1106123ca49048b0d161e1e1c57643758c2619621a6c58d24850cf62c988ba86573e9c19586aa864713fc40b42d1a0aa0cca011c0ed006a15b4246867d00460fa477b91310d2217fa011c3490cfa008a145c03703920674168828b25610a66216856d24cd07ae191829883931eec0ce81c9005207ac129433389c642e203bc56100ed0c0e1f5828e855f11dc45d8843055d0bc6215852280b33bbc440805906990b1619e8c6c851f01141ba84871fad068694682350c32121c16281a12006412c2c081a3051d068611a8619091e1cd40d983330342142c14942c5846a1864219917f06060b1215cc5bb06e907365908f610399026604c8f61164106ee2e38b0a82270ae4089418780e6139414640a3814647320c1d00b0b6601140c38231033a0d84020818300a206ea0c6cff3031a0bc410d43e1862e31da10dc61f04350bc675d81a31ed5086e10d8f7504820bc41778468831b3fcc30f8fd7076600642bf818d04363dd491984fa87bf089c1e8d1cf20b50f3e09c807081c719c422d40bf87b2354a011c3f901da00d4246856d245a3d344438023017d01d66cc8074809703b409a80e300950eb667d83d91a010e8621283a107590dee391837b0c5218ca0adc15b094d0cee683856306750f361c985c114c50f2e5dd8f13177d0f0e37d84de877f04b423b88bb058e20442718ed120b637421ddc44913f50c861c1872906410ee66858d311a5e091c1dbc6771a690e8e6878d19025a11dc1d143a59a0e1c9467b43a391760e86421905a873f1e4c2a843998d26491a1c7c47108dd091e113824682e310ac0b8438d8cee331a1c5cbd1179a179457f41b589ae06d21bdc7230c610ab62778128836306c409440eb87ce3fda025c091026a03ac83882ef055a45e434c81a31f3a0dec0254387a3663fca1c0c229196d0dfe21790628677338419d8d06867f3d8482d404f888a0f9c027833e851f4abc642404b80960a3a159c42d0c324b42156c091026a0bbc838874505660ab49324311888e0c421bcc42720890d7e223835e8433087c3348218852b409414a86d507750dd67518e8a86e74b1c63b4371a35208f2168c619046244643dd819d205a0dd4168436f87f6466a164c61905910db62138b210e523dfa1b3c61902de0c441b3422b8c26195a051c127014500c6115803086d70f64434410189ca) (ReplayFast.packedGroup 6 0x35c6b34109811e044c6ba8681022635c40118d6b0e46023c6b9808b1abe03dc65780370c2616b41008d670332160c7b34007804635ac0458d5f025a32bc1fc80f7006e013c6b4808f1ae6044c6b88c091816001c08485bb051e359c21a84771ade080433f8f671aea160c1ad4109822635c40118d6b0116357c0968d65029e1ca41c183cd11f21e94474408b809632bc0278d69011e35cc0898d71004635ac07b849101da359c1ec8d6f0cfe35d43918563011601cc2048d61039a431c6b2404b995e0fe40898d71004635ac08480731ac206840258d6506721ca41c189391352055c4c141a18212000c65783f9022635c40118d6b01ee30246058d5f025a23b40a785bb051e06846b3867f08ee0e846ba4109822635c40118d6b01ee04246af812d036616b46b38477005e0e8412341b3821206860278d69011e35cc6b785c7004635ac6af812d195e0fe40898d7101ee302460584371ace3a2c181912d0b76053c5354109811e35cc0278d6908820e740898d710c26008c6b584270922359c0848d61036e0fa440b8d750cfe35bc937836a8117044c6b8808f1ae6008c6b5804f1ad204246b0842709ca484443684911ace32bc07680f7069a022a084ccaf01ee12446b380ed009e35a40898d71011e35cc8638339041a022e1b78d6e809f023c07b8109009e359c02285ad07ba440c04583fd095a0fcc0da404f8342013c6b641a1a0c232ba027ccaf0212008c6b5905d1abe157c0478d73088606841cd81131ae2184c213918d009e125c29e8d60834306cc2528d6d092e06820dacd6d011e35cc0898d71004635ac6ba87230eba15741ab41b3a31a32ba084c109195d06a633f8d6e811716b404541a78886138c21387230eba14ec425883f10de49240d341a1804635ac2af808f1ae6110c27181131ae219fc6ba87230eba0da429d819f904622d2084c3d7088a044c6b8808f1ae6184c0118d6b084e03dc6048c0b231a44bc8308497094635b404f84e30886157c6b381cd0736359429e822d1ac244448e48fa7021219a2047c19f0ae6067c2ad80231ad6044c6b880f71812302c0d08d670ad235b427186751ade16341df8d5f062e35940478cae834303dc0228429033e156c0118d6b022635c42138c09181615a418183eb092235b4347869f076a357c2718471025a143441e8ebd20a60e1c6b0419f833e359c21481a10892118a0d0c19f1ace0fbc657419f995e0fe40898d710cea35bc2c68caf074e008c6b580f71812302c0cf83d91ad241846b684e30abe0b1c18b8d5f011e35920cfc1131ae2008c6b581a90eee0f2a0bbc6cd06c5044e08986711ae504563529106822732bc07b8651006e0fe43dd828b03920c2c07681c4804703dc089811502ee008c657417781ee04546b98fe11ace0e6c2b681131ade35c430984251b6235a422085c707b208341a28caf04461d6401b83f903d2268c5de8177102a1fcc1e284e10a62125c1a38d6c82ef03dc08a8d731fc2359c0898d6f1ae236c46b48caf07b21634212856d1016219c1d783ab0be200bc23886e721e6357a08accaf089210ac0bb83f90ada044c6b78db11ad213f413583d903520e2433b80f71812302c6b6856103ca2e6c3f481b4822710ac1fb90b11ada19d46b9856d022607c433f8d75071215843ae8115174e457486d825b06e104566b98d6d1aea1d742b0842b01ee0e4c3f48b5124122ae40aa8d6109de48fc09e81570229044e07b8caf040215b433a8d730cfe35d41c481131ada15843ae8aed24122c42089ceab195d03de657819f1ae603dc6b384911abe09ac09683eb08523d642c18147090e123c2388d63005a302460581131ae2109c113904510da21c44398ebd0f723b4480080a31ada3e9c1888d608227067c6b980f71ace12446af826b025a0fac2148f59028e10c40fd8d691ac6302c1fa8d6f225a171c0d08d65029e044a0cfc0f71ace12446af826b025a0fac2148f590b06051c2388d630cee35d41ef86711ae103de0d98d6f0cf606cc6b781fb1ad20e746b18d71084a164c11382771ae64124309831b10da21cc2388caf104e03dc6b691b91ac2067c6b58ee30172357c0258d64833f10ac2b68f690cfe1c741b48d7481ef35c46b182771ae641244398827195e0c6c2388613044e164c0d98d6f07ee302460584470ad2067c6b5842b0cfe48ec274816f01ee3ea40d783050e6e1b2c36780ed1aca090459382791abd067e7718d5f033e43cc6ba86e723fd09de0d986751add091e33f8d748367091c6b58d630b2207ec6b483d90bb60e9c2b681b31ae20e5c8f98caf1ae6187c1fc817103522eec2b08d6c8367091c6b58d6303e616440fd8d6907b219c46b984410b8e036c20185f30692219c6b6867d104a06ca123c1fb1ad2358c21190151026156406d8d730ce219dc6b882471ae907ee0fd8cae84cf163c113830f01f6002c68f41fb9ac607ec1338d67060219c404f42679ac6214c0fd8d6f1abe41846b682631b6235aa131c4e30abe0b2a0fdc3e7088a44bc2e78d730b8641846b6809f1ace07ec33d8d7083f7110c824861310da209433f81b38caa1d746ba41a98cee35d20cfc6f921e5062e19f925081e706740658be301e60b6c7ca405b85063f3402d417d8b820e4c57a41738eba110c2b087c481d308e416440d78b760c0a012c0e9004a035c65e85731a96)) (q (ReplayFast.packedGroup 6 0x1d0c20741139972044c7c18d0a822733440848d2d07060be465c8edb19ce348c0d2827921ca0324698913502264aec6974113834a163c0f98aef03b62b82084ccb91db6339c084808d022604947c18d0b02e640dc69a87cb0cfa19fc3ea8d3105ca34ba089ccb9030a346a084ccd11972085467c40f59f6e414418940f399a2011c02a882081af32e42b48d2d19f2035c012855b01e615cc69a40f382aa110c217875d02e60ccc673884f253a21248a88d1a81af159c2b88edb1a5a34d40b98ce6819b003465740bb885e112c0af8fb70622085c04440af885e034a056c24d1f62022400f805121a2344c0b540598ede059402c40ab8892112c223855f014f393400380a3801a002472540a185fa2cec3c18b68813742d401d408f86fa026a01dc00d087600ec30b80a1089604a427c823d011e00ea050c617087608fc39a864f011f3b8433d91a880bb115411c403b807600340558215059101661be808880771864006843b089604a401d86930d4a13dc02e800d1dc210ec11f90e9221e005400c844b253219ec2de8259043d00ee21d800d089604a401d805900bb10ec006844b025208dc765821f0592042c03e405989c200342258e27232a43a4887811d0272005401584fb1d6e02142a1867b00b23bf40a8805d011700946a4405d801a19ec21d90bb1dc2439433e83d700ba34a467491bb19f5017602e808b0ac633cc8dd8d068117108c05d82bd247a338c06d8cec80bb34cc69a8d2f1a16158c0f981ba80b30034770844b087602b201dc0cd001b19c4006901919b9003611b800d046e44ac01d8ccf070619ec33e83931dc233641048ccd04fe105201dc67b046e44ac6648ee1046e44ac66c82f90076082466681f30b2201640538145053215b40ee8ccb19ae05a408f80a113e5016611b912b0076013e0bd81d0807708dc8958ed919a1003601d8eb88013013c0d28009004e00342c185931d523342006c02700b2013c0d28009044e00f42138613208a21c443987b90fa63b44113805d19923b8c66890f7250a11c40068cce80bb10bc8318ccb012a19fc66f4059809e06940048227007a10bc01386130c4a194402c8cc9240a333c05c835f19ad0166013804f034a089c01e86130c4a01647088ee319a10166027802d007a06940048227084e009c87b8ea908e2160c822886d10e221cc75e87b90fa63b4400680a303a1013e013804b9f06333201ec04b1f9e012c2178027199a3e6c013901319a210bc0258ccd1db63324017914d199e08a4212839b0c26194409d8ccb007a33647f29237041a0f5c4368cd32372016466b403d8ada009c0258ccd229a10bc76d813b009e00f45f5865107ee08bc0ce80f5083a074c7b281cb0b5609c414880af053a0a6c129922a809f009c01e822f01e500261eb80088097012c0129013004e334421280db1b62334a025c04b004a009c8098cd08097009c0128cd90ada012c21e8417088e066c212839b004e184c66b8cc906361f24238907b1995012e1fb856d24c1009e7c1804b222e013c04590af2256088c0388613004e04cc6f480b91bc1009e02e839b011642bc89582232116009c2138e3918da37f4220920a804f022c22184e30abe073402e839b009e022c895822300e2422c3098e1b1bea0834039802707d249e202ec04f011601c48458de3027e04cc02e404f8116109c8578071023a44ac111908b0c26023c22184e301ae38a41ce87c90abe073402740d7a256088c04586130c4a035c33f80f71dc5035e04584770736422c895822300e20474857808f09c6110c21386130f92157c0c582bf1c0a164c117836d03b1023e7168e3908ee08340c58e490cfe393a045c625011e035c045867f01ef3e0c70840d7811e01c401281411bc6164c7c18dde811f00944fd843d00e204ec0a090af2256088c845808f1bca378c6f48ddd073a109427380730fe9023e0388025027642bc89582232116184c045867f01ae023c7168e491c7200bc13940d79bee37e41068dfe811f022c33f8071004a051489582230c26414c3e585590faa18d42128e1903be0b941178e08811700944fd843d00e2051409d90af011631dc63680771be9022e0388025028a27ec21e90af027605042b683f91f0605a4082808b04f237cc70780771c2d022e1c981bf170e05fc558405d9c5238646fb839d0882061a027cdf702723862025c3ef1d52160c87b8471086242bc2488025084e01c408e912b04460de443888730f721f4c76890011c1e37a4006911718d9008e1cb8af88013008c004804b07ba0fbc669404b804600240258e0b21163332025c023001247cc714908b19a1008e0118ccd19b247cc1f68cd080470fbc1fd8e2f23e63172004cf830b8e0024451881b0f5e039430986f50bb618940118e111c1217cc12a820c8047171c00488a310361ebc30986f504b6460c2f940098b8e176c312804700020dac7c180091c12333401f912b00e2445c5e283ef00d601a422686450afe0b6c15481e124ba01747e34009800200240f9858f0fae0c3a003c0231ad6022c6af812d195e0fe407b8037011e35cc0278d6908820e740898d710c2630246058007009635940a7833906ca1ca4590828d07060f346b6887309c213942b9844710023584190815b05c20c6408c8161003a07f4035404b821206a4025804f1ad203dc6048c0b07b2) (ReplayFast.packedGroup 6 0x6e0078593085e027494e804f0896026c0d284630ab615cc04a867521b208241cb801b08ee33b486b8ce907b22be200dc593044e419400d8813080e1564163862b19e502562c9809519e248f41ff8d5c812b164c113861320923b8c4398cf3214a3b4404a8056813b013c113842f01360274056800f0b26044c95e8d250c264124771887319ca3b448318573081e04841624113885e42ec1eb8109a3e64af469240ad813a013c113842f1d62047495e8a0b1a4a118421390f71d5211c42c1818b208a413c1b9409d809e112c113842f0136027400792bd02121a041f684630ab602b2084c04f013a03f400740ad8e5204bc21380ac81fb15cc505409d8e52013c217809d0ae642ec1eb8330813b069404d842f009e0e0c39483a7257a0c742c9844b081e17041c98ba9072e0fdc231855b013a0c5c02b84e320c633aa027c04f199e1ca4667838301ae026c0d2867519b208240f9867702f9013e21782f9253a33240279285001d013e2c9804e81e71b0c3a640e988960f22072c00d18e204bc72140e381c6354206ec27b01b9038e1fc8e4f1952329c8bd80331ba1009e01390191cb1035e057800919b900ee312803b001e42d4338867d00ae12440b38cc7197e32c40b98cc4817f00ec007842919b642ec22580bf0922059c8c885730d02330c75890f71d52052c24785030b724a8414b40bf8076003c02b867b0cea19fc6ac8d5b1986103c1f880d6807700ec33d86750cfe02fc6ad40d79a9e05cc67740bf9ab2035c69e844119b6015c8c8808b0246108c2b180bf0ad2353c3ae8173240233bc4258cc3240a20fc13440bf817e336a06bccdb0896038c05fd0bb085e330a01dc03b017e033466d40bf80ae112c05f842d0cfa19c485d80e32162035c1ec8d571aaa35340b98ced252a330206bcd3f1a8234e40b98ce9252a32ea05fc0bf064e34f201dc03b01ae19f466140d78076001c01d8cc3089610b485d80e3198e19c40f7844b0712035c0f3839505b20b54660842d217619c42258afb0c7a1924094838b0a82331465d85c717961de45e740d7973a330466285c7197502be0068cda80770e9c01d8f831aa60e9c1048397219634542c88af880af015c65980af0076340a057c057001e02bc6598ccb089610bc85d80e319f6156c06b86750cfe3414683861308820e2407290b1232233fc67e81a70eba1c8c1e0878d0caa209445a40e5a3e633d48a18ee71f360e941c987a3173d035e3128057001e02bc6598ccb089610bc85d80e31a020eb406b8cfd01ca19dc683833b0e460e2490285c107262e7a072c3ad1a0233ec12b8d0481c7015444590eb2532036476a40af88c20fdc68083e319f6015c00780af19fa108c65980e31a0619c47708d0501b633d2071ccb307ae015c00780e30cee34148f98f8319e9038e31280af19fa0f5c02b800f1a0e0cec1c485630e46481420640af87ae02bc68180d707ee340206bc057001e10942158ccb0b1a32cc76d8ce1005e0ebc40981851f064af42ac8261208a3412057c057007632ca056c1d5080e144a02bc0ad1a06015c6838ccb07d612440b3919119c233fc67e812d09c61c8c1738cb2815b42d465940578ae6282c665401d815a0352008c44b237a00441e380630c7a401488940118ce20f74875816d089610cc20f8011222612b485d4011a37a167c2d38ed700ae174c7b68895055206f40b5400f801e34cc33b8d35002234b42b08cb91f060074230800f1a6619d469786711a16439489a8280803b02bc00e87cb197200446968cd11db608540fa401d801e34cc33b8d35002234b40578561003a0e4c68d838501c608a439286751a5e156442486330f1e17a42b68b9a815f003c69986771a6a007468d838501c61c9433a8d2f0ce200446968cd11a5617042ae80af108a1564424921f07721e3c2f485eb049a3eec5cf82ff15fd02be0088d2d001e34cc33b8d350aba038c213826d058632e467c837f19cd007600e8d2b001e34cc33a8d2f0cee34d40718671002234b465c8503240a342c12f8ce7044e04b434a401d803a15b4288401d801e34cc2158cd1089604a432f8087197200544354011801e34cc1db8bf317ea33440078d33015e346c00e8d2b002234c465c8503017633e433a80951ec20ee200ec44b085605c42b384e91a46186c32e85510cbe021c257801d205d02be0078d330cee004417c80d70b8234d41c28d3104521c946688393167602bc65c40d7801e34cc17c92bf19a1003e668844b001e0be465c842f01ae02ec07280e91a6103960848025001e334465c80d7017633e42728073084e2c8443692110a5a34a206bc00f0212009469680d71a62184c11480b881af334465c8ee11a1634b4217800f05f2194422583830cf619f469782091a6a0e4c08b81f3011b1d7457b400f801e004604d8cb8801f32e468d800f19a2112c2178463214a035a007cd311a360234696800f038e32e2007c109004a138c1eb842719a2112c039800f02a2021407983f71a5d003e65c84430212009421386130a0648146858ce7005a049c414800f00220e743e88d29061e0f94697408d87ae34c408480250ca233441028cf909ca32e428192051a16339c093808d0226054407e87cb081e14b433f87af1a5234bc2e380e4822733442258085002a4452084c651085632e40848d2d0226346c01d814506b2)))) (q (q (ReplayFast.packedGroup 6 0x220c411800507d6121c0468cbb2422002c15c8cb5044e0c3c0c5809b1981023622181f7061a170c121822a800b109c00180052425012e02e801b198a0044046801b0096027430984710636017404584230736008c65f8cb51962138c1b68cb70abe49b480082c7196621142c691c9110633041218375013719fc663404b813a184c238831b00ba022c011801b197e32d4271836d196e008c00d8cbf0886108c1cd855f0096026a04ec09d00ba022c00d812d1961027602e808b08e20c6c00d8cb5025e048c65b809b864a32ca04ac29f08ce22ca03fc377022205aa02ec4710046004400d800717d22f9c03f800f0852017465e83eb0cee121c2478cc71056025402785831d163aec126821a80bb017403fc675003601fc65e8011198611c4660858d071a025600d8023197e0044661846f0702006c0118cbf0022330c003835d23aa32d203fc01b0022330c21280070896008c65f8be717d211c42158675091a122c2428cc119620bd4415858d055a0ec48f28cb2800311041b5800100060c8a025c07309ca102c8e6403ba5763302011c01b17ce2fa40038011007632f421584e901aa008a01dc167001e006c003852d19760254223804b007619d430f824d049e3ec46608677011209d41ec8cc702be01fc00f87230ac632d4502863880ff06748ea82f7203900ee00d80070a5a32ec1ce8167001e15a404a8cc50c26110403f8cc10cfe331c07a803b1965008e21592bb00461a0204ac011011b006c6614023888e05bc2b484e9066e3ea40d7802309420e7a03bc3eb23210176244800e807701cc1f44011803619f45f4842d019a112c01d9119063e08c485b8619009e19c4008808b01ba054a008c011003632fc6638561071219c4662875d088600ec88c82e1085a033430c804f00ba03fc6599121021632dc1c9812f14c9017601d80110eea4462008c011003632d4223842d003603343388be917ce18640c183671f7e032433e9121009e003c170808b198e015c17d804b0ac643c40808cb08077004400d8cb4802319ec33e8077085a02340d2801b000e32dc6638cbd00220174025856304120a841c4803b0ad2285c57683290686186410e864f256a28ac17540118036331c03b8cbd197e15740038671198a1d74225842d022e33040468cb7034a0824150830908c208d43818095001e004465d81ef0b8e2c7204acb0100363304003859107b22c6404a8cba80ef006c3388cc50cfa023400d8cb7046a006c0468cb70e962fa403180cd0ce2112c2168077083e185c30a802280ef006c6638389034a0a8410481e3055a04a408b8cbf00ae110c3ae856100ee05541848af719622a7408d8517072a282416690e0812b40241e9408d8036001c338801b05f2069410482a1044a0e0c0468cbf0cfa0e4c56180950075023600d8cc505420824225842d0a5e19f466381170726023204bc443066500ee338801b198a19c404b809b085a006c0038cbf08961d742b08117007611845d39153150d00ee33d86710c82192c04b809b003632fc3ae842d000e112c08b8129198200ec04e8a6517562e8408385df0112222c9188bac813b0e4c8a981e7047629bc1ca820905b217b204dc01b198d025e00d8cc7088e05e42168641062200ec23086710116158c320842d00360c4411a8393029a297a04ac11d012a012c0454095885a078c32383588097006c003812d009632c2027c44b0251012e00d811d02463dcc65940238ada0bc200dc04b087244f40258edb0036333467190131b624aec0078d0d18ba013c68a84370046345a027c01b0096333495d901308720d82025c09b0036012c7c18d151a1e013c0078ed907d6059c8c080fd044643dc6888583071e3462027c01b1f063454025842f009e4a7467180951a2e19dc1d18675248102560178d0f025a025462e924106d60e8c3428d0c812b0fdc33f90b11a3234443918191014a0da2027cd0f1a2a342413092bd1a2e184c05c8d1121624b9c1fb84211a19012e025801b8036404c04b809b009e3564007801b012a02bc0d28db12576439489a8d3d03de354c2e381f30b222c4a04bc01b009e008c0574095a32202ba027c01b0872013c04a80d70892428a04ac04f2322006a027c01b08720f5c1fb804f012a003c76791f310261f5404b809d1aaa06141728108813b013c011801a812f3b6c0118cf0812b404c00d404f87ee0f5c00d8edb034a332466c831501ae19dc66f804f001e00fc4358805199d013e00d8edb199210940688185199d008e21c827c8037006c0458cd50136351c0d286771a960e2402786751a8a4b5c2c790d9085e022c33a8d450412335422584630cee093c69b8023001e3ac476c91810556454c7928af315e2178c5754023874e0f64011404f8036022c66a809b1a8e0a2421781a507d60fdc10492d725aa0e5c0698ac8803710bc04d801b015e013c0078423012a015c05f83f707c6354c69e859101b605ec6ac91b519dd025604d801b009e003c21180af085e418c05d8cef1a9e098c6a9867f1ab60ac4197404f8036124476c8eb1015e112c217809b034a33bc11992bd18e20a540a58d59070609e405d8d4f141603f49658d5b07261d745c6401b813a4a14217809d253a089c04d81a5001e164c00d83d71d9e47cc40985590c56013c89a90e50cee19fc04b80b2809f33cc0bd90a50675) (q (ReplayFast.packedGroup 6 0xbe33a8dea805700346f68f831bbe089c8f8402789c610bc006800107f201c433a8023023a03dc15f401b8e4638d2007c00f0023001c8458000801f00540078e2b1c7e001471b8011000219c400783f907b2379c0178e43084a16341d7880b1d7a0d04003807122560f3c33b91531e420b8c0df8b9e8023003c00286751c810016007800b014e0054002801b1bde00446f6401b803638cc0088e30803700041fc84e3000e10bc84580710046047407c82bd057e2114401801b001238ec1ec8f83080a394470981310cfe009a00dce570b263e0c70a4015802a029c00a83eb1bd230ec0078e3f00c619dc727812d000e003487b91811c9611c42c183df07a2383c11485530b7631b200ac063001e00540158e370036002a015c0150056000404f8e3d000e00340048e3a8037001c006803f0cea10a475882f3016a082a00ac063001e005400d80311bce121c2478c39105600046b58bc50b0619dc72383eb089210a4006912b208619d40948e43098a01bc0e18f6b1c1a492c40283cf1c3900c600d802b802a003c0008449000e46042c184290cee123c0068363007e138c1f580712256410c33a8023023a088c8a984c500de3fac0e184130afe0adc094846911ea0f3c015869518e200b639389ec80570f8472c401b80360052011c55b0156118a00dc471000e0004895822f0035007672b83171c49006e007801b000201c408e91810b06003400e8def1c2a395c01684272002211442087d50f7204ac9428e24803b003c00d8001225601c48c0800d07d600246f68e130abe4a14202810504f20e0c00e867f1cb2454c2e09272803b0ef48968e510b8e2e449078b8880370034722803d1c8500561f590f7000d00460048006801f003c8098006801f003c0008011000a37b2008c3bb09fa37bc01e8006801f0004002800f002213f41dd800720be01c40a28015007a028c7008c7102e6414c01387cb0cfe1f547c18e511c22017c70940159cae31146208e4d1c06389482983830f961f1c3ea88030f723e0c0188e14801f003c009c0051c61003e00380091c66112400740119d560002007c9fb0001002e0128e44800b003400340039db6001a000c0010036001a000c0050036004c00e8be917ce32f4000811d001632c40018019024632cc17790a122f2107c0ae81591a26016c12290310179000e00d8013197a0074000800b1962000c20890a1024632ca001c0030036004c65e8005003a2fa45f38001023a002c6588015196a00ac00780111986164c1138023197e112c33f8cc702461c8c1c4862b196621cc177809103d642848e5882722f2030490d841f01ce0da41748f37018a3f346629033175100ae21483ed00860ed200ac19d045a475c143804103fe07e405e80cb228d000e00d8011001632c40008013197a008c00e812319660c94001803b1989002e000801b002604b465e4003803600446618cb5044e008c65f844309c63304150858f01f60de468f88710016000c83740018046006c65f8015198a110c0088cc3002632f427180050002003c21483eb07660ed42c1802b008a32d411383790d2a21c466387d30cfe330415082668003006c0088cc3002a33143098013197a109c0118cbf003a00141cd804b0b7600041fb867f198e1db439181910eba211441e8559242618c44df83a91359000600e822d033a006c6628013197a00446618cc10002163465d80550302040c10c8cb105c20bbc3088cb28097008c00d8cbf0886004466184e3196a089c05b859300161a540368cc70cfe0a8200ac01b002632f40118011003a00148ea8015003600446618cb5001e164c1138023197e1a541c640159fe6093430f842908960fac33b83b3076a0634819801504a23a6201dd1d5049a112c7d88089003e014480e824b05de05aa00ec013003a009401180110036330c65f8cb70c260e0405c401d8022006c661801b00ba00741118f7d1b31007600d8011049a22341708013004632fc65e8cb70e523b0c1c1812f07222112009c01d002601dc0078011003600ec2ad8571037e022c6618cc5198e32dc21283810eba18da01dc01d002601dc2158023003600ec0278cbf0c46008c02581bf07261db400d8cc50832331a025c42b000a148c38e800f0022006c39d804b00ae04dc17a8cc317d22f9c6628fa70cfe024c660836b1975012e007807309ce0e6c008801b198633142128381244d00ee00e801300ee003c008801b0076012c6618cc519760e0410681c0809701dc009801d09c213bc02b808b0a2201cc007839b0022006c1f28cc3198a33042128381088602c201dc01d00223e44288401da57e004e2b6801300ee003c215844b000a00ec00e852720f214943a482ad21aa022c046805d0096015a046cfc5066a4072045c01b004632fa00ec023003632fc09e805700ee003c009842b0896008c025801d00bb006c662404b8736004400d8cc319621094344403b80362fa2009c00500362fa45f3842b0896050c009856d0eae0c1c4fb907909d61d240d1874721c203bc0738fcd00760cd4195403b89d643547e68fc0800b001400d841b003600142468489001e0bd4003805d198a0044661836b0075001600d804b001e00142488cb0800b006c02e8cc508e2022c0088cc3004632fc2af8099196e138c213800717ce2fa4025800f025a1434422883d0faa) (ReplayFast.packedGroup 6 0x203ec0a30eee01540178043007e053c0a4800d020e027c03e868d0d2e02243a6407d8eee008403e8b5d0132010c01e806308be013c31f865f015f014c04880ae813f018c45391a50dbe0294137407d83262cf202ac0331d710086010802f0eee010603682d70116009e04c806e80431ddc0108055014222a403e87810082028c04f845f002a3d240508b5f1682009c031802f0086014401f809b0a8602d476285771dce1b8c61285df16c502d6021802700a2026c20f802f007e000400c8037040e0a7c03f821e813f028c22f80a1004e018c017867b02ee0d8c346825d1646010c04e803f01560a9c26d407d8146008400a8777014222a47a480550eb200bc5978b390efe2cd477585e908be01f433d817706c62cc436783a9164a426444b881d07b501f622f85690146018c017804300a200fc02f809b015a041c03e8a27184a027c94b40a1804e018c36f860b05ba029410340558eee1834230804116661dfc3bd8b391df62cea020c77d0f061e045ad8f3516b1008604c80210f0601bc02084d104ca2b1a020c78104ca2b32010c0a3005e01bc032875900c61ddc5618b2f00860144035805f006a00dc01088a916721dfc775845f02ea024479c82b51e562cd430792cf16490086051802f165e010c01f80510eb2018c00a8777005609bc0eb81ed164a2cdc2f384d1166601543bd842d014203cc2e089ef05f2008459a4003804600bc001876b035a199c2a6804080e301c400f805a80ef016c00f8076816703846dc40a38ada10ac05140b1806e06aa057c06f013a1a02056d269002600040378037243101b603683948157018c017805f234e00fa045c06d0115012e3868681022a0f0a024c04b009200f2053c09900d50296017804300a2026401b8069007d028e04c80548137013c044865f0d01023e01b809b011e01aa028c02f00860142043c043006a021c028409f808600d401f805100d301ac2bb800180d20002035c06b0001019e033800080df01bc000409d8406000204dc20100010186030800081330fe4000409381da0002048c0f10001023e1fd8000806700cc0004035806a000201bc0370001010e02180008007000c08b402b8dbe00aa02cc64300b101a6021806880d7010c03540678086019a046c045231d022e16a839480071004001401180220c42018d0db22ba0102008c0390062004410b8040811310b430c804e810f083c01440598af620ba00ac0150001000e02c8002807700ec0014085840a000a041c1f70005013e0278002810306540014077a03a000a039c2c1000501c67e2800280db079c0014065819e000a02fd299000501767c0800280b73ec400140579fbe000a02ad0bb0005014e7e6800280a3021c001404b80a6000a024c2450005011e0408002808b092400140438092000a020c089000500fe0428002807b3adc001403982be000a018c455000500be2258002802b0fbc00a402d8446469403a402b85be0a9a013c00300a6078475b402380060ba40478088803b0b4c00e87850efe1e2c5d9401d803a1e0c3c48be4803b2ebc3bd8bb080370d448ce8352802b000c01c80490852051c85d84c500d1004e14f903880233edc001400f821e1162006c00300a20564042400b8886108c1688f86800f038c6d38dc91bae36f41318d88800b000c00288070012059c2b4806302c6115400080491f0a496485783f925323dc406f80071fb2415c0374007800603a47c28063072e22ac53f818f20ae27aa002c005029242bc0004005800e0012004c001000615a403180491fd23e1492c803707f23dc47f340078176000a002c0031f6e49d44034003800e002c0068003000a396400486751cb5001633f800a80070014902800b001e000c00880050eee0e4c00684fd0b82392c63880e507121c9c1e6813300363802008c0030e4600143bb8393001a13f42e0800b001e10bc000906301da004a005c00309fa001400580111caa001c006842f1ca21c8c2b18389002a17041c98ba50ad239248318dff003705a40aa8ab2802b481400240118022002c003800d0d01004600380150ce2002c0028491003600449028e59000a000c27e8491044217041c98c77037e2ea41148001167603b41fc808300dd006e002842f000613f400d800101da445c85785c1072631c483181690059006e000858d00061c8c27e8005092203b41fc911700de42bc84580712256170408e822301062f1c34a83d91c710056338800b000613f40028491002a001c217800101da445c85785c10726418c009c16913d9002e00284910036002c009401b8016006c33e8e50803719dc0018005000200d407683f901d6321c023867d1cae38ec06180071f06384a005c0050922001c004800b0cee38ca005c0070012001421786250006418c94e86771c06000472984e507f21634011801c8007002c00180048017001c000800b000a03b4006842f215e01c48958e430cee418c94e915300ca05a417189ec802b006c71840119caa39642c68e34800b001c00090af0009003e2b48447085e3e22002c015000a003c0088e2d000e19dc71a8001001a38c4038912b0cea047411180f70d2900460038011001e001400a80271bd238e433a8e4907b2403c4098559001a392c2c6842f084619dc1bd8e4e804f009c6f2802b07b200ba015c00d1bda19dc6f887230055))) (q (q (ReplayFast.packedGroup 5 0x1ddc0018089005e0034024800b002a01fc083821f2046006c00c86c5072600a400e8ec508c20002005c037004a008c0078223001200bc3bb8071033a002c0e7808b003a117c04791a30d010096031802a804700dc0078223004a008c3bb819d0016018c014802b8dbe0292014c009003a1184035402580461ddc0078223033a002c0388009005e181c00e86050d0244640448043007e00a42a1810c804700bc3bb8037011600bc3bb800f04463e54166806c801701c40019051226d0026005819d001e088c0318015005e1ddc021803f011e00dc05880290046002408640238146067488c821f0b82010402c80808017003c111805500150086017804300be00fc04c8051085a19ec85880ac8017003c1118063002a00bc00580b3147e3064216867b0c3202340218051013200fc8588069050a02b2005c0a3001e088c0388021001e088c038800b1b4a089c2b18dd90cf602246ea84e10b220b1c00b8d868017158c38e802f008600fc0a88017007a002c0968d8106d2067c04b400b805e010c01f8151002e003c0058d9f1b02089c1578dcd0b2219ec6e54021804a371a001c02f0005003e00780178132024a007c02100c600bc3bb804f002e00f40218051013200fc02f802300ca00ac052808f006e1b7c0358001003a06e4007845f013500ae0518777005e008402782330132019401e8023008600fc028801700c608d4024805b0422083c10980610dbe09bc015834f004e052416e805680c31ddc017809900ca018400e406580da022c16b806e80c3028c017804300be00fc04c80150eee00ec045868108be027409480ab001e136c15280c708d2041c1a7400f808601840079268807700bc021803f0132014403180150eee01bc04882a7249a1a02011c233005e008a00bc0a3000a028c3bb8015007610b40cb8041082200bc0278021066a0d2c031804300a2026401f805f00d2005c08c807324d2036403780a109b500ee3bb802f009e008411980630c9a0104028809900fa003401d80ae809f028c01087771e42013c3bb802f007a00c47808076809f00f40518021009e1ddc1c9843f029e019405081bf05d90196017804300be02640288063002a01ac037803700ca024412082b500a619ec02480830d321b7c61282bb214d013e3bb8393004200bc04f801d08c2010c019803f00be00047c99269020e013a04fc0a10066029a011c023006210b401d407d814619341cc82130361013e028845f0426013a020c0a30d1a1a5c3a6403d81460012010c02f0eee0104051802f00861ddc010803d0132024c002866700610086010807d146e062459e407d813201f4049c093006a) (ReplayFast.packedGroup 4 0x1a002c051003200440104001801200cc0028f931d720004054801e8007014400c8003002600cc04c8020803b010c00e401980860062010c06300d1007e0178086801b00bc006401d805e017a00dc06300a5005605180150929000e001801519190066017803e802700540018dbc8023000c617400f814602640288015004e486416e804b09be020c04a400b8146018c00a857301320294346869b092a0132003c0a3000637246178d89005e010c01f805100c60054071857d20ba21041eb880f00d200dc0038da70cf60cf46ed4009885e00cc3de4005814610bc01980790296010c017803f00a210bc019807b00f2084c08381288007003c11180550006008400b80a3001e002c03a80030292001401780510012010c01f4009808a1ddc007822300e200bc02480090016011c009926900da02ac1aa826f05261b5434083f709b5000e024800f044601c4004800b005e1ddc001807500ba0bbc04280450062006c09a8019043e107c00891bf007d0046007800b000601d4177822300920174022877700e200bc004801b026a004401d4019801e002c004802f0eee007c00c803f0022007403682d700cd00760078009001600b4137802880230034045802d059e2d543468292800700bc021803f00be00240078223085a186433d864f0022)) (q (ReplayFast.packedGroup 2 0x1e3468000800b002404c804c8003014400280010035000e00b8014800302440008003000e00440068009002e003a000c01700160002008c6770001003633f8000801315cc0004005801a0012003c00500720062002c0010cfe007402880190132005c01e80ac800719f4000c003013200040028035007a) (ReplayFast.packedGroup 0 0x240038003000a0002004c69b0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26206 : (runProg 6 (evenMask 217) (s26206,get4 s26206 0) p26206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h80 h85 h88 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u24 (R u16 (R u8 Z361 8) 16) 24)
  have u6 := (R u24 (R u16 (R u8 Z367 8) 16) 24)
  have u4 := (R u24 (R u16 (R u8 Z370 8) 16) 24)
  have u40 := (R u24 (R u16 (R u8 Z373 8) 16) 24)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,Z5067,Z1031,Z1031⟩,⟨(R u37 Z1875 37),(R Z6016 u4 4),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u120 Z2684 120),(R Z7065 u7 7),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z343,Z3823,Z343,Z343⟩,⟨Z1344,Z5173,Z1344,Z1344⟩,⟨(R Z2141 u44 44),Z6554,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z7566,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z643,Z4196,Z643,Z643⟩,⟨Z1504,Z5381,Z1504,Z1504⟩,⟨Z2341,(R Z6775 u4 4),Z2341,Z2341⟩,(R u57 Z3106 57)⟩,⟨⟨(R u16 Z787 16),Z4512,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,Z5552,Z1606,Z1606⟩,⟨Z2537,(R Z6912 u6 6),Z2537,Z2537⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5087,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6082 u6 6),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7124 u7 7),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z480,Z3873,Z480,Z480⟩,⟨(R u91 Z1382 91),Z5214,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2197 108),Z6676,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2940 121),Z7850,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4276,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1524,Z5417,Z1524,Z1524⟩,⟨Z2374,(R Z6835 u4 4),Z2374,Z2374⟩,Z3169⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4568,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5716,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2574,(R Z6955 u6 6),Z2574,Z2574⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3745,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),Z5108,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1970 37),(R Z6161 u7 7),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2783 120),(R Z7159 u7 7),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z510,Z4056,Z510,Z510⟩,⟨(R u27 Z1399 27),Z5315,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2260 108),(R (R Z6727 u4 4) u6 6),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z715,Z4360,Z715,Z715⟩,⟨Z1541,Z5470,Z1541,Z1541⟩,⟨Z2411,(R Z6855 u4 4),Z2411,Z2411⟩,Z3199⟩,⟨⟨Z920,Z4620,Z920,Z920⟩,⟨Z1773,Z5773,Z1773,Z1773⟩,⟨Z2593,(R Z7022 u6 6),Z2593,Z2593⟩,Z3437⟩⟩,⟨⟨⟨Z181,Z3786,Z181,Z181⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5145,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6390,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u120 Z2837 120),Z7244,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u16 Z566 16),Z4132,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1447,Z5346,Z1447,Z1447⟩,⟨Z2276,(R Z6748 u4 4),Z2276,Z2276⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z766,Z4432,Z766,Z766⟩,⟨(R u27 Z1564 27),Z5497,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u16 Z2445 16),(R (R Z6885 u6 6) u7 7),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3221⟩,⟨⟨(R u91 Z967 91),Z4704,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1848,Z5852,Z1848,Z1848⟩,⟨Z2651,(R Z7042 u7 7),Z2651,Z2651⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1038 u88 88),Z5073,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1886 37),(R (R Z6030 u6 6) u7 7),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u120 Z2690 120),(R Z7085 u7 7),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3835,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1351,Z5178,Z1351,Z1351⟩,⟨(R u108 Z2154 108),Z6564,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2926 57),Z7695,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z650,Z4220,Z650,Z650⟩,⟨Z1508,Z5397,Z1508,Z1508⟩,⟨Z2348,(R Z6795 u4 4),Z2348,Z2348⟩,(R u121 Z3132 121)⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4524,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5603,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2548,(R Z6916 u6 6),Z2548,Z2548⟩,Z3280⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u24 Z1110 24),Z5092,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u104 (R u101 Z1932 101) 104),(R Z6092 u6 6),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2760,(R Z7128 u7 7),Z2760,Z2760⟩⟩,⟨⟨Z486,Z3879,Z486,Z486⟩,⟨(R u91 Z1387 91),Z5220,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2205 108),Z6688,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2944 121)⟩,⟨⟨Z681,Z4292,Z681,Z681⟩,⟨Z1529,Z5445,Z1529,Z1529⟩,⟨Z2379,(R Z6839 u4 4),Z2379,Z2379⟩,Z3178⟩,⟨⟨Z894,Z4581,Z894,Z894⟩,⟨Z1726,Z5741,Z1726,Z1726⟩,⟨Z2580,(R Z6982 u6 6),Z2580,Z2580⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3750,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1188 85),Z5114,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6178,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2790 120),(R Z7163 u7 7),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4080,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),Z5321,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2264 108),(R (R Z6731 u4 4) u7 7),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z719 u80 80),Z4380,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1545,Z5474,Z1545,Z1545⟩,⟨Z2418,(R Z6872 u4 4),Z2418,Z2418⟩,Z3203⟩,⟨⟨Z929,Z4640,Z929,Z929⟩,⟨Z1800,Z5778,Z1800,Z1800⟩,⟨Z2616,(R Z7026 u6 6),Z2616,Z2616⟩,Z3446⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3799,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5151,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2096 121),Z6510,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2845,Z7279,Z2845,Z2845⟩⟩,⟨⟨(R u108 Z600 108),Z4145,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1470,Z5361,Z1470,Z1470⟩,⟨(R u101 Z2304 101),(R Z6755 u4 4),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3073 u44 44)⟩,⟨⟨(R Z772 u80 80),Z4452,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1571 27),Z5508,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z6892 u6 6) u7 7),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3251⟩,⟨⟨(R u91 Z977 91),Z4732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1853 108),(R (R Z5956 u4 4) u6 6),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2661,(R Z7048 u7 7),Z2661,Z2661⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1070 85),Z5077,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1891 101),(R Z6040 u6 6),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2700,(R Z7091 u7 7),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z437 65),Z3859,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,Z5184,Z1356,Z1356⟩,⟨(R u108 Z2158 108),Z6580,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2932 121),Z7738,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z660,Z4244,Z660,Z660⟩,⟨Z1512,Z5402,Z1512,Z1512⟩,⟨Z2353,(R Z6801 u4 4),Z2353,Z2353⟩,(R u121 Z3142 121)⟩,⟨⟨(R u16 Z796 16),Z4544,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1655 u80 80),Z5633,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2557,(R Z6926 u6 6),Z2557,Z2557⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1128 85),Z5097,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1936 101),(R Z6114 u7 7),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2774 u56 56),(R Z7134 u7 7),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z498,Z3883,Z498,Z498⟩,⟨(R u91 Z1391 91),Z5236,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2252 108),(R (R Z6714 u4 4) u6 6),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z690,Z4312,Z690,Z690⟩,⟨Z1533,Z5455,Z1533,Z1533⟩,⟨Z2385,(R Z6845 u4 4),Z2385,Z2385⟩,Z3188⟩,⟨⟨Z903,Z4588,Z903,Z903⟩,⟨Z1737,Z5751,Z1737,Z1737⟩,⟨Z2585,(R Z6991 u6 6),Z2585,Z2585⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,Z5129,Z1194,Z1194⟩,⟨(R u101 Z1997 101),Z6358,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,(R Z7167 u7 7),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z548 91),Z4096,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),Z5327,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2268 108),(R (R Z6738 u4 4) u7 7),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z724,Z4396,Z724,Z724⟩,⟨Z1550,Z5481,Z1550,Z1550⟩,⟨Z2429,(R Z6877 u4 4),Z2429,Z2429⟩,Z3207⟩,⟨⟨Z933,Z4664,Z933,Z933⟩,⟨Z1813,Z5786,Z1813,Z1813⟩,⟨Z2641,(R Z7030 u6 6),Z2641,Z2641⟩,Z3488⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3813,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5158,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,Z6522,Z2117,Z2117⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7356,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u108 Z611 108),Z4156,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u85 Z1482 85),Z5368,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2313 101),(R Z6762 u4 4),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3077 u44 44)⟩,⟨⟨(R u16 Z778 16),Z4472,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1585 91),Z5532,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 Z2475 104),(R (R Z6898 u6 6) u7 7),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3260⟩,⟨⟨Z989,Z5020,Z989,Z989⟩,⟨(R u108 Z1858 108),(R Z5986 u4 4),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2668 u56 56),(R Z7052 u7 7),(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5082,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1896 101),(R Z6064 u6 6),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7118 u7 7),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z471,Z3863,Z471,Z471⟩,⟨(R u91 Z1378 91),Z5192,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2181,Z6656,Z2181,Z2181⟩,⟨(R u121 Z2936 121),Z7763,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4260,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1518,Z5407,Z1518,Z1518⟩,⟨Z2365,(R Z6805 u4 4),Z2365,Z2365⟩,(R u121 Z3150 121)⟩,⟨⟨(R u1 Z840 1),Z4552,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1659,Z5696,Z1659,Z1659⟩,⟨Z2564,(R Z6948 u6 6),Z2564,Z2564⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,Z5103,Z1138,Z1138⟩,⟨(R u101 Z1940 101),(R Z6148 u7 7),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2778,(R Z7140 u7 7),Z2778,Z2778⟩⟩,⟨⟨Z506,Z3890,Z506,Z506⟩,⟨(R u27 Z1395 27),Z5297,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2256 108),(R (R Z6721 u4 4) u6 6),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z705,Z4329,Z705,Z705⟩,⟨Z1537,Z5461,Z1537,Z1537⟩,⟨Z2401,(R Z6851 u4 4),Z2401,Z2401⟩,Z3195⟩,⟨⟨Z910,Z4604,Z910,Z910⟩,⟨Z1762,Z5767,Z1762,Z1762⟩,⟨Z2589,(R Z6998 u6 6),Z2589,Z2589⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3776,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1206 24),Z5135,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z6378,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R Z2830 u56 56),(R Z7171 u7 7),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4116,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),Z5338,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2272 108),(R (R Z6744 u4 4) u7 7),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z761,Z4416,Z761,Z761⟩,⟨(R u27 Z1554 27),Z5491,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,(R Z6881 u4 4),Z2433,Z2433⟩,Z3211⟩,⟨⟨(R u27 Z941 27),Z4684,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1821,Z5829,Z1821,Z1821⟩,⟨Z2646,(R Z7034 u6 6),Z2646,Z2646⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z3818,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1324,Z5164,Z1324,Z1324⟩,⟨Z2137,Z6532,Z2137,Z2137⟩,⟨(R u120 Z2896 120),Z7529,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z630,Z4181,Z630,Z630⟩,⟨Z1500,Z5376,Z1500,Z1500⟩,⟨(R u101 Z2322 101),(R Z6769 u4 4),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u108 Z3095 108)⟩,⟨⟨(R u16 Z783 16),Z4492,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1592 91),Z5539,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),(R Z6903 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3265⟩,⟨⟨Z1019,Z5063,Z1019,Z1019⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5994 u4 4),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2677,(R Z7059 u7 7),Z2677,Z2677⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3603,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1035,Z5070,Z1035,Z1035⟩,⟨(R u37 Z1876 37),(R Z6018 u4 4),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u120 Z2685 120),(R Z7066 u7 7),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3824,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1345,Z5175,Z1345,Z1345⟩,⟨(R Z2143 u44 44),Z6556,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2916 57),Z7688,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z645,Z4200,Z645,Z645⟩,⟨Z1505,Z5383,Z1505,Z1505⟩,⟨Z2342,(R Z6776 u4 4),Z2342,Z2342⟩,(R u57 Z3110 57)⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4513,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5557,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2541,(R Z6913 u6 6),Z2541,Z2541⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5088,Z1095,Z1095⟩,⟨(R u37 Z1910 37),(R Z6086 u6 6),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7125 u7 7),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z481,Z3874,Z481,Z481⟩,⟨(R u91 Z1383 91),Z5215,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2198 108),Z6680,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u16 Z675 16),Z4280,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1526,Z5428,Z1526,Z1526⟩,⟨Z2376,(R Z6836 u4 4),Z2376,Z2376⟩,Z3172⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4569,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5735,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2577,(R Z6956 u6 6),Z2577,Z2577⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,Z5109,Z1148,Z1148⟩,⟨(R u37 Z1972 37),(R Z6162 u7 7),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2784,(R Z7160 u7 7),Z2784,Z2784⟩⟩,⟨⟨Z511,Z4060,Z511,Z511⟩,⟨(R u27 Z1400 27),Z5316,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2261 108),(R (R Z6728 u4 4) u6 6),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z716,Z4364,Z716,Z716⟩,⟨Z1542,Z5471,Z1542,Z1542⟩,⟨Z2412,(R Z6869 u4 4),Z2412,Z2412⟩,Z3200⟩,⟨⟨Z922,Z4624,Z922,Z922⟩,⟨Z1775,Z5774,Z1775,Z1775⟩,⟨Z2594,(R Z7023 u6 6),Z2594,Z2594⟩,Z3441⟩⟩,⟨⟨⟨Z182,Z3789,Z182,Z182⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5146,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z6398,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u120 Z2839 120),Z7251,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4136,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1450,Z5347,Z1450,Z1450⟩,⟨(R u37 Z2278 37),(R Z6750 u4 4),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z768,Z4436,Z768,Z768⟩,⟨(R u27 Z1565 27),Z5500,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u16 Z2451 16),(R (R Z6887 u6 6) u7 7),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3232⟩,⟨⟨(R u91 Z970 91),Z4708,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5854,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2655,(R Z7043 u7 7),Z2655,Z2655⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1040 u88 88),Z5074,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1888 37),(R (R Z6032 u6 6) u7 7),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u120 Z2691 120),(R Z7086 u7 7),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R Z352 u69 69),Z3841,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1352,Z5180,Z1352,Z1352⟩,⟨(R u108 Z2155 108),Z6566,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2929 57),Z7696,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z654,Z4228,Z654,Z654⟩,⟨Z1509,Z5398,Z1509,Z1509⟩,⟨Z2350,(R Z6796 u4 4),Z2350,Z2350⟩,(R u121 Z3136 121)⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4528,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1636,Z5606,Z1636,Z1636⟩,⟨Z2551,(R Z6918 u6 6),Z2551,Z2551⟩,Z3283⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z1113,Z5093,Z1113,Z1113⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z6094 u6 6),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2762,(R Z7131 u7 7),Z2762,Z2762⟩⟩,⟨⟨Z488,Z3880,Z488,Z488⟩,⟨(R u91 Z1388 91),Z5221,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,Z6690,Z2222,Z2222⟩,(R u121 Z2945 121)⟩,⟨⟨(R u16 Z683 16),Z4296,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1530,Z5452,Z1530,Z1530⟩,⟨Z2380,(R Z6842 u4 4),Z2380,Z2380⟩,Z3180⟩,⟨⟨Z896,Z4584,Z896,Z896⟩,⟨Z1733,Z5742,Z1733,Z1733⟩,⟨Z2582,(R Z6986 u6 6),Z2582,Z2582⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3752,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1189 85),Z5116,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6194,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 Z2792 120),(R Z7164 u7 7),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4084,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),Z5322,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2265 108),(R (R Z6732 u4 4) u7 7),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z720 u80 80),Z4384,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1546,Z5478,Z1546,Z1546⟩,⟨Z2421,(R Z6873 u4 4),Z2421,Z2421⟩,Z3204⟩,⟨⟨Z930,Z4644,Z930,Z930⟩,⟨Z1801,Z5780,Z1801,Z1801⟩,⟨Z2618,(R Z7027 u6 6),Z2618,Z2618⟩,Z3447⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3800,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5152,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2100 121),Z6512,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2850,Z7283,Z2850,Z2850⟩⟩,⟨⟨Z605,Z4148,Z605,Z605⟩,⟨(R Z1473 u21 21),Z5363,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2307 101),(R Z6759 u4 4),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3074⟩,⟨⟨(R Z773 u80 80),Z4460,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1572 27),Z5510,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u104 Z2469 104),(R (R Z6895 u6 6) u7 7),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3257⟩,⟨⟨(R u91 Z979 91),Z4915,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5958 u4 4) u7 7),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2662,(R Z7049 u7 7),Z2662,Z2662⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1072 85),Z5078,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1892 101),(R Z6046 u6 6),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2703 37),(R Z7092 u7 7),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1357,Z5185,Z1357,Z1357⟩,⟨(R u108 Z2159 108),Z6584,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2933 121),Z7755,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4248,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1513,Z5403,Z1513,Z1513⟩,⟨Z2354,(R Z6802 u4 4),Z2354,Z2354⟩,(R u121 Z3143 121)⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4545,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5641,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2560,(R Z6927 u6 6),Z2560,Z2560⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1129 85),Z5099,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1937 101),(R Z6126 u7 7),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2775 u56 56),(R Z7135 u7 7),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z499,Z3885,Z499,Z499⟩,⟨(R u91 Z1392 91),Z5266,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2253 108),(R (R Z6715 u4 4) u6 6),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z702,Z4316,Z702,Z702⟩,⟨Z1534,Z5457,Z1534,Z1534⟩,⟨Z2388,(R Z6846 u4 4),Z2388,Z2388⟩,Z3192⟩,⟨⟨Z906,Z4592,Z906,Z906⟩,⟨Z1759,Z5752,Z1759,Z1759⟩,⟨Z2586,(R Z6992 u6 6),Z2586,Z2586⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),Z5131,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1998 101),Z6361,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2824,(R Z7168 u7 7),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z550 91),Z4100,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),Z5329,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2269 108),(R (R Z6739 u4 4) u7 7),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u16 Z725 16),Z4400,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1551,Z5486,Z1551,Z1551⟩,⟨Z2430,(R Z6878 u4 4),Z2430,Z2430⟩,Z3208⟩,⟨⟨Z934,Z4668,Z934,Z934⟩,⟨Z1814,Z5788,Z1814,Z1814⟩,⟨Z2642,(R Z7031 u6 6),Z2642,Z2642⟩,Z3491⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3814,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5159,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2124,Z6524,Z2124,Z2124⟩,⟨(R u120 Z2890 120),Z7512,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4164,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1483,Z5370,Z1483,Z1483⟩,⟨(R u101 Z2316 101),(R Z6763 u4 4),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4476,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u91 Z1586 91),Z5534,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z6899 u6 6) u7 7),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3262⟩,⟨⟨(R u24 Z1002 24),Z5057,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u108 Z1859 108),(R Z5990 u4 4),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2670 u56 56),(R Z7054 u7 7),(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5083,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R Z6066 u6 6),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),(R Z7119 u7 7),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z472,Z3864,Z472,Z472⟩,⟨(R u91 Z1379 91),Z5193,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2193 u44 44),Z6662,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2937 121),Z7764,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4264,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1519,Z5409,Z1519,Z1519⟩,⟨Z2367,(R Z6829 u4 4),Z2367,Z2367⟩,Z3155⟩,⟨⟨(R u65 Z859 65),Z4556,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5710,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2565,(R Z6949 u6 6),Z2565,Z2565⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z5105,Z1139,Z1139⟩,⟨(R u101 Z1941 101),(R Z6152 u7 7),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2779 u56 56),(R Z7142 u7 7),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z507,Z3891,Z507,Z507⟩,⟨(R u27 Z1396 27),Z5300,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2257 108),(R (R Z6722 u4 4) u6 6),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z706,Z4344,Z706,Z706⟩,⟨Z1538,Z5462,Z1538,Z1538⟩,⟨Z2403,(R Z6852 u4 4),Z2403,Z2403⟩,Z3196⟩,⟨⟨Z911,Z4612,Z911,Z911⟩,⟨Z1763,Z5768,Z1763,Z1763⟩,⟨Z2590,(R Z6999 u6 6),Z2590,Z2590⟩,Z3417⟩⟩,⟨⟨⟨Z139,Z3780,Z139,Z139⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5136,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z6380,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R Z2831 u56 56),(R Z7172 u7 7),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4120,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),Z5339,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2273 108),(R (R Z6745 u4 4) u7 7),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z763,Z4420,Z763,Z763⟩,⟨(R u27 Z1558 27),Z5492,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2435,(R Z6882 u4 4),Z2435,Z2435⟩,Z3213⟩,⟨⟨(R u27 Z945 27),Z4688,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),Z5841,(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨Z2647,(R Z7035 u6 6),Z2647,Z2647⟩,Z3514⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z3820,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1329,Z5165,Z1329,Z1329⟩,⟨(R Z2138 u44 44),Z6536,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7538,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z634,Z4184,Z634,Z634⟩,⟨Z1501,Z5377,Z1501,Z1501⟩,⟨Z2325,(R Z6770 u4 4),Z2325,Z2325⟩,(R u108 Z3097 108)⟩,⟨⟨(R u16 Z784 16),Z4496,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1596 91),Z5540,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),(R Z6906 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3267⟩,⟨⟨Z1025,Z5064,Z1025,Z1025⟩,⟨(R u104 Z1863 104),(R Z6006 u4 4),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2678 120),(R Z7062 u7 7),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3604,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1036 u88 88),Z5071,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1883 37),(R Z6022 u4 4),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2686 120),(R Z7067 u7 7),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3830,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1347,Z5176,Z1347,Z1347⟩,⟨(R u108 Z2144 108),Z6558,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2917 57),Z7691,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z647,Z4204,Z647,Z647⟩,⟨Z1506,Z5384,Z1506,Z1506⟩,⟨Z2345,(R Z6777 u4 4),Z2345,Z2345⟩,(R u57 Z3112 57)⟩,⟨⟨(R u16 Z789 16),Z4516,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u24 Z1621 24),Z5570,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2544,(R Z6914 u6 6),Z2544,Z2544⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1106 24),Z5090,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1911 37),(R Z6088 u6 6),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2753,(R Z7126 u7 7),Z2753,Z2753⟩⟩,⟨⟨Z484,Z3875,Z484,Z484⟩,⟨(R u91 Z1384 91),Z5216,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2201 108),Z6684,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z677,Z4284,Z677,Z677⟩,⟨Z1527,Z5432,Z1527,Z1527⟩,⟨Z2377,(R Z6837 u4 4),Z2377,Z2377⟩,Z3173⟩,⟨⟨Z883,Z4572,Z883,Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5736,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2578,(R Z6957 u6 6),Z2578,Z2578⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3747,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1186 85),Z5112,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6163 u7 7),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2786,(R Z7161 u7 7),Z2786,Z2786⟩⟩,⟨⟨(R u27 Z518 27),Z4068,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),Z5318,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2262 108),(R (R Z6729 u4 4) u6 6),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z717,Z4368,Z717,Z717⟩,⟨Z1543,Z5472,Z1543,Z1543⟩,⟨Z2414,(R Z6870 u4 4),Z2414,Z2414⟩,Z3201⟩,⟨⟨Z924,Z4628,Z924,Z924⟩,⟨Z1786,Z5776,Z1786,Z1786⟩,⟨Z2598,(R Z7024 u6 6),Z2598,Z2598⟩,Z3443⟩⟩,⟨⟨⟨Z187,Z3792,Z187,Z187⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5147,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u57 Z2067 57),Z6493,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2840 120),Z7261,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4140,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1457,Z5350,Z1457,Z1457⟩,⟨(R u37 Z2285 37),(R Z6753 u4 4),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z770,Z4444,Z770,Z770⟩,⟨(R u27 Z1566 27),Z5506,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2462 108),(R (R Z6890 u6 6) u7 7),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3233⟩,⟨⟨(R u91 Z971 91),Z4724,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1850 104),Z5872,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2656,(R Z7044 u7 7),Z2656,Z2656⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1041 u88 88),Z5075,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1889 101),(R Z6036 u6 6),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2692 120),(R Z7089 u7 7),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3854,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1354,Z5181,Z1354,Z1354⟩,⟨(R u108 Z2156 108),Z6568,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2930 121),Z7735,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z656,Z4232,Z656,Z656⟩,⟨Z1510,Z5400,Z1510,Z1510⟩,⟨Z2351,(R Z6797 u4 4),Z2351,Z2351⟩,(R u121 Z3137 121)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4532,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5607,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2553,(R Z6921 u6 6),Z2553,Z2553⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1126 85),Z5095,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z6098 u6 6),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2770,(R Z7132 u7 7),Z2770,Z2770⟩⟩,⟨⟨Z492,Z3881,Z492,Z492⟩,⟨(R u91 Z1389 91),Z5224,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),Z6706,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z2946⟩,⟨⟨(R u16 Z684 16),Z4304,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1531,Z5453,Z1531,Z1531⟩,⟨Z2381,(R Z6843 u4 4),Z2381,Z2381⟩,Z3181⟩,⟨⟨Z898,Z4585,Z898,Z898⟩,⟨Z1734,Z5746,Z1734,Z1734⟩,⟨Z2583,(R Z6987 u6 6),Z2583,Z2583⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3754,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1190 85),Z5122,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1995 101),Z6196,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2794 120),(R Z7165 u7 7),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4088,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z5324,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2266 108),(R (R Z6734 u4 4) u7 7),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z721 u80 80),Z4388,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1548,Z5479,Z1548,Z1548⟩,⟨Z2424,(R Z6874 u4 4),Z2424,Z2424⟩,Z3205⟩,⟨⟨Z931,Z4652,Z931,Z931⟩,⟨Z1811,Z5781,Z1811,Z1811⟩,⟨Z2619,(R Z7028 u6 6),Z2619,Z2619⟩,Z3449⟩⟩,⟨⟨⟨Z191,Z3810,Z191,Z191⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5154,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2106 121),Z6514,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,Z7287,Z2858,Z2858⟩⟩,⟨⟨(R u108 Z606 108),Z4149,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u85 Z1475 85),Z5366,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2310 101),(R Z6760 u4 4),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z774 u80 80),Z4464,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1580 91),Z5521,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z6896 u6 6) u7 7),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3258⟩,⟨⟨(R u91 Z980 91),Z4935,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1856 104),(R Z5962 u4 4),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2663,(R Z7050 u7 7),Z2663,Z2663⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1077 85),Z5079,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1894 101),(R Z6048 u6 6),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2732 101),(R Z7093 u7 7),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨Z1358,Z5190,Z1358,Z1358⟩,⟨Z2168,Z6598,Z2168,Z2168⟩,⟨(R u121 Z2934 121),Z7756,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4252,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1515,Z5405,Z1515,Z1515⟩,⟨Z2355,(R Z6803 u4 4),Z2355,Z2355⟩,(R u121 Z3144 121)⟩,⟨⟨(R u16 Z800 16),Z4547,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5661,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2562,(R Z6929 u6 6),Z2562,Z2562⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1130 85),Z5100,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1938 101),(R Z6130 u7 7),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2776 u56 56),(R Z7136 u7 7),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z501,Z3887,Z501,Z501⟩,⟨(R u91 Z1393 91),Z5276,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2254 108),(R (R Z6717 u4 4) u6 6),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z703,Z4320,Z703,Z703⟩,⟨Z1535,Z5458,Z1535,Z1535⟩,⟨Z2389,(R Z6847 u4 4),Z2389,Z2389⟩,Z3193⟩,⟨⟨Z908,Z4596,Z908,Z908⟩,⟨Z1760,Z5759,Z1760,Z1760⟩,⟨Z2587,(R Z6995 u6 6),Z2587,Z2587⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1202 24),Z5132,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z1999 101),Z6362,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2827 u56 56),(R Z7169 u7 7),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4104,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z5334,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2270 108),(R (R Z6742 u4 4) u7 7),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u16 Z728 16),Z4404,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1552,Z5487,Z1552,Z1552⟩,⟨Z2431,(R Z6879 u4 4),Z2431,Z2431⟩,Z3209⟩,⟨⟨Z935,Z4672,Z935,Z935⟩,⟨Z1817,Z5796,Z1817,Z1817⟩,⟨Z2644,(R Z7032 u6 6),Z2644,Z2644⟩,Z3495⟩⟩,⟨⟨⟨Z290,Z3816,Z290,Z290⟩,⟨Z1307,Z5162,Z1307,Z1307⟩,⟨Z2126,Z6526,Z2126,Z2126⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7525,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z618,Z4168,Z618,Z618⟩,⟨(R u85 Z1487 85),Z5371,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2317 101),(R Z6765 u4 4),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u16 Z781 16),Z4480,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1590 91),Z5535,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),(R (R Z6900 u6 6) u7 7),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3263⟩,⟨⟨(R Z1013 u4 4),Z5058,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1860,(R Z5992 u4 4),Z1860,Z1860⟩,⟨(R u120 Z2674 120),(R Z7057 u7 7),(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5085,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1899 101),(R Z6078 u6 6),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),(R Z7122 u7 7),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z475,Z3866,Z475,Z475⟩,⟨(R u91 Z1380 91),Z5207,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2194 u44 44),Z6664,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2938 121),Z7765,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z671,Z4268,Z671,Z671⟩,⟨Z1520,Z5411,Z1520,Z1520⟩,⟨Z2368,(R Z6833 u4 4),Z2368,Z2368⟩,Z3158⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4560,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5712,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2567,(R Z6953 u6 6),Z2567,Z2567⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z5106,Z1140,Z1140⟩,⟨Z1958,(R Z6154 u7 7),Z1958,Z1958⟩,⟨(R u120 Z2780 120),(R Z7143 u7 7),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z508,Z3930,Z508,Z508⟩,⟨(R u27 Z1397 27),Z5301,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),(R (R Z6725 u4 4) u6 6),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z707,Z4348,Z707,Z707⟩,⟨Z1539,Z5463,Z1539,Z1539⟩,⟨Z2404,(R Z6853 u4 4),Z2404,Z2404⟩,Z3197⟩,⟨⟨Z914,Z4616,Z914,Z914⟩,⟨Z1765,Z5769,Z1765,Z1765⟩,⟨Z2591,(R Z7000 u6 6),Z2591,Z2591⟩,Z3432⟩⟩,⟨⟨⟨Z175,Z3783,Z175,Z175⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5137,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z6386,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u120 Z2834 120),Z7205,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z560,Z4124,Z560,Z560⟩,⟨(R u91 Z1429 91),Z5340,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2274 108),(R (R Z6746 u4 4) u7 7),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z764,Z4424,Z764,Z764⟩,⟨(R u27 Z1559 27),Z5493,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2438,(R Z6883 u4 4),Z2438,Z2438⟩,Z3219⟩,⟨⟨(R u27 Z954 27),Z4692,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u104 Z1845 104),Z5850,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2649,(R Z7037 u7 7),Z2649,Z2649⟩,Z3515⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3821,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1330,Z5171,Z1330,Z1330⟩,⟨(R Z2139 u44 44),Z6548,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7563,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z640,Z4188,Z640,Z640⟩,⟨Z1502,Z5379,Z1502,Z1502⟩,⟨Z2329,(R Z6773 u4 4),Z2329,Z2329⟩,Z3100⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4504,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u91 Z1597 91),Z5541,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2525 121),(R Z6907 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3268⟩,⟨⟨Z1029,Z5065,Z1029,Z1029⟩,⟨(R u108 Z1864 108),(R Z6010 u4 4),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u120 Z2679 120),(R Z7063 u7 7),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1037 u88 88),Z5072,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1885 37),(R Z6026 u4 4),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2688,(R Z7084 u7 7),Z2688,Z2688⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3833,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1350,Z5177,Z1350,Z1350⟩,⟨(R u108 Z2145 108),Z6560,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2924 57),Z7693,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z648,Z4212,Z648,Z648⟩,⟨Z1507,Z5388,Z1507,Z1507⟩,⟨Z2346,(R Z6778 u4 4),Z2346,Z2346⟩,(R u57 Z3118 57)⟩,⟨⟨(R u16 Z790 16),Z4520,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1622 16),Z5601,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2547,(R Z6915 u6 6),Z2547,Z2547⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1108 24),Z5091,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u37 Z1913 37),(R Z6090 u6 6),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2758,(R Z7127 u7 7),Z2758,Z2758⟩⟩,⟨⟨Z485,Z3876,Z485,Z485⟩,⟨(R u91 Z1385 91),Z5219,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2203 108),Z6686,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2943 121)⟩,⟨⟨Z678,Z4288,Z678,Z678⟩,⟨Z1528,Z5437,Z1528,Z1528⟩,⟨Z2378,(R Z6838 u4 4),Z2378,Z2378⟩,Z3174⟩,⟨⟨Z892,Z4580,Z892,Z892⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨Z2579,(R Z6958 u6 6),Z2579,Z2579⟩,(R u120 Z3307 120)⟩⟩,⟨⟨⟨Z88,Z3749,Z88,Z88⟩,⟨(R u85 Z1187 85),Z5113,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6166 u7 7),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2788,(R Z7162 u7 7),Z2788,Z2788⟩⟩,⟨⟨(R u27 Z522 27),Z4072,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),Z5320,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2263 108),(R (R Z6730 u4 4) u6 6),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z718 u80 80),Z4372,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1544,Z5473,Z1544,Z1544⟩,⟨Z2415,(R Z6871 u4 4),Z2415,Z2415⟩,Z3202⟩,⟨⟨Z927,Z4632,Z927,Z927⟩,⟨Z1788,Z5777,Z1788,Z1788⟩,⟨Z2600,(R Z7025 u6 6),Z2600,Z2600⟩,Z3445⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3793,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5148,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u121 Z2093 121),Z6495,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2841 120),Z7278,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u108 Z595 108),Z4144,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1469 u21 21),Z5352,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2291 37),(R Z6754 u4 4),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3052⟩,⟨⟨(R Z771 u80 80),Z4448,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1570 27),Z5507,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u104 Z2463 104),(R (R Z6891 u6 6) u7 7),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3234⟩,⟨⟨(R u91 Z973 91),Z4728,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1851 104),(R (R Z5954 u4 4) u6 6),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2657,(R Z7047 u7 7),Z2657,Z2657⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1069 85),Z5076,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1890 101),(R Z6038 u6 6),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2697,(R Z7090 u7 7),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z434 65),Z3858,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z5182,Z1355,Z1355⟩,⟨(R u108 Z2157 108),Z6578,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2931 121),Z7737,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z657,Z4236,Z657,Z657⟩,⟨Z1511,Z5401,Z1511,Z1511⟩,⟨Z2352,(R Z6800 u4 4),Z2352,Z2352⟩,(R u121 Z3138 121)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4536,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R Z1654 u88 88),Z5616,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2554,(R Z6922 u6 6),Z2554,Z2554⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1127 85),Z5096,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z6100 u6 6),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2771,(R Z7133 u7 7),Z2771,Z2771⟩⟩,⟨⟨Z497,Z3882,Z497,Z497⟩,⟨(R u91 Z1390 91),Z5233,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),(R (R (R Z6713 u4 4) u6 6) u7 7),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u16 Z687 16),Z4308,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1532,Z5454,Z1532,Z1532⟩,⟨Z2382,(R Z6844 u4 4),Z2382,Z2382⟩,Z3187⟩,⟨⟨Z901,Z4587,Z901,Z901⟩,⟨Z1735,Z5750,Z1735,Z1735⟩,⟨Z2584,(R Z6989 u6 6),Z2584,Z2584⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3755,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,Z5127,Z1193,Z1193⟩,⟨(R u101 Z1996 101),Z6212,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2804,(R Z7166 u7 7),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z546 91),Z4092,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),Z5325,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2267 108),(R (R Z6737 u4 4) u7 7),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z723 u80 80),Z4392,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1549,Z5480,Z1549,Z1549⟩,⟨Z2427,(R Z6875 u4 4),Z2427,Z2427⟩,Z3206⟩,⟨⟨Z932,Z4656,Z932,Z932⟩,⟨Z1812,Z5782,Z1812,Z1812⟩,⟨Z2626,(R Z7029 u6 6),Z2626,Z2626⟩,Z3471⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3811,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5156,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,Z6516,Z2112,Z2112⟩,⟨(R u120 Z2886 120),Z7343,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u108 Z607 108),Z4152,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u85 Z1481 85),Z5367,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2311 101),(R Z6761 u4 4),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3076 u44 44)⟩,⟨⟨(R Z775 u80 80),Z4468,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1584 91),Z5529,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2473 108),(R (R Z6897 u6 6) u7 7),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3259⟩,⟨⟨(R u91 Z982 91),Z5010,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 Z1857 104),(R Z5974 u4 4),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2667,(R Z7051 u7 7),Z2667,Z2667⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1083 85),Z5081,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1895 101),(R Z6062 u6 6),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2734 101),(R Z7094 u7 7),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z459,Z3862,Z459,Z459⟩,⟨(R u27 Z1377 27),Z5191,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,Z6654,Z2170,Z2170⟩,⟨(R u121 Z2935 121),Z7759,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4256,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1516,Z5406,Z1516,Z1516⟩,⟨Z2356,(R Z6804 u4 4),Z2356,Z2356⟩,(R u121 Z3149 121)⟩,⟨⟨(R u1 Z833 1),Z4548,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5671,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2563,(R Z6931 u6 6),Z2563,Z2563⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1131 85),Z5101,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1939 101),(R Z6134 u7 7),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2777 u56 56),(R Z7139 u7 7),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z504,Z3888,Z504,Z504⟩,⟨Z1394,Z5292,Z1394,Z1394⟩,⟨(R u108 Z2255 108),(R (R Z6720 u4 4) u6 6),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z704,Z4328,Z704,Z704⟩,⟨Z1536,Z5459,Z1536,Z1536⟩,⟨Z2392,(R Z6850 u4 4),Z2392,Z2392⟩,Z3194⟩,⟨⟨Z909,Z4600,Z909,Z909⟩,⟨Z1761,Z5760,Z1761,Z1761⟩,⟨Z2588,(R Z6997 u6 6),Z2588,Z2588⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3775,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5133,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u101 Z2000 101),Z6364,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2829 u56 56),(R Z7170 u7 7),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4112,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),Z5337,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2271 108),(R (R Z6743 u4 4) u7 7),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u16 Z731 16),Z4412,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1553,Z5488,Z1553,Z1553⟩,⟨Z2432,(R Z6880 u4 4),Z2432,Z2432⟩,Z3210⟩,⟨⟨Z936,Z4676,Z936,Z936⟩,⟨Z1818,Z5805,Z1818,Z1818⟩,⟨Z2645,(R Z7033 u6 6),Z2645,Z2645⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3817,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1319,Z5163,Z1319,Z1319⟩,⟨Z2135,Z6530,Z2135,Z2135⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7528,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z621,Z4180,Z621,Z621⟩,⟨Z1496,Z5372,Z1496,Z1496⟩,⟨(R u101 Z2320 101),(R Z6768 u4 4),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4488,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u91 Z1591 91),Z5537,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2493 57),(R Z6901 u6 6),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3264⟩,⟨⟨Z1018,Z5059,Z1018,Z1018⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5993 u4 4),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2675,(R Z7058 u7 7),Z2675,Z2675⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5086,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R Z6080 u6 6),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7123 u7 7),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,⟨(R u91 Z1381 91),Z5213,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2195 u44 44),Z6672,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2939 121),Z7784,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4272,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1521,Z5415,Z1521,Z1521⟩,⟨Z2371,(R Z6834 u4 4),Z2371,Z2371⟩,Z3160⟩,⟨⟨(R u65 Z866 65),Z4564,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5715,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2573,(R Z6954 u6 6),Z2573,Z2573⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3743,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,Z5107,Z1141,Z1141⟩,⟨(R u37 Z1969 37),(R Z6158 u7 7),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2781 120),(R Z7158 u7 7),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z509,Z4052,Z509,Z509⟩,⟨(R u27 Z1398 27),Z5302,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2259 108),(R (R Z6726 u4 4) u6 6),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z714,Z4352,Z714,Z714⟩,⟨Z1540,Z5465,Z1540,Z1540⟩,⟨Z2406,(R Z6854 u4 4),Z2406,Z2406⟩,Z3198⟩,⟨⟨Z918,Z4617,Z918,Z918⟩,⟨Z1771,Z5772,Z1771,Z1771⟩,⟨Z2592,(R Z7003 u6 6),Z2592,Z2592⟩,Z3433⟩⟩,⟨⟨⟨Z176,Z3784,Z176,Z176⟩,⟨(R u24 Z1212 24),Z5141,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z6388,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u120 Z2836 120),Z7238,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,⟨(R u91 Z1430 91),Z5341,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2275 108),(R (R Z6747 u4 4) u7 7),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z765,Z4428,Z765,Z765⟩,⟨(R u27 Z1560 27),Z5496,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u16 Z2439 16),(R (R Z6884 u6 6) u7 7),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3220⟩,⟨⟨(R u91 Z964 91),Z4700,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1846 108),Z5851,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2650,(R Z7039 u7 7),Z2650,Z2650⟩,Z3551⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3822,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1331,Z5172,Z1331,Z1331⟩,⟨(R Z2140 u44 44),Z6552,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7565,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z642,Z4192,Z642,Z642⟩,⟨Z1503,Z5380,Z1503,Z1503⟩,⟨Z2335,(R Z6774 u4 4),Z2335,Z2335⟩,Z3105⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4508,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u91 Z1598 91),Z5550,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2529 121),(R Z6911 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3270⟩,⟨⟨Z1030,Z5066,Z1030,Z1030⟩,⟨(R u37 Z1874 37),(R Z6014 u4 4),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u120 Z2680 120),(R Z7064 u7 7),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26206 ok26206)
