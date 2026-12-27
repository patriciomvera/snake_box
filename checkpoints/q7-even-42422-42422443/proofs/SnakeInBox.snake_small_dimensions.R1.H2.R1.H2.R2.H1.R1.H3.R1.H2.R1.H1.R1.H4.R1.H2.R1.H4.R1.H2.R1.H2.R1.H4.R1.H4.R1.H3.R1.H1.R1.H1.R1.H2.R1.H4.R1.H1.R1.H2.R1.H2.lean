import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s30411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 57349) (lf 57349)) (node (lf 15369314469) (lf 1112479277443743758) (lf 15369314469) (lf 15369314469)) (node (lf 876611) (lf 8781641052375011262484) (lf 876611) (lf 876611)) (lf 13503584176538449985582)) (node (node (lf 9740205152083657170948) (lf 900803498022076440) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7449468943) (lf 6493893499862860808200) (lf 7449468943) (lf 7449468943)) (node (lf 2007253) (lf 130857722298476) (lf 2007253) (lf 2007253)) (lf 13872528070710259515448)) (node (node (lf 99516339626131) (lf 1135043455203901560) (lf 99516339626131) (lf 99516339626131)) (node (lf 2023591) (lf 8707854069482969071624) (lf 2023591) (lf 2023591)) (lf 68725987057693) (lf 70927023841345)) (node (node (lf 51129237069845) (lf 1080969475362652206) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341855) (lf 8707529813608332689422) (lf 8523341855) (lf 8523341855)) (lf 6778806309) (lf 3440927))) (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 13288128563) (lf 15503515783) (lf 15503515783)) (node (lf 15906611405) (lf 891797393983979546) (lf 15906611405) (lf 15906611405)) (lf 141303419363505)) (node (node (lf 17985404941) (lf 864777999537930270) (lf 17985404941) (lf 17985404941)) (node (lf 167129056133160) (lf 8707529810309797806088) (lf 167129056133160) (lf 167129056133160)) (node (lf 9076798001593970114710) (lf 8117459201921619902512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250171)) (node (node (lf 2080563219) (lf 6862999529118679597084) (lf 2080563219) (lf 2080563219)) (node (lf 12953526425) (lf 9445372553860781031436) (lf 12953526425) (lf 12953526425)) (lf 139103053717661) (lf 141303956250849)) (node (node (lf 121506572181645) (lf 1117024661869101120) (lf 121506572181645) (lf 121506572181645)) (node (lf 70922862567473) (lf 738668409583337486) (lf 70922862567473) (lf 70922862567473)) (lf 131407143526599) (lf 3309873))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 15838666860) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893165199) (lf 108863462883376) (lf 13893165199) (lf 13893165199)) (lf 2056419)) (node (node (lf 7600842271574581174410) (lf 837768496401563700) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1532083) (lf 120955406614536) (lf 1532083) (lf 1532083)) (node (lf 16711852185) (lf 9445723866517553774662) (lf 16711852185) (lf 16711852185)) (lf 141304224719037)) (node (node (lf 10268893333) (lf 9150485866255372320796) (lf 10268893333) (lf 10268893333)) (node (lf 1126003273486450842) (lf 108861046964236) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 105785658228184424395685918) (lf 3211529)) (node (node (lf 87421577519247) (lf 1080990369707769956) (lf 87421577519247) (lf 87421577519247)) (node (lf 680003) (lf 1152999578523009038) (lf 680003) (lf 680003)) (lf 13282196221107966115880) (lf 3350935))) (node (node (node (lf 10134560903) (lf 105562781081664) (lf 10134560903) (lf 10134560903)) (node (lf 15906250893) (lf 5682227753418909384712) (lf 15906250893) (lf 15906250893)) (node (lf 14430134419) (lf 122059079008326) (lf 14430134419) (lf 14430134419)) (lf 16712114357)) (node (node (lf 14161191059) (lf 1144019868133081152) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 8117360100739585015816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6376087579) (lf 115457138711701987074490430)) (node (node (lf 87421711769747) (lf 7084360464600666636328) (lf 87421711769747) (lf 87421711769747)) (node (lf 139100906021045) (lf 8191246158425383026700) (lf 139100906021045) (lf 139100906021045)) (lf 1585337444088922192) (lf 3178773)) (node (node (lf 1017911383462019235) (lf 1112479277041090568) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 963883583378350214) (lf 122055723565076) (lf 963883583378350214) (lf 963883583378350214)) (lf 200118431989860) (lf 3178833)))) (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 15369412773) (lf 12013699092) (lf 15369412773) (lf 15369412773)) (node (lf 1794253) (lf 103364428267546) (lf 1794253) (lf 1794253)) (lf 132507192058031)) (node (node (lf 6198790635083801870468) (lf 810733704497758236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015240155279) (lf 8117206978352254140424) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832803989) (lf 8117360116132747804708) (lf 14832803989) (lf 14832803989)) (lf 2056315)) (node (node (lf 99516339658901) (lf 9297969744653746339864) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 8781650052977196253192) (lf 3825639449) (lf 3825639449)) (lf 12839492374438441861148) (lf 70926889590881)) (node (node (lf 33537050976269) (lf 1080987067548958766) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 693632413309550606) (lf 17114341567) (lf 17114341567)) (lf 130307497681061) (lf 3227941))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 655411) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465223) (lf 1071941381092147226) (lf 5436465223) (lf 5436465223)) (lf 140753663541424)) (node (node (lf 1171471) (lf 837761899331797032) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 6051225685288554807304) (lf 11879702673) (lf 11879702673)) (node (lf 14430150809) (lf 999895880608383024) (lf 14430150809) (lf 14430150809)) (lf 68727732019293)) (node (node (lf 14429659287) (lf 1080962877084827676) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 666609716033650700) (lf 16711622809) (lf 16711622809)) (lf 9298167940976811278492) (lf 9482770506746634698944)) (node (node (lf 990878240020267148) (lf 1080987069293789256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744829) (lf 7305703364793423233038) (lf 141300197744829) (lf 141300197744829)) (lf 1108016365720846502) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 828759099802173576) (lf 98417297195044) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 53331750412361) (lf 129754184122416) (lf 53331750412361) (lf 53331750412361)) (lf 1859763)) (node (node (lf 97316511015049) (lf 131953476108340) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538930286629) (lf 140746616209416) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711753881) (lf 999920069864292432) (lf 16711753881) (lf 16711753881)) (lf 139104664527069)) (node (node (lf 12416393365) (lf 9298167905236374257692) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311931) (lf 129751768203276) (lf 68723839311931) (lf 68723839311931)) (lf 140202699579551) (lf 3178765)) (node (node (lf 122606218043535) (lf 1144050660901109880) (lf 122606218043535) (lf 122606218043535)) (node (lf 125358554317000) (lf 8781650056275731136526) (lf 125358554317000) (lf 125358554317000)) (lf 7449976939) (lf 3522881))) (node (node (node (lf 11208351879) (lf 16107307147) (lf 11208351879) (lf 11208351879)) (node (lf 15906349197) (lf 6936606350433440595976) (lf 15906349197) (lf 15906349197)) (node (lf 1531274456545771540) (lf 14764703824) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 16443547861)) (node (node (lf 7748434236364146507923) (lf 1117002668415320136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515699) (lf 7305757404690416893960) (lf 1515699) (lf 1515699)) (lf 14832853147) (lf 141304358887615)) (node (node (lf 102815008776339) (lf 7822257249148155150376) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557138589) (lf 1062926485121794060) (lf 106115557138589) (lf 106115557138589)) (lf 17248821471) (lf 3375385)) (node (node (lf 10773348927599102173218) (lf 135798813491208) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1646665) (lf 8707601874500905631764) (lf 1646665) (lf 1646665)) (lf 139104127639781) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 3211625) (lf 548883) (lf 548883)) (node (lf 6912598055) (lf 98416626106394) (lf 6912598055) (lf 6912598055)) (node (lf 1925327) (lf 122056126218266) (lf 1925327) (lf 1925327)) (lf 9372026984762366017742)) (node (node (lf 7379454317793767399558) (lf 1008892088102420508) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458745999) (lf 9445372551661757775880) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104419007622332438) (lf 8781541981979301953572) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523833403)) (node (node (lf 6641530511650192507012) (lf 6862945485923151052828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120705081) (lf 9445804897225986129928) (lf 8120705081) (lf 8120705081)) (lf 139103322218715) (lf 14167680482238421270592)) (node (node (lf 10478164998020038606868) (lf 9298113875234985246772) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 103363622961166) (lf 12819226783) (lf 12819226783)) (lf 15906676901) (lf 3195179))) (node (node (node (lf 1409359877) (lf 3539315) (lf 1409359877) (lf 1409359877)) (node (lf 3288670217) (lf 14764703795) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 108862657576996) (lf 6375989319) (lf 6375989319)) (lf 2023669)) (node (node (lf 9961593105864873598982) (lf 1008898685172187176) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16174686377) (lf 8191047997842755108872) (lf 16174686377) (lf 16174686377)) (node (lf 16711868617) (lf 8781650074967428808752) (lf 16711868617) (lf 16711868617)) (lf 68727329366109)) (node (node (lf 14429708439) (lf 8264979100320919928860) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550665754) (lf 84671790792716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 69825498701911) (lf 3195139)) (node (node (lf 990895282651824268) (lf 1144046260170244168) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 141300197695665) (lf 891790796914212878) (lf 141300197695665) (lf 141300197695665)) (lf 6913040425) (lf 3359035))) (node (node (node (lf 1006706695) (lf 83572548526104) (lf 1006706695) (lf 1006706695)) (node (lf 163834346455074) (lf 135801497845808) (lf 163834346455074) (lf 163834346455074)) (node (lf 184724396580942) (lf 12617121852) (lf 184724396580942) (lf 184724396580942)) (lf 8389599349)) (node (node (lf 96766755192972) (lf 1008908580776837178) (lf 96766755192972) (lf 96766755192972)) (node (lf 93091568007182266614972436) (lf 738665111048454152) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117010369560772760) (lf 1062971565098647632) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 9445872513900345000124)) (node (node (lf 50031738724379) (lf 1117024659453181980) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738221977629) (lf 738667310071709708) (lf 35738221977629) (lf 35738221977629)) (lf 9371954918371161129118) (lf 3293453)) (node (node (lf 999903581552459926) (lf 630578722608611336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125358554316932) (lf 693635711844433940) (lf 125358554316932) (lf 125358554316932)) (lf 16040960235) (lf 3227975))) (node (node (node (lf 7305658333200028598407) (lf 139647641542782) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754989985932) (lf 8190984947447971807240) (lf 129754989985932) (lf 129754989985932)) (node (lf 1745107) (lf 17180917840) (lf 1745107) (lf 1745107)) (lf 1040503)) (node (node (lf 46731190542357) (lf 1135030261064368224) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023609) (lf 8117459179931387346952) (lf 2023609) (lf 2023609)) (lf 14698569883) (lf 9445881521099734106334)) (node (node (lf 6862900449933387776138) (lf 1080973873006575656) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980091037) (lf 8707854071681992327180) (lf 16980091037) (lf 16980091037)) (lf 15504023779) (lf 3195163)) (node (node (lf 11342749859) (lf 9395658764) (lf 11342749859) (lf 11342749859)) (node (lf 5436416009) (lf 891794095449096212) (lf 5436416009) (lf 5436416009)) (lf 16175177933) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 15503532199) (lf 12013928496) (lf 15503532199) (lf 15503532199)) (node (lf 1053962173398220938) (lf 738675006653104154) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 9372026984762097385646)) (node (node (lf 1269899) (lf 1116978479159509020) (lf 1269899) (lf 1269899)) (node (lf 1071961176731410574) (lf 6936642379230459625480) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967038151) (lf 1062939679261327396) (lf 14967038151) (lf 14967038151)) (lf 16980598971)) (node (node (lf 7822230220957683957892) (lf 8412471988117571960860) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622761) (lf 7305550241306580729868) (lf 12416622761) (lf 12416622761)) (lf 123709890928845) (lf 141304224751857)) (node (node (lf 103914386186381) (lf 1144046258828066868) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 122055320911886) (lf 1581121) (lf 1581121)) (lf 6913024071) (lf 3440943))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222821) (lf 14899634270) (lf 101716705222821) (lf 101716705222821)) (node (lf 6375989263) (lf 129753378816036) (lf 6375989263) (lf 6375989263)) (lf 2007219)) (node (node (lf 113811198828687) (lf 1134999474738790440) (lf 113811198828687) (lf 113811198828687)) (node (lf 8855301943827497287824) (lf 96766150443016) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711950549) (lf 1062958370958999622) (lf 16711950549) (lf 16711950549)) (lf 141304224768189)) (node (node (lf 1261038683667218452) (lf 9298023790048298139676) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 138001528610971) (lf 9445426597056309575692) (lf 138001528610971) (lf 138001528610971)) (lf 69825364451359) (lf 3326211)) (node (node (lf 52231030431759) (lf 1080990369439334496) (lf 52231030431759) (lf 52231030431759)) (node (lf 1153027620231151792) (lf 8781541969884674048014) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 8120999977) (lf 3178813))) (node (node (node (lf 1543626759) (lf 92368640958504) (lf 1543626759) (lf 1543626759)) (node (lf 11879620749) (lf 140754065293392) (lf 11879620749) (lf 11879620749)) (node (lf 14430150867) (lf 130854501072956) (lf 14430150867) (lf 14430150867)) (lf 8389566517)) (node (node (lf 1543675923) (lf 1008911879311720512) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 8781388844198808289288) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376104027) (lf 1153051255569743952) (lf 6376104027) (lf 6376104027)) (lf 2089087)) (node (node (lf 10404368998033204142098) (lf 9372080982320913285148) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11658900736126696767516) (lf 8191147079233580695564) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 53332690051153) (lf 3244303)) (node (node (lf 303139) (lf 806225706286743560) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 103364025614356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16846282987) (lf 3244363))) (node (node (node (lf 9740205143286557491204) (lf 131951865454620) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228259887) (lf 5460875831733246869512) (lf 4228259887) (lf 4228259887)) (node (lf 14295916693) (lf 140752253354076) (lf 14295916693) (lf 14295916693)) (lf 2089207)) (node (node (lf 83418980840616371454885892) (lf 131956831551590) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564839) (lf 990866690986868744) (lf 1564839) (lf 1564839)) (lf 68725987057755) (lf 9408965512754617893054)) (node (node (lf 8043618172539877081226) (lf 1080989266169593896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592303) (lf 8781650055176219508748) (lf 4362592303) (lf 4362592303)) (lf 15772442787) (lf 3326235)) (node (node (lf 15369281699) (lf 98415686582284) (lf 15369281699) (lf 15369281699)) (node (lf 1646729) (lf 999880487445594132) (lf 1646729) (lf 1646729)) (lf 1957999) (lf 3195229))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 891790796242968590) (lf 125906229469349) (lf 125906229469349)) (node (lf 876635) (lf 9445723839029763080212) (lf 876635) (lf 876635)) (lf 13503584176538181550126)) (node (node (lf 92919001391241) (lf 131951597060120) (lf 92919001391241) (lf 92919001391241)) (node (lf 91277957943850287122137102) (lf 6936615357632695353352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1745045) (lf 140753327095916) (lf 1745045) (lf 1745045)) (lf 17249018101)) (node (node (lf 117108525670547) (lf 1144050654458658936) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023575) (lf 8781641045777941495816) (lf 2023575) (lf 2023575)) (lf 68725718556701) (lf 70927023808609)) (node (node (lf 33537051025421) (lf 1080973873409228846) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575611) (lf 84671925010446) (lf 12953575611) (lf 12953575611)) (lf 7852630117) (lf 3522847))) (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 13289021510) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832738445) (lf 8781541976481743814682) (lf 14832738445) (lf 14832738445)) (lf 141303419347121)) (node (node (lf 147336437276676) (lf 131951999713310) (lf 147336437276676) (lf 147336437276676)) (node (lf 167130062790702) (lf 8781316786604770230280) (lf 167130062790702) (lf 167130062790702)) (node (lf 15101255893) (lf 8707755012281399296048) (lf 15101255893) (lf 15101255893)) (lf 16846119099)) (node (node (lf 5838725143) (lf 7084360458003596869660) (lf 5838725143) (lf 5838725143)) (node (lf 16711688377) (lf 5682263784414951669772) (lf 16711688377) (lf 16711688377)) (lf 9298167940976811344076) (lf 9482770506747171700960)) (node (node (lf 121508719730837) (lf 1135039060378615872) (lf 121508719730837) (lf 121508719730837)) (node (lf 70922862534705) (lf 8191093037137563779086) (lf 70922862534705) (lf 70922862534705)) (lf 131407143526567) (lf 3326257))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 828759099802173604) (lf 16577822828) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040845519) (lf 11811815472) (lf 16040845519) (lf 16040845519)) (lf 2056403)) (node (node (lf 7600842271574514024582) (lf 864790094165835828) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466531) (lf 122054918258696) (lf 1466531) (lf 1466531)) (node (lf 16711950537) (lf 8781650087062056714310) (lf 16711950537) (lf 16711950537)) (lf 141304224653533)) (node (node (lf 10268893321) (lf 8412724189696705167388) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998078618) (lf 9395896332) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 140202833862815) (lf 3227913)) (node (node (lf 122606218076311) (lf 1117024664285020260) (lf 122606218076311) (lf 122606218076311)) (node (lf 15369609417) (lf 8707854072781503954958) (lf 15369609417) (lf 15369609417)) (lf 1621361843396739112) (lf 3375425))) (node (node (node (lf 11208302727) (lf 109960827592776) (lf 11208302727) (lf 11208302727)) (node (lf 12684927117) (lf 76974940848136) (lf 12684927117) (lf 12684927117)) (node (lf 14698569875) (lf 129755660517446) (lf 14698569875) (lf 14698569875)) (lf 16980549861)) (node (node (lf 10403111059) (lf 954873081829687368) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 8191147077034557440008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14967087323) (lf 141304358985967)) (node (node (lf 102815008792731) (lf 1080962877890134056) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 8781541968785162420236) (lf 12685107357) (lf 12685107357)) (lf 1585337444088905808) (lf 3195157)) (node (node (lf 1351717) (lf 891811141637423112) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 129752305074196) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 200119438647402) (lf 3211601)))) (node (node (node (node (lf 286727) (lf 3440993) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 98416223453204) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925325) (lf 108861986488346) (lf 1925325) (lf 1925325)) (lf 140203907735727)) (node (node (lf 7379382255801213173892) (lf 837755302262030364) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131404458762415) (lf 8190993954647226564616) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443416725) (lf 8191147092427720228900) (lf 16443416725) (lf 16443416725)) (lf 8523849851)) (node (node (lf 117108525703317) (lf 1080987066072563736) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 9445732839631948070920) (lf 8120639541) (lf 8120639541)) (lf 12839492372788973043740) (lf 70926889590849)) (node (node (lf 51129237020685) (lf 9298167915131978907694) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325103) (lf 8707556835206096961550) (lf 12819325103) (lf 12819325103)) (lf 15369789605) (lf 3309861))) (node (node (node (lf 729663413244969092) (lf 3309935) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 26940786647049) (lf 1466448) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 1153006175592775706) (lf 6376005711) (lf 6376005711)) (lf 140753663525040)) (node (node (lf 1216014782356905990) (lf 864783497096069160) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 97318524493969) (lf 6936669400828223897608) (lf 97318524493969) (lf 97318524493969)) (node (lf 15101255881) (lf 1071953475720052784) (lf 15101255881) (lf 15101255881)) (lf 70926889492573)) (node (node (lf 10671546515) (lf 9150395794262824747036) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405299277976) (lf 8117234002149041668108) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9298154428528259072156) (lf 9482770504547611443392)) (node (node (lf 990895282651873428) (lf 1080990367828721736) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197744817) (lf 792711605111881742) (lf 141300197744817) (lf 141300197744817)) (lf 1108012517094375590) (lf 3408183))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (node (lf 828759099802157192) (lf 135800692539428) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1513262256791076936) (lf 130853695766576) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1728691)) (node (node (lf 97316510998665) (lf 1135006071808557108) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538661720085) (lf 6493992579054663139336) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867253227720) (lf 1062970465587003472) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139104664395965)) (node (node (lf 12416393353) (lf 9371954881531346681884) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504349) (lf 130851279847436) (lf 33539064504349) (lf 33539064504349)) (lf 9371954918371161194702) (lf 3195149)) (node (node (lf 122608365592719) (lf 1144052859924365436) (lf 122608365592719) (lf 122608365592719)) (node (lf 116561924391044) (lf 8781713106670514438158) (lf 116561924391044) (lf 116561924391044)) (lf 8255283307) (lf 3547567))) (node (node (node (lf 13355835527) (lf 16107307075) (lf 13355835527) (lf 13355835527)) (node (lf 103365905514636) (lf 7305541231908302716936) (lf 103365905514636) (lf 103365905514636)) (node (lf 1531287650685304852) (lf 14898937936) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 16443547829)) (node (node (lf 1220629) (lf 1135017066924834888) (lf 1220629) (lf 1220629)) (node (lf 1564857) (lf 8117414143935113560072) (lf 1564857) (lf 1564857)) (lf 14967070931) (lf 140204578824415)) (node (node (lf 120407194820755) (lf 1080966176425066536) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559197) (lf 1071933684510752780) (lf 12953559197) (lf 12953559197)) (lf 17248821469) (lf 3408153)) (node (node (lf 10773348921001831055364) (lf 1071955126732570632) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416071) (lf 8781388850795878055956) (lf 5436416071) (lf 5436416071)) (lf 16175177957) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3309929) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 135800021450778) (lf 11342766243) (lf 11342766243)) (node (lf 1925339) (lf 129752707727386) (lf 1925339) (lf 1925339)) (lf 9372026984762366017710)) (node (node (lf 7379454317793767399556) (lf 1026906486611935260) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 855780697969049742) (lf 5682263782215928414216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967038163) (lf 9445624768634053771300) (lf 14967038163) (lf 14967038163)) (lf 17114833147)) (node (node (lf 7822122132367603810436) (lf 7084306414808068325404) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825541145) (lf 5682236762817187397644) (lf 3825541145) (lf 3825541145)) (lf 123709890977949) (lf 141304358969585)) (node (node (lf 86322065875085) (lf 1080987067951611956) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325167) (lf 108861181181966) (lf 17114325167) (lf 17114325167)) (lf 16443547813) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 14765416540) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731143) (lf 11006509092) (lf 7449731143) (lf 7449731143)) (lf 2056437)) (node (node (lf 87420906365063) (lf 1026913083681701928) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460881) (lf 8707556831907562078216) (lf 12953460881) (lf 12953460881)) (node (lf 14430052505) (lf 8117459208518689669180) (lf 14430052505) (lf 14430052505)) (lf 68726792364093)) (node (node (lf 14429642887) (lf 9297996768450533867548) (lf 14429642887) (lf 14429642887)) (node (lf 105016045559963) (lf 6936669403027247153164) (lf 105016045559963) (lf 105016045559963)) (lf 53332690001951) (lf 3227907)) (node (node (lf 1302559) (lf 1080987070099095636) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 8117459183229922230286) (lf 869299194305118384) (lf 869299194305118384)) (lf 8121016393) (lf 3391803))) (node (node (node (lf 1543577607) (lf 85771571781660) (lf 1543577607) (lf 1543577607)) (node (lf 163834346553390) (lf 1112510066051481648) (lf 163834346553390) (lf 163834346553390)) (node (lf 184724396580936) (lf 120958896275516) (lf 184724396580936) (lf 184724396580936)) (lf 8121131093)) (node (node (lf 96766755192968) (lf 131953878761530) (lf 96766755192968) (lf 96766755192968)) (node (lf 103916265447589) (lf 8117306057544056471560) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117015867253129368) (lf 1071978764487606352) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445872513899808129212)) (node (node (lf 50031738740763) (lf 1144046257217454108) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723839311925) (lf 7305703363693911605260) (lf 68723839311925) (lf 68723839311925)) (lf 9371954918370892693662) (lf 3326221)) (node (node (lf 999903581552459918) (lf 1112466082901360648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 8117261028144852451348) (lf 1630279) (lf 1630279)) (lf 15906726115) (lf 3293511))) (node (node (node (lf 1122313) (lf 810733704162213916) (lf 1122313) (lf 1122313)) (node (lf 129754989887628) (lf 8707493781512778776584) (lf 129754989887628) (lf 129754989887628)) (node (lf 14295916693) (lf 122060555403356) (lf 14295916693) (lf 14295916693)) (lf 974951)) (node (node (lf 46732801155093) (lf 1144037460319125600) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564851) (lf 8191246156226359771144) (lf 1564851) (lf 1564851)) (lf 16846119067) (lf 9445881521099734106302)) (node (node (lf 8043492070650799079562) (lf 1080980470076440616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808194401697948) (lf 8781641047976964751372) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15772459235) (lf 3244315)) (node (node (lf 99517145063587) (lf 12013633548) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646791) (lf 8781541973183208931348) (lf 1646791) (lf 1646791)) (lf 16980484325) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 16577331248) (lf 11745419427) (lf 11745419427)) (node (lf 1810637) (lf 792718202181648410) (lf 1810637) (lf 1810637)) (lf 9372022478413690945710)) (node (node (lf 1155085) (lf 1134992877669023772) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 7305577260705321746440) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 1071946878650286116) (lf 14967038103) (lf 14967038103)) (lf 17114816747)) (node (node (lf 7822230220957885309060) (lf 1080956280014962716) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 639588118269378572) (lf 12416622745) (lf 12416622745)) (lf 139103322218709) (lf 141304224751841)) (node (node (lf 121506572230797) (lf 1080987068354265146) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356260913) (lf 129751902421006) (lf 35738356260913) (lf 35738356260913)) (lf 7449927751) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 16577708126) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731087) (lf 130852890460196) (lf 7449731087) (lf 7449731087)) (lf 2056439)) (node (node (lf 6420178585566483398790) (lf 810743600102408238) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 434227) (lf 103363220307976) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 1071965570347958342) (lf 15101239449) (lf 15101239449)) (lf 139105067180253)) (node (node (lf 10330428896601853558792) (lf 8265042150715703230492) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855787295844221082) (lf 90169349013516) (lf 855787295844221082) (lf 855787295844221082)) (lf 105785658228184424664186958) (lf 3514795)) (node (node (lf 10551960982613777399830) (lf 1117024664016584800) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231119024) (lf 9445624756539425865742) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 6778593321) (lf 3195197))) (node (node (node (lf 2617368583) (lf 95667176431662) (lf 2617368583) (lf 2617368583)) (node (lf 15906250917) (lf 999920069864292403) (lf 15906250917) (lf 15906250917)) (node (lf 14698586323) (lf 140750105870396) (lf 14698586323) (lf 14698586323)) (lf 16980582645)) (node (node (lf 1812111379) (lf 131954281414720) (lf 1812111379) (lf 1812111379)) (node (lf 134702322458773) (lf 9445471630853560107016) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241869907) (lf 8781650099156684619868) (lf 6241869907) (lf 6241869907)) (lf 70927023726687)) (node (node (lf 10404369013426501156891) (lf 1080956280149180446) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11658900734477227950108) (lf 8117414146134136815628) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 70925010329693) (lf 3260687)) (node (node (lf 319523) (lf 1112470480947937288) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 108861583835156) (lf 127008023060679) (lf 127008023060679)) (lf 1126030764565946594) (lf 3260747))) (node (node (node (lf 9740205152082650513412) (lf 131954818244680) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719375) (lf 5682236760618164142088) (lf 3288719375) (lf 3288719375)) (node (lf 1810645) (lf 129757271130206) (lf 1810645) (lf 1810645)) (lf 2023655)) (node (node (lf 83418980840616371656237060) (lf 136355549151352) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564823) (lf 999873890375827464) (lf 1564823) (lf 1564823)) (lf 68725718605853) (lf 2105473)) (node (node (lf 1286173) (lf 1080990365681238056) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 81373390077966) (lf 8523358271) (lf 8523358271)) (lf 1053968771944571042) (lf 3490077)) (node (node (lf 125906229436579) (lf 135799081926668) (lf 125906229436579) (lf 125906229436579)) (node (lf 745551) (lf 1062930883168305172) (lf 745551) (lf 745551)) (lf 69826438324271) (lf 3277149))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 125905424130181) (lf 891790799531458574) (lf 125905424130181) (lf 125905424130181)) (node (lf 1486246157188972610) (lf 90170288537626) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132507192090799)) (node (node (lf 110511187435657) (lf 711654512695427100) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524477583) (lf 7305550239107557474312) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443416725) (lf 7305703376888051138596) (lf 16443416725) (lf 16443416725)) (lf 17249018041)) (node (node (lf 117110136283283) (lf 1144052853481914492) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361316282518) (lf 9445723832432693313544) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 12839492374438441861204) (lf 70927023808577)) (node (node (lf 51129237069837) (lf 8265096203806836424750) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575599) (lf 6051225688587089690638) (lf 12953575599) (lf 12953575599)) (lf 7315693605) (lf 3178789))) (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 13288529990) (lf 1384489) (lf 1384489)) (node (lf 15906480269) (lf 990876586591518746) (lf 15906480269) (lf 15906480269)) (lf 140753663541484)) (node (node (lf 10537279629) (lf 783718703803252776) (lf 10537279629) (lf 10537279629)) (node (lf 167130062790696) (lf 9445399573259522048008) (lf 167130062790696) (lf 167130062790696)) (node (lf 14430150857) (lf 8781541988576371720240) (lf 14430150857) (lf 14430150857)) (lf 9372081034554964132026)) (node (node (lf 10671562903) (lf 7379508363183486566428) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 81373255860236) (lf 12416524441) (lf 12416524441)) (lf 8265136760400524181660) (lf 9482770506747171700928)) (node (node (lf 121508719730829) (lf 1144046259633373248) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705601592) (lf 8707601871202370748430) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 127008828350631) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 792726454291169416) (lf 16577839214) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972559) (lf 120958090969136) (lf 14966972559) (lf 14966972559)) (lf 2056371)) (node (node (lf 79724190736521) (lf 900818891184865332) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466515) (lf 129751499767816) (lf 1466515) (lf 1466515)) (node (lf 15101141145) (lf 8781713137456840015942) (lf 15101141145) (lf 15101141145)) (lf 141304224653501)) (node (node (lf 101715094446217) (lf 1080987066340999196) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 120955675049996) (lf 1548349) (lf 1548349)) (lf 122610245099679) (lf 3293449)) (node (node (lf 105014032031887) (lf 1117024664419237990) (lf 105014032031887) (lf 105014032031887)) (node (lf 13758963845) (lf 8781641049076476379150) (lf 13758963845) (lf 13758963845)) (lf 1621361843262521384) (lf 3408193))) (node (node (node (lf 13355786375) (lf 116557897359444) (lf 13355786375) (lf 13355786375)) (node (lf 15906349221) (lf 6051162634893771505672) (lf 15906349221) (lf 15906349221)) (node (lf 981902380739747986) (lf 130855172161606) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980549845)) (node (node (lf 14161207443) (lf 1035937875122503752) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8707655911099364409352) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832853203) (lf 141304358985951)) (node (node (lf 120407194837147) (lf 9297969753449839362088) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091067) (lf 990868890010124300) (lf 16980091067) (lf 16980091067)) (lf 15101321437) (lf 3227925)) (node (node (lf 55528894308389) (lf 1112497968739041288) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575462789254) (lf 130851816718356) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1639378441399517284) (lf 3244369)))) (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 12013748250) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679499) (lf 10335420442) (lf 1679499) (lf 1679499)) (lf 131407411994799)) (node (node (lf 7379454313395251101828) (lf 864776900026302492) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403519221903) (lf 8707502788712033533960) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 891802891542118436) (lf 1761367) (lf 1761367)) (lf 8389615675)) (node (node (lf 99516071190661) (lf 1144046256949018648) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543145) (lf 8781713103371979554824) (lf 4362543145) (lf 4362543145)) (lf 12839492374438441811996) (lf 70926889394241)) (node (node (lf 51131384569877) (lf 1135039059170656302) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325087) (lf 90169483231246) (lf 12819325087) (lf 12819325087)) (lf 16443613413) (lf 3326245))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 974928) (lf 3288670245) (lf 3288670245)) (node (lf 7449747535) (lf 96768029491236) (lf 7449747535) (lf 7449747535)) (lf 958547)) (node (node (lf 1216014783430647814) (lf 900812294115098664) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132503030849681) (lf 693629114774667272) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711950551) (lf 8191345257408394657840) (lf 16711950551) (lf 16711950551)) (lf 70926889492541)) (node (node (lf 14429642899) (lf 9297969746852769595420) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 8191020978444014092300) (lf 1531963) (lf 1531963)) (lf 9298167940976408625308) (lf 9482761497348356702400)) (node (node (lf 990895282651873420) (lf 1117024662405972040) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197728441) (lf 8117360104038119899150) (lf 141300197728441) (lf 141300197728441)) (lf 1108016365720617126) (lf 3424567))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (node (lf 3959808035) (lf 1071955128611618852) (lf 3959808035) (lf 3959808035)) (node (lf 1513262256791076936) (lf 140749300564016) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 9224480056518695862450)) (node (node (lf 79724123619464) (lf 864793392700719162) (lf 79724123619464) (lf 79724123619464)) (node (lf 93089501971846011145191444) (lf 6936714436824497684488) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1008923978503880856) (lf 1071977664975962192) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139104127525053)) (node (node (lf 828746454143238280) (lf 1080989265364287516) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860085) (lf 140746884644876) (lf 68723570860085) (lf 68723570860085)) (lf 8265145767599913156766) (lf 3244301)) (node (node (lf 855771350710796430) (lf 9372081032898448162936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125358017413252) (lf 84672327663636) (lf 125358017413252) (lf 125358017413252)) (lf 893035) (lf 3162439))) (node (node (node (lf 13355901063) (lf 136349106659448) (lf 13355901063) (lf 13355901063)) (node (lf 129754989985956) (lf 630578719991365640) (lf 129754989985956) (lf 129754989985956)) (node (lf 1531287651155091476) (lf 15838576720) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 16443416757)) (node (node (lf 29138736029715) (lf 131956428898400) (lf 29138736029715) (lf 29138736029715)) (node (lf 1515687) (lf 8191201120230085984264) (lf 1515687) (lf 1515687)) (lf 16846151899) (lf 140204578824383)) (node (node (lf 120409073901723) (lf 9298023796645367906344) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980123837) (lf 1152998479011381260) (lf 16980123837) (lf 16980123837)) (lf 140752589668572) (lf 3490073)) (node (node (lf 10773348927598900822020) (lf 639588116323221516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 792714903646765076) (lf 44535120453641) (lf 44535120453641)) (lf 139104396091597) (lf 3391829)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745435815) (lf 12013830180) (lf 11745435815) (lf 11745435815)) (node (lf 1794187) (lf 130852219371546) (lf 1794187) (lf 1794187)) (lf 8855513644349823500462)) (node (node (lf 1155211) (lf 1035913685866692636) (lf 1155211) (lf 1155211)) (node (lf 1071961176731410598) (lf 81372987424776) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134471) (lf 990882084149657636) (lf 14430134471) (lf 14430134471)) (lf 16980599019)) (node (node (lf 7822230220957885309074) (lf 7379454319987958022172) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639513) (lf 78074720927756) (lf 8120639513) (lf 8120639513)) (lf 139103053766869) (lf 141304358969569)) (node (node (lf 103914386186389) (lf 9298167918430513791028) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325151) (lf 9530114062) (lf 17114325151) (lf 17114325151)) (lf 1099008066820260004) (lf 3309867))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 16577691740) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302181903) (lf 120957285662756) (lf 5302181903) (lf 5302181903)) (lf 2007267)) (node (node (lf 96216999387271) (lf 131952670801960) (lf 96216999387271) (lf 96216999387271)) (node (lf 16174686353) (lf 9445426594857286320136) (lf 16174686353) (lf 16174686353)) (node (lf 16711868569) (lf 990900775847329862) (lf 16711868569) (lf 16711868569)) (lf 114852675792889672658419772)) (node (node (lf 7895918115861830975622) (lf 8265006121918684200988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138001528627387) (lf 693631313797922828) (lf 138001528627387) (lf 138001528627387)) (lf 69825498701855) (lf 3293443)) (node (node (lf 52228882915343) (lf 1144046260975550548) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445602264933595545776) (lf 8191246159524894654478) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8121016361) (lf 3506491))) (node (node (node (lf 2617319431) (lf 86871083409438) (lf 2617319431) (lf 2617319431)) (node (lf 163834346553378) (lf 129754385449040) (lf 163834346553378) (lf 163834346553378)) (node (lf 5839167571) (lf 122058407919676) (lf 5839167571) (lf 5839167571)) (lf 8121131061)) (node (node (lf 96766755176584) (lf 1135009370343440442) (lf 96766755176584) (lf 96766755176584)) (node (lf 101716973625493) (lf 8191093033839028895752) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867118911640) (lf 1153043558988234832) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9335178535360133824700)) (node (node (lf 50031738707987) (lf 9298275991627431346204) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723839311901) (lf 792710505600253964) (lf 68723839311901) (lf 68723839311901)) (lf 9371950412022486253726) (lf 3162383)) (node (node (lf 999903581552427150) (lf 806222407751811080) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 98530627489893313900199942) (lf 90169885884436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16846266603) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 837755301926486044) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877964951692) (lf 8781280757807751200776) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14832804051) (lf 129757136912476) (lf 14832804051) (lf 14832804051)) (lf 974935)) (node (node (lf 83417800140907063963435012) (lf 131956697333860) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466535) (lf 8781541966586139164680) (lf 1466535) (lf 1466535)) (lf 9224371956933029675162) (lf 9445881521099733975230)) (node (node (lf 8043618172539944263818) (lf 1080981569588084776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 9445723834631716569100) (lf 1564735) (lf 1564735)) (lf 15772475619) (lf 3277083)) (node (node (lf 125905424130211) (lf 9396215820) (lf 125905424130211) (lf 125905424130211)) (node (lf 13490512009) (lf 9445624759837960749076) (lf 13490512009) (lf 13490512009)) (lf 16980484301) (lf 3539287)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 12617932860) (lf 15503515811) (lf 15503515811)) (node (lf 1941709) (lf 8117360110635189665818) (lf 1941709) (lf 1941709)) (lf 141303419363565)) (node (node (lf 147336437276676) (lf 756691608480841758) (lf 147336437276676) (lf 147336437276676)) (node (lf 35737416622121) (lf 666607517010395144) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430036119) (lf 1153011673150914596) (lf 14430036119) (lf 14430036119)) (lf 17114816731)) (node (node (lf 2080579607) (lf 9150341751067296202780) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 8190993956846249820172) (lf 16711622837) (lf 16711622837)) (lf 123709890928797) (lf 141304224751809)) (node (node (lf 121508719730843) (lf 9298276008120105762874) (lf 121508719730843) (lf 121508719730843)) (node (lf 70922862583857) (lf 130851414065166) (lf 70922862583857) (lf 70922862583857)) (lf 6912794663) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 15838576691) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966972615) (lf 140748495257636) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 7600770206283894702214) (lf 864786795630952494) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 483379) (lf 108860778528776) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 8707854103567829532742) (lf 16711852233) (lf 16711852233)) (lf 141304224719085)) (node (node (lf 1261038683667218440) (lf 8412616103305648078876) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1126004373065261234) (lf 96766418878476) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 105784551419033653416149022) (lf 3383707)) (node (node (lf 10551960982613777399822) (lf 1135039062526099552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620096901296) (lf 990869989521752078) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 8120770601) (lf 3277117))) (node (node (node (lf 4764852231) (lf 98965711314996) (lf 4764852231) (lf 4764852231)) (node (lf 12685025421) (lf 999920071542030428) (lf 12685025421) (lf 12685025421)) (node (lf 14295916691) (lf 13288210502) (lf 14295916691) (lf 14295916691)) (lf 16712114405)) (node (node (lf 10134659219) (lf 1116998270368809024) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 7305703361494888349704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8255152219) (lf 8781713149551467921500) (lf 8255152219) (lf 8255152219)) (lf 115457138711704186634747966)) (node (node (lf 10404369013426366930962) (lf 9298275992726942973982) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11658900736126696718364) (lf 891789697402585100) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 70925010329681) (lf 3293455)) (node (node (lf 11208532131) (lf 12013600776) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520135) (lf 9932767252) (lf 127007083520135) (lf 127007083520135)) (lf 1941613) (lf 3293515))) (node (node (node (lf 79791760605869319544422404) (lf 131956697292900) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449485359) (lf 78074452492296) (lf 7449485359) (lf 7449485359)) (node (lf 16443482325) (lf 130856782774366) (lf 16443482325) (lf 16443482325)) (lf 2023639)) (node (node (lf 86321931657363) (lf 138554572406908) (lf 86321931657363) (lf 86321931657363)) (node (lf 2023615) (lf 1152996279988125704) (lf 2023615) (lf 2023615)) (lf 68725987057749) (lf 70927023841401)) (node (node (lf 15944730714125) (lf 1117024660258488360) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 7305577264003856629774) (lf 8523341883) (lf 8523341883)) (lf 1876069) (lf 3359007)) (node (node (lf 12148088997) (lf 12013649934) (lf 12148088997) (lf 12148088997)) (node (lf 876623) (lf 1071938082557263892) (lf 876623) (lf 876623)) (lf 13503584176538450182222) (lf 3293533))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 1112518859862933518) (lf 12148056197) (lf 12148056197)) (node (lf 1695949) (lf 96767358402586) (lf 1695949) (lf 1695949)) (lf 140203907735783)) (node (node (lf 110512261177481) (lf 756690508969213980) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403519221927) (lf 639585919246123016) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443482325) (lf 792723699739787300) (lf 16443482325) (lf 16443482325)) (lf 1153058410315284664)) (node (node (lf 86321931657349) (lf 1080956279746527256) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543157) (lf 8707863076682223829000) (lf 4362543157) (lf 4362543157)) (lf 12839366271999406669852) (lf 70927023611969)) (node (node (lf 51131384569883) (lf 9298113871936450363438) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575583) (lf 7305604285601620901902) (lf 12953575583) (lf 12953575583)) (lf 15906676963) (lf 3195173))) (node (node (node (lf 1335435) (lf 3260783) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 16577511494) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 1062934181703188506) (lf 1695823) (lf 1695823)) (lf 132507124990128)) (node (node (lf 7526974222789667537028) (lf 810740301567524904) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702697) (lf 84671522357256) (lf 11879702697) (lf 11879702697)) (node (lf 16711868629) (lf 990888681219424304) (lf 16711868629) (lf 16711868629)) (lf 2072701)) (node (node (lf 10268893319) (lf 8264952078723155656732) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 6936642381429482881036) (lf 16711622825) (lf 16711622825)) (lf 9298167940976811344028) (lf 9482770506747171569856)) (node (node (lf 846763051944411276) (lf 1080980472223924296) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705568816) (lf 9445471634152094990350) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 131407143297191) (lf 3391797))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 828755251310133384) (lf 1112485875990003748) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040714383) (lf 122057602613296) (lf 16040714383) (lf 16040714383)) (lf 1859795)) (node (node (lf 97316511015053) (lf 1008905282241953844) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 130851011411976) (lf 1482805) (lf 1482805)) (node (lf 16711950489) (lf 9445795924111591833670) (lf 16711950489) (lf 16711950489)) (lf 141304224522429)) (node (node (lf 10268876937) (lf 9150593952646429409308) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026805) (lf 122055186694156) (lf 35738222026805) (lf 35738222026805)) (lf 140202699612319) (lf 3326217)) (node (node (lf 122606218076303) (lf 1135043461646352504) (lf 122606218076303) (lf 122606218076303)) (node (lf 15369674953) (lf 8707863079980758712334) (lf 15369674953) (lf 15369674953)) (lf 1925227) (lf 3440961))) (node (node (node (lf 10134610055) (lf 125353990381668) (lf 10134610055) (lf 10134610055)) (node (lf 15906152589) (lf 6493884492663606050824) (lf 15906152589) (lf 15906152589)) (node (lf 1744981) (lf 140750776959046) (lf 1744981) (lf 1744981)) (lf 16980549813)) (node (node (lf 14161240211) (lf 131954818285640) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 8781442887394336833544) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16846135515) (lf 141304358887647)) (node (node (lf 120409073885339) (lf 7084387486198430908456) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559221) (lf 999876089399083020) (lf 12953559221) (lf 12953559221)) (lf 141302345490653) (lf 3293461)) (node (node (lf 10773132748219717271556) (lf 98415418146824) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035945575865442438) (lf 738671708118220820) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 200119438647396) (lf 3260753)))) (node (node (node (node (lf 286739) (lf 3539303) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 16577151002) (lf 3154452519) (lf 3154452519)) (node (lf 1794255) (lf 120956614574106) (lf 1794255) (lf 1794255)) (lf 140203773452463)) (node (node (lf 7379454317793297612932) (lf 900805697045331996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 8781289765007005958152) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 8117459195324550135844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8523833435)) (node (node (lf 117110136348821) (lf 6641584557038233780252) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543129) (lf 9445795890026731372552) (lf 4362543129) (lf 4362543129)) (lf 123709890978005) (lf 70926620958785)) (node (node (lf 51131384569869) (lf 9298059832039456702516) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325179) (lf 96766553096206) (lf 17114325179) (lf 17114325179)) (lf 134706081079461) (lf 3162411))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 2751766537) (lf 2023504) (lf 2751766537) (lf 2751766537)) (node (lf 5436465167) (lf 103365099356196) (lf 5436465167) (lf 5436465167)) (lf 111830139851395718072385586)) (node (node (lf 1216014783430770703) (lf 954855489643642920) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879653521) (lf 8117261021547782684680) (lf 11879653521) (lf 11879653521)) (node (lf 15101255833) (lf 8781641067768174051376) (lf 15101255833) (lf 15101255833)) (lf 70926889361469)) (node (node (lf 10671546503) (lf 7084387479601361141788) (lf 10671546503) (lf 10671546503)) (node (lf 4094124059) (lf 9445399575458545303564) (lf 4094124059) (lf 4094124059)) (lf 1826911) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 1135039060915486792) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728433) (lf 7305757407988951777294) (lf 141300197728433) (lf 141300197728433)) (lf 8121016421) (lf 3522871))) (node (node (node (lf 1105927) (lf 3277185) (lf 1105927) (lf 1105927)) (node (lf 163831125229602) (lf 1112497971423395888) (lf 163831125229602) (lf 163831125229602)) (node (lf 184723389923400) (lf 108864268189756) (lf 184723389923400) (lf 184723389923400)) (lf 2007157)) (node (node (lf 792713258540826760) (lf 900822189719748666) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93091568025198314593337380) (lf 7305649318299359805448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867253227672) (lf 1153042459476590672) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9445872513900345131196)) (node (node (lf 1269787) (lf 9150611967044938924060) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 6493992581253686394892) (lf 68723570860061) (lf 68723570860061)) (lf 9371954918371161194654) (lf 3260685)) (node (node (lf 999886538786652302) (lf 630578718045208584) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125358554284164) (lf 6936669407425293664276) (lf 125358554284164) (lf 125358554284164)) (lf 909419) (lf 3211591))) (node (node (node (lf 13356032135) (lf 138548129915004) (lf 13356032135) (lf 13356032135)) (node (lf 129754184581260) (lf 8117197971152999383048) (lf 129754184581260) (lf 129754184581260)) (node (lf 14832804051) (lf 15972810832) (lf 14832804051) (lf 14832804051)) (lf 991351)) (node (node (lf 46730922074131) (lf 1117015862554853472) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515671) (lf 8781496930589865377800) (lf 1515671) (lf 1515671)) (lf 14967070875) (lf 140203773386943)) (node (node (lf 120409073868947) (lf 8265042157312772997160) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058205) (lf 8191345237617185357836) (lf 12685058205) (lf 12685058205)) (lf 6913040483) (lf 3162395)) (node (node (lf 10773348927599102173188) (lf 639588120886624268) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4899528713) (lf 8117414150532183326740) (lf 4899528713) (lf 4899528713)) (lf 16980517101) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 16577232932) (lf 11342766215) (lf 11342766215)) (node (lf 1925259) (lf 140747824168986) (lf 1925259) (lf 1925259)) (lf 9372026984762365821102)) (node (node (lf 1171595) (lf 131951865495580) (lf 1171595) (lf 1171595)) (node (lf 1071953480082833550) (lf 6051198663690790535176) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134423) (lf 999889283538616356) (lf 14430134423) (lf 14430134423)) (lf 16980599003)) (node (node (lf 7822230218758660702340) (lf 8264898035527627112476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 6936615359831718608908) (lf 12953526453) (lf 12953526453)) (lf 121510733455517) (lf 141304358904033)) (node (node (lf 121506572230805) (lf 1080990366486544436) (lf 121506572230805) (lf 121506572230805)) (node (lf 9371810785588751483038) (lf 120955809267726) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1892455) (lf 3326251))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 14898937907) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449862223) (lf 122056797306916) (lf 7449862223) (lf 7449862223)) (lf 2007251)) (node (node (lf 96217938927759) (lf 1116985076229275688) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030800529) (lf 90169080578056) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101239497) (lf 999907975236288582) (lf 15101239497) (lf 15101239497)) (lf 141304224768221)) (node (node (lf 1253401) (lf 1080969474154692636) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 8117261023746805940236) (lf 138001394393243) (lf 138001394393243)) (lf 52232909938719) (lf 3318163)) (node (node (lf 52231030431771) (lf 1144046261109768278) (lf 52231030431771) (lf 52231030431771)) (node (lf 1153027620231151800) (lf 8707754993589701623822) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 8121000009) (lf 3522875))) (node (node (node (lf 4764803079) (lf 92368641548328) (lf 4764803079) (lf 4764803079)) (node (lf 12685025445) (lf 135805658841168) (lf 12685025445) (lf 12685025445)) (node (lf 6107619411) (lf 129754989428796) (lf 6107619411) (lf 6107619411)) (lf 8389566565)) (node (node (lf 1204243) (lf 900825488254632000) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 8707601867903835865096) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 1071986461069115472) (lf 1794139) (lf 1794139)) (lf 9445872510601273245884)) (node (node (lf 10404224882845128286226) (lf 9372062967922403770396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570810909) (lf 8117360102938608271372) (lf 68723570810909) (lf 68723570810909)) (lf 1843297) (lf 3211535)) (node (node (lf 1335331) (lf 1112467182413004808) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 96766955749396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943843) (lf 3195211))) (node (node (node (lf 9740061028098481635332) (lf 864776899690758172) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 9445363544462503018504) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 130856648556636) (lf 121510330785941) (lf 121510330785941)) (lf 2040055)) (node (node (lf 83418980840616371656237074) (lf 1135032460087623780) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466519) (lf 9445624753240890982408) (lf 1466519) (lf 1466519)) (lf 1810525) (lf 9445881518900173848766)) (node (node (lf 8043618171440365453450) (lf 1080987067146305576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 8707863078881247084556) (lf 4362592315) (lf 4362592315)) (lf 15504007331) (lf 3293467)) (node (node (lf 12148056227) (lf 16577036300) (lf 12148056227) (lf 12148056227)) (node (lf 13490512009) (lf 990873288056635412) (lf 13490512009) (lf 13490512009)) (lf 9298240007368016167116) (lf 3178845)))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 16577429564) (lf 15503581351) (lf 15503581351)) (node (lf 1679501) (lf 8117414153830718210074) (lf 1679501) (lf 1679501)) (lf 132507192107185)) (node (node (lf 17985282052) (lf 837756401773658142) (lf 17985282052) (lf 17985282052)) (node (lf 1369129474381430824) (lf 8191020976244990836744) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976533143) (lf 891809488611885104) (lf 122609976533143) (lf 122609976533143)) (lf 17114816699)) (node (node (lf 5838675991) (lf 9297915703657241051164) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 8707502790911056789516) (lf 12953526441) (lf 12953526441)) (lf 139103322218653) (lf 141304224686305)) (node (node (lf 103914386137229) (lf 1080987068756918336) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222010417) (lf 140747018862606) (lf 35738222010417) (lf 35738222010417)) (lf 108203214782563297027211302) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222793) (lf 15839158380) (lf 101716705222793) (lf 101716705222793)) (node (lf 16040714439) (lf 103365904662576) (lf 16040714439) (lf 16040714439)) (lf 2023603)) (node (node (lf 7600842263877932630150) (lf 131953073455150) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482931) (lf 9127460872) (lf 1482931) (lf 1482931)) (node (lf 14295834777) (lf 8781641079862801956934) (lf 14295834777) (lf 14295834777)) (lf 141304224719069)) (node (node (lf 84122774184073) (lf 1080973872201269276) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 103363488743436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 105785658228184424664121374) (lf 3178761)) (node (node (lf 10551960982613777367054) (lf 1144046261780856928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 581699) (lf 999877188910710798) (lf 581699) (lf 581699)) (lf 1621361843396968488) (lf 3309885))) (node (node (node (lf 9597689991) (lf 102264246198330) (lf 9597689991) (lf 9597689991)) (node (lf 15906349233) (lf 5239505895649074839560) (lf 15906349233) (lf 15906349233)) (node (lf 14698602707) (lf 120959567364166) (lf 14698602707) (lf 14698602707)) (lf 16712114389)) (node (node (lf 10403094675) (lf 1135012668878323776) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 792708306576998408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869851) (lf 8781713150650979549278) (lf 6241869851) (lf 6241869851)) (lf 115457138711704186634616894)) (node (node (lf 10404369013426501148690) (lf 6862999535715749363752) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12685107381) (lf 8117459182130410602508) (lf 12685107381) (lf 12685107381)) (lf 70925010313297) (lf 3326223)) (node (node (lf 15235063971) (lf 16577003528) (lf 15235063971) (lf 15235063971)) (node (lf 1035945575865450695) (lf 120956211920916) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1639378441399517284) (lf 3342667))) (node (node (node (lf 9740205152083657170950) (lf 136355549110392) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61026184060943) (lf 6051171642093026263048) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832803989) (lf 140752387571806) (lf 14832803989) (lf 14832803989)) (lf 2039929)) (node (node (lf 99516071190675) (lf 139654084034686) (lf 99516071190675) (lf 99516071190675)) (node (lf 1368215) (lf 8191345235418162102280) (lf 1368215) (lf 1368215)) (lf 53332555767837) (lf 70927023841377)) (node (node (lf 33537051025429) (lf 1144046258022760488) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228243487) (lf 666610815545278478) (lf 4228243487) (lf 4228243487)) (lf 7315693667) (lf 3408159)) (node (node (lf 11342749829) (lf 16577052686) (lf 11342749829) (lf 11342749829)) (node (lf 745539) (lf 8191345242015231868948) (lf 745539) (lf 745539)) (lf 13503516619794991923246) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p30411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101c6e84d9188360da42158c729a8705f46cb4cc582fa36421b4cbf306d210ac217855f173e01ac2038dd118fd2fce1b484291bc2157c6334383805e01ea1b4c41d0706373c20d836917e6107c2148c5f08520ff4611cc631b922d025f9c429189d0da620f8429085a10bc1fe83fb1bc22d042ab8409081a101c1b48b93014205ec0c581851bc615443738bf31a86308a1b4c5570812101c3a88807103a0da42808185198a1b9c2a88b931bc7071c6054cc58bc633121b4cc6518c6102420385570dce152c2a88749107e1dbc3a88807103a178c2f086a70afa2e4c0d981c71816056406b80db17b6120c02583cf096212cc393811306d2045a6f0c41b0852317a3bac8290ee9377e41f876f1bbb0cbc0ad47818c42185a090c15b02ba04843c081be9bb712642a54dcf9b9e0e0a6ecc041011d1ae635c86c10c99375e03283f507c53756149861a9ba708b46994d9d9b3a0e926e8c3f31025373e216842f0aae1024203849907e6152c1f086e700d62e726cac815103a20fc403876f0ea2365227ec4fd013d0e0e20e83829b9b120c0894dc98d6637226e5c48301be012c0894dc9831e178c67980a09b8f1bd43fe4dc5881a269e16282c300551a0e04e84fd99e6178a224c807103a178a1c1c41b083e10a42158449085a10bc1fe83fb0aae101c6e38c6118fa28ec51c8c7b17320fcc03583e107c6125424e85a10b4e37141c1868309aa372430386e30dd2269c326830509fa13fc0a489af127e1b040d84dc9947228ec20f8dc9060a052c19080d50c421caa6e4c41f168e102c20684070522339c30b81c50c42304406a81851b6e051c2be8dbf17c11a0e205840d080e1a1418286e90522339c34186168707107c5a38a391476102c2048467094e120c2408be10c9a00d40c586e3013a1d4c3e087ff0a161a9c35987270d4a31541c183ad0609371e20d8c728d07102c20487190d0a1a0c182864d071a1a926e2cd370c12239a6e1c02f046234c23d0c8070f413706025841b09120f2a6dfc035014636f667985e08deb201c40e4553809a0f3a2a7c553081e153a1afc6790de90cee1b286990d9d0b7e160835f05c20b7c19d8dbb809207dc6dcc0df005536de02083f9079d36d619382489b4f0b046d34db383b233c26d8cb3d030a31126d7c7530b9a1f043efc7df080936b604f8dab889a36a63a987c10fd5369e1c6833a9b4b01ec3a1c8330e85368e3ab8da19082205a198c2bd0661367e17782eb039936763e18d9b9092211a6ccc4e1036a05626cbc0db02b1365604e800302b1364e3e688149b23036c04e81591b1f33e43a44d8d88fe14926c5c7d110661d626c4c801107e1f826c3c43500ba0284422ccfb01551f263e487cb108936160a3808a8f6321243d84d838132025c04a8b47166206d458a4d81830a2a9a438c86110da1c144384d658cee35926bfc4990a9935f6237864c9af7190c3684d798cee0c9c6b24d77872618526bac2f905d60922343c677064e1a1a69cc6770d0d1e061738d390f012cde0c68b3686870e3c1a14d738cf21a4c3784d718cf61ea21a1c09905821a7c1a147c78f8e20f641d88388e771cec41e42e5857e0b926b7c7a7106d074e23f8118839f073c17d81d297df06045984bcf979e06145f74d6d865e30426b5c5ef0da535a633b8661063a1a1a3b5c8430ed51fc63f887688f5315c42d547a790861e9a39ec73d0f520b9a6b3c1391a0f0b9c68387689acb196c3434d638d2619323b6c18517bd1cee39d876c9ac30b0433c869f0c99357e15f82de85c70afc1714d5d828e023a6adc097150a09ec56e4d59812e02540684d578b9a178a3f8c8490fe10a6634986f2852f0a5c17c82988447077411146d789d205ca16ec2bf05b91b4e36b86330da5355648989610696259a6a9c2c10d320d026a8c6630daa353e32085949a9b0b0419d4d4b8cca1b521d3c379074e35261738d070f850ef633d821d0aee16a21dcc3bd05d60ee26a3c2eb05f2091a6a2c9a1138e1c044e44d4381be05ca6a0c325049134fe04a8043014d34f61d883ab0609204e24c83e08e6f1cdc4094d3b863e09241dac2f90769339621180430342029a3ccc04719c90a0e14182e70f3234e641d87ac849708642d64245848a0bb41254d37812e02fa69ac21f0ae216a2699c0371a63027c697c2a11a5b1d2c420879c9a57025c05e80bf011a022c0988391064a33aa689c3ef1a2534a641f878e9a4f1424692c74f1a4720a43fd421b8ba2086c00e81e10b56164430883d10bee1a74332845b0c99086e10e821b0c293486331864c9a3f00cc117807a8f2b1cdc3ca4d1d8ba210623c5c8070f15346e275864c8f2321043c84d1984fe02b268bc0ad19eb33d43c84d1589de1062678c03719e2027a689c05700f534462e7827d04a1343e192824287770c841dd47f38c5e1fcc686c843105d1f3641f87cc9a171e1c42087409a1317342f04d0790921ea2682c23b0119340e3c7883f0e91340602e80ac99ff02b467ec3fd04a133ee3a48755907e1d5267cc83f0edd33de3b88cf590821d5a679c81d100e1d42678c1eb19df1d343c4c8330f11041e2c285e081fb03f4083802a99db110c30c4ceb8cf608641824ce9871e1a7c19f4ce7888e030a102c1f5040a00aa672c41f079927164e285b112f9338e10c85a899c302940d841ff882e07c60f881ff0055) (ReplayFast.packedGroup 6 0x386670c84310866334a717cb4303063032709c7950eed1ebe17387cb0f5d1dc642087709c0b31a40c38c0c9b2b025c27781c71b29380659f8c53030a30226f7c7410e9721043a54deb840209126efc04d0799377601787a89b2f02646f54ce9858233a26cac173004202f26c6c69d06bd30ae35985e2975f00bc118809f1a5a0a925c3cd2d05452df6002825092b31ba41488616905f0e1c41781d4867f0b041c6833e92a7254c0c781871661254e5a28183181d1ef61fe83fb0d661ef2423c6410bb216ac30d483991c2236438188dc905f0bbc1d947a38f821e8a40ec02f01421d2c42087410f51205e22c864c8ff715946c647bd96fa178a3d4c2311a2504863d48429024231423b7c82f0c5d04863d48431085231ac3d48121085231b2370c15d001e0952327c0430326037c08c4227865e30aa090c81d0f5210d421483fd07f631a45ca86b30bc6205440b881b107e2104414876f0e821ef43fd81210366071c60681871bb904863d48429086a2e5440e8c69170e0254213822702420d64196832f181a13bc0ba81790042029405e422782f6061c0c68c0d1bd62f72090c7a9085210cc63783a118e21b9c1cd839f145a20746348b870862109c1fd850b0a12119c2ab855109de13b409085611016202441d88491072211c370895912a61c6436a89570c9e1a02090c429181a0e6c1cf8427086a2e546fa8abf00ae28a4516843107f606ac021832f06b604840ae82c7044e035c0018e13022d2e1e3d48429103a0ff46368c691b922d0a40ec7a9086210a463585650f5210d42148baf172a10c42148c6b085231b4271881d0852109c1fe8c710d5a0e842f1881710362104414879d0f7a2e1c0e38c0d0852108c700817b02fe14942448bdc970f37d45c38abe903b10d42148e2f172a10a404b83fd18da31c45a186ad0bc620744038751014205ec0c18189181a37bc5ee4baf8f5210a463687a9086a10a47028d95172a10c42148c6b07fa178c40a883f0ede10cc214842718de2ebc0d981c7181a377c5ee817f1b2d36563d48435085238bc5ca87a907fa38142f18e310852109c5d781b3038e2d0c60681831b2938c6219842918dd38be214843118d538163d4843508522e543d4841b0d4e10cc218842918d60a6c2138e0518dd38b62838e2b8ff21f8a712c81710821f8a702c097175e072c71247a98f52313a3b1c41b1c090206420876280ff0204000807e9c0b38142914e29890e11d47104e2788f6148a70fc39506bd381624384751c451d9641987649bff036c0ae4ded842a0a5219ec2c106791ea63d48c5c976f017c0628d368f531ea45db8c630d66317a611c6e71bd92ede2158bb718c12eee02f803b018a02325dbcc23084610b421787a90d4e109c2718dff176e2ee43568bbb0ace2ebc37385290a46152c0cd8131039a0e1c7024dff885a308c3d486a71bfe072c70f8423012a0a6c2138c6518ce389627185670dce148c2a5867d08b2129c23e872707660ba4711c4191c4317642eb864c9bff1ea46ff8e1f8d5a318a6ffc4271bfe2ebc6334dff885a31926f1c3f11bfd308e6f183fd1846317a70dc34904a5381625387269bc7378c70d4df780820fe41e64de398ba318c217841b0f521ab45c98df71682319c6f18dfd0ace38143a44e1d841a0b541824e1b98ba10ac6304e198fda32ec21b8cb68fdb10b42158cc28ed71dac3f64e178dce185a70ac6990679384e09b80768f7721043dd4e1186420eca707c55b0a1136561fd8d949c1b0b5408b4e0b9a522052704c1450609365e1fd8d969c0f119c28547a98f5231726f7c1c71bdd380e40d835910521ef2700c32f06b11d4e3e087528f531ea42178b929bfb060c0504de988f614923d4c7a9189d377e27184230342159c6c647a9885631846fe87a91c0206cc1fd8de91bc6377c40a84e3084620fc3b7832f02b615940bd817f1c051e3e3c7883f0f3537f63d481b3084e0fec6f48abd1bc6205402f883f0f1e37f469b80c51682060c6ca47f990821fe26efc7a903660fec6f48de318be20540c38dde9c0b20fc3b784e303660fec6f1832f02be056c06d817b1c0736345ed4e0198c637c45a047a9885e2e4c3d48c4e9bff08c403d4b7d9036348c28447a9885a2df4215842718ce37a46308c650dce205440d883f10521e3c3fd87a91bdb15a42a847a9884e10ac630842d18ca1b9c6f68c5f144e025c1fd8409082613bc60581870a16119c6fe80c30c36005c03487a907a137f61fe8277065e094a6fdc4e30aa137e602f80d4975f138c3738bae9bef10ac216842707fa319c6308c6518461b9c62f8ded89c62ebe2b3855096fb10bc5c98b7d07fa318c2f188171082109c5d78df51bda2ba26fac09500be031405e4ded812a1e7421383a1054609dc06080c515792ebe62783fd18c6178c40b88410f3a0e845c3c23105492df61fe8c630bc620744038751085e37b458c8baf1ba202846e48183006a05ec5d98b8716fa37ce04c8dee9bdb0ff463185e3102e21043ce84271bd937be06f86d69bdb025c6f7805f1bda030a6f8c02f1ba137be04b829b01aa03046f6c27705460e846274deb81be13bc0b94de987fa178c6314de7805e027a6f2c2a51bc31e843f44dd187fa13f26e7c67d0cf215526c8c67d0cf2152a324c2f50c9216a25f9c23d011d0da620d8369085e2e5c6c88bf300d6)) (q (ReplayFast.packedGroup 6 0x8c1064f559c4234527a9c14902820c127a8ccf5015d357601e8d5c92b3065c4ac4f4f807e022c047823b01a13d3609f83049e9701bc1824f498926119267dc0ab19f602727a3c5d11a2b026468a4f458a5605dc7a1c38d0fdd3d062c88e609e7f08bc6894f3d80a201e279dc55b0a0933fe13d81d919fd3ce63ca873481db07640f380ed0e653cde2e88e569e6b06d44034f33887206d40574f31822219b40894db3845a36ca797c5d50ba61932796c111022619b46af4f2b89ae142a794c66b05c93c9e06d817d1b313c962cb86149e471a9c2824e918b9e07647484f218b9e379c3a987de9e3f38c432685d5083124762db891c9e3b1f544014f1b883a106278cc5cf0fa937360258dcc9bbf10746ef4f0788723c1a78bc4951e2b03842324ddf8b22377a08dc2cd1b16340208ac11b00360452789c22b1e23379c6f783828bd3002c67843c7883a161c2c683c71c6214ac2f484189e1f13c43264f0d884217dc785c6c91c6210626eecf0b1bb93c26784809c9e1737bc6f34f098e9a1d0c03c4f07836a02aa782c04d0b223942781c4471be93c06401853c9dff0f341e584190b0e163422d84ed0c993b360208ecc9dfb0fe40454efb80160b3277cc6c30bed20c63a887490f2a1d544184ef7801602b277ac41d07ea164469a4ef3806e07640518ef19a063442777c8291ddb1d5c3a580a08e5f1cbc775c74901453ba6026859107a13b9e1f483cc9dcb3b6c1e446938e5a1cac34986f89dc715c42d44ee199fa34aa6cac43b1b2939c62198e709dbf120c1e84e9588763a5276ec5d50ba63b6e23884810c993b663a9809c9daf127409a4ed58082120c7214ed38cca1b42768c04302313b3e22e80e89d9b0fd4032808a9d971e541284ec98afa3b1e1f987989d8b1b9c2a54ec381b606040ac433f8d460cfa760c12b025e00aa75fc75501553af635385e49c9f011c2118e4e9d771aac2f34eb98042022a75bc1d904a134562218d149d6b15f41e64eb387963ac633485949d5f00e40f780f90afa119c1e84ead80ca00aa755c6ab0bc53aa625483e09d4f12641ef4ea58afa07aa751c27b1d461d5c0564ea38f22173413d87d50026094239cc5cd03b21ce43ef4ea18b9a1f5274fc1130cd6082418d8d5e9a2f09ec68b88489d3b1cc440a4e999d32094274dc06101113a663cb87de9d2f107c02380a69d2b014468c4e93830a0282748c28104a13a3e3a480a09d1b1104035827701853a2e0ee802a9d1311e43264e87831600d40514e8580960f42741c4030a113a062c585930c9935266a483a49cff19742b885949cfb20ac2ff4e7b8082019473cc3f5011939d667c84df1cea056273bc4670a0d39d600887309ce7137c6ff4e718b360b32737c2cd1cdb17fc735c82b0fa539a636c85fc9ccf0cb412a4e6581be05ca731c02f0139398620d804b09120f4272fc5cd0e61390627088069c7b01440554e19851a030270ac43f07c136560288281015934ae02880ac998b110403580c292b3037c089484f813e000405648498b9a09ec12948478d3e0e3c19e484384fe3402420c1b51b320024055483f8b9209fc300483b846e08fc1824833888201ac05e4831815a002c128482984f63402410c27b0159086e207821a9027017c695480d8c76211a403c035198920062148e408edb10a471e40938852024a36fc44712b11a060be876c8ceb10f4409459f8ce6167a247c675091d19be3378680892319d424846dd8ce21b7a1ecc6710db90f5e1df83d8859b0efc1eb42bb85760b32167c2bb059d0b4615d82d087ab0efc1ea47ef858238523e5c7cb1c311fb62228d948f9710a43f647b78f961eda3c1c7cb0f050b9e41d82e68f8320ec3f747398f821ce23cbc7c10f2d1e363e0878c8ef31f043bc475f8f821d7a3eac8410fa9005642080148f0f21043c3477b901a1dea3b7c8430edd1ece42187b28efb21243be47bf900e1efa3eec829109d1cce41987328fa320cc3e84731907e1cc2397c83f0e5d1f6e41f88208fb320fc400462f906218ba202c7db08091f5e3ec84048fab1f5c20247ad8fba1012398c7d508090b9e3d682e6802b1cc400a47398e72005239ac73500291cce39980148e5f1cbc00a4e5d8132025c0e74d01886a340269ac04107990a6633c82988daf026436b4ce78cf634d2125c67b049505d604c817482e302640b84177813205da0bcc09902f102ee04b80ba99c7025c67340c3812e030a378c6790de10d0616083408df319e437c46f38cf21bca0b9c09902e51bde33c86f681d30b1407442e1857e0b822d5c67b0b55192633d8ce28b5319ec2d445ad8cf616b20f0c2c303c1030604b80c0817b025c05e40a7812a029a250c67d094102fe22380be8c7f18fc3244ce5812a3392402c8291009396e026841b090e39662c983d09caf10fc20c4e3189ce38c272ac3f31b8137a620d8de89aff10f46bf4e53850a0c12415c8071055394620d8e4f88f60f42726c5cd1b7d392e36d86009c93111c14686149c8f16142f34e458082106c23d8e4387f20f2a030c06100c60c12720c02f1c811d1e3e087469c83024c3f18e3f8e96027271ec3eb089d024e1f6844e8123024400b80929c77198c3674e39883611ec02683ca9c6f1acc2844e3580ae0e0a686c5690e551eae173862f1a1a1eaa05fc09700d20a3c05f4e3383820c12718c4e50c99) (ReplayFast.packedGroup 6 0x574007903ca18300ec20f8e42a17f136471b500b99f234a40ad824f0366402a85ec5cd08a2416671285e0a08b2edc7de904487ab1f343aa805d07aa02ac2469058a177015c1664ed98b0e163471885228fff142476c87fea0a7039c2324fff87e619d2316d053014111b62108ffe88d311b431684689e970c2c337406d80da3d2a85cc41f079542de01a809d1b5241b2808c19b202142d617f8248a167020c192814ca16321043a450af8312315a6b3c4e3087a152a189c3131acd42b60c18840a157011c1e850a9828e1352853c0550e794296014801d022d428e3f3844ca143315c1d08c489b5736ac04e509f80d611041f0509d86420eda84dc899112616e444350998076029a84bc3f3079135be00b8f5685a335bc16850959a52093a849c41b07a14246014820ca11f10d41ea508d885e1132845c1b51c79422620d83c8a10f068c08a46538ca619ba842ce81210701341e8508180a23afc03d41d3857e0b140e9507381b600d4839815ca0ff10bc0564ed1857e0b14768507d8d8e149a83dc7e1089d210667c87550872210283cc74b0fc6113a83bc22d059607ba83ac12d005541ce3ba874f01450e9e33d86790c350a7614e820f074d24c6217844e924f249c498834d129141c6118822d15ad41be20984090c3a17da836c429089d41ae209840f20d319ec33c8610a0cf014403d506580da0f8a831c3f100a2409a830c04902213fde15181210f423fda82fc2a31fce34026ccccf71b313f5e024811502260afc7eb505d80c2023a1edc4a107b6135282dc5c9085a1cc2422c05110891e0637387808a8306cc2468540a0b306cc2a65057830a137c0ac505583163a1c829cd250a0d414624e8ceaa09f136421587d4a09b129c1f0452d80ba0b32293c527081214b2825c391052941260318292a08f022c04682151a1d4116045808d042a3e12821c6db0a7d0f5602e83d4a08301044094ec389be3b0a81fcda908a140f62e682548daf015c1ea4365804213a40cd81770dae14a41c683650fdd40ee045808d024a20ea81cc4471a6d40de2238bb6a06b0fdc04784b507c140ce3049031843e16a234bc4ef02e91a5634a869708313d6e02583f31eb540be13e8252a05b106c20c4ff5806e16147fa46918d220cc2815c06b088234da345c68b07b140a603283e1095e022a39dc65302721cec33747c78e160c4433787c70749409e217844f0ebe02b2707c4d91c1d409627184430831408e71886bb0a45408601b809ea03f0ff42f0501d885a113a7dfc3bf1f7d406e3af8d00a03315642254ced8dce33b280bc0571ce240567fe80929fff15ac7ff501385021d5c68042118e6220542f141db83b608441284fa59f4a39927a2cf4502e540462748524a01f019c69e4e8989163a22806c4ef03263992762c4431d893afe75f873e9ccf1e443a585cd0faa027c26b80051cce05da0a8c7910e9617343ea80a1013e054400282548e5f0764397500b84ee0302804c5d50ba635f62438d7c8ebf1d7c3f5500781b6137c39c50058b9a16142f08fd90f1b1e3440f4fbf9ce217247df50038066400679f876d0e8f1d1c3f54fe98b9a3fa22a7c6e70a9d3fa602b84290eda1f8c3f087e51b421f343a185e11fd20b327ffc6c30a453ff63e887e49ff738943b64f159e2a38827fcc5cd0bc21bd47fbc7e9089d3fd62f08cf3013d3fce0178ff18eda3fbe6d4809e9fdb1db43f18da11a113fae01a809e9fd316c46894fe78eaa1e6a5f9c14517e53f9613d87551a5234647f1c00b1f6d3f8610481149fbf174430b4fdd8ebe1f7a6cbc1c71b2d193e023864e9fb71e1c7ecc1d903d53f461178fd09faf03741824e7d9cfa1eb27eac2770c291ede13b87b69fa715f47e24fd18066161479f8fcf9a1607aa7d8c5cd0fbe1de43cb8fb09f9b0a440604f1988663c627e5c1c901793f262b8864c9f633ec40ac4fc789da13ac7cf4fc58b9a3a742f04fc38e8e1f7a7e0c05d086a02aa7dfc7d10fad3a7e24e83e08ff7138c0d087fa8c9f037c74f864e9f2b120c7ca4fbd9bea0e445db4fbb887e388a7dcc27f015d3ede2e682509f6b05dc7a1817290270fdc220806507c6204c1f04fb380ca0fdc33a4fb1801e094268cc43b1a313ebe211819b014d3eb613f8d010eb21f447384fab850234027d4c57507cd3e9e24c85a907cd1a7e29485250cca1a54326438f8d3e0e3c3794fa5871a05da7d1c4f309e23e7a7d0c5d71db53dae20f8095018e071c27780bd0182106401082891ed605e27cfc5870b1a193270cc0c71c313e7639f87cd1ce13e6e7488cf51a013e66415875c9e031dc47804f9788f63e561f983ca9f2708742bb81e09f230fd46e04f8f807a12247308113023219ac0a28d5e9f1b15942914f8b8afa33c27c4c1b31cc93e1e2e485e09eeb010420e8d350796161c76e8f751db53e160a5814306093e0e33185949f0310dc3984e53817a394c69b4f7f872a186a7bec28f05220c127bdc00b1a213de60e481cb0609394e1c88e529eef00fc02f80c91a093dd627984189ee709dc69b4f71832e3dbe06f81769edb10640bb8f6b8d420cf27b4c7410e96398a3dbc1b3018507ee0fd802a8c5f0cc43db862e9ecf0bac0e84e0d8ad6148a0a4c1491c193d962e782509ec7019c03483049c6707147194f619e5e10627afc41d1da93d760258f5b883a3d6624183ca9eaf))) (q (q (ReplayFast.packedGroup 6 0x46fe0348e52a37b0a2406051bb8cf619f403583e6a37346e40c7818b17b146e6629818917bd2a4e0c18189152546de26f84d9156146d6216842b19b546ce216842915e946c62ac855f161546be214842b15e546b6564855f158146ae216842918c946a62a18549099d469e03381c9093603740a08134a34b15642af8c7ea34719ec1f34f6583b23d9278fc4211e3d468621085f70826148a7c0c4d90b9e3e028adc74d0e861d243e6843122b638d28cfc2c5058205da8cec12b024a41828cdcc352333061460251978aba11328cac0210179464e06f819500920b6408c4f0f89e63c3a8c8c74b231f1f8c86347eb8f2e1faa8c6d03f0139462e06f81789abf19ac6af5189a0ee0f9a8c3c31f19d544c60278f72a0ef19f409883049c9710dc72546ff8aae114a2fdc3fd0bf5094e37f8252861b00e483b429d861a0a72397c0370e5d213e217884e9ea30a047a84d8f830a363a188c70b06210d962118364a06b019481a4f3589c23cd2839c17d20e51cee18a873aa02f0fc480b502987ee40a2327c64f21553e9e21e8fa69ed711147b5401180260042868c03d21a11a4618591308a5b10d4296437d86fa1a427a4c4eb1e9138662238e188ff7108c3fd4f9580963e52739c1811ce5461622281cb0726030a85cc047217142ae20f90aa920b173c12a490399ee057a470c90311c21c2c482518389d2395a3d8c7b11d214606353852aa2ff1b348b5517d89b214f22fdc4d90ab217ec863917b9b1214fa821c55b208535de6bb8610a2f3037c874802a8c9315c4324517787ee35728bac55f08a145ce35385e69eb3012c7ac4df3832e37ca8b8c3f51a691ec63ca87b0a2df139c7cf516d845a079a85dc42907da42ea7c6c4e31f1945ae274819d0a5545a626c90549f5b01747d64d05807e34128b3c27f1a6545967c2808e9ef73dec68c5163887a10628b0c7e10eaa1f8c3c8827b1fc620823e1c7890f250e9685387c30749457e75087e2a2bb37bc03f40ff81fe00aa80cc42b2031456e2d890baa2b3031c81c51578326365a8aac57d2179454e82c8092a2a30fc447351438066450a8a7c03304563e728a6c2a10f121e7a287c4750a1e388a8a5c06b1ffd45261df84d908621cc28a3c61508220e542ec854306bd3efe1f78fbea28b15f41e45143845e401276fc04b1dbd450626c850aa147141c2158d2321453ba620e8ee8a27f01041fa83caa02308bc1f8803321b93e5e20d8f96867f108c808416d82da0cfa89ec22b00a200cc89a807aa277011c23d90b8a27305d40bc80df036144de21c80aaa26b1cfc3aa87410f2233fa67ec27b19fa2082899c4d91f01446e1f58e708c330fbc738461380be032481c44118c32104430950bf8ab2416c3fb90be9d17037c0b84e0180de3a2a6b6c0991ad9254e60481b518a921f604c809510cf254c70047c98212446a329c3150ca51e963d28095012e034443347b18ea2027a09cc11f02711e9643382b510f91ad63d887a48d1b1e2c39a4311862219441a4868d074a1f2435a51318caa0b3a897c099012e44b65c8832f170544ae3878f4b8caa3d2a88ec099223944a63468330a24f0e4c37b50078716185a75aceb51fb121164228e628f8b00e4803425386f61e9c3e283a482bb34a467c8253049e100c007815c9ea310ec7a88e90a1d710ec87551258ebe3cca677ccef03d91f1e32887c6a19f1ae43934d8f89be433c6c780a0a2471b1c2945121805e01447b4cf6900f5447e1f783d485cf016402d82e69dc30e1c1db4d078e921d543a887951dc104f6683813c85c30c74170511d8716353288dc099012a069a88cc00d015939360c58e4c9a5b0a8c69680a29b0b00f46c251178cba1a1a86cc4df065e4364709902ea22b0dac1dc511384f6406a388c3a10d5e1c42888c5570aa1406e80d876ca21f0a8418682a2a21b063c050510b83b234421c1c42f00a208c41c150a780a6429a884c06b0055441e24e91058b4e0c12881c1931a7d43f674a827f21f941ee410875520f5422e21c908aa20309ec87fc82121fb3f9c15050fb9c42409287cc3f1089d402e26f832f21b2003c805435987420d62817c5cf205d3e7602b83ed1f3943de220806b10660f840d9848d0a793e767ce8092a1eb035481550f384f60a8218dc31b05b92fce01f8bf2a19301ac3f490c91056100c2fe4ea7887a3a9a875d0eb0159359e24c8d66a1e3017473850ef851a031c8154e2b89be4362189ce2b0a11083e695820f00a202ac0178079023a0dfc18950ed851a40aa75fcebf00f140e61469038a1d71d744158600a1d3008c1de83e29e7f00cc79f4e6d886639b485d50e78bfe20b63cb882ca1cb01941f150e39d22340c74350e19fde113a86fc2cb119543762178051089e3e763a3807a87070fc42278747070534be32086f28eef015c1f78f9d1a25100669780a086b31abc1ac43ff89be201a008c3ff0022100486c832f0eee436e3ca8254a1b30cbc0c3815ca1af108c0cd9098a1ab0c6416e50d3832a365a868c0dd027e045a867c18502b1349669280a0a19b111405e50cba07e3a1a864c4410fd21f8441587d90a7e14ec0d9848d01860f9c13b85970c05431e2ac842b08a10da6227836908a5431602083cea1871acc2e48682909b111c03585a107c51dd6216845087ab10d41ea46dd909a1b72202c5cd065e10143d687750f2a) (ReplayFast.packedGroup 6 0x17fc41188250f221f4477d8fb68c2715f4730424b81be399a064c6130496291412591bb144e3ad4064824b0cf6166c1f583f911c93ad6517824a9ca720547c3424b80be025c95b805f019240ec12542a783263a5a125ce530496184c1538b4a9a8713847808d429ca7092c3098c3b0496184c5f28613049600dc020805f01920fe4722808d011631dc112823f02863a1c7298751080e1e2c75a52bd8afa3f6295dc5cd0b0a4164225424b84964ae604b805f256f01044d352b5806e4382959c1830bb5092e125805f019240ee1fc8d848bb700dc051424b854e092a158c5730bb618cc2ca42a78192097474b805f07f239145dd81ab047e08dc1538e330175092e95980c920822d0481d805f01924104020861307d6166c1fc808d04960ac2959c0c92082010402f92b7256a34dc05d844503662f6c6308e412566302a158c2b113554ade958903b9686017c06492b5017606cc69b844500822f7463583f9207607147208c0ca56b032402f8285051242de02083f9216d439e2e790e71ec94ace0e283f920754ac61f5842d255f438400092ada0da3ff473850b79f0a022a494c3eb216d07964a6891b03ca24a2482c1d912094aae16581ec99df06241658cef01454aa67128f869f9711147e5529d8ab22d1a94dc42d08562de218dc31b0121307e0be8c1e9af718dc6bd4bd38cfa133a5e7cbcf0306063c5e940b9881e02e40bc45fd905617f2555c12503a1252649a89490e02252a54cd29d18a12a4e81f809e88ef4a6c5cb411388ee0384089415b95262aac0be8a9882af055c0ad800f254f100c12a50afa15e2f8a237c46f08c94a962718d7e846708e41198304912b221c2d88894a547315c0c78c74924b0b2c49252a1892e119294fc185108146c603283f7011e1a1c26a4b05a3622bfc2ae8b04a53b316c2ae8c54a537063c5c852998d5e383a5e4c42d17914a5e63a818518250d861b08118a52b051c8eb528f828e044274dc13f1d3536066c08ac0a2ef01948bb43898712185a8e3d1c718a10a1e143928ea4b30b1492c5293832a3992948c445038e02f2947c28b06094a36353927c9c3b012490a802300ce38727a1cdf31ee23d0c8ef528b8ad23b12944c0df02914a1e197903d001e055a477c125029920e636c88390e0a1c1c477528589ea1062941c4390e614a063559222a4ff01941f2527d8b92177a75fc0511d7d49ee33c8410a4f32e240be8b7e803b00a400e8118a4ef10bc498875f015d300e0c4818f18051416201850495db13645764f3d8d5a06243414def9bce37bc79e4d0580ca341293ac6770cf21caa939c42f21c1441e21f872d0e521a14374806d07c2441c1f15271850220c6418809ea4df3c3c0bc4ef7813e1d443a487950eaa3bdc7db47ef8fde211c39450c3831e430a936c28b0dd21042935c32f030605747754e1f9cae185c81284e71c3d19c633886730bf9475e16c91d6a3bf065c8ef5269885a43828aec22b22ba40826ced10f1b3a0a8a933c23d19d548b606e922ca4cb09dc6e15263831649863558682829301240a4525f84621dda92ece331989496e0ef802aa4b30afc08b454f8ad2153a92bc5b9129916b610f85ac85a70b4c1955251885a494266fc42b19bd3fbe7f7906ca09701ac22083e32056087c825502f865e40ba92ac00f1d31494e24282db022d49462e485fe9b8f371c2f3473b823a1cea927c48d036645f2926c2d50229492e712844aa4931f8c22552478d66179a922c27d0b9e076474c4e7d8b3609f42e78e7ca4871acc0c38508a2bf457c22752418d4e1c9a91fce250bcd48f626f8404a47708bc7ec5239874231c291bc5c908661cc291ac3890ded48ae239922aa1f71afc87d500b830e402a919c6a1068148c62d383e6a45f05fc6ff522d81be0742915c0e11e9148a62498ec4a2af455c55352278ab22b0a701c3a11c05489635992238b92178a910c6eb0d49487e21181a10a5548060278d369edf064c7b74145828a480290ec4df20b5486e13b91fca43334a47db50bf89b242fa90bc7911f6d485615f82c30419484e2e6904ea42317348a4520f834a09b2686c6e71a1937866f082a0a41b16e447d520b8b364742904c23d046a0c12903c19502ed48162be8d08a4070494182520185aa41828ffc1c7168d260e13e898282d304ac0b451fd8b9a3ada8fdc82b23a147e626f818708090a561c58294a3a3173c8e851f783663a32843c2d9210d44161f083e317e6127c88251f5839647ce1488cc4a3e347c46628387072a1c9a8f8c393070a1c9a8ddc441237547be37a8d08a32b11140e3919502f147b613b902aa3d717347ec91e98f1a17928f3c27d0c01380e3568e030bc5479600780f8a0fb06742b5907ca3c7159421184e3034a1492888c5c90fc6208c3ba86010db244428f0c4230336477e274852aa3bb36843ce51db8db626928ecc0df0326044a8ebc0df032a41828eac4e902e947262b591c8a3a71a7c20c504b9066412c81551d184fa17fa0b4c38d02d20742822c05f018a00ec82251cf83263a2a8c1c423230547368e485250d9638c28e5d1c90d7e38c28e4c5290a4e11f47184f7189d23dc28e3c18917b91a0604b805f007e269a105c6810416062c607420b8d022f320fdc20b03f547162a283e6a387063c634518b8362462c0d64fcb80ce3f2a8e0c02102f12bde57b855d15e5)) (q (ReplayFast.packedGroup 6 0x17c2e088bb04d201c49698a3f144627f441491ef0eb9090650a82e905ea01c414d8241233e0bcc4ee822b00663e74511806b01a60a4c45e89fc919b08c47ce48c3918623341a688de93d727ac1158a4c917b09ec45248bba33e01c445d88bd25a2285245ec2670b9a28fa45dca1d00e20a6c17982e90766467c02792d5142a099c51f92d713ba4b64511806b13fa034c21789fd05360bd417982bf0526345c13d88bd068e22ea96cc04705360bd417482c3057e454c2be824904194b5e038868113fa17048898a22a5ab467c03892d1a5a227742e0805f1446444c4fe52d1a33e00cc1f892d0a5a715f41fc8798a5a301c41158f9d21ba288c03589fc9da3122476852cf8806142a966c34d20793ce679c903ca5571f8c3b645c1812a170292cc6f50bc1467e04a8047134d437e24190b89e1300bc1f890e094670ebc36a498f83b2242601c92aa8c8b09740d545c180763ab21a7c7e10ee90bde0238f9680e3170450c834f00e2098451f4071812a011c4d382f505ee3c2403883f30f3215f420f8f9514123c2417b82e9029a011c7cb89dd006228cc2ee86450c720afc12e8259143a1b5450a86b3059647ac4848075131d3c2620f85dd0c8a18e415f80cb1c8a3b5412c8a331412285412e8a1d0daa19fe35990de869f17044fe8a1913e619fc0208f09147e0d3c1f58a2300ca3ab47d98dc5013228e47ca8a0d1e6a2822784c3f9083a377c7ae8d35142a28242be803703b233bc12f8a1c869f010416182bf12621f8c3a58da10f22408450a823b041a49cc12b857d000a028450e85e7069e40f233fc9dd07e227cc4ee85c113fa00bc93945c1943203244ee85c104b2098450a9143147d170606489dd057e0b144f9802f0b82005c027806b14460fb433f8a0909063c2492c467fa33e20022e0c9f30192277404b82c3058a00ac025804d141228548cf8e630e9a1d0c2e08f3f144517064f980c913ba025c16182c5005611041f98fff07c60fc451c842b0b2e0fcc4ee804b1412467c73187510e6e013450a82f705d205346d585570ab228cc23d908909aa15f433f822f0b81467e0bd818b02fa28cc8cf8a0c9e13046409b817b1e114b162108f36a5871acc478523d87e236aa8cac28d088e174430f86149b5700d46d54ead85860b147564ed183423b4249cc4ef232924be49c834d125d481e01e814724b1467e274919e99e733cc7c34aed95da2baa8e6c00d20b53af62be8ebd0a451fde40a87f70bc2141c8bcc57d08ce0f3a19bc0df066e481a8abc2a919890ab615688329eef11041f9806b0096025c8bc42ad855a3312780c04d1f2d3ad62ba85a891cb00bc1f8926886bb125423740d981920efc06c835d018e339412e826111ca2afc5608abb158a1acc91188151f0248748ab8ac291cb0d7406c80c704c209746728433077e096420f8e97054e05ec75a88e51dbe15f48e64eb598ae31d461c8f77182523966348c51247a30321aec0c906ba3c023e7c5911dbd0d76967901701b2025c5158a2f0f9e31441ae8c6d12524b0c3bb8c3286bb28bc51588e51d6a30cc966835d18d11f3e30c87cf0f0e00bc06c92c518da107476f857d0b2248ec61952c5805e23948618c33258a31a2967c6190fa21f940498b42a59b136426f8c6b21a63032940d21d0fc149263a980a0a39b17248a94f778b9e3dda3e9c0df035917f62fe87d29c7f0fa47ae4929883a068c3668dc1091239841e38905881e14aa262c5910763107476f435d85b2068c6e084891cc2106c08a858b098a473206cc0c912520d7406c8261158903661ae892901b209845f140d99252036471f835d076200cc1f68057018e10cc1df826104ba315c2e7890518263dac63d8e97033631d491bc559209e49227b5c25d1ed50ec61308c3886bb38fc49480c907622adc0ec825d156e2a5401c8abb059616141ae43b191ca24a471f85c90c321f3c6d0825d1f0e178c617857d0d6642ac23d8c3486bb3e1c3c681ec853b0ec439640d99c7e24a40638433077e03245ee8abf145228b461980570062173c0ec8e97008e05ec130825d18da31441658905181a3dac7d78c6b18d2136435992371d321ce440a87850f72036494081e7053a0d72482c1d912094b2e1f4913a9c7f0964494c9291c7e2d0a237c0e708dd38fe49480c91c7e2afa964cedb079547060e380c29c7f24a48e092c51c7d4b1e1f48e38a58b18643e78da11e0a31b42e48e510afa1782728c04d1ca138fe4948bdd125200bc6348619031638fc3e752c3877e025c5158a2f18d231b420e8ee90c321f3c78c8edd09ae136420c844518d54a360738f48925324a4064901714c524a68e080c9202e2a5412d8ac501924b045608e5b083627744ef847b210615f42c58e3107d624a480e817b0fc614ac6d0928ca583062c494527d8ad61b0c21091a1201217da8e0d1c124fa30ca95fc57d1d7949f60649017156d45be23d856b0c461b0c23691a109ca45ba30cc0570c310aae06182ab017947063bb91c08e7b0de439e51c181923c0653192b11e013efe0ec91fd207a09dc19691c10185241606d832f0e661e4c4824f7789be0cbc3ef879712093c060648abe9df70cbc4824eb580ae10cc7df4777806608bc3bb4e718d5649f26c9c09f0e9a1d0c79f48e580ae17241f785851ce2364c2f046678cce0b92064c0c907f23dda412c5c90866) (ReplayFast.packedGroup 6 0x8843268ee309e6176472b533b806608bc998456789c6108c04a81a11cc2122496b8525243e159c34a8e3a9e4f01741f58f2722354ce6217916108a14cde3c88ea104fa4a160098fb68427084c015523b8d361bc277fc43d1ffe0fcc77f806f1d6a3a9a854c4832151347604b84471a3939ae361852683df33cc05041e983de00140f44d4f9a9e32241188ad29a9f08b41178ae093830a04735497b8c66353a323c6470c8213d24bcc033247515e60f086470c8215e494245b59a8e0ae22d7c5b512f216bc4bd45b58b7216d44e0533592a62e42999c347049d4cc60da90809cdb173c736532f8dc2207a996cfd90f1a34227b0cfc71ec14cae1408988a65317442218f1aa64f0fac6fc53258c2e184410f85aaa647107489f434fa0b60d3a1e3c40f078d3c9e7fe893099ef3c9c67b908a9aff13bc6bf4dab831636aa91ec18b0ab210ac91e52a9a5521dd2891ce21224511f623e8f8ca64301743e2531f812202340318f84a63b0a44671407d8e8601f2970c60f19cd494e15f8319060935169298d4525c2269298dc06507ea0104766808d09524c66324927ea62f161c78f5315883e4c4e0629098a26f107489b52f980824b8e1fa8065011d494e36c92e286c3106c1b040b3813202ca469c04d11a5204e4f18812a307012492943778132460a188c3770621193e0c9864e9e330efc78c483f887620fa820c58925f13e9606f8fa488df1394237435d89e20d727fbd2b9208128ae0388a2a94ab01c452a45198bba3fda10dc41d0435143e28c850e9edb02647b650c9886e43227f4c3f11fd11a7e209869ea6231a6c20c530f883e3e52986c3f1203143ee24990faa61713bc0e38c22a6133ecc62a530787ee361208dc05d0dce110c30b861104ee165c08d45ff8b9210dc2ff478188861e0267ec001000a33f2982c0a109f6488a981c59b0eda47ee8fd87e89d5345c486284071d514c060ec822d04a54bfe2128ed4a5fb00cc115807aa5f710943e752f983be15ee2d0857aa5ef1d2c3f183f112614bd601788cca5e70fcc6ef4fcf80663f3c833500fa07202fc80752f18b923a747c352ef8c8e1652736c59b04fa39b2976cd7705254bae251909ea5d309fc6e952e78b163b6a685c07d1a1648ea7dcc43b1f7143c63048ce69dfb010477e4eb980363ae2693c18b1a4e3a1a735d0f11cd64b962cd85c9086617fa1c9c60b07261bca971cd4525c64b8638292e0a5c71bf44d152e18e16272a504c27b1412208296fc1b51d8633dc7e04f8f89d2065c292460d8c1a087c75a433789e60cda1b0c04101be065c2448f8f06c245aa96ec19b018e3a5a96dc49509e94b662be90aaa5af42ac2f9852a9e4742ac2fb84671e454b567cf8798a4fb11ec93e858d0b0e38c423652d3808234d41e586690ae61652968c5711db53bde13d8ef6a523004c6884eff802e007c77f42f385e617da90bd18b0d2d458e277809922c547be804902ca09b017c9484f7581323dd269fc06507c61924046419f833e34fa7b8c6e10fbd0a5694881c7127201a414a80c09d9f3ffc00b8f969d0700bc3a590ba9c53071c2a84b5b9c52448a599d1711d6244fa593c91f014a22e22bbc21d0aee16aa479c0a10ea21d3c37a8d231d0617921b0c1a301be0d847b84127824a049c05e48df96b62c9c0c08b3290731bf446f45d3907223ca2bdc5d30af504ae25e904c820704ac0b081031d9d45a690b8756a26f3e7c8b8512388364092884cd37072202f27abc03f1eae023a85dc1850139308e2218c22a0f7118409680e8a0db15ac891479780a244da370c7790f2e1b8280ac03724e53f9e80a90ba9ecb17346e44d0587ea3412733c74b085e027c050800702f6399a0a8c74b013e001c0a84df9806e3fd41fe90e09ab301ac22083e282b31dc40ac4a4d8b2e474251fc27b1ba528e667a8f64944740743f190e10f2228760028d1093fb110c70b42c385860afc024820c93e7014483d49eb8596258a4f1c09705860b1488449dd8ba2108481249d984860222469c2f505d2234c12d8248919f233c462834711ad234e16182bf0b220832464c74d109f1d0c3c7c3f11a3d195e3a8878b03b2151667781e70b7649ca179c6c504d5094e688827d04831e3c15041718ab245a2038c171147e0bcc95c884f057e0b1403887e30e9602847f58de7013e05ec4ec802d09060462038c24100e20a6c06a89dd109e0bcc4f1901d08a641b422783690856288c21383fd012e01ac8158833134e09dc016809f1ba21d4437a87a10bc2443c15182a10cae27ac12983e71192181420c8545147123262d888f884a70b0415f86090c1e234c46488ff068e094a4f1c24100e20a6c0b882f3012e278c03589a7009a09ba4f5c04d13d5278e3b683f113c52776427885b8b9a3fd2427c24113e50bce4fe807104f60bca3cdd027000249ca179c2f30f361d543ce874b048227cc42789fc85e701c414d81710482034417a82f3052609bc150885b046227f44ee901b007e3ab4511425384a60b3a50ac44719c637e40604a099fce0a7a45ec165035922ee079807e82e309044f9841d02e228247f5874b0fc601c414d82f505d21db451183f31bbe2854121822d117601040328ead1ab2023245dc24100e20a6c06a89dd07e222b20b8c24113e63e5476a8a231fe62772059c2c1058a05c405989a6848322ec131919f0482)))) (q (q (q (ReplayFast.packedGroup 6 0x28346078b310ab22a9c6088033119a452c6054a0d84aa14047228aa7083e15146038c05045a283c50681d92286094c6098c151813347427384e51f3e393a598ca0f141a156460883f9088a41124b7c59b04fa439a280cb3104aa3014810874b0fc61db460590dd181109562a28c07141e28344b78b310a02304c7c88c0b07d61db47f787e3006a1d2c6d08bcd014205ec12a841b1cb61224730857d0b16179c71891809f2325bc6048f910e961f8c86ecfb31c8a44146084f9192de30242a28c07166214046098feb01422f347c882548a0325bc2808c0b1dea30265988545180e2a9c06a83831b8647b45c145018a8a301c4b78b311fe60fac3b68aa71fde1f8c01a874b1dd22f3405084890a0125be133896e904b166c13e882492df304c4b78aa70a8a301c6048b83085e43741f58c0b1f6639146088c0f22c2431a604c96f154e02542a28c07141e28347fb931504c6302c604876d0fc61fa42e68da1105617849ab857d181e42ac28b8c1504fa4b9228bc4470a2d43766098545180e34462179161089d25be0228545180e283c506896f181e099c72d8f9708f6304c60590ab012623342be858b0fc600c47188da1179a45cc90f496f8a8a301c11883f1012a34445e680311f3a43746058b8307e601ac8a587992172427c60884a320f61564102896e9a23107c2418f951dd242ac6058c130afa3fb23d1c82d1a210906120910a85cf09fc40a881f0dea0b9c3ed87a30fd220fc15187070ee944168638c0e8a8b30348828aa701922e0c2179359179a15141f58c0b1c8a3ecc6078c110ab233f48658b3099fb032c322454599fa3014606935b166237e46099359179a00e48828aa701922e0c7f587510f16076412f8c09059615129adccfd180a30348828aa701922e0c2178261182616147fc535999fa30148828aa7181a4d6476a83f91eba107c6098df916614d668828aa719fa301460683e907d6302c86f8e451f662cc46078c11232346448104cfda20a2a9c606823b26b22f349ad83eb19f94d6e12d8c1326b22f348828aa701922e0c6068259166210bc49887e30fc21d2c6d0809f0b9a355c05085e1000e15f43988e6109f6303a9acc259166244145538e4507f2303c6ef8e8718261d4437a825718124d5e2e68c2a8a3b3e5c60545178a3a145c2908762a20b4d5c609910522863012882d10504b22cc29abd10504c22cc29aac49b03994416606802f07e24414605809f0e961f8c49890e1170610ac8a58c10a20b3fcc6064d93806e364a322c6451d2d143e243850e8aeb15d42d54d8b9b16186267ed1771815305e2af84528a032cc412a92971ebe082a12acb310416219c6078a0f141a05ec2808d8126aa1f8c3f0874b1b421e443aa809f20420014003919b05b2355c2e68cfd143a095435386ab09f6413c3ea8b83182a0cb41b98c171822109c214805f0752302c1fa91048a032cc46078de70e961f8c1f890f908a614046f85355981e431c3b68c111f66302a50eca1d013d44de20e913708f244fa70bc4430c3a385a191c3231a71480e1c89202859f19641a982cea0eb01041098dd88fe313b42a546618a3a15b2170c66105c10b8e330831d05c504ce09990748277047c09d4491823e115407984910fe204ea10bc21703e14d4e1f8901ca5b3119c96c520fa41e3a5a8e6c5cf08661f7a88dc281006e20c26edc4671b6d1ce62b48dda82ab12f425b872c82a7036c0ec873902aa1ccc3ab87930156054c81e510fa162027a4b3c3f31ab11b767488cf51b291a3e02e911a8ce320543ed92e48a7309fc21d90fe86f705ec0f742e7885a172440a87db0ce2207c3d1875504fe20fc68c80af0546443c1bd91cd0a720b9c34786dc85830b0415f8961069a259a6d1cd091b4620829a8ccf520fd4c8613d9062a3bb09ec68491dd05413d8606a8d369c4b0efc21a932091ab00bc87048cb91960d1c46a4bef9c4a1142321c549072a04c41af86430941083e028842f013e083c78841558f220764750801502aa40f24c6c58d1ec1262e2ad8c6a930f018c04645bd92a2246c2de893e927b311c49e8c44922f251c48b85bd1275082e1058b45130b2fbc59245038a02263227fc503131613fc4c345038a0614044c24417882e00aa20ac41500554d3e02f80c2a69b41ec074845d099546fe18091bea463299c1178b4e929f10741e840bb80be02ea48ec41d1d0924662dd891a922b245448c85bb123924664a785bd123123de47b89010b722c9a49ec5591885148e2748522922b245449e4895912a224a60fc4250bed24162038904979f31d462b818718252bae2ac9338955f2abc537818315d5154620384090aa10e1e1c381d0928301bc21f923091bf250446f8bcf0316307a46fc94111bd49c606c8abc966f2d2c06c8b40965710ec2e49270964738bc62849c5a4fe0f8421f83bc938719dc33c8722928325044e18b23030e2caa4e1c17f166d25060c48bce922b24542dc89408b5f16bc4e289c29bdf00bc6f7534b8ad21c8a479c6b311e5287e4fb8a35031e287a9a4c069050a02ea9a3c03521854d1603480ba821b17246e440ff821a03fa109c21704253fde0628ff6841f1d343a187490eaa083a847c18b10013ff61f5876d1ffa423a346c1d90d1a3f6290ed21d1ca54d0e2ec8418a683119c860533f8d56383a99ec609198908861ef83e10ae2) (ReplayFast.packedGroup 6 0x9e46a4407b8b9a1f8c3f487e51b421e843a193571d560a84152807f00f609e418783a4a707318c20f82631dbe3fe6090857d1ff1418e140906286d309641b45381889e1f8c6d0935686d30da45a0537f9826318a1b4c3691726283e01792f7013d0da6026825b18c617346f3874b0fc61d4437a802f166e319414680a9141e01c41f8836921c21784215857d18c20f4476f934317b611ec76d8c5f0bae498c3c08c66966f036459b937f04b230c29bfc0d9166e450c1308c62966f17e44728b36a4e303249388ac6a6fb09f41158240a6f7037c025802aa3db08646b851e58eca4792759ceb31a693f6e0da8439030a33ea798c09909e63eea40bc669102d240625492f885bf068404a84e9024904be35991ec824b037c0218f6f02e63e940ea8fdb024a04bc79882df022103ee3808705120103de07d800301ed477e2108f430d9a477a9bcc34d0696226a6afc3190406357a9a7c0d1269e035237cc2f904aa1be21afcd8d26220d7a906c3f108a523d690688f4a6ef197424090c4a6eb07447b15373845a2b62338c6711f0d36c66d880baa6e33e143da47278e4e1cb29b7c3f5213d4db66c98c4086df0dbc1704f69805e3da225fc119097e0442836c1a520d94dae2e482e70bc121fe33e887e842b085430a536980ba371a524c07114914d9e7028c5097a719dc5e9465589f21f52168c65505a142d633b86790e490c2e17790b485a30c2c1688f4aa54b2d143598b3e99df00e467751cd877e47324e2c065138942a61fc90a89cdb0fbc7364139862a04e2873c43f21cd47662b292a4a0d7010c8ec471d8cb61c7212ac43f04a93c8e2128f22843741ac10d4e1f887e387a883d275220d03b63c480ec823710d408d51cb8812472a805ccf920153cf601a8f3ca4c700d49314e1d80d238728adc3ef22b53dd61fc8f748d3f102c34f52d788364b5a9b2c5430ad91ff60da80ba889309941dc42118b9a08421c4c7fd0b9a11221c2c38507110a661ca8298876b0bb41da43078402090a167c307059d04ee18480f302754d8e21a825082af0cbc0ab536187d61dea9afc66d05c94d7625585549bab19ec17e83010cf237529adc00f03cd4d663a187a8a687111404b898d89da4d0a499c41d1319081e0fb8207005524be497834706a624ca969c40b25a5176e0c485daa12f106c23d9096a63f026427492c482f305cc1b18178a32f1b8c352475f90861d7c80e51818856465a7a4c55d18e53b4e0d8876b0b79119690f8d710c21103e00b801b092a119420783e09cdf35f47a4487f8cee132a43dcf9b083a0f323d2c7a510f616dc43f428b85161e026e3c43909b23a8a698d0b90f32119c2be8dc70a1508fe29c827f000234c211bc0cb1cde08fc11b8061216d39be02083f9263d38a62198e6e864b0c948c045218a423b4a3b5d1b90ed62c940c68b4496fb1a6436a476ba3722cfa235c4ef088a38a222acb7d013d04ee22a813b0ed611aa38ec71d06453c7621884d91e3a14fa9a8c5211a954ca60fe90d486cf0c5c1b383b2a0f3138c294452788f6149a3dac3f91bb11dee83c80a0832344a40c8877b0f694b9e03683e6a55b197c1914f639ec6030a90fc611043e185a398c5cd0ea21d243ca92850e61480e20e83caa20b15dc0154ef78d56157c8824cf5883e03140cf425184f63bdc2e680050002094467a882097df157c5f78ebaa24b449486351ed89be061c6e38508a3a71744210844720d238c468e5181842a480a8b9c27d1c9545162178a92a20b374454950ff8b9a13f287ec9bb137a1c2c4cf50e787ee1684872503fa07e4082393c6070e4d18663aa85c90e62003468c45fd8b3617f430c50dd84f634ca23ac4751c62474a1efc67d0cf60f7a851c27b1b8505f60be80baa0ff0fc46fc50459c6211d4710902c9fb70bbc17581d49fa30c9419384d29f373f1c9944f3b89b21aac79d4f91884a440c13080d28f8f0de43e346038db6392c30184030b2e14ec246927e9e2f410478b864c9d93157c6294ea58d56371c99f41538072054a733c55909b2428a60ac2811f35304e2e4842f050220c4002800126a23eda608c1d91fa1303e11982b8981b119c8a24c0b9f0e205440f87550ea63464000809e832f065c2748df31f4a0752603c0df1ccd30161f592ac979b17247fa47eb8fd6407251cc281147241fa5c1c1b316633f043af876c920706d484584e112052a9e6cc908a82b3422c0da84e101b605643ab4a0f93fe255e8dd8a269297252c4ab8707128d252e382870f129528363cc92e7217102ee05d8c0c8bf708c487e4545a2120742280cdeb12e1095603785a707c502ee2a28c0704aa30141168501083e02ec1f483f107d61e645538c0b0afa391476a8fb3181e2f34608803908561564228851d9fb61f8a05dc545180e0954602822d141a114c3f487a1054214043f0851d181e283c55380bb04f62e0a05dc277018a3fdc81b8bb70176302c60a8445036630442fd9148941f15146038255180a08b450684530fca1d0c3f187870a0200cc3c78d130016302c76481ea8a3b15146038255180a08b450684530fca1d0c28080471c8a2a9c0198d130a39283612a8c05141a2e0c5079011154d283e5068b83085e140420f8545180e0954602822d141e43fc150800b000201743ce8c0b0f0e3a948b84a0f8a8a09ec6034a0d8a0209546028545180e)) (q (ReplayFast.packedGroup 6 0x16b447c459d8b9e0efc74b817b189231141348c3f07d6167491b80bb209a311a39ec96f186a0fac39e45999d2e05ec625859918ee08b41f5876d0fd21e841508277176e111463e93411ccd19ce8d5807b15722b1c55e867315891da626f84d901764134630424184fa090239ec5cf077e407491b87e30f223c6488584df186e413405d46e18f22442a28cd1ab00f6031455c8ac70dc201ec5628abd0e7a2b044b78ab704c62aec963827d0b92407428c87e31b421e4470d92228e7b0efc39e8ab70eda1f8c6d0935704c62aea39ec27d221649143c884d709be136405d8ac3038e111488846e180f6031455c8ac7157a46ac339c26712de2ada335d02f017511d672d841b088e025c1e683cb0b16145c28784748c5f47a44c746138b2e39222cec5cf09be0cbc37091cc8b3330ec1338c8089bb19ec93d44dba53a2d1208fc7410f0e25e2049c17f02b101ee0498033200201ea049c07b0eda1f8c3a58de700f61674049811f164a00c47f4411f812601ec2ce811f0b9a39842be9152823f1db43f1874b0c263fcc1f684290eda1f843e686d70fca1d0c3f18da11fce16643398057077e27c42e68ea126ae413c26b84db09ba137c59f8b47017618bc59280311f3a01e42d8811f0bbe123c35887f28c5f06546cb929317062c52309cde71689171698580ba878f1b1c29340938b3a0f1c049807b04b618ba2cec09304b20f1e03d83c7083e024c03d8261187217347f4803122a6434c5ea44538ab236aa1e3cff31675076e373846482273de47b140938226024c59e8ff300f5024e089807b03b60f1c624809302731f8c6d092051c9d044e03d914f00f63fcc0ed842907da044c4fa89f101263f9c3f487e10fca1e8439b87cd0e861b5c11888cd0b3a01fc018811f164a39842be85c502720c5415082a50e7a1da2089c07b202e01ec0ed83c707da024c3f187e90fca36843c887a10e86044c1318231119a01fc0028031026e15bc5f1845317b115be24481a11fc23982089c07b01261f8c6d0811303b60f1c61c8c3d119a00c45ea81a11cc215f42b585e70d4e149a089c07b03b60f1c37d83ed00e6024c7f387e30fd21f942cb8da10f421d0c2b78231119a18ac03f8031026e044c131866b054a0e845ec86131a1119ae85082a48227011c0388a17048a2f5445a84890342398408a80d3022619ac22382a11c423f522b7cc3b1902098c62c86ad1aad114e6ab903d06920a921e3c56f00f6076c1e3845326da2cf2229c7771896025450d83ed00e2277462387cf08a6157462688018c3a49f23e7c057109e1f923d5c3a1054915be1e3914f00f50f1e03d83c7144a15ba1e3c3c703b641ac017803116763d0459243c783b601c41e3803120d50f1e1338095142e2f5415ecdc10912068473083c725ad076e03d87cf057a076c2b7cff31679076e21483ed077e18bc0498fe70fc61fa43f087e50ce61d2c6d087910f421f343a18de70dae27c45a28fe9000a173459b8d571a123edc0ed8ea1054a01fc35886a90ade09e426d830f023e1eaa317cff316910af603d900300f61f3c15e8c49188a30b404987e31b424d5c1318c3e857b01ec3e78429077e233400280311a66024c7f387e30ce636843c88801211e4d5c7508d571a123edc81e84dd09b6137c358856f04f20af431750d38afa3b7a847c79117be098c7508c53207a135c196832f1ede02ea400c07b01261f8c21483ed077e30d45ea8da11a2217349ab8ea1171a48dc61784df100230da699c8cd006230e463a8be304c61db462b80030fc61dc471590f8966f36842d88d089003434c05d47cf80f60fb459b841d1a661f3c8a78b3d10023cfc3bb8db10e86312c7a387e52032311a3e7c07b166e34cc3e78b3d185a3ba4241908f17ad1f3e59b841d20d600bc0188b3b0f9e2c92835c8cd00f534ce5a292f518892cde03d900300f60fb459b8a250eda233411887e30fca000c01887710e8601fc133813717aa09a4241906b185e38ac05d4b3784ce30d2512c267185901ee03d8c31259a2cdc62f841b00f630c411783f11a6600cc12f8c4f24962d048108f110ea2002c3c581e7144a33c259bc07b186208bc1f88b371a664df45a08df918c6187c20e912117260a342238d1d1fbe379c788874b009e1f8c06190190a8e3182890c3f100f630c49be8b411bf2318c1178d332242063c12f8c4ea6fb01ec618924b259b450c631524b84c234ca3a3c747203138de0c78e36a4031acc2f187bd249507b62e681d91b421e1c3c885e5259a07b259bcd3318ca2cdc5c9807b202230c2699c3f11a653fe60d981c71d8602ea699c07b1862310411580331a66318c8028c309a93179c0f48353054934ce03d8c31188208ac0398d491ff22d0406a8f11009e01445c984471a6e09dc6994ff99a92310403d8c31144e01cc0388425048a480423d90ab0b1a161c7188d1d1ff1480603d8c310456317c1348c4f1bca319c30e88b5014a246c0c6818717b643e605d84830c9d379660b83a11bc93fe689e8b929a9301ec6188c4126fa3192512c57d05963b7c5ed436989aa205c269407b80e60da4620807b168203546f3874b0fc60e0c11883f11b8643e45c98f1104ee109c900407b86d231041338c6307e201ec62f847b04c63fe4855407b84ce318c1b48c4104620fc49c18bdb00622894510807b089e098c09043a580aa) (ReplayFast.packedGroup 6 0x1a3c61d4359865e13840da8f330eae1dc43c8835902bd07fe0ff8b37188209a4624826313ea30b25c1c57d20b12cde0ff813901a6025403882690c1a107c51c842f2226289c62f8c631a2245841f490c70f3242e4630857d0902110c23891dd1c4208b420c8c3109da3a0251cc13917262e6c1318b8d13eb16147f6473d97c64a5461c460d84d246ac39e860d18ca318c7f288150fc2113c1f492050f31183639e841f0272098c4fa857d1a6a0fa430649f580ba20a43ab8da11a12320451c8c388e7b04e45c98b9d0e7a2e6a0ffc13901a607fc4fa8c41109e28966248c4507d630fc2149380909f311409c8b8f1882017461f842507d630146258f47188e3b54860884f17ad28866028c4a93eb07fc4fa82e713b327643af842f083e01c45109113144e313c3598d1107d21e6485c857d0cd22fbc2f38c670dea1fa4863845118c2155c27792291ea928868898c6293b31d7c8898c5e8ebf04e45c98b97172227645cd42e7942e1d7c5108c65189e0b9c62f475f8ebe285e09c8b93172e2e445ce8b9b1ff64892173c2e718c527d60ff8139084a27d47a38a1718be2e4c63090c70fd21e841338c31045a43ca50bc139084a3d1c8898351972e2e445cc84d90ab20fac3b687e30fd21fe43c387a104ce2e342e8822d1bca0a945cf861d1e4615f40f4835106a614224fac4250272034c4fa8a1718ca313c13f87bb203a0fa46ef87991daa30c42be8bdb045a45341864a178ebe27d68d5813917264c0c5ce496ba3f640723ddc7e30fc21e443aa8f7a8ebf0fac09c860d8ebe14620ffc13901a602ec0ff815d0c0a31041df8c49188a30fc21491f88c0b057405d81390f76137c3068c4f0c0a318a306c0bb2226137c5c88b9b0c0b061c302415d817604e40ae8c41171e311461f84df030e0fac3068c4d023624f4623908d10821f820aec0bb007604e404a87bb12d6313c5c9842f030e289c038827b065e057489287e118c2113c1f4887a92d7444c20f876d0fc61dc405d912d1ce63b545bd47bb8272317c8898b968237174408d460d8d5e157c189908c8237187408d42e785ce4892302c6b307f234c20ffd1ab017604e420b81ff18ca313c62f85cf04fa436426f801124a907fe1df81ff09be39f428cd1131739105e8d58c4118962e3c62283bf0b9e3eac26f8fdc86b3003c12741ff972e31dc1f58fac827301ec09c80c924e2031c55e9159077e005c0278261158a07fc5608ce504ba3ebc12c8a95157602ec55b832f01b6076401c8f3883ff01ec09c80c924e209845628e19157a07fc12e8aba83ff173421483bf23f202ec0e38ac3229220549ab413986b2391428c8359206e09dc78181b3088e3ef402f81391d2e05ec05f81ff19ea09a413181990176181420b8c448c0b137c302860d17b630c47618e1323f918361df84291f6118160388a43216d105e61a8c7517be00e4202c22d200907fe28c844706b2017c81b8f030272107c74b8047012a10143e7816502c209b420c841703fe183430281f901120f4426085ae880b04e474b81ab083e3b541acc1391d2e05ec28c8047088e025403d80711572277c55e83bf08520d647d788cd0a2e069405d8ac5241e42ac55d832f0b9a396c2c58e03080a38c456484e1205a15ac56192291c410d6603d8abd08520efc09c841f0a323a5c2238ac106b209a4131819f03322b1455b8a95017617340ec87c509be013c7b98e9886b301ec5608139083e146455e844715760d643dd8ac50b9a4d5c40a9149158624e40e393431f9a0cf23ddc41f13be3a5c0bd804700e234747a384f109e62b0c7cf83cd07a20fa43dcc4671ccd0d6603d8abb15822af421483bf0272146455c8e9702f6111c05d832f201647e43dc8ac504ce0d642e88ab71592187436f8d4d048a08b44b5413980f6031455e84290f764b2c038851913be23345628139089d27c62c2822d1a91233620f8c088f7701ec0628abd08520efc28c844715821eec05d88cd1576098c55b8269158a0fac2e6844f246e1f8c561879109de071c7df48cd80f6031455e8ac1119a2b144eccffb26ad233603d8519018a2af43dd80bb1582277c023841f00e234747a384f109e62b0c7cf8edf07a20fac54a884f88ce063473347bb8f762b0426f8429077e011c20f8269158a3a847e287e30afa3b9c22747bb95722aec560818708520efc22391f9065e2b142e883eb0eda1f8c3f087710f761f340ae8e2b06b209dc0048ac9059a18747924127a1ae111c7de805f00763c0c05f809504ce27740e882ef024e27623f5c5cd26ae136474e47cf9e06109468e816521311da635183408b3313642ac85088a3314642cc91ab0f9e1fac6208c650ed220967228c5e8ed33a5c0bd8769266e1f8c41280bb209a06646308c4f20321acc1f48d30904b1fcc62782631862442c69488150fef161468447f3802247e23f5ce45077e3a5c0bd87eb189631143f980bb209a066462390bf187d1fce8fc921d187e098c2c28c2c8fd71cf41df8e9702f6011c63b85cd0fd602ec8268c7d09b2156491b914907d21fda3f5d1f909be31647e282630b0a30ea3e7c59900f62ae45638abd0e7b0fac41245998a32011c74b85991f5e069405d8e4500f62ae45638abb205e4b2c3f545998b3231046328c630ce7099c2ced301186116663398519235616642ce827d0e7a099c313859b117e))) (q (q (ReplayFast.packedGroup 6 0x3245cd876d04961f8c2418da1240a36da091c0c908520efc58a825b16921db459885cd20363ff43f187d506fe115c29b81231c8a123c5a287f509be1e0c0dd4351827206440a885c510c60d4406489251c8a10a461c876d103219cc3f14925971a4c9c5cd486382a20fe47228139032226ac2e2c3eb0b8a1db43f18da116921fde3fb8b3a8b8b0fe47228041083a3d749018d350cd2097c5928b3b167e0b940d8876b1249092e5cb92c116f505460c8813900f6298c2e283eb08520efc12d8ac50eda1dec3f18fef02f6054401a80bb04962a522e2c07b0272261453145ada44e2b02287c0db0366363a18dcc1315890646214813900f617142d6819101a20c6c55c8b8f07d6143c62489310fc61d2c339809f006a2f5a287c3eb083a010450d80711c8a0fe476a8c452406218c5eb846710f605c4623431b8b8a064409c80d100f6143c4ec831b1fe200d49b183f916f627de24181471b6e0804048431b9c8a0fe418d8ddf1fd602849518be3252a4a5a4ecd11314f9143e2e2807b130a39147f880370a1e051c4ec498586a22ada347c69509e917967be868e8a1f00dc01a8bd4832316b422385c5027201ec03885e503222ae450d805f1c8a0fe462283eb0eda37e43f18c2d0e963a1c5eb8ed5090635745f9840b1b6e08d41018d7121a23df41828f7f142906462f285ad0b8a01ec2878e45130a27dc50b92c1142e10a41df83eb0eda3fbc3bd87e3000a064250bcbdf07d600d47f749f787f2017c2148147090635746db8203022a05ec9b0498580f617142d685e50a1e39144c285c51c8a051c1a889d988520fac3bd817b1b96466a39ecff90aa1143e21483bf00e2277c1f5876d1bf23fbc3bd87e3156e00b401a8a950906143c5608d81031e464c55d45e58b8a10a403d85e51c8a27641f58fef0ef600dc01a92970e7a4a8a4ecc3f91c8a17146ef89ab9eba26161a88819986a4b045ea45e5958a0fac7f78037006a2adc2628a948b5b17142d6881913b22e3c6098c4a8b5b20644ec8c4b0b9201ec09c85c5130a177421483bf1c8a0fe4622862707d6166c47385e5246e26ac05d8c470b5a071c222934e93b320642e2807b130a39149588429077e31dc1f5876d1fde1dec3f18005006a06460c78190930b4ac456348198b8a01ec40c898513b127d60c280ba930b10a41fc8ddf130a32024ecc35113b124ce222893293b310a461d898587d64aba40cc429158a2ae45638819156e377c1f492ae903340843a8875f8f2a442a302c1b1112d171609c8b3d0b8a1812083c5cd23fa382c083450f9b42111c04b8ea11a12355c26b857d0d4e424c28787628b8b04e403d8a6310321d7c1f5876d0fc639145a28da108520efc2e68ea1246e3aac26f8b470b8a2d3240cc139169204e403d8a63103225ae1fc8dde90331d7c09c8b3d167604e41168429103204e403d8a6307d6111c04b841d008227dc0388e4507f23b547ba8b45079621ec4c284671cce2d1a427c54706bd206658a805d22011d7e09c8b4b0b362cf41f5842912d51a3e0388f79142906463c88da11aae05447508fb7207a13ec13c81908ce7054460380ba8cab469463c462f8fc618363a58791143918168898b1486a3408418dc74b255507fe86a831a82bb1f0c81e41538b9a18ba09cc1ff027201ec0ae835102a614667228abc82a7011c7d780bb04c209646728e4508520efc53e8a95156e2b1402e815286a30574722815d03fe011c7d780bb1d2e069409c807b14fa2ae49658abb06a214646888ac48a332ae453e809513ba07b4561435180f62af409c8a7d00ba05749658ab90d1e2b1a173cd991e0d07b613d835882bb07fc1a8842f02ba0964130825d03da317c6188c63189e1fcc05d82a717b61614173935683db07fc4fa815d06a210bc28c81ed0c0a0fac9c0460583fe27d41a8815d0a3210bc0f6825d0b9a0efc12c8c2f07d61db45db92bb0caa1f8a0f6c25d04b2314c61a8417054e2f7c01c876d0b0a07b43f1451984ba098412c8c571872105c1538be305960fac1fc90c126be231220bc41f1daa33f2173c78d131d05760ff8e9706a210bc0ae8c4118be0b9c13482630332318c61880bb03b2173413d84df1d32003475142e782ba31044fa82e70c0a27644fa815d18820b9c3028c5f083e0d441338f471862318413d822d1bc2431a173c15d18820b9c0ae8c650ce631020aec1ff1d2e107c1a8815d04d2067c13181990176444c6228c49185a38945eb415d86a205748898a2482bb105c1a889f502ba444c427441786a2017451084170bba0b9a20bc41705ce312220bc35113ea04e41338519109e105c05d45e5a50240721a8c1ff02722e4c5cb83bf08520d4412c826104ba2e345cd8b9103b247e42e685850d6602ec2f282a710322dec3c4890886a30d4451c875e86a3183409c8b8f083e2e4c4fa82690ba2057468a83508c1b04e45c78b93085227d43068b9d142e099c4b78b8c93eb04e403d8a7d157a2b044fa826104ba2b1459b8aba93eb444c55c41ff83fe032c03d8abd13ea098456285cd1c9e2e0c3b64bd98846066c0738f4493eb07fc12e81ff019601ec5608abd027229f455d89f5166e2b125dbc76d0b0a48fa59bc3eb085e4e024fac26103fd1f468e491cb0d6e35f4292468f84fe409a0ffc1ff02723914069451990521d643e887570f221a3c88585188d1f) (ReplayFast.packedGroup 6 0x4541748e88858331442e884470772077c2f585f3188225b416087d283bf077c62847d3884a34742e88447012e41a447b84651f36363208fc76d0ef62d545a8877b083a3d7c5368edf00ae0fbc97e857d023d1db61338c6683bf48e462140ff83be012404b8e1d24b6083407f8101020a1db22d7c049022e1f4c3b6435598be319c134826706aa109468e898b048a1dec62885d119da24448558799183e19941f482e5097a16bc2cb890f00ae22d4670891b12ca3cfc39f87cd059a10c46328f4726cd3196664818d17f1259664a818d17cd243e6288a9d15f22b44165818d114e3384487491187a6111c2e890690ef6314402384251a3a16342f9846505ca211c4b08e9701664d9c48840b381663e8a4b0c17b014a344459348f7884a42ac60f86650d2a1b421aac4251a3a262c30e85ef0bd642ac3cc84bd09020b941dc82450ef6314467a8c6506aa23dc0d5435587721dec6288c3317ba0b2c4b0890f06aa259247bc17b014a059c47b8d11914e0d344544cf595be2a745688afd059608b41d0896099db319455f498b888e37d49898165035515e62bc802b08c603a248fc98b18d1244648f8911069a243a633c77b16853196118822f190d318e118923098c31dec5ca4c5f8ef631b4627c77b04c22d0a620c2f91ae235da1e3c56b078d30f63a58e92955f02ec0c28aae986311842504c2d883612247a14c2b89064312604c3350d49088e1118f84980f11c41e5494b866e3a248c94935929624d2602ce6f0c992fbe35b8e0c97b710848bf480d891238c478a902c8d63174430e86108bbf1bac40645838d62160c2ef4bd59bbe12dc77445198842187428c43d587aa1cfc3d44825806220925dbc4df24852e4e00d90908e7b175439e4b4d8b9e479a59bc5cf22e52cc67cf83c8964b10746fb4985930a2dca51fc56b1cd528e62ac8dac944f0e5498e4a2580363ed2510c57d1b6d285e233920281ef0b2c0c480f693ef05f48c649d98db23f7a4d5d04f231d263635992cf1b9126167228a749267063c94c49318ba2385a492c23126e51bbe3778616921313642ac8313218d2066116881890c7124c26e473580ba1e0c39a840321b520969ac87588c8b031c322481980720634165935b05963aba3fac03b018a109413487d58356029a3c1c17f01b6076419787330ee637fa173c05d05cd1dee1e9807a8edb49347eb41db8886076a282c6b30a0a30aa3a9c44313191cf627684188e6311148e046738c4233b2307c67901be49bc4238d612326116c94945e58c1e1c922e2c4ef2515154618182fd039a373a296c09713b90af604a82bc8a33174477c44f98196426226ec42309c615948f18f8d1d8a38ea093c0c5024d123e211906c88fb138c222841888af1c0447f4429905a392a1f5c6c908f90c5e2be8dda832b051c06f81951b990b7618b82dc801f003c484419984ba06641bfc0d31d2d06ee14684dc8323064c06f8fa51ed9048e22190691a36106203dc07b02462af4412812302a2064409c8b410376318c2e68dc904ae313a1a8c483028e42920ddc15104b606460c8813902462d046188037037601ec55e815101922e4c62f835118c640847fa91450ea2171c2af85590f2a319c630921b0f010d460918c3118be107403d8abd008206ec09c8b4102a2289c03883f91daa0f349018bdb0b1a119c0c5817104be318462781b105ca21ec1658872837704e40918b4100f62af40a880c9172631949bf812318ca06ec618825b02a106ee09c8123168201ec55e8bcd18c620940918139168201ec55e815101922e4c20e8ed521c62f6a0a8c12302722d046208151172610bc1a881ba86f70fe44fb435180f6048c55e8139168231040a88b9307f2377c51f8c30849708fc2dd8c0a837709446314151824601ec55e8825024601ec55e815118c6017c09c8b41144e01c41fc81bb04960ff42158ff518c230c41a8803517b62fcc6ae91a7046a17921a8c07b02462af41fc81391682289c038809f1dee1d443a48c670dea33e42b486e70bc20d442be8bdb0e7a34d2125c1bb088e01ec0918abd02a20fe4631805f012e04e45a08a2700e2092c618837b006a2f6c2418bf31aba36dc11a8203040a15f42c5859321a203845f7864d1efa319c371880c86f7048c1258c31037601ec55e815118c604e45a08a2700e2027c77b8a930e92319c2ab855919f2318498586e70176137c1a88bdb1ff2285413b873086a30fe402f8ed517e635742a882351ef1092e0dd812302a2318c09c8b41188200dc8108dd3045a161477b8a930e9209dc6788c670ab233e450a800f18c206cc9859057017506ee091807b157a05446318c4102722d048d58c650b923fd46e48c31189e06ec01a8bdb0906051c16c8db7022a15f41bd41bb824604e45a085c9013e2a4c27e87510ea613e43ca92910fbd0546091815118be0646091807b0a31054620e807b02462af4020809702722d04513807107f23d7469a83cb17b6119c238817112663182091c139032205441a8812308520efc72281bb07d6092c3b687e31b420dfc7508d5709f61dea1bfc74b0ce63fac5ef424b84960fac3b683f91bbe391463a823b0fc61f843a587550f9a3a1c680852d17c609dc2cb8ed5028e101c2058091056a1852125cf2707f2377c722842918ee32043b687e30e963a1c3398be483770fe46ef8e450246)) (q (ReplayFast.packedGroup 6 0x95486f8579893a15e2439c5d1084a025472b8071087e20a68b883f507be3e8a412c0d1103920860048cfa856f391415b481d80ca4c1a3fac03d06a91f4e7c983e6856f0adc3e7c78307ee019470a841d227e097c25480d11d990ade0388783087e174415b8867143e1eaa15bc783087e0fdc8728f9300ca0fdc70a8495093a10fc1ef8071083a010489f8f951eea12a40748ecd25f200ac06882b700e210fc2e890690f5606b443c47ab883a047c8b847a9895238523c1c0150edb01ec62e473587a645d228ac55909b238b48634415a18e0f4e3f487a121e50dfe1fa8ecd1cf609546874361835e237c4294343885610bc5da406180c2039401542e78596176c67791e50e990b06109824283a7297c53d8a7f1506056c53c81d9006e028c05acd03065e4a9c83940b3807a3a6a00ac01504c2005412d801504be02d405941a1888613bc7ef8847227102d63bd8b43016a02642e8842109d210642138d1d0ef631440e981a1174200dc051874d0e863cfc7228a8683a7471c24491de83431dec0d087490146398c01b81d306c22b420d0c05d0ef61d543e68fc1036637cc0e98bdd01461d443c58c33059607644c781e70b6216ec16640b5817602cc0d080b5002a187c51583d30f5502d62e884210342409404b84e308861dec62880150c3e0b040c181a710a602d443982a905663f7c43b8343068e21d2160c3bf16a22ca458d803901b60cbc0ec873483a700dc01a8be683431dec6288e2f16860f4c00a8a2b0ef606840e98b9483431dec0d08c6a83a7187c14684471fbe108468e80970ba21f4c28c85f706be14541ca894f002e338a0d0c2e71082000c7754015802a099c20a8c66802b02cc3bd8421058200542748d1d172902d621082e50cda1b2429540158ef6310c3bd8c33082a391400a826908421dec1608e45082a00542e88095204a02d41bf81a10086074c51788cc86ff02ec3bd8e45082a0b0400a85d10842025481280b518a20dfc02b80331a3a135c1df878317b90dfe4f489e7119902d61df8a8717122efc0698057006613841348ce518a21e0c5bf40158ef60efc5a88a6d166a015c01987a90e82076400a80b501b62ca2160c77b188602a420a82c11c8a319c0cd837e8583108420a877b0ba21db4812809505811db63bd8c6b082a1db4134877b05830b045a8476d8ef631443bd82c103db07b460c458982fa060c5e84415882a3914059453f8a3218742c4858f23a510563bd841518850ec61dc88aa84571f641ac40778456208489a80770eb1048e20485f681db1d4c091407781da01da08dc11b0fe90d6622381b3016e276429f411b818a1f3a059c3b1023602cc1ac84c50ef630cc3bd8d93157d0d9e85d80ba8167046c51580b307a60d64262876d0c3e0d9c3d58e3f0ef6207461984350ef62afc99d80ba903b1dec63547ab883a3b7c2e8844320d21194375922b1f3d0d9e3bd80a91f222d0a1accf5f0237207408d87ab06b2096c3bd8bdd1d0e1d343a1836683cb1dec0f2481d82361eac1ac877b17ba3a1c3a8878b04b6107461983f91a6a15f412f898f18a11eae627876c86cf2afc0f2cf3f186502ce515841d0bba02cc1e9876d04b61eac1b387d31dbe07921b3c77b1742364c54341e58eda096c30f85dd01661dec1b38c51031e28ac20e809b0ba20f4c223828d1a3a3f7c26b80a10e9e348c3e985f70d4e142c233894f002e40e406181b1055e0e542a38d8d0d7a0b940f28c328fa7187c223828d0ba241a420e9195012e3e6c08f8c411ae20bfc17693748f571db412d85dd01660d9c20e8ed50ef631440648ba120421d443c58b7f131e15f4592476d8ef6046c62143678236097c1acc77b1885046e1d887d3012a1db420e836700ba0a6c3bd881d04d23b5486f84831dbe314467683e90c9e2094414875d0eb21e843a187ab1a3e2bf4556811b04f60d6457d48259492292c60c8f9b04f60d6464b481d8fa61db41b3881d0582017421a877b15a22f9c4128820903b017421a877b164a15f4619822d04d2314441487570f0e1e440f4827b03b24ccc50447d386ce319c3b6841d1bba017421a877b10423bbc3ab818b0e9640845f38ed515a11db6133836718ce1dec1328c51031e3bba325c0d311590ec63bd8c6886cf192c1d883670bba02cc3bd876d1bba2be23b6c5d10ef60a6c6ee8ad120421d443c58ad1006e33b4122841d01363f642be8edf0bee2a7413583710316246a1d8c3670bba02cc3bd83d300820fe459292030afa11c41d8841d0ba2111c68e92b920d2119434e8fc71f4613d2325c3670bba02cc2e8877b083a13144b5859104ca17dc62886a70c962fdc57c81891039192e3bd8c511dd2119c20e818f1bba0284543874f1a3a348c79543678bba02cc1b384158ef60ece6ee8abe876336cc5d043678bd62c921aac0991b710b06116805d086a440210dd2ed0c2902ce0598c60823f02647d18418816702cc3bd8c6c81670d5462780b2816b1dec5368b51045e3cfc01987410f0e3f642be83b08167047c13484251a3a010c3b685d1088e1dec1e98c5125fe09146768edf0b0e0b0430e86df20d2119434e86e7108e17cc1b380b5032602cc88140b58be609a41e984470ba2119442384251a3a1a742c3877b18a2010c9b384f5164e192c070821b082a01a46b88615016a22ac1a488a886cf0d9c70883b312c2) (q (ReplayFast.packedGroup 6 0x16342c38c050d7648820afc127023601c40a88055263e025c4ee84211a3a135c27384e5089a46ec0388ae31562374c13b8cc51f3e06cc7308807153d015603d83f10b86046c3a38055048a033c63188f680ab1d1c39f81270b8610fc2e8861f20d2097c14d842b263e00cc03885f9045e20043d791810fc61f943b887870f221d0c833878f13de27b458b8b1300160024029805509c20cbc0af81b703ce093c16482828f5f2c849988b388bd310842f4473f87e21d1c2e1812702361cfc12280cf18c6215c4ee8b59227a2c7239fc03300e2187c12f822f0f5e10bc028803320ce1d0439f87870eaa02b413b82b718aa07640f38fcf059615f47308b2c8f5f4c7c58e8b17162608ac15b81d9065e15f413b882903d51d1e0938737884201c432bd1bb0bd3347427384e50b01170e03d83f1024e08bc2bd859f8afa425a2c0cf9f212d15ee2f48f10856f2774012843f0ba241a42108fdf0c2a1bac2d083eb180908ae4ee8027004a10fc2e89069084217dc36486bb0af630120a8c43f0ba2187c8348421012e01ac8ca828d1a3a40e42d08cc509ca3c7c7858f0d1c3e1974159856b0e4d049e08d8127156e05440938c3482a3049c59d807b005e049c08d81510b02033c11582450b3e170c1188383116a187415b45c38b3e01c452388768b3f322c1c18ba28b030544017812707e2244408d85811916499487a4151805e0544115c42b0ab208aa0a8c65702a10ade1f885d1174e107460b8d150fc63a0c5c24151986e049e08d81511582049c15b83f1089b10ac95a4359885645ec22642b7824e054403d811b002a17e415b83f1045e09141ac859f019e23da2cfc07b0b0301c41bcd1bb10ed0d6611783f1006e296c52e8cad2042374c3a3915d1e261d445d7800b00a601543c58737061e0de467881e7214e1ebc2c08835101e44ac2cf85c2856f10fc2e8861f20d201c443b8c7282a3049c03d811b056e05441ac80cf048a464421f80710abe40541f483df131608b44b688b50c3a21dc582498b90ee2b8a2afc07113ae21dc545435982a2049c03d811b06b2157c2ac896d806e45122afc55f0caf10fc2e8861f20d201c443b455f806e3d6c12f8a9f18aa3a1c165865686b3054415b811b14f9054615b812702360fc41178359019e054408d8245045e1d1c45a855f0c3a2e7a1acc3f1024e00dc1ac8911885628e21acc22f07e2049c0a882b700f610fc2e8861f20d201c443b8b9885e715f467742b7824e01ec08d82f3056e0d642ac898a900725b4815435989b215642158359100620143a587e71d0e406471f8a94856f0bcc2ac842b056e049a179c12700f6046c179891113b209dc6e98ab893b3244487a498ba1ea25b613b8965806e027c3a8874b0f2a1f8c75b83fd08a1244656188cd851a331421f861f1fbe025c2e8896485e701ec093811b0ba208bc466855f122243d413b8dd3189a18740ec841d19e215f41794911812e10fc03885d10c3e0a348ca8fdf198a168448889658a8e3c6a488d1bb012e10fc2e88c7f07e61b8c78d909f121e4b6a466c12700f6046c48883f1006e43d413b81d91bce36b44668750922308bc1f88097006e10fc2e8861f051a3f7c662841d1e36135c2a3825f18aa063c3ff8f110d4e002c7c585f6824f049c5a2490f883a047c2798ee486b301ac30f828d20720d646624901891a14ea39ac0d50ada22c2093c73500f6046c3e783f1045e049c12280d511ed049e04b843f0ba2187c1468127198a185c78d8547168d23361fe8eca8e6b01ec08d88cd019e1cd41f8822f048a23de1f988ac8e6b046c52f842f119a299c067822d048a22d430e873514ed23363e7807b087e174430f906900e223348088877163923363e783f10f9e40643f28743006608bc8338b1490ef3ffc1f98017003e21ea3e7c11b14c51eae1f892b48e8f40842bccda924190ade01b822b87e236b2093c4d90ab210ac146861f024e0fc402790192072338c11587e082a3014478841398fc61d2c1b341278f1e0fc43a3411b9c8a0adc08d91bb00be111c04b85d114561074020913f07ea1eac78d936f10ee120c2bc411b8236005462e411b856e03240a88127018a046c40e813882a3054403d87cf056d204e7d98c368f9f391404b87cf00e22cec61a841d227e21dc8cc84670a2a30da3e7c4470ba21f3a0a8c2b702a2031401d881300f515162a280bc90eb0fa480c415182a23ecc466815110ea0adc47b805f0192374c13b8cc507ee385412a849d03a20bac121841d120244fa47bc8f7056e03247228c4491ef23340a88875056e23dc810874b0fc61d2467c8dd304ee431c66281b301763b0c20e913f09062f8247bc4f7006e032405d83671b6224f426f874f083a44fc6918e76919b05447d988cc90ef010443b48cd82a221d44668e451689233627b8b47083a44fc1fa84670a2a3d741054151856e03240a84875856e111c2e887cf00f507b65d08c9703da321a414d0950f090ade72282b68f9f0264032841d256e20a478d42b7856e30cc5158a2f0f0610fc2e8841d227e45c443a87ab08ce15f45a187cf26ce00dc62882e709062f72439c3f71c290ade722878310e60ada43ac5d1084a025472b803b087e20a443b887490f338542bcc2550af121ce7d9887290ef10fc1fa83df10f521ce43988758ba2109404a8e57007610fc03283f51c2a) (ReplayFast.packedGroup 6 0x46c19a807100aa05440d74513908e401c19e437980d6144a093c05500d602542128f37024e011c1f98f5b06f1144e6ac84ab07cd049e8dd843f00e2015421285d1024d127e06983b9115222e445588b10e1a0d2462d444d9e6e0fcc1bcc43f10f10cd602382f39eb6034c3ea424fa3ea46ec21f85a70c12044a0e9c3f3213d056e035843f205620cc30491c481db015404a8425087e174437386b10b4203b435e8c1f0cba4d2a0a8c5eb1d8d049e08f8ec680ef098402ac0551866015400a8c5d00aa046c093815113f229b44fd8033045e056c12f824516aa074c58d80cf00a2215c42c89dd12522d9c594843900ed074e02a81d282b7015408d815114da0bcc1178033024e015458d8c51023609ac98f8b3513f629b44fc815b16ce0cbc0da84391206420406d83e91b822ca20e9c9fb13f217a20a8c12700aa046c0a8825f19da091417980cf04be10fc2e88dd51456215c96284e509ce277436688b904be00dc98f824f1f3e24a428c81d302fa49e486e8bec83a7028c443874906d6144c0e988ab0e1a22c2179c1271456108432b424f942216020a8c15104d5074e5e0884119a906de98f8a11142616020a8c15100aa3144093931f087e046c2e8861f145641a40ad81b7006e08bc5438aad15f6060c88741b782360154093931f18a205440e981b71559074e62880370306028c3a8878b0b3e3f620dbc037171206dc3c587450ea2419c05183e91b8216220dbc1d91fb2079c2be82cb1cc22f420a8c12704d628ac0a8412780aa046c0938ced03a627e45368b6513f62d541278b1b00a20bcc59a81b710ee2d9a179c41d1e8e2d9c21c9100849f049c08d80d520560b2408d8127048a015467680d51169074e08d8127048a015467681d3093e0cd42968037049e2ef465381d904f6341c04f424f8ba210fc20e803705e6379c3a887490f2a1d5412783791456374c13b83a710ed0de60678185110e1744226861d06f111366f387510f161132127c24f171111361b8844c85e728645288bab183601447ed82f2893f046c093805519da074c24f852d95be4374543449f8236049c122805519da074c02a849f177a4374653449f8236033c20e8f47006e015404f87510e9a1e2c3a1852d0c3a17ac459849f06f3374c13d8379177d127e5d58ca9189a419c2ad849f0b6e22c445784b9116d14b608d80cf11690cd6093826a856f0d1c1a488a70cce22e20e9c11b00aa2afc02a8c69056e046c093805519da09ac0e9833486f31cd42ad8c70866b00dc04f874d0e861d443c5841d1a3a135c60d818506f2187462683351952156c316849f88ce10740ec8fd903ce15f448e83c917da0fa445d4379830a00dc04f874f1a461d443c5841d0ba20cd46548379189a383c353844d8bee15f44bc43798ba21b1495e85f6866b28641bc42f390ee32a215bc11b024e43d413b841d1e8e091402a8ced145606bc15b861d1ba631342ad8734859318244b342b7883a3d1c635424f80a233fa0e9d0f504ee374a093c055024e2d0a0dbd08b036a1d5c3b88ec31eb62ca2093c0550236049c55f41af87e6074a093c055024e28ac30f811b019a06dc1f481d31eb6097c0d7876b112d074e20e843f0ba241a404c811f1e3617dc1e683c9002e19941f185a11e1d06de01b809f0e9a1d0c11790671729049e21f85d10c3e41a45158097232a0a342d08cc51fbe0e5409383e9213e152409881d102bf243c78d412780aa187c21f828d1fbe33141ca91950b4201ac81c8097119a08bc01b809f0e9a1d0c68f800b19e215f412f85d10c3e41a45158c512386107478d835f0bee1af41578f0f035a246a02ac07b00aa2cec093931f00aa046c0af8aa9036e2b2c0e98a7f049e3b3c56a424f89c206d44038a971b820fa413d927683a7074c4f0842100e2025c68e89dd09ce139456a8f9f0a32398456d8a970aba00d44fb41d3885610bc56a852d14fd06de98f811b15522784038825f02a22b3453f818302b62b5485880a082bf0154093873707e200bc038927321c228042158877174502d611888b480ab046c00a8055016a29ac4f2812700e2057c56e90211ba61d2c6ad87e313ba46bc0db845082bf046c02a8015016a29ac093825f15d207640af83e91c7e11ec54d82f32111057e038803713ca057c8d78dad036f200457b415f93ba025c9398a8482b7097c30f85d1036d02d602a87cf006e049c02a811b02be02d40e9824f019e056c36683e91b8210ac98f8071013e1d2c3f182b70c3a11442ae8ab515223cd455242b7887e0fa41ef84210ba217dc2c68587050738c443492c482b710fc1f483df263e056a127c43f02be049c0e9852f016a4c7c08d83e9213e01ac24e80d50a89074e08d80b5048a10fc0af83e907be00dc093931f00aa108403885d103a6033c2af842f049e2774271801f003209ac1f18e15079a0f2c3668dc10b42127c40b86eb0d4a0cd40e68dfb0aae46340be8a94849f2b8c11688b5045717ac84b41d3887e0f7c2108d1d109a139c2728e311f3e121c1e440b5887e057c1f483df024e4c7c02a80710236097c0a880b502b70fa401b8071013e1d246e081d302b62104127855d12d902d612f861f07d24c7c038811b04562ac462a8dc12566076405a8a9e82bf015408d815f089a40542af424f90022ad2115c43f0ba241a40dbc9dd09c608ac15b8025223a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5416d80d5145641042e88395071a04d40d688bd021e026472b85ed0d4a3c5a09ac1670237037c78781768213005400e81fd0246187400e8d69002a0b5417980d514560124820843f0ba204d44198dd5034206b408081090132380408d41a181aa0684745816790ce426a0adc5b9113104d630e8d69002a0b5417980d51456012421f85d1004e375409a81ad0202043c08480991c0241dc18284cf038615b209ac0d5002a0b540138135039a219c06e8853040d04d604c8dba804f28ac21f902b017e18248c4401d85e6048c5158015208210fc2e8801d1aea009c010801f00d601bc6ea85f102b63cda013c2f3003a35d400a80d5024618745159041087e174401388331baa059c09a81ac82cf03541dc81a11d16219c44688891116077c1a3816683430cf46a6863302db037c16e4167987e3a2c433888b225a2aec1c18b3e804f0bcc00e830b1aea00540918027039a04d604c80df03e1009e1798d7501aa28ac21f8015237640ac05f8609064a35641f384a50b5d007600a804905e60354091861d077203ac0f185d1041a35bc2f885ef0052009c0ee8f37026a0dd400e81ad02ce053c68a81550ada2a6461f8c5b11b2234446388f107460aec35a9128803b0bac00e8014826b3cdc179861d14560054820843f0ba204d46ea815b9ea6460c8308f0f035904d606a83b9145610fc05e902b02b605b4304860b0ada05546ac83e718a241dc0d084bd0291048e091881d0246019417985d1087e04d41c8931d01a105161d0899e826b048c40e8015009210fc2e890690246019409a8235047a021c70a849d060a3ab490384a70f4904d68bb8123826a10fc2e882f3002a41040ea814502460b6c08081ad072241a493783390a25048e00a804905e605146ba820d005235bc0ea8135208210fc091811703ee132425a8e14824706b42e8839120d2085430b838b24de462c3328122842b174437488470dda462c290812283ef0bcc0a285d1087e0e448f980cf1aea23d445a414585e604d40a281ad002a075421f85d120d20b5403681010132081a0eac2f503a9068662a8c5b0aba174a0aac8c311960d241a988c0828b00540248135087e174483482f301aa06b404c80df1c0207540a2883302aa3d4c08b4155835a037c02480991c02410421f82931fbe0684423860f231619948378d8c828b00541798135035a037c02480991c02075421f85d120d23d4c21f85d1026a06b404c801505e6037c0248e0103aa41a42d78155028907561748249058505566da8d6f0255051621f8015026a06b417980df00920264700814505263f7c2e8821b20d216bc0aa830b03aa150c2a481f107ba134a0aac1ad02c60bcc149809902ca3cdc21f85d120d217d40aa9115126220ba0aac0d50656015425b815511ea127a0a2c43f0ba241a400a8135035a037c02480991c0216bc0b28f3702c60bcc820806b13c604ac71980150b5e06b406f8099230611cc32681f10ba20cac2fa9197222904d621f85d105e605141c891f3104a0bcc0a285d1087e0e4400a813505b641a482080d5042a037c0fb421581aa0afc16e81f790ce225a0a2c015026a05140fe9176828b174421f82f3026a0afc00a82d502a203540a24151861608541244145802a04d416a82bf087e1744834814501ba037c18288670b4e22520a2c2d5057e01b402481f706aa00ac4338852826b04d42e8843f08a504d600a843f0ba241a40a881118092044411a823d026a0c14162928e826b019409a411180924854106802903ba04440a28f4c82a310fc2e89069002a0ddc024921502a1114e1c882eb05f20054179801d089b019498e882487230e541c88616803b01241248d6f041a00a400e8111097e1ea210acceb04290ec63328d62827f24bc4958923125a0c44490413581ba127409f919d02690dde00a804905e6035444b886710fa037c0888e011a810546106802903ba0542179c25b00290b767878172857b26fc4dd8705133d0ade48d925712a107b662a8c5b0aba24d20dbc0491c020c14036849d1ea604d20d7cc03165e06345ba417f893215520a8cf530221049e215845282373b5c18240eda14a434470440778ab2314a02ad07700da385200ac127002a317402a8269024e046c55f812718a2015403b82610ba20ddc04a89dd035e07b403b85d1087e015413081af012a109479b83771baa0adc0938c5109ca139c0a880ed07d24b540db817f1415054603b85d1087e015413081af023602542128f3706ee375415b8769024e054215bced1057906be02a8047024e314408d807704c233b41228095084a3cdc27284e70ba20ddc8dd89e3057a3e7c3b485192156077c1dc8517090e0b946aa40ed81da06bc0bf913d16fd06be60d913d171105466288ced048a034c1d8888711521b0c15b896105ba22aa076cbed02fe306a03bc15100aa10940d7811b008e03b403b82f28763034c0ef83b081db06bc03b8f5b00d601548cf8127023633b4122844d01da06ac9b3855e889b01ac02a8047012a1094226455f83be0ee448941af80ee157c51585d1087e01546ea8095084a06bc79b455f80aa02542128f3709e213cc03591bb233e0fcc96a412780f6015417b81268a5b1a8c19e4335885e014488041af9f463b1a0a8c26900a9049e02a826900f605448a5812681db18740764127824e054603b8055084a) (ReplayFast.packedGroup 6 0x16cc4dc424f999a156c6694249935a26c437e89ae844314b46a680990831086e37b86f105d618cc69c42178ad248a210ac44705221bba107d1bb24b9081e27b91ac83fb026c55741fb8886177a0fbc4e517b1007e21985fc8037006c00f40ed8df603b20f9c679076107c621e873883db139c5f741d58cfa205a0aac2f502a9070e2208378836f188493641af88420faa0d0c09926f505de1fc937682eb0264110416f886e180a0b6c02f041d059e43b8efe82c7173422a406380c641d20adc3090921055617f91be82a30d0c65b8439176104fe85281150fea06b2091c4cd21a230c408b410f929a246449f40e181c211cc0fd811680ef315403b8c508203063c3ff40618c6a1904368405585e20c041244015802a1e0a01fc03f047a07d40309208809319e434e864d08be116c268401f88c2007609984a0802b005477a801d020210841f5813f003a04044ee80151456043c21f801f00aa009498f90410ba230140248da723b1043e21f801d0202277400f8055004a005482086c90d763012080ca2b002a007412d9041087e1744080861d0a7e1464834810e82030054080825b0891040651582f3003a005482081010c3a14fc28c86c3216a043e069858f05050406179801d263e108400a9041087e174409f812302023c2c04b80951cba03446a9885510be44bc05d9335036a35b2080c015003a0bcc09f81232082099c06a81011cb638c2080d31f08424b1468e8e5d10de218442a80bb1b064cd40c183530692214c42e885f034e35a43e4810f19d203ac080413f84ca0052091c2fd087e174418091bb20d20e9c30f8292810f021c076891e822310fc032805507ee09548b2408585d60bb401f80651b8a103421f805507ee021200ec01504ca007207dc43f04aa0f7c03640eda34a3d2205bc8fb11fe1bf447e40b3937e26f4380899e80db01b474f8304803b0054133801c810f195463840859f0a10fc0328055007e023c70a81f502664822041c8db08ae23f200ec01d0b22005200ec0ed0106007409f8014803b00740d8808701da021400e8083022217c40598f370bde10fc0328015007e0bcc05b81f102460ee407d81548247118c3438fb3205218cc27a876b02de048a09fc065007e07f473c40b7802a03b401f8065016d03b607685ef0109042646d88fb0e0a23fa076c01d036204fc17980870212056c69d801d0106044400a85dd02aa03ec423815111be03b20aacc5b035e223444d81fd06a622220a8c15b1aea34ec21f801502a205d434b840906be07f407d815518b5056e6da8941096209520a8c0151aea34ec21f85f103fa3cdc0aa816b109e316c10b8db501f504fe00a85d1021210fc179801d11a635d40a88319064e0bb40438d3b010604fc0aa88470c2e351414981af00d602f46d38163112d04fe62d813591fa23ec38588da82130bcc00e8083010e042404241239122222c44493791531044604c836082130ee43b581b1111a221c44981090bde226c1a9888905c2056a084cc3f04622aea05bc0831cf1021e30e8085810600743b586048107021c00e810900ca021470a84b5010606c43b58914810f02dc2f7811105e604240688065010e385421f90e5002a08f42e8868102364142085c2e1056d02de00e81b1016d041683d802a816f007405b9329022102de00a8109016e1874515801d05e610fc1dc876b01a2048c085823d010e43943048607049e4d3c2b68da7020a314462d8ec91291048e0688a2b087e019402a8015021608f404382351c664cf4872410b80ca005401f810a82230054084803f25c502de0848065002a00fc00e82f30362034408885d1016e046e21f839123e504460fe810b87ee023a05bc015007e01942fb8dc50812103421f8055208202dc1fb80651eae427c83d81f0816f042c42385130c2e184431980b705ba2e4c0719266821705d40bb81c124122e4a084c2f301a904164978921125a0d2449140fb91c203ec41c88dc82032154436886510a221c439d40ed9116226444d8311111902ce21f86071bad01262769220804f071498e401d804e0054091801d0c3a03b417982db009245dc0f9881d00ca0344041809723ea00ac2b681052361009e00a801d00ca03b401381010359009e21f801d00ca0154091861d01da35a400a82d505b628ac17990410212009c433810b02ce214c0599208821710fc068934f012e3df4059c0dd036d015633e91a2804f0054515810910ce0b54032804900aa009c0e68853016607cc760405585aa28ac8bb8235010e0152084c06502031fd40f9917681db007417980ed089a03b400e82f3020206b40e28824820303b4179801d024645dc40e801520820124515861d0ba204040848867071a0e541dc85dd01a2021c04191f5213e04542b684a70bde04fc0f68c5082130e3406f811b090a0462076c5d105e600540248101003a01945158111035a026406f87f51c0203b4085810922ee3b5c90441098246005400e85d105e6040408881ad013222f42f88e56820310fc8dd8dd4803b048c30e8a2b002a0bcc820843f0ba2035400e82db05aa35a4080801f00d601bc1248dd50be23cdc7878769035a04d2080c1230c3a00746b4801505b60bcc06a8a2b2082042417e8d750342059c0d68101021e3c3c93783391e2d059e0b6816683430bcc0848d7505fa048c30e801d1ad2)) (q (ReplayFast.packedGroup 6 0x8c41f887992172239c4b8866908e2034c122830b21663a04220909f0b16129c02442f587e60b4e3cc90b91ab215c475842bd883e025403883f921823b543cc84710afa28dc51d807b1fee2e64169824f05790b4e03d8a371666439c15ed36b18f9093e74080650cd23854798824b80ca12a483d820525f107ce25184a9121502160428c7a82030eb41d480fa810b31ac3bd808501aa040412781f3057a0fcc47383f11516092c58441f385a611040f98ac285a72bcc4728cc28387425c6738d58820331ac04280d5049e070c08042bd95e60e0c5da424f8ef62d84538824987e645420e1c44718d6021406a877b038607cc57983f304de489c71c8afe83e708c41f88dc322623c420e1cc6b00e21dec04280d5017e111c476815b16162bcc40183f300d620cc56a909f2212128c0269077095a12bc13883cf075a0804169415b8af2379a080cb9907062b0a042cc6b00f6021408080d11cf608945a38b99047e31f2080ce45020230dc5a38e4502b6021c63983f91ab2056c63e85c90aae4dbc24a91bb00e2372462a81c31b6e15f42c58ce703de1ae413e84fe83874dbc24e91bb090612a42538be125f200d40c592090d061a9c8f8415b9c8a0fe40ad91b519b62a4c95480350afa30ac5ff415b82b6114454987e3000e31f43a58da1260a0d3a0adc42d18f904060ad8c7d179a04020adc15b207e2de42c292a882b70ff47fa929a810b31ac0208e4500f601941fc807104aa10fc70a83df092a0214068837f1d9a42dc81484b509520bcc89f8db7010e102c74086e3070a1caa042cc6b00f601c4036815b186d01b603283f91c2a127424a843f07be01b424084a91c424be408d920880db0fe421f83df04aa44fc6db840b010a046c036415b98d60fe40208e4500f610fc87280651c2a127424a83df21ce095403881e325a6046c08880fb1f0a0c9c18f815b168e01c46e9903f04ee155c043861707b607cc393415b87fa3fd45a34145a48e1e340f4413b84fe4942024c69509461c8c34d8049083104261b5872c82034a745b740b78daa352c72c40b38b0a08b401b932c80c3018437d80150166040408486db016e35cc7828e45048a33b44bf40b7802a1bec17e841d02761bc434e8e268167005437d80b31ae6018408080b70db6391412d88ff055e2afc619822f12fd040600a86fb02121b6c080410980c202de00a8c6e81670984515801501661b6c08482fd027619e405b413b8df6272c3868709134a0c8c4e4410981661b6c37d80150203021c17e40b3802a018452b8a2b016602de23d841d1db24682059c061002a2dac666824f09b2097c12d8c51193600dc0804083883a45c498d932280c3020c05980610be6011c4a784b70f31018605980150df6020c6b98061083a15b43668e45077203541a181088167005437d80610aba0bf436d80b304d202da059c0150aba0bf436d88ed0df6020c6b9806101aa0bcc02f80b3016f0ee40a28c4a81671bec059836d052502ce6bc8d6506521ed2041c0150aba02cc36d82fd00c2107437d80b7027602541dc856d010611ec0e18d4506020294482413b8df600541dc856d0106391406a40b784d21dec00a855d01661b6c17e8061083a1bec2b68e4502b6035405b9235010502ce030855d0df6005409d80b3077215b4722808301aa086e0238f9700f5020e37d81350436020a0e1c4b9098642e2059c6fb077202ca09dc2690ef60184215801503860994722813b01aa09141f988b511ce24941f88ae6838701842ae86fb002a15b44de82fd016623b437e80d5057a26ea09dcaf516c61eac64840618aba1bec00a80610db60bf42b6813b0be6425c03d413b8df615b47228bd5083a005409d86f7247648d489382f91a8e17dc1308ee3057203340e1807a82771bec20e8015139604ec47f82b31a89018612f842b0aba1bec00a82491ae601842b685110a3e146c5ea92d70ef617cc188909716c501862ae88ed00c20bd437d8d691aca264c194847b121626cc079807b1eb62f92030c55d11da01c437d806105eb0acc149406180c235ec33b8d690cb61c743268993133e1a644cd834718b1092600a877b0856157420e86fb05ea15b45ea8e450672092437b923b246a0be42fb813504c23b8c18880cd03862d8a124c6fb0aba10ac17a83391c8a01ec56383f307e2092219cc47b00e2107433b8339095a130c2c3858d21720f2c7188d39002e00b429582ed0ef605ec771918d07ca2d8a191d2ad064616348d043438be60ce209dcd69098e12e426184ad02b6266448689b5136226dc1f6865902750bf637d82fc82b7086c6b484c70972130c19c84ad133224344da89b1222e26dc4bf807502b50ce625c84c3079102ce37d80b286231dec22887e30e96027c7f5803717d63d6c64842f58df623b415980b385ea02ca184d15710650c0691d86f10d3a10620b7c7e90fc220ac3ec816e828b051462c42dd888201ac36d842b0aba1f8416e90c90fb209dc2cb8cc50a820f9a17ec9bf246a35cc17ac21b21f90bce06888ec858709f416142e98c1a208a16ec44100d6157421b86db0fd21f84864882b0fb2165c72583e708062402161c5cf0586442a162c5cf050210a474842c3905a1802080c6af02010afe1408964857b05dc19142bb928a266c1a5899285270af4149870f0e0e2722149c2bd134a1c0c4d042839376) (ReplayFast.packedGroup 6 0x21400d80d5085611443f083f30fb243dc47384d907e22c02141c01b007e0214215855916e23c24580403f807e01b603d801a807f00fc0238f9700d9038625184a7050626a2036c06d007e006c042842b01c2107c8aa917081c3107c8b8857d1fee156451a8a31172e04249b58c7680db006c03d803f008e3e5c01f806d01c109262c28a7e80db00fc17a803f008e3e5c01f806d01c3006c0708084846b491c96c850481c310ac1f987990afa42f41f987990afa10ac2ac8d09102a1bd469487e9089e0c446d1827b1fc501b601f82f7003600fc20f806d010a10ac22887e1083e01b4220804713c646ec04a842b060e0fcc2b687992172356484f858b094e3b6c2cb848d03e626ec3448695062a26f4328866f106a366c63c87d909b245f41a1853b07020f62036c307010d00fe00d807b04de09241fa8065007e010400d808501c201b47a78f9701a2010426d821e80db01047cb842b09b611443f4882b07ea35642cb807100e601b48e8898481c30fd403280410ab2038411a421f84060bca070c55907ea01c42158d59218e1fa43f087a10fb20ca413b821f07ea35649b782a1044a4be4254855300da3b8a01fc01b00f60384124806507ea0dd40688ecd06fe00fc98d834a86eb09240208f9704920fd46ac8597010a006c070836f06ea1d2c8108c3486eb1e744088c3520421d443c586f5045a374c2c289f1054a179c3e385be86df10ac2ac84d9218e0db654987e306d3001c75040e1803601ec124806507ea03841b0c0d11e9e39ec01f8201069712a41a5917081c309241fa801b010a4dbc2468361085603845498451006a1f8c3a5879100e2391409f806d143a3002070c0710aae391409f806d010e2f7c63b8feb006a17243a884fd0dea1a9c7c380e114410d866ac85970856156426c90c715261f8c3f487e1000e1d2c82787a10fb20d0c88685cb0a7645f4194838104ee36741ec41eb845a16140f5434b880e0f82124c01b0696035403d824914c50d2e00d807b010a006c06a834b07e6239c1f88ac886a700b47cb434b80f621ac03883f311ce0d4c13a82490696425c2b583c70d8e15f40bd836b220e07bc563434b88560d2c81f8ab686a70fcc2158e3907e20d2c22887e324262b021a5c55915810ce612288b48653427c9278cc486230fc45444307812e0fcc02683cd0796164c02440f1818a03c2127c1931e1e049211ec06508ba11644e2802a8037006c636423581a23d3c4768203897640a4203913e827f0fd46ac80651aba01b424186491b6d048e26c85cd1b8e00349414049a376278c024411b8d72441a06ed09f109a125435c40a5831e349471b40638c6e4bba00dc063003602941f990b909021e6420f809518e22afc5178a2b046201240698deb11690126220806b213e356409584a3095215c40248368814b018c00d808518e22afc118812318d244ec727847b0ad60cfc0528e9719ca37ac5ee897712e6158c08d880b120e20f4079865312c60dbc4be40a598e231a42b5847b227628ac517841f01ba162c05287d081bb31a4638856b067e2afc118824512ee25cc2b1811b101603743e0846882471db421884d90eda0efc55f8231083e048c76f8bdd00620ce468941238eda0efc7e9411b896625d4298853312fe256c1ca8aaa80c7006c0318085083e39148b8857d1fee28bc5ca8c6908721364084834b18dd042620f913f08e20fd486f91710b82011c04a90e7049e3aca078c3f90f32430474b8047012a017c5dd8efd0402343c823821302064d12031c08500364304023809507f21e64078808f11f2042426084a709723ae40488fd100c60c1a084c8e70b6623ea078ce45018a1db46349369172903764b9890701e2029448d401b810a006c06e8b4301aa04241888b94821311040358d3704ee370c55f40dd9686391406e8467003602142418c71145631a45ee84d903163fac82a874f0aae348c8a0898d0d4e314407080d11d9a225c260810881c30fd4032844126de356409584a9093a47c4396918725f1037600d803f01a201941fa913f080e01041e78dd707c20f7c6e2840b093a31a406e8bdd22ee051c3248219023601b49298c33022e374c9168e8c81bb0fd402083cf0afa393201fd13f080e01041fa83cf1cf634fc100837e8037006c5a183b30ed9006e00d84831c8a02146348b430eda2f741948fea80370fe402080851b6e0f2c203840d0816006c068803f188241a404786152092269c0469047046a42da047cd7123da261a01fc57d1c8a1f2c435803f06f6038201fc36109b24bc4637401b87f201041e5840b081210342038db71c8a021495c805f04de164c2c580dd01c231048348465024618541478f85011e08f410281f5007e006c32684d10dc634e2091cd71220a4b8417f8a1503a2039c32686e318e103862be835281bb35740a38bf3046a081410181f501c2006c06e8123027e13442b686770e361c543268c0906090d4e6348c6f0b920db47c3881506a6062c5ee436d8b923e1c40a881f24920d4a1b0cc9516ca2f346664353a2922d721a5c6191ca50d0e21b87d90fb614f48fb85fe86733a843a04329a4221d22193c08711d90b9e0c482e68647010489f83cf080e39fc6eb431188720942014c029003502160428c46857b14043cc408598f631ac042809500e2107c15e8c7f147601ec56183f31f2a))) (q (q (ReplayFast.packedGroup 6 0x4ac2548edd05ca057c2d28e3302a60abc159832a855710742c68448821f0fcc6ac844100d60ab466282ab050a06c43b58ee3021d0cf61f9909f093a35648a585f90096120c1e78571067a3ddc0e882f90b510cf61f98d590bf2012c24183cf0ae240c46624221867a1a8411043db889a0974226906308b210b41ed8b9088b309845cd44578a2a2e6222ac7e926a5114e1f98c06889b23948318b1481d710741f980ea848f1a1412344499e5e047a040c081089201ec2268453169609648a18c3a88a7452c1ec8c7c889b113422941039ab201ac04b841f008e096406390b9014e3e4c081883288a72d2c1308c80889b32048a58f5b18fa48f45f244498102112403d845300d64564226914b168d114e8a5844d07e237e461b85cd1b92095c62a444d87e6427c246828d198a06cc13a88050fce4c32224c01500f601ac8ac84491691112e3f087d907e60ca2224c07b002a0a346f38429229631ea214c55908561d243a587d90fc621d41944275885615648be416d883e1a549a881279aa242aa075c43d07be059a040c081019a09d41f6805101d632045a5807b07e63d6c6ef8be51876232474340eb802a2d2451e8a4100f60fcc1f8816d169200bc03d8051085e13dc075818b1b56049c67d888f0aae31ec0d98d7f035109d60408275141e10bc8088b3b07b6095c59f434da0222cea13ac081173a01ec13a834d162a13dc12b8476869b033427b83f3069a0d1435983f122a223ac3108d6a869b17341a6802f22a2188434186ab04ae316a1a6c257162d09d68a18b8c82a70fc444740f9887e107c04a83f30f3242e41ef80630cd23ac41fe82748103054c20f8a2b085201ec04080f91f2a2f9207cc07b085e0fc422787e10eaa422c21f841f07e63e541ef83fd17c1020603d818101b62a9c0408c7d00df0fcc7ff87991d4e01bc771408181b606045538031085e137c0a783f12022113c3f187f901021dc47618e7300f610fc1f990b907be119c1fe80f90a1630dc1a6825712a510a65ce841f085201ec7ca8b7a885301ec0c08a2b13fe0fcc1f890b908ce0ff47338b9887fb0fcc85c8799083e0254753875325a10fde3cc92d12171054e515815301760fdc03d83fd19023e445f243fd883e00547ca8be287ef01ec12e841f07ee320462c8a45031a059c1f98c7d21720fc43dc43f784ba107c00a8c57148606341f987992172119c334847107e2399c7aa8c7a87db2e6c00a8b9c82a702ec515825d07ee10bc21583ed04b2054c20f89ff173a2dec5cc864f08f2122c7aa4153885610bc03d815317310fde1ed83ec82a7107c21e86b307e61e6485c83df0afa120423881531eaa30ea1f6c25d04b2450c6174175883e0fcc21e84990f3242e41ef859308e205d21f5c4df0b9e3bec3ca80110f590f96220806b093a12642a243e188123e220acc18102b10f7601b87b086270fc418943db87e24e021ecc42b1e110c9e1d3856d064d0f4e2779216878f179c2f1857d0806381c1e743178ff2368479d83171d750ece72f8eea87631dec5af4103820600aa1d6c18f01421d443a786f51a46063c923917913190b9e01a82e6849f10ac12741898596062407a4145859608b42c2814485871b6c16143a78c56005431443a3806a0624696439f87a61142189d2010f7a100c189844a870b10bc2158b1c82df09fc0b743818aba11421bcc77b19822fd4649867f198d000e0c28d8f00062082082c3e121d2041214fc6b305962642114c39f04520a7a1a1c41b1d7a424a183c413042e3882127c42f179104fe04a824e82133e5c6514085803631240848085003631341a1807b083e0fcc18382d28213021400d81090436310a084c01b010a0d0c03d810901a604fa084c93d07e61e642be8a1b02124aa4625432380ca21ca13ac6471f75087e29b8e5e810b006c59e83430036021406a807b027f0fcc8a88ab8810b021400d8c4d04ea0d0c515821f00f6391449e813f188a10ac8658bd6827f0fdc84f849d1ab246ec76a8483032a45dc09f840b1b6e0864191864901ba1b7c12181d1075a1794662421f81a201ec0208e451d9a24f410f43778eea36a481043578ef62d4a1a1c01b188509d600d80850686310c72283570ef609d45a9435786ae09d61f98e3904e90d5e3bd842b1e122b721a5c67b07c90d0e6218b3d187e0bcc622431587de1b5a179c4d90ab2029215dd2090221080e85687491bf903863bd8b1880db368c40a800b243100fe3bd8cbc803701b401f80850036080c17980471f2e0fd4141841f227e34d415d8b330ae2038493f42bb8506107c89f8467057605ec28a8c748577107c1fa8d35227e19a413182090402315c97c84bb128a264c15d835716fa26f2179c203008e3e5c042801b007e080c1f990b90f3219a4023841f012a0bcc0248c8285e70a0c85c84670f32034c74b88e711da05ec6f584bb0a2a22d444180751601080e1018e45007e080c06a8f0106850a0e2ac8c74840700fc5a4803f18ea006c141803f010a15640208a55062a034417982031d990c562ac842b207e30e409f83748507006c01f8283010a10ac1bb8c57062a0d2c22887e30e9644345a443778506006c01f8085062a0d2c067842b08a20d0c3f1874b16920dd42419193039e4a5c4518e630ffa2a321bad0cb17c50d2e5b88b0107062f0a1a1c24520e222d218ac283007e) (ReplayFast.packedGroup 6 0x1346ac909f1cfe15c46628ee3093a3e0c17682f911de074426a916b0aae42bc8c64311885a337a179ca2b2376110404b8b49057f3e5c1f9909708f6103c2c693168553081c15f8f0105e60aa484b42f387e237e461d42bf9e02096e8a18b3a83870fcc0e14207968a452c8da8f0881c3004410382f304b60c44070877b057d0c46188877b20c62d8a188c4e30aca37a40bd92f71cc50bce103801114560bcc1888ecf01d62f0a188c011040e3b3c1798a2b20c603ac66e42f385e60c4c767802f178a0c4493443139d9e0bcc6098c7685e73b3c5a24207840e01ea15fc8e51771096e1d8877b197e2ecc12d8c131979096e3bd8bb3197e1b7412d8c8e840f00441278f09040d0aa62be8cf31bcd09b620d84891cc24afc2954207840e2c541f98e390699081e1278f091689064633e834a8293418c63b413f8b0e163423d841d10fe408c7cf410d89123e3a008c011157201ec00884f71456043404b91bb00d611040c8801507e6452c6ac909f093a12540a4813f083e011c3cc90b905a63a042c9812b09463cc49a681fd83f200aa09fc01501aa40ac304813e83c30e9c3038685219d05261f9909f093a0954426914b088201ac8dd8a2b21be120c06a902b106644242a28f7d245a06840a481e083e7198c742419183221104035809707e6427c1f280d5008e437c0824191a29613dc49e815f0322189c04286fb0ada0fcc6ac909f0f3242e44d4864903e601d44bb419182be011c20f8441237628ac1f9845302eb0aac3cc415f81aa0fcc82541538c4e04fe04286fb064d04e61f98104821f10742ea8edd16610436008810d021e034c09f8015083e011c05384f7145604e413180f8827f034c0878199187e107c02380a702f600545158c49027e05d4136413f8d6613dc49e8312821b00445c78011021904e620f84f71f2a06aa087cb3d141e2e3a086d06318950046008807a814b012c1e740778ef62bd2008c077021a040c03b8011021a452c052810d051a298c05d8ac308523a4a052c10d00d60a3467181c7014a043c56181911529043e9138a710856112c86340a580d60a3467181c7002a068453180a504ae0aa2052c4f7014a100c57684d91b922c1a052d22715760294562401180ee057c0868ac72296004412f8a6309ee36048db922702a62b12008d14b027e2b1c8db9227085a081c00883f31bbe04e4530810f14d104fe0fe84f710ce3d6c15f8abb14c604fc56142bf885a46dc008415f945601dc086815f229604345639227057e10b453190cb15290afe035825703420aa67c9896682bf057c56341fd95de3d6c179415f82be081c8a581fc840f2aec5319347152907f6562922709ee057c0d8876b088246ec20e83f3213e125415583c9094e128c4a3893b0b6e250a0c8c4291d0d057e8a5815f1576298c561818f027f430c00390be802313dc5398c57156607f42e7832f00223dc2086ca2b021a0ddc53e825d085e06445638015027e0d9a0c8c207244d04fe563813f087e00541f990b907be119c1fe82be827f10fc20f82a70c9e0644245841309de0ad415490690c2a168409f43eb9d02164c7984377821a0ddc18d8a63158a216c12b8ab686ef0c6c55d8a631eca2b12179ca75161a0bcc584431b802a2b1a086c10d04ba0c6a1b3cac506ce2aea103c20713be0fcc75384ed07ed0d9e22887e30ff20d9a18dc10d04c20ddc18d4207887a155c1038d9103e20fcc75386e507ed0dde2fc806e86cf2edc05d431ba61e0c6a15fd22708a21f8c3fc82bf15290c6e913842d08a21f8c3fc8a9507e642e423382bf9576063428a850d0d662c1a086ca2b14c6043418d8a7c821b03ac08641398272114401b87e3187a2aa2086d22709ee04348db8d8102a60d9c7ad82be86cf46dc5468367160d0436913810d06ee0afe1f982be86ef489c1f98f5d0906464c1bb42bf885a112415f8ddf2196304c55042bf87d60afc224c42d219629e21f5c42d21962a5a1bbc3eb06ee29fa1f5c42d18260f6e56b83758b9e446a1b3c42d0ab2431c09c87e1000e4a7c82d8ab2827304e4228433d809e3ffa195d0c705671f840b3c755050244647c0410f87d62992086c10f019a13dc3b581b114c610b40b38ac5021a2aea0b3c89709ee188c10390cb1122276c20e862302ce15b2087ca63021e057e7ad8ac482a710b41a780072319043e0868c13150502061ef82aa80ef020403d83db00ee040e1f9810280ef02041ed807b145601dc087815307e6427c2468d592296057c0d988e5253a2d1c3ba82ad9b1209d20a9d14b02a6156412f8c7a82a7054c12f842d06e9054e12f8b48821f120c1f98d590bf2012c1e7909f093a452c08782ad02bd043e24183f300960f3c7ad8d59229617e47bb85f9169231ec017836719ce10a203bc42d09ee043c2e483f3229635640af82b30ed6054c3ba929d00ee00bc86141538fc61f843a5815285670fcc84f849d1ab2452c2fc804b09060f3c156c2ad03a20be477142ad87e6110403585f921d206820afc597198a09dc928882b08a9054e0d984f71cc639d495280bb121247fa087c5f909ee0fcc8a5909f091a0cf43b581b1021e06cc0a993530fc61f843a587d91cc609d45bb415387e6427c24e8d592296110404b84f702a6074417c85a91d6a191c78d415387e6377c220841d213e12546ac806b2376025c15583c90902)) (q (ReplayFast.packedGroup 6 0x8d607584510fc61fe46d08234848310b416e83808457048446a421b884e09dc0278f6081d701ec07582f5158903ae07582f705ea0c6c17a82e901d6004414d80cf002a29f413f8297045622fa075c2bf04ce0afc00a82e905ea01c400880eb04820054008821b151e249420a8b088437004413483f31eb61e642be8335061a086c8638ad4861b004488587bb0f26431c3c48c55061a2a7a19ac01114fe2a2c13e8559045a0dda120c24116050afe979807105ea0ba4075801500220a6c19a801500220afc2ac8b09151629c49748ad4857f005415f8a8f14ea25b456c42bf802a004415f8310866b2a245378ad31a9e459c581431188a21dd42178a8e85d30bd456282e900e200541ac424185362b4c6a7824085d30bd41ab8ac482bf057c00842c585d20b1217ac33d008e3e5c00880b505ea0cf418883a307e20cd21d1c3f32172119c86f8071140e2f0c5c083f107460c4c1fe8b8b178e060473343a385360a5c313898317950cd621789f300210c4619e82f5016a004411883f321be1e6485c83110afa3ac42b88ea7066a08c45e18ba5178e0fc428e9018867b0bd4008833d1e020e8a19ec011016a0bd49908b1f178600bc04f874d0e961d0c3f190c71bc60cf45e3436784fa0fb217ad2f3016a0fcc1f8801105360914118864a816b02d4164c04706ce01ac04b80710022452c16482f507e60c4c86f8799213e41ec0fe42f5883e011c03584412376025c038829b0c4e006c37d830107e6114c3cc8d5921723a04771812b04c61a541da8d4485930d9c17a80b586ce00441d1804d1f2e00441b3829b01aa40ac05a914b064e1bec164801a87470a6c13740b580d6110414d91091bda189c05a43779bc21dd21b3c071002a0d5c1acc0470209057e14d815e86af004414d801502bd04161f9909f092a3d6c20e806b0882025c08283cc858b10b41628a22869b0a8413b832886730a6c1188338827719d4753804f0b2e34647cc813a858b0fa45268d58857f1f8c370821b8f7629fa103c3a107450736217842b1515049604a81932206102409241c3885a10ac658419b884613a40cd8faf144a14a2098c06b10660f942a283e7077a3b02084c06b088220cc2a281310fa63b02083c015173500660d98358802300640838109008e0044570877b1f2e2b72084c019020e299c0088ae10ef62b74084801515ca17347fa82068213006408381090ef62b7400881c315c1042600c810714ce0044570877b15ba04240e682079e022b2a0e6c1070032005442d8ae482130064083877b15ba00445708ae71e0200640838a81085e299c1ba8aca820f041c10d801900223112082c0810209041e08380190212073415f8e5b009a081c2238015012e28ac3bd8b53149e328c23a83e91ca2162c718834d1e110afe00c8109039a081c00a82bf0ef6321483f8ca2857f0d5c103cf01002a09ba0e6c109020e00640e1877b16a6239465241c3838643d2084c01900222d5c08483d91959042600c80110ef632848a581078032081c02381cd0ef60b1415f80150ef6011c084842f0b9a393c1f88106857f1dec02382bf058b3e5c5d442bf8ef60bdc8318ca4839b081c00c801114562eb4217877b1942073415f8cad07e240442278c890fc21d54845831318390afe3bd8ca114a628ac1fe42078032081c5c7842f0ef60afc7848b52857f3c045079011169d081e00c8011175a283c5ab41cd802200645d69063195d038651582070399006603d80e1002200640238f971581041e5c1844e803303840088ac100323c045318015158a216c55b4019945600440708ac10032041c53e8097088246ec15f410788360fcc23d90971d9e38e42be8a7d1ab2427c24e81c31dc615c473f897b198a0bb417c86f91f060744274916b0a4638341db85570c4a351458892a9161d006651580e100222b042178107058a0fcc7cb847b212e38e400b8019005a103c0c88367027e16342c38f9f0aae3c7c35d890502f646321b3c3db16190b164e98a7314ea0fcc767916f1bbe29c453b82c514c9041e07080111582041c6098ac6820f29d4140810706973c0453240e181c201ea0a4c66312f61b3a070c14901c200441a54365a2d202b21a5c04706963e5c00a8c748697011c7cb914304b230d2189c047083e10fc1f984530f320f7c1f5414980f60384081807b01c200440a44207833613a41ae8423087a12642b2916306ca36447d4869e839b108c04a843d0932138c2a891d9040e10646cf839525ce073417f8eb48293011c7cb8b97008e3e5c0a44311806600c45f440e181c20c4c188801100f600541f9884d06960d9c63a841b08f6425c71c8f8322d609ca1b3c01507e62134223809706ce106c23d90971c7213a42be8f83205a14ac2e3817b1b7a398a1a5c3f3213e1274246828d198a06cc223806b07c6452c00a81d105d60d2c63a847b212e395471c814d1cfe13542ab8c7b01762f8c2158d4286970d9c84b857d06950d9e8a583d918e50d36017809f1be21d2c35387e30dfe1d8a189c31101c2004403d8313002a425c2be8a0f17360d2e6f387510dea407c7844313941e2e5a188c0e100222d1403d80151f2e013412dc25b16910bce2419288855333e46949286840f15946b340e180f6038404b8011145611048dd82070552452c17982bf005e106c1888e551f2e0fcc84b847b0386) (ReplayFast.packedGroup 6 0x4600c801118e900660168071000e0104029809b0032020c08280d08033014c0168019002231ec6248c8105060122029c071000e01040378105000e01bc77a802d00320044127805318960fb463e8c3b0ab208b41cf4053800e01bc01683f5083a34d40298019002201dc2f585f3052e01fc0758503131103ae13f836680ff2e3c49e932a80ef01bc0039323005a00642338ef50a2a311c9808c3680df00b400c8011000e0fd463d8b49189232041418ff70c4e1dd400d816f1735014e00383f5083a34d499180650976128c98c8dd8809318bc3ba402d800e032400c824f002201240298c75172e31dc77a802c80a7014c024c019000e0324008806f00ee0fb46408c7d1dea1564024407780de001c0648019049e01dc03f80072646119c03883f500ca06445cc845702e2061423b8b7b01d602ea03fc0071dea0cac03f40eb866e44da03fc375186d01de00380c90032093c0088b9b18f60a0c03f406f800e01bc5a58019000e01bc94e80c9049e01da03fc2b308a101264b68c3a805b0dd461a40118092006412780110bba00b449e84510fc61fe46d0815301a231142ee8627010a001c1fa90b908ce01fc79d8cb080ff177400383f50f32189c2be8e71010900b60168c77005a001c0378049168a304c5cb4053800e01bc5a2402d8032014c016800700de2d2a029c049003201fc029855918262e6203fc00700320124037824f253a01de3ba87e1168e059c58a406f87ea032c3cc931b2171014e003806507ea4aa42be80531bb20abc766405380ca0fd475440498022177400380c90032070c3138c4b000e032449e84510bba021416e8c468023004400c829b0bba0124068815280930064008824f0536177400383f50f3215f4313808501da42f2008c0071fee0064008842d253600b48da4011800e0fd400c8ff700220b1400c800707ea3fdc0088c77058a00b61b78c7c802335642cb801116e6136c8fd8774802335642cb929d08a21fa441591d108a21f843ec87e30f222de42e689ab00220ca200ccfb3000d004613b9284800f014c3bd8abd000e10ac0298ac3000e10bc029914b14f9001e03d800700220064075809b053617741f9843f07be012420d8f9708f6425c72a8ecf1c72005c016840f1c2a0f8c549849d0b4239fc2ab8f830b2a135429385230c7203540a681a70642078409a8084809301242ab8007087e0fcc1ef805300e246b42d686e71ffe126475381f1002e1fc42d08409259101260248019002203ac029825114f9012600880eb003211443f1874b0f220a6c04d90f504ee058a003c049002200643bd80eb00a6001c03b8a85047e302c13f85bb0f3501b637d80ce800f01b41f98049000e006402980eb002201bc84b857d181629f2037c01101d6014c2d6813b14f901b60298ac680931dec0298abd0032026c0af400780a6001c024842d085646cc8a58b088093001c00c80eb00a62a4c81f8451009200d43f187e90806135c3a58da10f4220ac2f085e3014215f427d817b00fe01b413b801100321dec04d8053053603548158acf1ca22bc2003c011003203ac02983110fc61f843a58da10eaa3fac04f80a10002001c07c834f151e10bc03740f982f6100c26b85e309f601fc68c8a7904da2a2203fcaa304da2c0a037c0eb00a60c443f1874b06d2027a036c01101d60a842d89250809303ac00c836d08a1006603d805301d6004400c8049039a01b452f807f14de01bc84b40cf8c4e021203fc04900a600640368a7114be004457580ea80db011c7cb8053039a03ac008806d07e61e64037c57d00a901b602981cd01d62a2c5448559046a2a0c13182492179015613d806d1a110126029801914c601241f986750f32013c2be82be809301bc02989d513ae0ff200cc05300920064537834b01d600442c2822d06a64cb200cd14b009201542fc805314e210ac4e789d101d600442ac90c70fc61fa43f08da10f421f6468480190b760fa41a6401981d6004486387e30f22368426c8559085617346848d5722be3aac2c1857f0d52004c1e08fb70ede09dc13c884b198a1a2c00c405580a629c4008829b01d61774313824114e90126024806b233e107c023809701d617741f990df08a6427c1698799093a0c4c07481fc80a700443bd80eb0bba015407c80cf005e379c3a6874b0e8608c41f88baf1e120e0c0ad8de3045601fc6e88a051406014c1a2830f0e1a0a9207cc0f900220a6c11883f1019e3c246e1821b1e21033e02a80f90ef62d0205ac47b0836025c22284e30aca3e346f4902d0d4e05ec2e3868280ab03e4008829b01d6177411883f1016a033c1f99151115a28ac31383a7048a35d4185805504aa1bec0f18e3901f635049298db5063e220446288e911ae0b447a580f3106e238c3d38481059e1a44475834516fa233a07cc0f900f5085e275821681f3011c7cb801105360af416480f905d2107c06980711d2e3e5418981aa85d3004414d824507e208c416480d311ed03e61648263057a03ac2ee807101f10afe0758011085e368a07cc19901f10a9600882310e821e746f182a1074a0a9215ec07b01d61774008829b0c4e0fcc11883f10579012607585dd00220a6c024424184820212024c44100d6189c04a8047083e452c1f983cb079a0214169909f1ab204ac24084a30092339c7718301198a0bb41318ee10525)))) (q (q (q (ReplayFast.packedGroup 6 0x2540b64109812e042206ed1bb01b9060e039833882cf10ec0b340b7809a02da0abc18302ad03ae2e080ea80c314bc030432b8866482a18dc6390635043620d810c82ab0bb40aa402989e2414a012c02500510ca62439044823f107408f40ff8c7a03fa089c44502250c860268474863f1fcc174431b8c6218dc319848b21090626680876c81ef1ff4115400f8bb61d443a6878b0eca03dc606800f006e062218bc43312dd0c461c783d2861f0bfc2d49064861b09fc4218f9925c900461168011000214e2008c22d04fe0042032c0650a99001e0038cec83bf001c0ef430b800e2c8a183c007238d0c0600391c285ef001c7024227800e089a17ac00719ad0ba60038c5085bb001c5b542d3800e2da2168c00718dd0b3e0038a288593001c51642c5800e29b215fc00716850af60038b6c8567001c52c42ad800e295a152c007145d0a6600385608507001c64c4279800e32e213ac00719a109b60038cd884a3001c636424f800e2fea125c007195509260038b648483001c665423f800e333a11ec007199108d60038b668457001c635421b800e2fe20ffc00717f907f60038bdc83e3001c5f641eb800e334a0f1c007199907860038ca883ab001c63841cd800e31a20e1c007184d06460038c2882e3001c60c416f800e30920b1c0071559057e0038c2082b7001c65d4153800e32da09dc00717e104d60038c8c825f001c5ae4111800e32d2083c007193d04160038af881f3001c55f40f1800e325a076c007190d020e0038c9c80ff001c619407b800e325203bc00716a101c600389fa80df001c5ca40118a720a8400580110f39019614c854a807f001c621401b860e1b0439440118f0e07aa003c07b002201bc00383f5109a017c0c8803f09ee00540828065003601c463d842b0506431c8c890cb0fc630e45f1874b221a3a4c62b894b017501be00d80ed020e0042032c0770036001c008801500f63fdc5a4403f8106006e00380710022010403d83f500ca38540c8848d00fe006c082803f01e20eb407c806f036612748f982ba81f3025c03283f5032238540208c55093a0aec98e8027036602ec26f8d8f100e035c5f0802b05b20d42078c011000e01fc082807b007e006c0388e4500ca0fd470a8191008231cc24e82bb263a009c0d980bb1c822f7c8bb8483040236da01fc105003600fc42d836f186d01be15690c6807f001c037801b80220054003803f00fe01ec7fb810501e2044407c843f1bae16841fa8b470856006c8634111800e3ecc94e40f1800e01ec03f8e451fee2d1200dc7e30fc20c5c3ec80f1003504160038fb300f503e6003803f00f601fc7fb8b3c81e340cc194407f80ee001c03d8e4501da01fc5cb4077800e01ec0388077002203ac0768b1481d710fc6eb85a100ca0fd40c88e15008203aa076c03f000e01ec00880ed085e02a400a80f1013603447228c751f66207463d8be30506432a078c007002201ec00a843f1bae1684054807700ca0fd40c88e1501da01c40208b4901e2025420f8799217213dc2c981d508ce08f43a98f3118f614541318bce81d7025420f87992172164c11e81d51e6203aa076c42f0152001c01f80710022010403d83f500ca10fc70a81911bae168403b80ed020a026c0688f4f1cf604a490480f909ee3ecc24a9029096a0c9c37483a9219d03e672280f8820b03b4054807b00ee098c003807b1f6602a4078929d007e4ce459e40ed8152001c01f807b00ee01941fa80ed01360d8207cc251188903b60548007007e01ec03b806507ea004470a807101e203b4003807b1f6613dc03280d1168e4a946c2876b121103c6003807b00ee01941fa80111c2a01c47228b4501db02541898799217203ae86f824a80ef0044003843f1bae16841fa803f002a01041bf8eb3083e034201fc011002a001c0648077173603b412b8011002a01dc003807b007e03ac27b92a301421d2c3f18fb3218e31ea076c00700f6004401f80eb09ee01dc00a8c391f6631ec141896c81d701dc041c011002a001c7228c7480ff0dbc7d98b9880ef01dc12b807e80ef00fc003807b00ee17341b78ff5102501fe03f807b000e00fc7b2836f261101fe0038011007e026c03d83f5087e010403b823b1a0a39148bb9035237206c415a85bc80ef00fc003806f9c8a216c61a4049893a01ba01fc011002a00fc12e8049169101be41d81108093001c03d8fb3007e0974024929d01920e1422887e31b42095c3fb4049807e09740248b44807f001c1fc803f04b208ec008804900822d1403d843f1f660c8c97c9177206a12bc94e876b0362245a01fc049000e28ac0088015008201dc20f84f901960fe486f90c10f3207fc67e92d31d6635440378d150c7a439c2b88c57046e06dc01f8661010e23c4357837880df001c1fc87990afa437c67e80cb03fe430420f84f902f628ac008801500824b4c7598d511a2a18f48738571046e06dc330808700fe4b0c037407f8ef623c465986ad06f101de00880151692012459f8011168a001c00a807b1f66439c1918b33091a102494e86b316762d1c03b8585025e205440d80bb0fb2348c13a8599036605ec732876a80ef391c59d406f98b63a9462a405382ee1a1a024ce45000d00460038e450021006600c8e90805b032407840198f86263a008c07b0022001c77a8019005a311463b93011869) (ReplayFast.packedGroup 6 0x3e43b6802f0762027a00dc00300ea02ac0e6801504a2012407c802f00361db424c85c50195006e03a8003009203e40178051013602a405581cd09de005412882a500360ba40c786b30146361c04787510e9a1d3c0d981b123161bd43df87431a46012c24180df065a0d6c1638117026e01e41f483c6803701d4001804901f200bc51580ab039a005412882a50036032e1b481d48093000c51580750156073400a8251054a01041fc800f081601240ea86ab01960ba40c780a10ea21d3c37a8d23078d032e0018a2b054a003c205804903aa01d405581cd002a09440ca839703f902ae00a82511c8a106c23d8f8d01f21a9c01790fe8133026c27b81ad0616033442982e9002a110c359889b0da609cc1a7840908160a2c1de408f819a026400a8a2b0886226c369804904e6102c1a7401b8ad21b9c31083af0036012203ac003002a28ac0548251054a0afc1fe876d077e10d402e80750176023c0e68417063e03e426f801504a202a407581fd030200c406d85cd1d421f5c3ef87570e661de4056824d1bfd023e04a841f0ea6011c00a8a2b08f63e34849825d09ba43ec71d4075812a107c3a98a2b054a0054128833f04ba345400781cd05d2175c07c86b31db600cc946908500fd012614385c4801f0fe402080991a2a0f2c3a98fa08007023c00780750176000c0c281cd1c8a370407c83e906b1000e03a80f7011e08ac02480bb0872000a024c07501ee02a40e7822b001e023c04d81cd1c8a03340244075811e00541288a2b054a08ac0078483009602a406f8141039a02ac07c807502f60c046e6811905d204dc16c807f20421d246f7875507d21e5c1f08f5880eb023c054800f002a09441528a2b0096120c0a081cd015603e4017822b09b210e4422809d03661d443a4874f0dea348c03a82e90d66032c3b683f3078d032e04780a9001e005412882a51456012c2418141039a02ac07c822b0872136401780ca80eb4a4c03a84091f2a1db2055c0df028e37340bd84831b6e15f476a840b080e39141fc81470096026c06f8195022e0ba46af88f322ee02442ab808701a242a4310868518824172024c439110a01240d182e90872080c422816280932114082400f811e005402481fd01f208ac128803519ee02ec00783070316073420d847b22d61a9c87f400f8456023c0fe80350152012400781cd0136033400a8251013a1d3c691933f03aa13643a4843902460ecc01f862110d501d600a8251077e397a007c22b011e012407c801504a207f401a80a9013a1d243e687510f16014421c8cfb036633dc05d809b019a106c23d80ab001e0fcc3b68315077e087a007c2e908f6106c0fe8e39079201fc794857d001e0b2c0f48075118902ae00a819d20fa45ac8ea86cb0675012604781fd0456012407b8e41017501260fe808f1c8a07340c5801504a200d411583f900823a1c3a887490e9e1bd4691933f03aa05443b6804905d21acc1e34049864612741fc82550eaa39140e684d9002a094421c8a2b054a01042e68123076620c401f800d04ee012469e80ab06661ba419b41518456005412884d90872032e1df83b2811f005405481e5011e120c15f841f21823e540a880cb01d60ba405d82510fe60732075c41f04ba034c0cf40cb8332193a047c1e50152023c03982bf019607f411581cd09b203ac0ac80ba81d70fcc0e6801504a207f40cc82e9031a1acc69840cb82a207f43b6822b039a032c96f80ba8197005412881cd00e602a40cc82e90d6613641df801504220942047c08f01f2005487382bf083e03ac599408f81f2079415f808f002a1db401f822b04a24da40e6408f87f21e6420f8041002a28ac12c825d01960ba47598d51011e18f411b81b7047e0e0a0f2c0a91c8a07b472a8151067a0afc67282df01a603dc71e82590eb21d0c0f2876c867b13dc162833d076a33920f6c47b0836391400a80a9057e011c19f81cf01ee0f04069834d074a098c0f682e90682227c19780ba878303e412e82e9012702ec0fe809304550cfe23d8e45008e393c0cc833f23c23ebc331856b01a61b3c12c897a832f0054128414192b205040cb428789360a1a0a8c0a9086a05421ded28b26aa308a1dbc26300fd0d36122800711390b0618c82c0847f08fc1a68240876b032c07c43b1a23e1d221d4c3ef07a90e9605480d30747108c05480a71f5e069407b81cf222a077c450439f84ba0ba2143c6e70c42110c30b921f050e34f43428d0c872f1734931438583621dac1dc8936870715b404388f08703096415f437f859626521bcd2330ed21062093cd4b024d05be0b8816f06ef1acc019423f8d5a1acc11f4375846244021b7c6b301461a0c3a784031a4638da1b6ce5b08de19321b4c5cd0d5613f21b3c585045e342a1b2cdaf1bcd0d8672f8e8e86b302ec017822b040610e467b87fd05d207f48408ebf091208bc09b908700fd0d5e04c84e908310ca6347841883ef108c27484190bae0ca40fb8e2086a7110c2b343518b0a25e21a7c695016d0d36357826c866f06cc1cb4055883e094421d8fe500aa20542be922522e20ba4131833686971d5c3c88848867b034c672810482e7064c06f81730a5a473a000c43b05022cac002800106c90ce618380a285cb3ca4172866d21550cde03f8c150ed90cd688580f080671614019822f23d504c6220813082db)) (q (ReplayFast.packedGroup 6 0x7417f82ef00a2032402f814304861ed200ec0512572017c06480971dd2007431383f902861ed403684cd09a2014c37d856901090076028801d0392012402e406d825204b418182fb05de01041e7820520b901761fc814309361342024c2ef02ee126c2a78d38803b050c00e8ee905de0104028805f0192025c6db83f902ee1ed469c81f50df604cc04287210999007602e840900a24ae404b830305f60bbc0208db707f2050c02480fb09a241740fa801c80bb01047214059857e05f40fe40558eda01fc18b82d080a300040374043832203640af401f802a092c0768777020d0066411832a801b02fc146867321da15d43c0400780d6110409c40038f460caa000c00d00020064001800703c617ec082400d8002006400f80590006001c11e81e31f660c3408840018086007c00082351c8a010c00c800300023b3c16e82c5001a04ba021c0510086000c05480e10ed9014608c805105d2006402c805d04fe10ec82f8fe51a2e20541a4922280a3006402c81190086159421181a520f2210c35387571b42488a00cc0190087007c1154019807e0064021805500a2108c02c85dd008e11ec849825d02923e32021c25900a10066028825900fe010c02a84e300a2123c3fd801903f9010e0288055007b15f4727401985d2006408c401f8086007c14d80b100e601b40018007015200f40f180d319c9010e021803d8162007c02c85c9007a1b6c14d852f0159007e000801f057d010e001800105b9007e02a80b1003e000c168806d0162010c12c8007023502c603680510127120c86080f880db001c0e680510a5e02a404980af00e6034c02c80030bba011c03683a28127024c057ce4501f1024e028852f00b21774054825d05d20cfc049401f8a5e0164001824b015e011c2e486db1f2e007c08340af80b202b600185dd019d0166028805904a2098400182d1260200fa02dc30305e205345e9405980fe09440008267057d015600381cc80930394950403b808e0f340a890b8802313b4988400d9b163a52004c4970051001e00082bf0012001c08c80ad07d20fcc4e0876c801300341748009023208ac130825126ae059c40a400d84ba002608c803f001210ec0068011015e00442ee800d007e002408c80a9024a0154069401184a202a40068009000e0494069811904d2099c03f819301be010c7a881b302e60bac0a38f2c801b0044003800d0455004600882e9023200fc2ee80090152015407540118bba00fc08c80550161003601f8119087613640088757001a00ec99b81c28077000c006852f023200fc008875b100a10ec0da8159019d003608c803f001a00463fe8fb8801b00fc08c826905d21d5c3c8866a801300fc006800904ce01fa004c00d00220ba400481190bf603e2004c11904fe177403982cf059207f4003818d059600e4115804900761e143c487550f3e34647dc82290012016c02c81b9027a03d201dc03b084a2062024c039059604643b387610f161d5468c800b22d9003600882e9007e012440a881b1a4602c412887db0eaa046413f85c90d6620fc0fe818d001a08ac7d98188801b1d5421d800c8163046402488150eaa3a5407c404980060122006c4d922661424006853501610046008826904a1004601f83b700220462057c27b09de40347b781b3065a0d2c05740ad815a1d5c140843b01a234ac07c40d1815a1d5c7d98fab0ed902b600380511b421e642be8f86800f094405680a900060a5c0288119050203440698267000e091445240d19f6625ac068859d020d03467d5875d10560cac01f40ad84c2014600082be807b014413f90ea8003048c0fe803d000203e2048c43d02fd000600081190dba131403f403d80060b4409b8091007a08ec091917703f902463b6805d0122391421d812303fa02ec0a3828123ae0ba41808eed0159024601e823b02c645dc04884df0eda3c6480940919c8a073201ec0a90136034409181fd028e00f41bd8ed520760fe4241840d00420244160811682c7048c0fe415989b2410a0a8c5731db505060d78f2e826f0f7403f41238246000409b896b01f104de08c812301f201fc72290e30399048e09187570e963a1c0e681230eae1e44000800308f63ba41688e9100fd048e0018d9505a1046e0e6807f1f2e1ddc3b6411980060b4207bc3f30ed900060008250819b11c494640018006000416840cb866a07aa01bc0370b0a33cc05140ab85a203643b6409986c624e40d4408f9de604d203ac44505290126168922504a100161188049000a094a024c27d04620a84129879f00163692009c02f086e1364790809f00263bc200dc89706e223f2007c16f02c5000e001800f003600fc85180f88007000c7d9876d001e006c00a825126c600fa007c0490036000c1528a2b057e00fc1fe876d086a0174007837501f1003e152800314560ff43b6805d086a0efc04a841f0ea6005412883f9001e3b5450680bb03fa1f1403f40498036000c22182a514560afc0e6803f07fa1fec722856509c61db40fe80f900620ea200dc01b0176000c02481cd09be01d40c282a5002a094451580a9011e03e404c802f01561db41f98ea70b420da40ea8569042e18841d7811a81570efc21a83b2811f006c05d80030092073426f8075030a00547d9876d077e10d403cc36104a101260018075088639142b284e31d9e) (ReplayFast.packedGroup 6 0x2446978fa68077014427781c70e6200840bc4037845600242b6808704be01fc0288009019203e4312803705fa1b6c8a182f4806f00240ea4033a1fa00cc3868709134100ce4d1870f138d009e069805080174b740284009801215ac0058051018e09740cd400b80a200242b580c908f6043402d82bf00a2002401386bf0d6e28ac00583f306ba425c7e48d58801701440558051012e032407c802f001213a42b58de902f611ec01386bf0d4e002c5158447261640b42e38e2108de123405187510e921bd43e6803704f20d0c019804d026900de35380cb1aae09d2013c00909d211ec20d8e0c80170024274847b08d90026004803b0016009c15f402986a201ea013c051019203e4017809f0ea21e2c1a8807e80130144004804f006e0a3405e803b145600a403581d304aa009c24e820f04661a1417982571da500a601d82bf00a200dc005930b019203e40178029047a04442e6809f0ea2456c92c402980a2032407c802f26161db411583bf086213646d7809e8017065c01b400980a2013c01b930b002a00ec1f483f3001209440148051019203e4097807700ae08bc005402980a2032407c80291bce1d243e6822f01e201ec09a914900ae10c416685c70c2500a602880c901f2379c3a687431c6a04d42c2857a80173c440978c1100ed00260288097009e00dc05e8a2b011201341f9800b051a111c01d8257055e0024176806903ba3d8c015835502c205ac073876b00a6042c106400980a2013c01b80bd145602241578257009a0fcc00580150076038c724840b0bb2175c05b8edb210a0024014830509560342071c0511ae215dc2d5820d01fe0b84670876b056d002e02882f90dbe002c0db403780a200ec06480f901de0afc01780d9088201ac1f990e90342094416881cd21860174174803701c503be028804f017a28ac07780ab00a2107422083f303a6125425182ab079103be04b8051009e02f420e80ef1456036422083f303a6356424e8495021e0aac78d83c9061213cc76d81c50b4a047a077c051229603660558050809f188c02780d904a1038e12b807e81b3014406480f904ae02e68a1807e809f188c310803b05d20afc1288051019203e401781cd21860b4201dc03b0c42013a01dc03b009f014408180aa8077014405e80b90ad2155c06380071456032407c903921da02fc1468e190112403c0278e3305720974112831905d200ec088827906ee04d201dc051012e0efc17480bf1c661a140d98447000e3a5c20f82a702da059439284190db21b8c2e385d700763b6c1f480d904ea3c7412040d9a15615f407c81fd039a01fc018868d053e03bc1b340bd80a2255c06c81bb055902e602880070246031c51581030172403c05540b980a2025c0638259024a09747b58e97008e001c09180c90fde02e415c80bd048e4d240b08212817b1cac39686930dc6049a05cc05114560a34142811f01c602e405e412580a2032414483ab0b69048e318863b24ea28cc4e1411f860a34f43428692823b1abc3558c56817b014403381c1017901d603a8050812f025c0284117a13a045a08dc1c708d6211c1e940038b9e09f42cd800282331a546904107802a0a52060c221038a0e2c060406d823a01b2082c5cd24c103f66a581f30da903ee222809709c611ec89187630cc6424a076d1bb0b0e339c18785a90c7e331417c811f03a103ae0e591bc81cb11ec09f83c88017175c2d540038006002c71440e1800e0afa069c95701b20ab204ac015015501be222805080ab0cbc037402d84c200fa00fc441237647ba003c04700a2109404a8015003e114c22091bb07e63e544f18175000d007e028802d01f2034c97d8261003e034c97d801500a9034e069801505a1034e028802d01f2098406981f11cda04ea069c2610062034a06fc4450e79037613482e881a700fc92f876c81a31a1414e40cb88620c52058c0cb03c102b624180188153025c23e40898c420a3422390390182403c03381c5181d01be2e6935709be4cba000c001037901b600081be809349ac3db8156803b10dc161401980a2017c04b80411c8a012400c801d018a4c548558f0304c607e4100802b0112058407e81aa80a7164c1e18e22803b0fe400e40258c6e2e4c16d80e8803b014c0288019088e0124774801d1c8a4ae402080c900be0f2c1e7840b0b26162c0129069264a3104054920919c61ed40a5806d1a72190c9b284ca80db1bec0ed8084804b01041e5840b08120f3c0288019088e012400e92b90192017c04b83a7054a01bc0548ce30c3647b48828d710f6a357417c80ad004a12d438c928b00d902b62b484af0e3e01b60b481d10d4a01b2012c4cb269a4c2c01240a9a572017c148828f24124dc2037c05f144e1c4c38b86070c16482411184d480db00a4740405380320124774801d008244fc1fa84090816014c1e7405d831607f2029c05123760fd49b784472572010406482bb092a47cc1ca838d07223a0435283a701ba09c200cc0491dd2391402880410192017c3138db707f20f2c20382d10032452c1f180cf1dc6192437d82f90f6a40d42b686f707760a4a00cc051019239141fc8049005a01046db857d039a00fc774801905a6014c09740199dd2017413c860d003101761d681ef05d227d40c5919303f9014e13e86708093014402080c907f24304901826e803b))) (q (q (ReplayFast.packedGroup 6 0x142008c097002102d600480ce8133026402840ab812e0de2053c0090709029604b81f6813f0024193409d87ca0142042c0090109025600481de8123025c4064089812e2d6a041c09706bd02067fc805080f711ac0284071812e21ea035d34300a101a6985805080cf3564028406380a2002450a405fa19a014202dc0092096014202cc68100a101568c28050809f40ac028404b8fda0142024cd3700a1011600480d48087030c028403f888e014201ec009074d00de0048626805b002401f402b80120ee2014c00904e1009e004826a804b017c028402380120912010c0970055007e0e38050802f0314028400f88820142006c06b00a1002e137800980a2002405d800f01561db400a800d077e08ac270843100a2002c12880c906ca03e2007c01704a20054007401780a2002c06480f91bce01443a48cf90ea21e543c5800b019203e40358441001202ec0178351009201fc12b82e8801f014404b83f31ab200240e983e5092a452c22080271456107408780ed212e0ca415a85f6801b00541288051001a032407c800b005e02d2006c051032e003431080c901f2002c0178009017607540e681850209003600685d70bb2104c20580bd1456002c04d80091db6003c00b8565003d005e028914b0eda0144005809b0012003c02c80c901f200bc00a809d0e921f3414680170822165c006841300ae0fbc1eb848d25160222007c051012e00342eb828d002e10448a585ab00d2176405e8a2b1db6102c00a844524563b7c025864d02323a04882865d1f1a035c9a5800f04f2014406480f900ae0efc005800905064a5c3974017802a005c128401f9bd200b40d34017802e15f400685d9017a28ac2eb8edb0816171c005809b0012007c842922b00b236fc0fe401f802e00342ec80bd1456175c76d86e7081600547c18f8d001d005e028800d0bb202f451585d71db6102c00a80c901f2420c027400d80a23924006801f002e452c6b8401f80a239240118fff0aed005e028828d017a28ac10a800d0226016c11c804d0016026c004820d04ae0c7416a830b034e0ada007c0510016032407c8de70ea21e2c02880c901f2002c017835101060da403d400d80a2025c222800d0dd6392414689fd042a02f45158015019203e4005802f00120bfc1768069043a08642d18f630366151c00785430a92005c326801f1ad2197432f8021078a1324816802b041a035c074811502f602743a887490f1633e4012905700520902012c0510012032407c817106a2070a010c0510192133405288ee803f014405e8a2b1c92168c222800d0dd6032414689fd05da08547b180170c9a15242a1801f0996134c24288ee803f025c02880bd145639242d18445001a1bac064828d13fa0bb410a8f63002e19340078219043a01a417f8015001203e41e283c30056009402740178c6e48ac69c88ef08e246a2007c051012e111420c8547001b014414686168017014400480c9001600341c0801f04a2005c12e82e9001e00cc0e6401780fe002405d8251002e0974174803705a21e146948efa802f014412e82e904a2031c00486211c3245640d9801700420754356803d0bce0aa440a4033830e015200fc0510702032407c800b04b5003600582bf00a2031c004800d003e00cc0238108806f00dc03f4033812e014487780c7001200ca00fc25900a202ac028800d017a031c515800901920a3470c9159017e007c0338305070e16d2019c045026100361cf8259001a094403f805300a2010c06480f903b20cbc019404380a200240214053a296014201bc05101920d4407c402182f60bdc21180a6801b0144063825904ba0ba40068009019203e4010826d044e020c0ec803382ba0d42010c051018e11140aa80bd145603ac7e58305051a096412e9159002e008400690ef1c32002401986451c9e018c2b280fa8067014420f81fb088a0d4c07e8edf1ae2018c30a91471c42197416b848b022e00ca016c56509c614941b88f8c803f0bbc7b3400b853600b415f400980a2002c01b80091456020420d801f0122014c72d8e510b16036422383570bb21b3c04f8071012a0aca04fc051012e106c22383570bb213a4190836d09561d8a04ac0510102106c00f8091006e30b406c844706ae171c17482511e7a07f2029c05300a102460288095003f025c028808109d2002c01b82e91456032407c8e550122007c77482bf03fa01fc017822f03b20b2c0f3878b0ea20ce2048c081001600dc7cb804d04e50206028809701a207140048a2b006e002c04f8015004e032c2b680b7083a0ba404880cd08823e541f981d3044206c46ef84950102043c1e4841926be120427986d1124d03460288309019b014404a809e8197025c028841d088a071c27780cd07a610641c7811b26ba043a05bc0510aae021c23581c70621027e02880370016002404f85570236021a04fc051001600dc17480c901f2094404882bf039a00bc1b7409186020afa005c051006e0ba400480c901f2001c063825900160a9c7b582e50da615b404380b904da0a0c120824f0d5e0dfa044c1d5039a07f41cb8250806f00dc12b805b80a20054029c0c901f2013e05c82508077014425b92ea806f00dc01d80d909d2014404b84411f2e425c816804d056100ee01b847b17b500de12b8051001200dc0e384ef00760a2414280d900d6) (ReplayFast.packedGroup 6 0xb4017839d07421bec04a8035000a01741528a2b0a5e0004382870f0ffe0fec201860124c60b44128804101a601c2000c003138e25544ae81a906c6053c4ce80010efe1ecc198837d0d120e4c4e6402f8006002c0128017057e00b4013806f039a024c0218e8704ee2e1a00ec345003a03740194029801600ac02240118022007e01c802e8037000c0d98017003d004600180110366001c00d801f857e007c0e680bb07fe024a008c011005100be01980268037002c003804500350046017800b0df601bc01c8015000e01140128055083a004201cc0330006014c00282bf04a20734049876d0d56498c02e8035077e37442018078805f000c0148039005e014c0e6809304a202ec3b686ab0302137c1df8033057e00d46e880788073000c037802d000a002c0038045057e00940e6805d0086024c05082770ea21d2410387a119f20ba41518399005e06a405d8e73065a0dcc13282e2805f13bc03d84ad017d00a6015802780360076022800a8037000c002800b039a005c15f805d0071004604180110de5002e01586fb003a002c00d401d857e008c00e8027005e062c1b480b8803b000c0118027005a1bec00a80290192031c1328091003a062c0568013013d00a600586fb0035008e00181cc803700f444b400b8006009c002817b0056006c0118249047a398c3a8882b007e00a40018023004e00ac1248005003608f40bd8e630ea220ac01f86fb001500fe001802d002a2cdc0f14023800a00ac00d802d0df6008c00a803f046a0b7400e855b086e1b6c1328b4d05d2209c3ee8710807f008c00a80050056006c0bd8027005a398c3a88795007e02b40f580b104fa099410382e8807f009c0bd8e630e9e348c01186fb12660ba4132803d0199008e01180050056006c0bd803f05a608d41c48e0e807f008c0158005003605ec0138de70e9e348c707822a80471bec08e800b807a0dac0bd80230015009e013802b800e00ca013c003004a001437d802b004e006c01f402b800a00ac0bd801b0073000c37d803904560afc04981cd1d0e13643a78d271a461aac28382510082034c50b402b80060094015803f8096017c15f8093039a143c05d402b8df600e437d803d0056251201cc003010d00ae0018005057e01740e64027800615b2011c033000a008c00d88968047000c37d856c8037000c04c400b91b6006c38688ec800702bc0018033008a11ec20d80230df600f400590830402022445a400b8006002a011c023015e0afc02280750eda000c027805307e6425c04290f100cd008e01980038006008c2b5803c8047008c001847b147e00f2011c02702f600b400382bf0056139400a8a2b1e0a033c11883e907e63da402b80228057009c2728a2b01a6033a013c00308f611b401e4023811e056a00ec02d057a08d416e801d00ed000e001802304ca01fa011c01505a24c040164003800e000c6ef80268007001c00a802d07d2008c01582ad0006030a011c00505d200542c88f2901260b4403f80390596008c32480d1132e166c3b64039805a024c03f822d13d500ae01584210bee009c8418059201100ae36181d50056018400a86c3084228ac152822b0152138c0328493028100ae35d86c3002a1594378802b012a08ac16891db03a900ce0198251012601fc01c8405005900ce1288049006600fc20f8a2b045601ac1318051008e0c4c04e80b6808f098c17480930eda03041df87eb039a44ec1f480d30112015c018841f008e11ec7d783d10176082410084e1065e257c4b4922f01e601f43b9406b812628ac1528047002e00c403581cd1cb6098c7cb80a505d21db405d80cb09c20cbc3a08771245d01ae04980170062173420f8a2b008e001426c806b0eda003418980b707e641ec1e681f9004101ae1df84311f86032a019c41f00a601ac1528a2b01261db450680330b9a034c0e6803101961d046d087711d56342404081d50afa153c25290aa8093011c039806f00a60a9451582d10eda0314012801701a6012402f4073806e02d437d802d04c60b441158095005609f44c0912723b50126024808d064a022a022c0730089008e03980228117022c07c408d811a03e2069c3f901f103461fa80f88083010407c4017802e03e2012c02501f1023e047802c814b00fc05240cf883a039204cc099036101960378064819b060c01640ab975e00b2028c0510155032e0448d12819300143b540c7800a082a062ce6d0059016602c88d2801f003c09540c1824200b205fc06f0aa9022e012808a811b0094046401180de004205cc005049d02b6002821a813f00140ff4093800a07f2044c231005900ce04490ab008e106c03580150aca218c05f400580661db402980048033370c0164005815a024c002801901720114027809f0df602d4042860907e6019a002c02d002a00cc7af8f5d1eb603e41f4800502b500660168093017211fc00c80f9008a0afc932804e817b09dc02140b9a61e024e019876c812301bc05e403380660afc05680f900eb37740164033812600cc016800704a20a945158e6d05a201d4608807e80eb00fc6e08e61083e162c2b7831b09660242019c00704a2073424180b904c60ba4327803301750026004807480a3030402840c392ae0142058c009016102fe07d8050815302a40284097812e037c02840bd8012041c02840b783a6)) (q (ReplayFast.packedGroup 4 0x3edc0eb802120f6153a006c00b001a00cc15f400d800600040e680931d0e1d4437a87490a5e002c128808503aa02d4059807f009a17346848d57229215f43b6800d07e6019c1e78607001e00ec920400b8006024c0e6801501c20b4474382650ea21d7c03f4009805a0ba400580090036005412880110006024c0e6814500fe013403a80f70759006e000852f05a202d400181cd00260382004c0030002002c049803105d207340c68095000a0e6c115856900360b4400e800701c201140d88e87001222443a4874d01760a6467c876509be036c761922f10120d1c3be806d01e9007600180930062073412890c30021006e00181cd05d2005403482510176014c06087f280170ba400582510022005e0018041039a1acc049818d1d0e1d443a786f51a46034c1e3400b8082034c17480e1012610746ef9203079a01fc233857d05cd000600180010136002c37d8005005a0ba401e83a1014d000600180010df6002c07086d28017007c132801d005a002c116807e8017002c00b8003005a00140058027008a0afc0e6805d00de009400d80bd0801004601582be8003000c008800b0052005c01381cd14560a9400086ab04a201040699203083a0f3423880971f3d0006001800b039a005c15f80931d0e1d444158025004e01bc00d804304ee) (q (ReplayFast.packedGroup 3 0x240554001800200540038023005a002c04982d1057e3a1c3a8879501a6377c885807e8017000400380450046003c000801500ea0034005400f81c2000600080b500260afc00480ab000202d4042803d1456008c016802b057e0944049822b002e3a1c17480d30e92003c08092110ed9004e00a8032801b0fcc02d400b805a056c0098152801300040018399001200b40e6809303aa002c128800d045600cc15f8e870ea21bd4415800f05a200dc2b480530b92488c3b686a70866166c7348728801f0004001800b04a2003411581cd012600cc15f8e870e9233e404087510f2a0754002806900c609dc00c80250082) (ReplayFast.packedGroup 1 0x8800300120004037802d000a001c01281cd0126017401a80a30ea21d243d08cf90102010c13b82a2800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30411 : (runProg 6 (evenMask 217) (s30411,get4 s30411 0) p30411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h56 h80 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z922 86),Z6116,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u37 Z1883 37),Z7281,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2830 u56 56)⟩,⟨⟨(R Z167 u8 8),(R Z4741 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1164 21),Z6736,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 (R u98 Z2157 98) 108),(R (R Z7486 u16 16) u80 80),(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z491,(R Z4901 u8 8),Z491,Z491⟩,⟨(R u91 Z1391 91),Z6871,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2345,Z3268⟩,⟨⟨Z678,(R Z5538 u56 56),Z678,Z678⟩,⟨(R u27 Z1572 27),Z7050,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u52 Z2545 52),Z3463⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),(R (R Z6313 u16 16) u80 80),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1939 101),(R Z7362 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2894⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4773 u8 8),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z6761,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2222,Z7654,Z2222,Z2222⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z524 27),Z5115,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1426 91),Z6900,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2374,Z3307⟩,⟨⟨Z715,(R Z5747 u56 56),Z715,Z715⟩,⟨Z1621,(R Z7087 u104 104),Z1621,Z1621⟩,Z2632,Z3550⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3868,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1036,(R (R Z6339 u16 16) u80 80),Z1036,Z1036⟩,⟨(R u101 Z1997 101),(R (R Z7425 u16 16) u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z350,(R Z4826 u8 8),Z350,Z350⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6787 u16 16) u80 80),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2265 108),Z7786,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3197⟩,⟨⟨(R u108 Z595 108),Z5154,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1498 u85 85),(R (R Z6937 u16 16) u80 80),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2407,Z3352⟩,⟨⟨Z761,(R Z5853 u56 56),Z761,Z761⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7151 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u52 Z2671 52),Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4006 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1137 86),Z6715,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u121 Z2106 121),(R (R Z7456 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z441 65),(R Z4858 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z6823,Z1356,Z1356⟩,(R u37 Z2291 37),Z3236⟩,⟨⟨Z645,Z5341,Z645,Z645⟩,⟨Z1533,Z7004,Z1533,Z1533⟩,(R (R Z2460 u16 16) u44 44),Z3412⟩,⟨⟨(R Z878 u85 85),Z5976,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1813 u97 97),(R (R Z7197 u16 16) u80 80),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z927 86),(R (R Z6174 u16 16) u80 80),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u101 Z1891 101),(R (R Z7296 u16 16) u80 80),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2839⟩,⟨⟨Z188,(R Z4755 u8 8),Z188,Z188⟩,⟨Z1182,Z6742,Z1182,Z1182⟩,⟨(R u98 Z2161 98),Z7506,(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z3105⟩,⟨⟨Z497,Z4989,Z497,Z497⟩,⟨(R u27 Z1397 27),Z6876,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2353 u38 38),Z3276⟩,⟨⟨Z688,(R Z5568 u56 56),Z688,Z688⟩,⟨(R u91 Z1586 91),(R Z7060 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2574,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,(R (R (R Z6317 u16 16) u80 80) u104 104),Z1000,Z1000⟩,⟨(R u37 Z1959 37),(R Z7375 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨Z300,(R Z4787 u8 8),Z300,Z300⟩,⟨(R u86 Z1230 86),Z6765,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u108 Z2253 108),(R Z7662 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3166⟩,⟨⟨(R u91 Z548 91),(R Z5123 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),(R Z6909 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2379,Z3314⟩,⟨⟨(R Z719 u80 80),(R Z5770 u56 56),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1636,Z7109,Z1636,Z1636⟩,(R Z2642 u116 116),Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1040 u116 116),(R Z6370 u104 104),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2016,(R (R Z7431 u16 16) u80 80),Z2016,Z2016⟩,(R u121 Z2943 121)⟩,⟨⟨Z385,(R (R Z4834 u8 8) u56 56),Z385,Z385⟩,⟨Z1318,(R (R Z6792 u16 16) u80 80),Z1318,Z1318⟩,⟨(R u108 Z2269 108),(R Z7803 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3201⟩,⟨⟨(R u108 Z607 108),Z5176,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1504,(R (R Z6943 u16 16) u80 80),Z1504,Z1504⟩,Z2427,Z3372⟩,⟨⟨Z768,(R Z5870 u56 56),Z768,Z768⟩,⟨(R u98 (R Z1759 u97 97) 98),Z7165,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u37 Z2703 37),Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4034 u8 8) u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1141 86),Z6720,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R (R Z2139 u34 34) u44 44),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z455,(R Z4865 u8 8),Z455,Z455⟩,⟨(R u91 Z1378 91),Z6830,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u101 Z2311 101),Z3246⟩,⟨⟨Z656,Z5354,Z656,Z656⟩,⟨Z1538,(R Z7013 u104 104),Z1538,Z1538⟩,(R u108 Z2467 108),Z3432⟩,⟨⟨(R Z905 u22 22),(R Z6000 u104 104),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1818,Z7212,Z1818,Z1818⟩,Z2784,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z954 27),(R Z6262 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1896 101),(R (R Z7302 u16 16) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2853⟩,⟨⟨Z192,(R Z4761 u8 8),Z192,Z192⟩,⟨Z1194,Z6747,Z1194,Z1194⟩,⟨(R Z2194 u44 44),Z7537,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z506,Z5076,Z506,Z506⟩,⟨(R u27 Z1401 27),Z6883,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2358,(R Z3288 u56 56)⟩,⟨⟨(R Z694 u16 16),Z5623,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1596 91),(R (R Z7071 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u98 Z2586 98),Z3519⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3841,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 Z1008 52),(R (R Z6325 u16 16) u80 80),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1969 37),(R (R Z7402 u16 16) u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z326 u5 5),(R Z4792 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u86 Z1240 86),Z6774,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u108 Z2257 108),Z7680,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3175⟩,⟨⟨(R u91 Z557 91),Z5131,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1470,(R (R Z6917 u16 16) u80 80),Z1470,Z1470⟩,Z2388,Z3319⟩,⟨⟨(R Z723 u80 80),(R Z5785 u56 56),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1650,(R Z7137 u104 104),Z1650,Z1650⟩,(R u52 Z2651 52),Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3974 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z6464 u104 104),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4842 u8 8),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1331,(R Z6798 u104 104),Z1331,Z1331⟩,⟨(R u108 Z2273 108),(R Z7809 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3207⟩,⟨⟨Z628,(R Z5187 u56 56),Z628,Z628⟩,⟨Z1512,(R Z6951 u104 104),Z1512,Z1512⟩,Z2432,Z3378⟩,⟨⟨(R Z773 u80 80),Z5955,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z7180 u104 104),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R u101 Z2729 101),Z3645⟩⟩,⟨⟨⟨Z139,(R Z4046 u8 8),Z139,Z139⟩,⟨(R u86 (R Z1145 u85 85) 86),Z6726,(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨(R u108 (R u98 Z2145 98) 108),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z472,(R Z4887 u8 8),Z472,Z472⟩,⟨(R u91 Z1382 91),Z6850,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2320 101),Z3258⟩,⟨⟨Z665,(R Z5378 u56 56),Z665,Z665⟩,⟨(R u86 Z1546 86),Z7024,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u121 Z2516 121),Z3443⟩,⟨⟨(R u86 Z910 86),(R (R Z6041 u16 16) u80 80),(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R u52 Z1837 52),(R Z7257 u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u86 Z2795 86),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z971 91),(R (R Z6302 u16 16) u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z7312 u104 104),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,Z2857⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4765 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1198 u85 85),Z6753,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2201 108),(R Z7543 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z510,Z5082,Z510,Z510⟩,⟨(R u91 Z1422 91),Z6892,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2366,Z3301⟩,⟨⟨Z705,(R Z5649 u56 56),Z705,Z705⟩,⟨Z1606,(R (R Z7077 u16 16) u80 80),Z1606,Z1606⟩,(R u52 Z2597 52),Z3539⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1026,(R (R Z6330 u16 16) u80 80),Z1026,Z1026⟩,⟨(R u37 Z1973 37),(R (R Z7408 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z346,(R Z4797 u8 8),Z346,Z346⟩,⟨Z1252,(R (R Z6781 u16 16) u80 80),Z1252,Z1252⟩,⟨(R u108 Z2261 108),(R Z7773 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3188⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5146,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1489,Z6931,Z1489,Z1489⟩,Z2398,Z3327⟩,⟨⟨Z744,(R Z5843 u56 56),Z744,Z744⟩,⟨(R Z1656 u80 80),Z7143,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u52 Z2662 52),Z3598⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3987 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 Z1133 86),(R Z6628 u104 104),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u121 Z2093 121),(R (R Z7442 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z408 1),(R Z4852 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,Z6804,Z1350,Z1350⟩,⟨(R u37 Z2278 37),(R Z7816 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3211⟩,⟨⟨(R Z640 u5 5),Z5192,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1524 u22 22),Z6977,(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2437,Z3385⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5962,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1789,(R (R Z7191 u16 16) u80 80),Z1789,Z1789⟩,(R u101 Z2740 101),Z3665⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4174 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1150 21),Z6731,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u98 Z2152 98),(R (R Z7478 u16 16) u80 80),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z484,(R (R Z4894 u8 8) u56 56),Z484,Z484⟩,⟨(R u91 Z1387 91),(R Z6857 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2332,Z3263⟩,⟨⟨Z670,(R Z5404 u56 56),Z670,Z670⟩,⟨(R u27 Z1558 27),Z7029,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2532 121),Z3449⟩,⟨⟨(R u86 Z916 86),(R Z6070 u104 104),(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z7267 u104 104),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,Z2806,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z6133,Z924,Z924⟩,⟨(R u37 Z1885 37),Z7282,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2831 u56 56)⟩,⟨⟨Z184,(R (R Z4747 u8 8) u56 56),Z184,Z184⟩,⟨Z1173,Z6737,Z1173,Z1173⟩,⟨(R u108 (R u98 Z2158 98) 108),(R (R Z7487 u16 16) u80 80),(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z492,(R Z4902 u8 8),Z492,Z492⟩,⟨(R u91 Z1392 91),Z6872,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2348,Z3270⟩,⟨⟨Z679,(R Z5547 u56 56),Z679,Z679⟩,⟨(R u91 Z1580 91),(R (R Z7053 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2552 52),Z3467⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,(R (R Z6314 u16 16) u80 80),Z985,Z985⟩,⟨(R u101 Z1940 101),Z7368,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2900⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z4780 u8 8) u56 56),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z6762,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2250 108),Z7657,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z531 27),Z5116,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),Z6901,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2376,Z3311⟩,⟨⟨Z716,(R Z5748 u56 56),Z716,Z716⟩,⟨Z1624,Z7090,Z1624,Z1624⟩,Z2633,Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1037 u116 116),(R (R Z6340 u16 16) u80 80),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1998 101),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z352,(R Z4827 u8 8),Z352,Z352⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6788 u16 16) u80 80),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2266 108),Z7789,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3198⟩,⟨⟨(R u108 Z600 108),Z5172,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1499 u85 85),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2418,Z3353⟩,⟨⟨Z763,(R Z5857 u56 56),Z763,Z763⟩,⟨(R u98 Z1750 98),Z7160,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R (R u52 Z2672 52) u56 56),Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4010 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1138 86),(R (R Z6716 u16 16) u80 80),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u121 Z2109 121),(R (R Z7458 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z443 65),(R Z4859 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1357,Z6824,Z1357,Z1357⟩,(R u101 Z2304 101),Z3239⟩,⟨⟨Z647,(R Z5348 u56 56),Z647,Z647⟩,⟨(R u86 Z1534 86),Z7007,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R (R Z2461 u16 16) u44 44),Z3413⟩,⟨⟨Z883,Z5994,Z883,Z883⟩,⟨(R Z1814 u97 97),(R (R Z7199 u16 16) u80 80),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3760,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,(R Z6202 u104 104),Z929,Z929⟩,⟨(R u101 Z1892 101),(R (R Z7298 u16 16) u80 80),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2841⟩,⟨⟨Z189,(R Z4756 u8 8),Z189,Z189⟩,⟨Z1183,Z6743,Z1183,Z1183⟩,⟨(R u98 Z2163 98),Z7507,(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u57 Z3106 57)⟩,⟨⟨Z498,(R Z5038 u56 56),Z498,Z498⟩,⟨(R u27 Z1398 27),Z6877,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2354 u38 38),Z3277⟩,⟨⟨Z689,Z5570,Z689,Z689⟩,⟨(R u91 Z1590 91),Z7065,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u98 Z2577 98),Z3495⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3824,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1001,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1001,Z1001⟩,⟨(R u37 Z1960 37),(R Z7376 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4788 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1233,Z6768,Z1233,Z1233⟩,⟨(R u108 Z2254 108),(R Z7665 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3172⟩,⟨⟨(R u91 Z550 91),Z5124,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1446,Z6911,Z1446,Z1446⟩,Z2380,Z3315⟩,⟨⟨(R Z720 u80 80),(R Z5779 u56 56),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1641,(R Z7110 u104 104),Z1641,Z1641⟩,(R Z2644 u116 116),Z3574⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3882,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1041 u116 116),(R Z6372 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z7432 u16 16) u80 80),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2944 121)⟩,⟨⟨Z391,(R Z4836 u8 8),Z391,Z391⟩,⟨Z1324,Z6794,Z1324,Z1324⟩,⟨(R u108 Z2270 108),(R Z7805 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3203⟩,⟨⟨(R u108 Z611 108),Z5177,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1506,(R (R Z6944 u16 16) u80 80),Z1506,Z1506⟩,Z2429,Z3373⟩,⟨⟨Z770,(R Z5871 u56 56),Z770,Z770⟩,⟨(R u98 (R Z1760 u97 97) 98),Z7170,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u37 Z2708 37),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4035 u8 8) u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 (R Z1142 u85 85) 86),Z6722,(R u86 (R Z1142 u85 85) 86),(R u86 (R Z1142 u85 85) 86)⟩,⟨(R (R Z2141 u34 34) u44 44),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z459,(R Z4866 u8 8),Z459,Z459⟩,⟨(R u91 Z1379 91),Z6833,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2313 101),Z3251⟩,⟨⟨Z657,(R Z5359 u56 56),Z657,Z657⟩,⟨(R u86 Z1540 86),(R Z7014 u104 104),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u108 Z2473 108),Z3433⟩,⟨⟨(R Z906 u22 22),Z6022,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u52 Z1824 52),Z7213,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u86 Z2792 86),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z964 91),(R Z6264 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1901 101),(R (R Z7304 u16 16) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2854⟩,⟨⟨Z193,(R Z4762 u8 8),Z193,Z193⟩,⟨(R Z1195 u85 85),Z6748,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2197 108),Z7538,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z507,Z5077,Z507,Z507⟩,⟨(R u27 Z1402 27),Z6885,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2359,Z3295⟩,⟨⟨Z702,(R Z5634 u56 56),Z702,Z702⟩,⟨(R u91 Z1597 91),(R (R Z7073 u16 16) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u98 Z2587 98),Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,(R (R Z6326 u16 16) u80 80),Z1016,Z1016⟩,⟨(R u37 Z1970 37),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z331,(R Z4793 u8 8),Z331,Z331⟩,⟨(R u86 Z1241 86),Z6776,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u108 Z2258 108),Z7699,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3178⟩,⟨⟨(R u91 Z558 91),Z5136,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1476,Z6921,Z1476,Z1476⟩,Z2389,Z3321⟩,⟨⟨Z724,(R Z5798 u56 56),Z724,Z724⟩,⟨(R Z1653 u80 80),Z7139,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u52 Z2655 52),Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3978 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z6472,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z7438 u16 16) u80 80),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4845 u8 8) u56 56),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1344,Z6800,Z1344,Z1344⟩,⟨(R u108 Z2274 108),(R Z7810 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3208⟩,⟨⟨Z634,(R Z5189 u56 56),Z634,Z634⟩,⟨Z1513,Z6973,Z1513,Z1513⟩,Z2433,Z3380⟩,⟨⟨(R Z774 u80 80),Z5956,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,Z7182,Z1765,Z1765⟩,(R u101 Z2732 101),Z3649⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,⟨(R u86 (R Z1146 u85 85) 86),Z6728,(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨(R u108 Z2147 108),(R (R Z7474 u16 16) u80 80),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z475,(R Z4888 u8 8),Z475,Z475⟩,⟨(R u91 Z1383 91),Z6851,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2322 101),Z3259⟩,⟨⟨Z666,(R Z5386 u56 56),Z666,Z666⟩,⟨Z1549,Z7025,Z1549,Z1549⟩,(R u121 Z2519 121),Z3445⟩,⟨⟨Z911,(R (R Z6042 u16 16) u80 80),Z911,Z911⟩,⟨(R u108 (R u98 Z1846 98) 108),Z7263,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,(R u86 Z2797 86),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),(R (R Z6304 u16 16) u80 80),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z7335 u104 104),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z2858⟩,⟨⟨Z247,(R Z4766 u8 8),Z247,Z247⟩,⟨Z1201,Z6755,Z1201,Z1201⟩,⟨(R u108 Z2203 108),(R Z7544 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z511,(R Z5084 u56 56),Z511,Z511⟩,⟨(R u91 Z1423 91),(R Z6893 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2367,Z3302⟩,⟨⟨Z706,(R Z5689 u56 56),Z706,Z706⟩,⟨Z1608,(R (R Z7079 u16 16) u80 80),Z1608,Z1608⟩,(R u52 Z2600 52),Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,(R (R Z6332 u16 16) u80 80),Z1027,Z1027⟩,⟨(R u37 Z1974 37),(R (R Z7409 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2935 121)⟩,⟨⟨Z347,(R Z4813 u8 8),Z347,Z347⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6782 u16 16) u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),(R Z7774 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3192⟩,⟨⟨(R Z589 u44 44),Z5150,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1494 u85 85),(R (R Z6932 u16 16) u80 80),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2403,Z3337⟩,⟨⟨(R Z747 u16 16),(R Z5847 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1657 u80 80),Z7144,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u52 Z2663 52),Z3599⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3994 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1134 86),Z6653,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u121 Z2096 121),(R (R Z7443 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u1 Z411 1),(R (R Z4855 u8 8) u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1353,Z6805,Z1353,Z1353⟩,⟨(R u37 Z2281 37),Z7835,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3219⟩,⟨⟨(R Z642 u5 5),(R Z5204 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1525 u22 22),Z6986,(R Z1525 u22 22),(R Z1525 u22 22)⟩,Z2438,Z3386⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5964,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1799,(R (R Z7193 u16 16) u80 80),Z1799,Z1799⟩,(R Z2748 u85 85),Z3666⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4574 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1151 21),Z6732,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 (R u98 Z2154 98) 108),(R (R Z7480 u16 16) u80 80),(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z485,(R (R Z4898 u8 8) u56 56),Z485,Z485⟩,⟨(R u91 Z1388 91),(R Z6858 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2339,Z3264⟩,⟨⟨Z671,(R Z5408 u56 56),Z671,Z671⟩,⟨(R u27 Z1560 27),(R (R Z7038 u16 16) u80 80),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2537 u97 97),Z3456⟩,⟨⟨Z918,(R Z6072 u104 104),Z918,Z918⟩,⟨(R u37 Z1879 37),(R Z7269 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2821,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z925,Z6135,Z925,Z925⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7293 u16 16) u80 80),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2836⟩,⟨⟨Z185,(R Z4751 u8 8),Z185,Z185⟩,⟨Z1180,Z6739,Z1180,Z1180⟩,⟨(R u108 Z2159 108),Z7503,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z495,(R Z4903 u8 8),Z495,Z495⟩,⟨(R u91 Z1393 91),Z6873,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2350 u38 38),Z3271⟩,⟨⟨Z680,Z5552,Z680,Z680⟩,⟨(R u91 Z1584 91),Z7054,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2554 52),Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R (R Z6315 u16 16) u80 80),Z989,Z989⟩,⟨(R u101 Z1941 101),(R Z7371 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R u86 Z287 86),(R Z4785 u8 8),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z6763,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2251 108),Z7658,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3155⟩,⟨⟨(R u91 Z544 91),Z5117,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),(R (R Z6902 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2377,Z3312⟩,⟨⟨Z717,(R Z5749 u56 56),Z717,Z717⟩,⟨(R Z1629 u16 16),Z7092,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2636,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u116 116),(R (R Z6344 u16 16) u80 80),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1999 101),(R (R Z7428 u16 16) u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z380,(R Z4828 u8 8),Z380,Z380⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6790 u16 16) u80 80),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2267 108),Z7794,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3199⟩,⟨⟨Z605,(R Z5174 u56 56),Z605,Z605⟩,⟨Z1500,(R (R Z6940 u16 16) u80 80),Z1500,Z1500⟩,Z2421,Z3357⟩,⟨⟨Z764,(R Z5863 u56 56),Z764,Z764⟩,⟨(R u98 Z1751 98),Z7161,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R (R u52 Z2673 52) u56 56),Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4014 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1139 86),Z6717,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R Z2112 u97 97),(R (R Z7459 u16 16) u80 80),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z447 65),(R Z4863 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,Z6826,Z1358,Z1358⟩,(R u101 Z2307 101),Z3240⟩,⟨⟨Z648,Z5350,Z648,Z648⟩,⟨(R u86 Z1535 86),(R Z7010 u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u108 Z2462 108),Z3415⟩,⟨⟨Z898,Z5996,Z898,Z898⟩,⟨(R Z1815 u97 97),(R (R Z7200 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2778 u22 22) u38 38),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z933,(R (R Z6234 u16 16) u80 80),Z933,Z933⟩,⟨(R u101 Z1893 101),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2845⟩,⟨⟨Z190,(R Z4757 u8 8),Z190,Z190⟩,⟨Z1184,Z6745,Z1184,Z1184⟩,⟨Z2170,(R Z7531 u104 104),Z2170,Z2170⟩,(R u57 Z3112 57)⟩,⟨⟨Z499,(R Z5053 u56 56),Z499,Z499⟩,⟨(R u27 Z1399 27),Z6881,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2355 u38 38),Z3280⟩,⟨⟨Z690,(R Z5582 u56 56),Z690,Z690⟩,⟨(R u91 Z1591 91),(R (R Z7068 u16 16) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u98 Z2584 98),Z3496⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨(R u52 Z1002 52),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1961 37),(R (R Z7399 u16 16) u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4789 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1237,(R Z6771 u104 104),Z1237,Z1237⟩,⟨(R u108 Z2255 108),Z7673,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3173⟩,⟨⟨(R u91 Z554 91),Z5125,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z6912,Z1447,Z1447⟩,Z2381,Z3316⟩,⟨⟨(R Z721 u80 80),(R Z5783 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1645,Z7112,Z1645,Z1645⟩,(R Z2645 u116 116),Z3575⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3883,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u21 Z1053 21),Z6394,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7433 u16 16) u80 80),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4838 u8 8),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1328,Z6795,Z1328,Z1328⟩,⟨(R u108 Z2271 108),(R Z7806 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3204⟩,⟨⟨(R Z612 u80 80),(R Z5179 u56 56),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1507,(R (R Z6945 u16 16) u80 80),Z1507,Z1507⟩,Z2430,Z3375⟩,⟨⟨(R Z771 u80 80),Z5872,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z7173 u16 16) u80 80),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u37 (R u21 Z2710 21) 37),Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4038 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R Z1143 u85 85) 86),(R Z6723 u104 104),(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,⟨(R (R Z2143 u34 34) u44 44),(R (R (R Z7465 u16 16) u80 80) u104 104),(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z462,(R (R Z4885 u8 8) u56 56),Z462,Z462⟩,⟨(R u91 Z1380 91),Z6834,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2316 101),Z3252⟩,⟨⟨Z660,Z5371,Z660,Z660⟩,⟨(R u86 Z1541 86),(R Z7015 u104 104),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R (R Z2485 u80 80) u104 104),Z3437⟩,⟨⟨(R Z908 u22 22),Z6029,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1825,(R Z7230 u104 104),Z1825,Z1825⟩,Z2793,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z967 91),(R (R Z6294 u16 16) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1902 101),(R (R Z7305 u16 16) u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2855⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4763 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1196 u85 85),(R (R Z6749 u16 16) u80 80),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2198 108),(R Z7540 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z508,Z5078,Z508,Z508⟩,⟨(R u27 Z1404 27),(R (R Z6886 u16 16) u80 80),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2361,Z3296⟩,⟨⟨Z703,Z5636,Z703,Z703⟩,⟨(R u91 Z1598 91),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2589 u116 116),Z3524⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,(R (R Z6328 u16 16) u80 80),Z1018,Z1018⟩,⟨(R u37 Z1971 37),(R (R Z7405 u16 16) u80 80),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z332,(R (R Z4795 u8 8) u56 56),Z332,Z332⟩,⟨(R u86 Z1243 86),Z6778,(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨(R u108 Z2259 108),(R Z7770 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3180⟩,⟨⟨Z560,Z5141,Z560,Z560⟩,⟨Z1477,(R Z6924 u104 104),Z1477,Z1477⟩,Z2392,Z3325⟩,⟨⟨Z739,(R Z5813 u56 56),Z739,Z739⟩,⟨Z1654,Z7140,Z1654,Z1654⟩,(R u52 Z2656 52),Z3595⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3982 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z6618 u104 104),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),(R (R Z7439 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4847 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1347,Z6801,Z1347,Z1347⟩,⟨(R u108 Z2275 108),(R Z7811 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3209⟩,⟨⟨Z637,Z5190,Z637,Z637⟩,⟨Z1516,(R Z6974 u104 104),Z1516,Z1516⟩,Z2434,Z3382⟩,⟨⟨(R Z775 u80 80),Z5958,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1787,(R (R Z7188 u16 16) u80 80),Z1787,Z1787⟩,(R u101 Z2734 101),Z3661⟩⟩,⟨⟨⟨Z161,Z4142,Z161,Z161⟩,⟨(R u86 Z1147 86),Z6729,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u98 Z2148 98),(R (R Z7476 u16 16) u80 80),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z480,(R (R Z4890 u8 8) u56 56),Z480,Z480⟩,⟨(R u91 Z1384 91),Z6854,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2325,Z3260⟩,⟨⟨Z668,(R Z5393 u56 56),Z668,Z668⟩,⟨Z1553,Z7026,Z1553,Z1553⟩,(R u121 Z2525 121),Z3446⟩,⟨⟨Z913,(R (R Z6043 u16 16) u80 80),Z913,Z913⟩,⟨(R u98 Z1848 98),Z7264,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u86 Z2799 86),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),(R (R Z6306 u16 16) u80 80),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z7337,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2887⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4768 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1206,(R Z6756 u104 104),Z1206,Z1206⟩,⟨(R u108 Z2205 108),(R Z7545 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z518 27),Z5085,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z6896,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2368,Z3303⟩,⟨⟨Z707,Z5705,Z707,Z707⟩,⟨Z1615,(R (R Z7080 u16 16) u80 80),Z1615,Z1615⟩,(R u52 Z2604 52),Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R (R Z6337 u16 16) u80 80),Z1029,Z1029⟩,⟨(R u101 Z1995 101),(R (R Z7410 u16 16) u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z348,(R Z4815 u8 8),Z348,Z348⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6784 u16 16) u80 80),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),Z7784,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3195⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5151,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1495 u85 85),(R (R Z6934 u16 16) u80 80),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2404,Z3341⟩,⟨⟨(R Z748 u16 16),(R Z5848 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1658 u80 80),(R Z7146 u104 104),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u52 Z2667 52),Z3602⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3998 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1135 86),Z6655,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u121 Z2100 121),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z434 65),(R Z4856 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z6820,Z1354,Z1354⟩,⟨(R u37 Z2284 37),Z7840,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3233⟩,⟨⟨(R Z643 u5 5),Z5310,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1526 u22 22),(R Z7001 u104 104),(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2443,Z3388⟩,⟨⟨(R u65 Z859 65),(R (R Z5970 u16 16) u80 80),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1801,(R (R (R Z7194 u16 16) u80 80) u104 104),Z1801,Z1801⟩,Z2753,Z3668⟩⟩,⟨⟨⟨Z165,(R Z4678 u56 56),Z165,Z165⟩,⟨(R u21 Z1152 21),(R (R Z6733 u16 16) u80 80),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2155 108),(R (R Z7481 u16 16) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z486,(R (R Z4899 u8 8) u56 56),Z486,Z486⟩,⟨(R u91 Z1389 91),(R Z6862 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2341,Z3265⟩,⟨⟨Z676,(R Z5412 u56 56),Z676,Z676⟩,⟨(R u27 Z1566 27),Z7044,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2541,Z3460⟩,⟨⟨(R u86 Z920 86),(R (R Z6110 u16 16) u80 80),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u37 Z1880 37),(R Z7270 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2827 u56 56),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z926 86),Z6160,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u101 Z1889 101),(R (R Z7295 u16 16) u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2837⟩,⟨⟨Z186,(R Z4752 u8 8),Z186,Z186⟩,⟨Z1181,(R Z6740 u104 104),Z1181,Z1181⟩,⟨(R u98 Z2160 98),(R Z7504 u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R Z3100 u116 116)⟩,⟨⟨Z496,(R Z4948 u56 56),Z496,Z496⟩,⟨(R u27 Z1395 27),Z6875,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2351 u38 38),Z3274⟩,⟨⟨Z681,Z5557,Z681,Z681⟩,⟨(R u91 Z1585 91),Z7059,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u98 Z2573 98),Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3822,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z995,(R (R Z6316 u16 16) u80 80),Z995,Z995⟩,⟨Z1958,(R Z7374 u104 104),Z1958,Z1958⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨Z295,(R Z4786 u8 8),Z295,Z295⟩,⟨(R u86 Z1228 86),(R (R Z6764 u16 16) u80 80),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u108 Z2252 108),(R Z7661 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3158⟩,⟨⟨(R u91 Z546 91),Z5120,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),Z6906,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2378,Z3313⟩,⟨⟨(R Z718 u80 80),(R Z5757 u56 56),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1631 u16 16),Z7094,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2639,Z3564⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3880,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1039 u116 116),Z6356,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z2000 101),(R (R Z7429 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z382,(R Z4831 u8 8),Z382,Z382⟩,⟨Z1307,(R (R Z6791 u16 16) u80 80),Z1307,Z1307⟩,⟨(R u108 Z2268 108),Z7795,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3200⟩,⟨⟨(R u108 Z606 108),Z5175,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1501,(R (R Z6941 u16 16) u80 80),Z1501,Z1501⟩,Z2424,Z3359⟩,⟨⟨Z765,(R Z5869 u56 56),Z765,Z765⟩,⟨(R u98 Z1752 98),Z7164,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2700,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4026 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1140 86),Z6719,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2117,(R (R Z7460 u16 16) u80 80),Z2117,Z2117⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4864 u8 8) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),Z6827,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u101 Z2310 101),Z3245⟩,⟨⟨Z654,Z5352,Z654,Z654⟩,⟨(R u86 Z1537 86),(R Z7011 u104 104),(R u86 Z1537 86),(R u86 Z1537 86)⟩,Z2464,Z3418⟩,⟨⟨(R Z904 u22 22),(R Z5998 u104 104),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1817 u97 97),(R Z7207 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),(R (R Z6236 u16 16) u80 80),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1895 101),(R (R Z7301 u16 16) u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2850⟩,⟨⟨Z191,(R Z4758 u8 8),Z191,Z191⟩,⟨Z1193,Z6746,Z1193,Z1193⟩,⟨(R Z2193 u44 44),Z7533,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3117 57)⟩,⟨⟨Z504,Z5075,Z504,Z504⟩,⟨(R u27 Z1400 27),Z6882,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2356,Z3283⟩,⟨⟨Z691,Z5615,Z691,Z691⟩,⟨(R u91 Z1592 91),(R (R Z7070 u16 16) u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2585,Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z1005 52),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1962 37),(R (R Z7400 u16 16) u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4790 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u86 Z1239 86),Z6773,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u108 Z2256 108),Z7676,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3174⟩,⟨⟨(R u91 Z555 91),Z5127,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1455 21),Z6916,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2382,Z3317⟩,⟨⟨Z722,(R Z5784 u56 56),Z722,Z722⟩,⟨Z1647,Z7119,Z1647,Z1647⟩,(R u52 Z2649 52),Z3579⟩⟩,⟨⟨⟨Z88,Z3890,Z88,Z88⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6460,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z7435 u16 16) u80 80),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,Z2946⟩,⟨⟨(R Z402 u104 104),(R Z4839 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1329,Z6797,Z1329,Z1329⟩,⟨(R u108 Z2272 108),(R Z7807 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3206⟩,⟨⟨Z618,Z5180,Z618,Z618⟩,⟨Z1510,Z6947,Z1510,Z1510⟩,Z2431,Z3376⟩,⟨⟨(R Z772 u80 80),Z5953,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7177,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u37 (R u21 Z2716 21) 37),Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4042 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 (R Z1144 u85 85) 86),Z6725,(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨(R u108 Z2144 108),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z463,(R Z4886 u8 8),Z463,Z463⟩,⟨(R u91 Z1381 91),Z6837,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2317 101),Z3257⟩,⟨⟨Z663,Z5375,Z663,Z663⟩,⟨(R u86 Z1543 86),Z7022,(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R u57 Z2490 57),Z3441⟩,⟨⟨(R Z909 u22 22),Z6031,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u52 Z1828 52),Z7242,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u86 Z2794 86),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),(R (R Z6296 u16 16) u80 80),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1903 101),(R (R Z7306 u16 16) u80 80),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2856⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4764 u8 8) u56 56),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1197 u85 85),Z6750,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2200 108),(R Z7541 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z509,Z5081,Z509,Z509⟩,⟨(R u91 Z1421 91),Z6890,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2362,Z3298⟩,⟨⟨Z704,(R Z5643 u56 56),Z704,Z704⟩,⟨Z1603,(R (R Z7076 u16 16) u80 80),Z1603,Z1603⟩,Z2594,Z3525⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,(R (R Z6329 u16 16) u80 80),Z1021,Z1021⟩,⟨(R u37 Z1972 37),(R (R Z7406 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z334,(R Z4796 u8 8),Z334,Z334⟩,⟨Z1246,(R (R Z6779 u16 16) u80 80),Z1246,Z1246⟩,⟨(R u108 Z2260 108),(R Z7771 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3187⟩,⟨⟨Z565,(R Z5144 u56 56),Z565,Z565⟩,⟨Z1483,Z6926,Z1483,Z1483⟩,Z2395,Z3326⟩,⟨⟨Z740,(R Z5834 u56 56),Z740,Z740⟩,⟨(R Z1655 u80 80),Z7142,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u52 Z2661 52),Z3596⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3986 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1132 86),(R Z6624 u104 104),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u57 Z2076 57),(R (R Z7441 u16 16) u80 80),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2951 57)⟩,⟨⟨Z406,(R Z4849 u8 8),Z406,Z406⟩,⟨Z1349,Z6803,Z1349,Z1349⟩,⟨Z2276,(R Z7815 u104 104),Z2276,Z2276⟩,Z3210⟩,⟨⟨(R Z639 u5 5),Z5191,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1519,Z6976,Z1519,Z1519⟩,Z2435,Z3384⟩,⟨⟨Z830,Z5960,Z830,Z830⟩,⟨Z1788,(R (R Z7190 u16 16) u80 80),Z1788,Z1788⟩,(R u101 Z2738 101),Z3663⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4146,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1148,Z6730,Z1148,Z1148⟩,⟨Z2150,(R (R Z7477 u16 16) u80 80),Z2150,Z2150⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z482,(R Z4892 u8 8),Z482,Z482⟩,⟨(R u91 Z1385 91),Z6855,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2329,Z3262⟩,⟨⟨Z669,(R Z5399 u56 56),Z669,Z669⟩,⟨(R u27 Z1554 27),Z7028,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2529 121),Z3447⟩,⟨⟨(R u86 Z914 86),(R (R Z6044 u16 16) u80 80),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u108 Z1853 108),(R Z7266 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2800,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z980 91),(R (R Z6308 u16 16) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7347,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,Z2889⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4772 u8 8),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6759,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2214,(R Z7652 u104 104),Z2214,Z2214⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z522 27),Z5086,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1425 91),Z6898,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2371,Z3304⟩,⟨⟨Z714,(R Z5734 u56 56),Z714,Z714⟩,⟨Z1617,(R (R Z7081 u16 16) u80 80),Z1617,Z1617⟩,Z2620,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z6338 u16 16) u80 80),Z1032,Z1032⟩,⟨(R u101 Z1996 101),(R (R Z7423 u16 16) u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z349,(R (R Z4822 u8 8) u56 56),Z349,Z349⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2264 108),Z7785,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3196⟩,⟨⟨Z593,(R Z5153 u56 56),Z593,Z593⟩,⟨Z1496,(R (R Z6935 u16 16) u80 80),Z1496,Z1496⟩,Z2406,Z3351⟩,⟨⟨(R Z749 u16 16),(R Z5849 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7147 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R u52 Z2669 52) u56 56),Z3603⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4002 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1136 86),Z6713,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u121 Z2102 121),(R (R Z7455 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z437 65),(R Z4857 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R Z6821 u104 104),Z1355,Z1355⟩,⟨(R u37 Z2285 37),Z7846,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3234⟩,⟨⟨(R Z644 u5 5),Z5340,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u86 Z1531 86),Z7003,(R u86 Z1531 86),(R u86 Z1531 86)⟩,Z2449,Z3390⟩,⟨⟨(R u65 Z866 65),(R (R Z5972 u16 16) u80 80),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1812 u97 97),(R (R Z7196 u16 16) u80 80),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R (R Z2774 u38 38) u56 56),Z3670⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4710 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1158,Z6734,Z1158,Z1158⟩,⟨(R u108 Z2156 108),(R (R Z7482 u16 16) u80 80),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3052⟩,⟨⟨Z488,(R (R Z4900 u8 8) u56 56),Z488,Z488⟩,⟨(R u91 Z1390 91),Z6869,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2342,Z3267⟩,⟨⟨Z677,(R Z5414 u56 56),Z677,Z677⟩,⟨(R u27 Z1570 27),(R Z7045 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 Z2542 52),Z3462⟩,⟨⟨(R u86 Z921 86),(R (R Z6112 u16 16) u80 80),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u37 Z1882 37),Z7278,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2829 u56 56),Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30411 ok30411)
