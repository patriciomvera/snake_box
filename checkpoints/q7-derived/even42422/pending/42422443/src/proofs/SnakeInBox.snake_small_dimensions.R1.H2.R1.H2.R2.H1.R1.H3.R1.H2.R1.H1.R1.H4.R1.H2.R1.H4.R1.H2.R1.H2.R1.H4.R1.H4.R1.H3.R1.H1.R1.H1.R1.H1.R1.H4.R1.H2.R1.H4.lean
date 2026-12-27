import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s35941 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664395965) (lf 846764695439769632) (lf 57349)) (node (lf 99517413499043) (lf 1135014319756378152) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268288241696) (lf 9298185957018279116896) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 130307766132963) (lf 7674692286165279014920) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 106507) (lf 141303956250849) (lf 122052099473450) (lf 106507)) (node (lf 33538124898317) (lf 954870336271843392) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695883) (lf 1062947927746248716) (lf 1695883) (lf 1695883)) (node (lf 1117024664621465768) (lf 8559982881516640485388) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5838725143) (lf 3391803) (lf 8560289158177139441734) (lf 5838725143)) (node (lf 93091568007182266614972436) (lf 1135039056821846128) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 135804450734148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926084202601) (lf 8781713105571002810380) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 52229017165851) (lf 3359103) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004372998078618) (lf 6862999537914772619308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025195735) (lf 639585918440816648) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980549845) (lf 1071938082557165588) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597575) (lf 141304358887647) (lf 8560226086891635212320) (lf 1597575)) (node (lf 1368103) (lf 1116987274916986924) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 9372081032898448162936) (lf 581699) (lf 581699)) (node (lf 108203214755541699262988326) (lf 8117459179931387346952) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11745353871) (lf 3514795) (lf 999902477678051388) (lf 11745353871)) (node (lf 1062952877763625100) (lf 1008922877850550356) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465167) (lf 936847138716516372) (lf 5436465167) (lf 5436465167)) (node (lf 68726792429613) (lf 738667309266403340) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2214797321) (lf 3162439) (lf 9445804952201567518828) (lf 2214797321)) (node (lf 319511) (lf 6420223625954293252120) (lf 319511) (lf 319511)) (node (lf 8120868889) (lf 1062958375723958342) (lf 8120868889) (lf 8120868889)) (node (lf 16175194345) (lf 846754799835119630) (lf 16175194345) (lf 16175194345))) (node (node (lf 122606218043535) (lf 954870333587488792) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 8855446056262632734764) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690051153) (lf 7674512142180183867400) (lf 53332690051153) (lf 53332690051153)) (node (lf 141303956283577) (lf 6936696432321592819738) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 4630683653) (lf 70927023808625) (lf 7305757420083579682852) (lf 4630683653)) (node (lf 10920940896786378440740) (lf 1116988374428614702) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8486466157489704943750) (lf 891787497708085256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274597) (lf 9445723832432693313544) (lf 7047274597) (lf 7047274597))) (node (node (lf 14027071625) (lf 3277079) (lf 990900775847247940) (lf 14027071625)) (node (lf 16174669997) (lf 1117010368419266646) (lf 16174669997) (lf 16174669997)) (node (lf 7584096337) (lf 1112510064977739808) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368016167084) (lf 7674692288364302270476) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6107389979) (lf 3514795) (lf 6107389979) (lf 6107389979)) (node (lf 4362543157) (lf 8855392002071987912728) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 1044956071842349148) (lf 16846151899) (lf 16846151899)) (node (lf 1007733) (lf 6936669407425293664276) (lf 1007733) (lf 1007733))) (node (node (lf 6510092321) (lf 878307491057238046) (lf 6510092321) (lf 6510092321)) (node (lf 864795044787683500) (lf 9150611976940543574062) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6510223393) (lf 8707556831907562078216) (lf 6510223393) (lf 6510223393)) (node (lf 16980598971) (lf 846761396904886298) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355786375) (lf 116061638510497148659695712) (lf 8560226089090658467876) (lf 13355786375)) (node (lf 12416524425) (lf 1135014320561684532) (lf 12416524425) (lf 12416524425)) (node (lf 7046995977) (lf 806232303625043980) (lf 7046995977) (lf 7046995977)) (node (lf 7584161833) (lf 666609715228344332) (lf 7584161833) (lf 7584161833))) (node (node (lf 5704458261) (lf 3326251) (lf 1044957166320730180) (lf 5704458261)) (node (lf 1974465) (lf 1035953267949748324) (lf 1974465) (lf 1974465)) (node (lf 134155184283858) (lf 114357195898922) (lf 134155184283858) (lf 134155184283858)) (node (lf 110621361578709332299202606) (lf 8781541968785162420236) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6241345549) (lf 3539313) (lf 6241345549) (lf 6241345549)) (node (lf 12416524441) (lf 8855464062964560855070) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218701) (lf 6936606350433440595976) (lf 139103322218701) (lf 139103322218701)) (node (lf 1728691) (lf 846758097832984596) (lf 1728691) (lf 1728691))) (node (node (lf 11208532131) (lf 878296496611885096) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 9371909865326282195008) (lf 12953575611) (lf 12953575611)) (node (lf 9445746397716005126304) (lf 738665110243147784) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 114852565098911132447113276) (lf 9445624763136495632410) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 286727) (lf 9445872513900345000124) (lf 891800691847757856) (lf 286727)) (node (lf 125906229469349) (lf 878300894926897196) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744829) (lf 9372026976508780085344) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307766132901) (lf 8707709954294892953608) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155211) (lf 9482770506747171700960) (lf 140746078847018) (lf 1155211)) (node (lf 59926403915789) (lf 1026926277485690944) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794187) (lf 135799216046094) (lf 1794187) (lf 1794187)) (node (lf 7315742763) (lf 6051252709085342334988) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893319) (lf 3375425) (lf 8781713137456840015942) (lf 10268893319)) (node (lf 134702591025317) (lf 1135043454868357240) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167513) (lf 135805256138820) (lf 5839167513) (lf 5839167513)) (node (lf 62129722695761) (lf 8781316789903305113614) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 52228882915343) (lf 3473791) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362575931) (lf 9371756731943835041836) (lf 4362575931) (lf 4362575931)) (node (lf 123710025162911) (lf 8190993954647226564616) (lf 123710025162911) (lf 123710025162911)) (node (lf 16443416757) (lf 8781541973183208931348) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335443) (lf 140204578824383) (lf 8191345248612301635616) (lf 1335443)) (node (lf 11342766243) (lf 1144008871808360492) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 806222407751811080) (lf 1859779) (lf 1859779)) (node (lf 131407277777063) (lf 8781541966586139164680) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805698697) (lf 3178765) (lf 1153024867290349628) (lf 10805698697)) (node (lf 61026049810447) (lf 1080980468130512980) (lf 61026049810447) (lf 61026049810447)) (node (lf 6375989263) (lf 846775146571595802) (lf 6375989263) (lf 6375989263)) (node (lf 132507057873125) (lf 8707601870102859120652) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 88520954929289) (lf 3342667) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515687) (lf 9371702677753190219800) (lf 1515687) (lf 1515687)) (node (lf 991257) (lf 990906279244038224) (lf 991257) (lf 991257)) (node (lf 141303419347177) (lf 891790796243107854) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140627843104918) (lf 1008913529116033048) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389107765) (lf 8486529189186280128556) (lf 8389107765) (lf 8389107765)) (node (lf 8657838175) (lf 8707529810309797806088) (lf 8657838175) (lf 8657838175)) (node (lf 9445854497302812360888) (lf 8560009910810986151962) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 11074084997) (lf 70927023743041) (lf 936838887815807012) (lf 11074084997)) (node (lf 10920940896786378424328) (lf 1144021519413788718) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 4765294601) (lf 936847137911209992) (lf 4765294601) (lf 4765294601)) (node (lf 62129454243881) (lf 8707908112678497615880) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1204243) (lf 3326241) (lf 1071965570347876420) (lf 1204243)) (node (lf 1581231) (lf 1026943873429831776) (lf 1581231) (lf 1581231)) (node (lf 1080987069898670284) (lf 98417297096740) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9298240007367613317292) (lf 891789696731480076) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 981871590588432522) (lf 3408231) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362543145) (lf 8855401009271242670104) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 1071984266676387944) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007267) (lf 8117261028144852451348) (lf 2007267) (lf 2007267))) (node (node (lf 106113677910169) (lf 963877533244899358) (lf 106113677910169) (lf 106113677910169)) (node (lf 1135011022429913260) (lf 7084387492795500675124) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 141302345490653) (lf 720650709988802568) (lf 141302345490653) (lf 141302345490653)) (node (lf 16846250171) (lf 8560136011600552755226) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355901063) (lf 141304359002337) (lf 8781713118765142343716) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 954870335869190202) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 860169) (lf 846775145632071692) (lf 860169) (lf 860169)) (node (lf 128108608659625) (lf 8559955859918876213260) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516071190661) (lf 3391797) (lf 1071984262045827140) (lf 99516071190661)) (node (lf 483379) (lf 1117018061242564708) (lf 483379) (lf 483379)) (node (lf 1098999269653364884) (lf 130849266098218) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140203773485231) (lf 8707800028486463782924) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6241394709) (lf 3375481) (lf 6241394709) (lf 6241394709)) (node (lf 33539064422427) (lf 8265096200508301541416) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232520908) (lf 8117197971152999383048) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8121131109) (lf 846758098370002964) (lf 8121131109) (lf 8121131109))) (node (node (lf 1351717) (lf 878307491728326696) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 9371954901322555981888) (lf 12819325103) (lf 12819325103)) (node (lf 106993846205060452603936802) (lf 8191093033839028895752) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141304224768189) (lf 8781587012478017601562) (lf 141304224768189) (lf 141304224768189))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 1044923081460056096) (lf 1106053)) (node (lf 125905692565637) (lf 954857688331354156) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559201) (lf 8855473108646722584676) (lf 12953559201) (lf 12953559201)) (node (lf 9003074085041039229092) (lf 936823494653018120) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1206988890263601156) (lf 9482770504547611443392) (lf 1044949469739221034) (lf 1206988890263601156)) (node (lf 15906218149) (lf 1080971125838446656) (lf 15906218149) (lf 15906218149)) (node (lf 15906513101) (lf 1044933529370951694) (lf 15906513101) (lf 15906513101)) (node (lf 15906726115) (lf 7674566187574735667212) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671546503) (lf 3522881) (lf 8781641085360360095824) (lf 10671546503)) (node (lf 134702322458773) (lf 1144052856904466556) (lf 134702322458773) (lf 134702322458773)) (node (lf 991319) (lf 130853897093188) (lf 991319) (lf 991319)) (node (lf 13577380161132323209296) (lf 720654010268516366) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 122606352326811) (lf 711652313336627224) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860085) (lf 8855301941074556616748) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 9445372551661757775880) (lf 140202699612375) (lf 140202699612375)) (node (lf 974935) (lf 8707800032884510294036) (lf 974935) (lf 974935)))) (node (node (node (lf 1089541) (lf 9445881521099733975230) (lf 9445732852826087604256) (lf 1089541)) (node (lf 15503515811) (lf 878307492130979886) (lf 15503515811) (lf 15503515811)) (node (lf 6912925767) (lf 806229004821676040) (lf 6912925767) (lf 6912925767)) (node (lf 9076870068535266394310) (lf 8560226073697495678984) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14027071631) (lf 3293453) (lf 8117504244514963456060) (lf 14027071631)) (node (lf 12819226767) (lf 1144030862913814612) (lf 12819226767) (lf 12819226767)) (node (lf 16040730831) (lf 1071941381091909658) (lf 16040730831) (lf 16040730831)) (node (lf 139104396091621) (lf 936825693676060684) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715631349897) (lf 3342673) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466535) (lf 9150359763266782461976) (lf 1466535) (lf 1466535)) (node (lf 6376087635) (lf 1044949474772582480) (lf 6376087635) (lf 6376087635)) (node (lf 17248952557) (lf 1044913185855406094) (lf 17248952557) (lf 17248952557))) (node (node (lf 1318945) (lf 1080971123154092056) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 9150666019036560490540) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329633) (lf 693629112224530440) (lf 70925010329633) (lf 70925010329633)) (node (lf 2056315) (lf 7305649328194964455450) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1105927) (lf 70926889590849) (lf 1062939679261229092) (lf 1105927)) (node (lf 11342766217) (lf 963877534721294388) (lf 11342766217) (lf 11342766217)) (node (lf 860231) (lf 1044933528968298504) (lf 860231) (lf 860231)) (node (lf 66528037642341) (lf 639588117464072204) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161191059) (lf 3408169) (lf 1044949469739221060) (lf 14161191059)) (node (lf 1417385) (lf 1080987063388209219) (lf 1417385) (lf 1417385)) (node (lf 14430134419) (lf 1112503468176310308) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574823) (lf 1044912086343778316) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214813717) (lf 3195245) (lf 2214813717) (lf 2214813717)) (node (lf 8120639529) (lf 9372026936926361485336) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 1112519965682810988) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023651) (lf 6936696429023057936404) (lf 2023651) (lf 2023651))) (node (node (lf 123708011454623) (lf 1026907585788018718) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592303) (lf 9298023803242437673012) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490593) (lf 7674566185375712411656) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889607277) (lf 999883785980379162) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 2751668233) (lf 141304358969537) (lf 936852081955274794) (lf 2751668233)) (node (lf 90068884478223274941366282) (lf 1035935129162006586) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695949) (lf 891811141905858572) (lf 1695949) (lf 1695949)) (node (lf 136905372803301) (lf 6051225687487578062860) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 954862087250813074) (lf 3522869) (lf 1153052355081388100) (lf 954862087250813074)) (node (lf 1532083) (lf 1144039659006836836) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 990895284127760444) (lf 52232641470535) (lf 52232641470535)) (node (lf 8855513644349823500462) (lf 8560280119092047478796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4093812749) (lf 3473785) (lf 4093812749) (lf 4093812749)) (node (lf 105016045559963) (lf 8855464068462118993960) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 8781280757807751200776) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389566517) (lf 8560136008302017871892) (lf 8389566517) (lf 8389566517))) (node (node (lf 55528894341157) (lf 1008898684836642856) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 9298276011418640646208) (lf 17114325167) (lf 17114325167)) (node (lf 8634112179769926238370) (lf 74771354435592) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224719085) (lf 738678304382681120) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597573) (lf 115457138711701987074490430) (lf 7674737335355692335136) (lf 1597573)) (node (lf 8412490009117514285188) (lf 1026915282369413164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559289) (lf 9372026979807314968678) (lf 17248559289) (lf 17248559289)) (node (lf 1099008067021611172) (lf 1062924286098440200) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 9961593097067773902854) (lf 3293443) (lf 1153051255569743914) (lf 9961593097067773902854)) (node (lf 103915460010125) (lf 1135014321366990912) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 806232304161914900) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 8707583855704349605900) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 3227973) (lf 8781695128555888640080) (lf 1253401)) (node (lf 9002839869819446395028) (lf 8264852997332330070040) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967253) (lf 936857586157355078) (lf 8120967253) (lf 8120967253)) (node (lf 132507192107217) (lf 9445471634152094990350) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 122606218076311) (lf 837753102903230488) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221977645) (lf 8855392013067104190508) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161129118) (lf 666607514460258312) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2023639) (lf 8560280123490093989908) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4630585349) (lf 70927023841401) (lf 936838887815594020) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 1026916381881040942) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575865442498) (lf 806234502379896840) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870067985174806694) (lf 8191345235418162102280) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026907785) (lf 3244303) (lf 9445669817824467091516) (lf 14026907785)) (node (lf 1071961176664227982) (lf 1026938375871692886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845519) (lf 891811143248035872) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590605) (lf 1071933684510441484) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 828746454143238280) (lf 3211615) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2023615) (lf 7822257240352062128152) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 1071971067906097203) (lf 14832853203) (lf 14832853203)) (node (lf 16175145169) (lf 8117504219226196017166) (lf 16175145169) (lf 16175145169))) (node (node (lf 35736342749209) (lf 1144021517937393688) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 8486367060699206123566) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010313297) (lf 7674539163777948139528) (lf 70925010313297) (lf 70925010313297)) (node (lf 8523833403) (lf 84666959085594) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1543626759) (lf 70926621089889) (lf 8707755005684329529380) (lf 1543626759)) (node (lf 15637749925) (lf 1035935128759353396) (lf 15637749925) (lf 15637749925)) (node (lf 7047094341) (lf 1071955126732570632) (lf 7047094341) (lf 7047094341)) (node (lf 66527500738601) (lf 8781289767206029213708) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1220629) (lf 3162411) (lf 999920069864292420) (lf 1220629)) (node (lf 1974445) (lf 1135030264486920288) (lf 1974445) (lf 1974445)) (node (lf 5704818709) (lf 12013043754) (lf 5704818709) (lf 5704818709)) (node (lf 69826438291503) (lf 7674737324360576057356) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111373) (lf 3309935) (lf 1812111373) (lf 1812111373)) (node (lf 12416622745) (lf 8855301933377975222302) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861204) (lf 5682227753418909384712) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056403) (lf 8191075026037589147668) (lf 2056403) (lf 2056403))) (node (node (lf 15101075617) (lf 1116999920575774750) (lf 15101075617) (lf 15101075617)) (node (lf 4228341791) (lf 8855446063959214129210) (lf 4228341791) (lf 4228341791)) (node (lf 141302345375905) (lf 8707583853505326350344) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926889361469) (lf 1153006175592677402) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 92919001325701) (lf 141304224751841) (lf 1153024867290284074) (lf 92919001325701)) (node (lf 1417261) (lf 1135014320964337722) (lf 1417261) (lf 1417261)) (node (lf 1679499) (lf 1112510063635562508) (lf 1679499) (lf 1679499)) (node (lf 1117024664621465828) (lf 7305604284502109274124) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1237015) (lf 3473719) (lf 8707800060372300988486) (lf 1237015)) (node (lf 33538661720085) (lf 1135033563021803622) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 135802974158916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1974385) (lf 8560289126291302236172) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020239933460) (lf 3375485) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 855787295844221082) (lf 9150666016837537234984) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664186958) (lf 5903597689503081414664) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16712114405) (lf 990873288056537108) (lf 16712114405) (lf 16712114405))) (node (node (lf 88255274414894044026257412) (lf 1035935127954047016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567457) (lf 9298185950421209350228) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731139018789) (lf 1044909887320309768) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224653501) (lf 8707601881097975398432) (lf 141304224653501) (lf 141304224653501)))))) (node (node (node (node (node (lf 155653) (lf 139104127525053) (lf 7674692299359418548256) (lf 155653)) (node (lf 125906229436579) (lf 1144021519011135528) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806492703664705568800) (lf 8855473106447699329120) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 128108474425509) (lf 8117414143935113560072) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 122891) (lf 141303956250817) (lf 127550328700970) (lf 122891)) (node (lf 59927477723179) (lf 963877535526600768) (lf 59927477723179) (lf 59927477723179)) (node (lf 1794243) (lf 1071933684510515212) (lf 1794243) (lf 1794243)) (node (lf 1117024664621449384) (lf 8707556834106585333772) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 84023517438318590189256710) (lf 3440955) (lf 8707863110767084290118) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 1135039060579942512) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272597) (lf 122057803939908) (lf 6510272597) (lf 6510272597)) (node (lf 62129856913489) (lf 9445795892225754628108) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 52229017165847) (lf 3383707) (lf 52229017165847) (lf 52229017165847)) (node (lf 1548349) (lf 7084360466799689891884) (lf 1548349) (lf 1548349)) (node (lf 140202833862875) (lf 7305550239107557474312) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980549813) (lf 7674737328758622568468) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1204363) (lf 141304358887615) (lf 8707800039481580060704) (lf 1204363)) (node (lf 3154452519) (lf 1116999921515298860) (lf 3154452519) (lf 3154452519)) (node (lf 811075) (lf 135805658841139) (lf 811075) (lf 811075)) (node (lf 131407277777123) (lf 8191246156226359771144) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 13892837519) (lf 3547567) (lf 1044938474622844988) (lf 13892837519)) (node (lf 1433647) (lf 1026937272601968724) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 990890334245060628) (lf 7449731143) (lf 7449731143)) (node (lf 13429734148749317144620) (lf 7674584201973245181964) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 84626873552489231146975240) (lf 3162443) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93696104730989123072213014) (lf 7084306412609045069848) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 991329) (lf 1071965570347876403) (lf 991329) (lf 991329)) (node (lf 141303419363537) (lf 7674692289463813898254) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 122608365592719) (lf 963853892469833752) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389140541) (lf 9150593961442522431532) (lf 8389140541) (lf 8389140541)) (node (lf 70925010329693) (lf 8117233999950018412552) (lf 70925010329693) (lf 70925010329693)) (node (lf 136905641238713) (lf 720660607338283034) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630814725) (lf 70927023808609) (lf 7674692301558441803812) (lf 4630814725)) (node (lf 10920940888539839889416) (lf 1116999921649516590) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436399685) (lf 891811141637423112) (lf 5436399685) (lf 5436399685)) (node (lf 57731273498665) (lf 8560289124092278980616) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1712265) (lf 3490073) (lf 999907975236206660) (lf 1712265)) (node (lf 12953444521) (lf 1135024766928781398) (lf 12953444521) (lf 12953444521)) (node (lf 1513271053890756686) (lf 1071944679626792992) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8855504637150434525356) (lf 8117414146134136815628) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 102815008776339) (lf 3228003) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825639465) (lf 9150539907251877609496) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 1071977664975962163) (lf 14967070875) (lf 14967070875)) (node (lf 111830139851395718072385586) (lf 693635711039127572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 53330676293657) (lf 954849991749959710) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697964) (lf 9371972905825460846638) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838113) (lf 8781343808202534502408) (lf 8657838113) (lf 8657838113)) (node (lf 17114816747) (lf 7305757414586021543962) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10134610055) (lf 116061638510497148122693696) (lf 8707800041680603316260) (lf 10134610055)) (node (lf 15637881001) (lf 1144021519816441908) (lf 15637881001) (lf 15637881001)) (node (lf 860241) (lf 1112477078286237708) (lf 860241) (lf 860241)) (node (lf 8121032745) (lf 7305577262904345001996) (lf 8121032745) (lf 8121032745))) (node (node (lf 46732801155093) (lf 3359023) (lf 1062971565098647620) (lf 46732801155093)) (node (lf 1080969475363537064) (lf 1035953271707844708) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 120960574963860) (lf 135803645329450) (lf 120960574963860) (lf 120960574963860)) (node (lf 140203907735783) (lf 8117504218126684389388) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6241624091) (lf 3359091) (lf 6241624091) (lf 6241624091)) (node (lf 16711622825) (lf 9372026940224896368670) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344076) (lf 630578719186059272) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9224480056518695862450) (lf 81368424202260) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15235063971) (lf 878297596123529256) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 8855446067257749012544) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564843680) (lf 7305649318299359805448) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 114852675792886373586534460) (lf 8117504225823265783834) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 548871) (lf 9445872513899808129212) (lf 936836688792551456) (lf 548871)) (node (lf 125905424130181) (lf 878304193461829676) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575585) (lf 9298276029010826690656) (lf 12953575585) (lf 12953575585)) (node (lf 134705812644005) (lf 8781496930589865377800) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1171595) (lf 9482770506747171700928) (lf 936857579513495594) (lf 1171595)) (node (lf 59927477723149) (lf 1026927930309902400) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925259) (lf 891811142040076302) (lf 1925259) (lf 1925259)) (node (lf 8255299691) (lf 720652909012058124) (lf 8255299691) (lf 8255299691))) (node (node (lf 14429659287) (lf 3408193) (lf 8191345275000580702288) (lf 14429659287)) (node (lf 103915996881045) (lf 1135043458626453624) (lf 103915996881045) (lf 103915996881045)) (node (lf 794711) (lf 129754385449028) (lf 794711) (lf 794711)) (node (lf 70926084186193) (lf 693632412504244238) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88521357615255) (lf 3539327) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 7084387488397454164012) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862863) (lf 8559928836122088685576) (lf 140202833862863) (lf 140202833862863)) (node (lf 991351) (lf 8117504222524730900500) (lf 991351) (lf 991351)))) (node (node (node (lf 1597587) (lf 140203773386943) (lf 8560280130087163756576) (lf 1597587)) (node (lf 11342766215) (lf 1144021519279570988) (lf 11342766215) (lf 11342766215)) (node (lf 6778691653) (lf 1112467182413004808) (lf 6778691653) (lf 6778691653)) (node (lf 128108608413863) (lf 9445624753240890982408) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171593) (lf 3195149) (lf 7674737350748855124028) (lf 1171593)) (node (lf 11142328850567594819598) (lf 1080980471888609364) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449731087) (lf 98416626008090) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639781) (lf 9445471633052583362572) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 88520954912905) (lf 3178833) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515671) (lf 6641602569237720039448) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 1112510068198965328) (lf 1794139) (lf 1794139)) (node (lf 132507057856721) (lf 936826793187901454) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140627843104910) (lf 1026904287253135384) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389107757) (lf 8855464070661142249516) (lf 8389107757) (lf 8389107757)) (node (lf 6510338081) (lf 8781316786604770230280) (lf 6510338081) (lf 6510338081)) (node (lf 1153058410315284664) (lf 8707583863400931000346) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 10000375941) (lf 70927023611969) (lf 990882084149559332) (lf 10000375941)) (node (lf 11342766245) (lf 878304193998700596) (lf 11342766245) (lf 11342766245)) (node (lf 663623) (lf 1112503466297262088) (lf 663623) (lf 663623)) (node (lf 8121032807) (lf 8781695088973470040072) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812127763) (lf 3227941) (lf 1153030364848504900) (lf 1812127763)) (node (lf 16174817455) (lf 1035951072684589152) (lf 16174817455) (lf 16174817455)) (node (lf 14430150867) (lf 135800692441124) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 936825693676273676) (lf 1957999) (lf 1957999))) (node (node (lf 981886983952621706) (lf 3457383) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4362543129) (lf 8855446045267516456984) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 1153049059969204328) (lf 1810525) (lf 1810525)) (node (lf 2007251) (lf 8191048004439824875540) (lf 2007251) (lf 2007251))) (node (node (lf 123705863954585) (lf 1008893187278503966) (lf 123705863954585) (lf 123705863954585)) (node (lf 1135012671898681516) (lf 9297996781644673400884) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 123710025212065) (lf 6936696422425988169736) (lf 123710025212065) (lf 123710025212065)) (node (lf 16846119099) (lf 891797393312874522) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13356032135) (lf 141304359002305) (lf 9445795905419894161444) (lf 13356032135)) (node (lf 32438747504683) (lf 1008913531397734458) (lf 32438747504683) (lf 32438747504683)) (node (lf 876623) (lf 1112492471449255948) (lf 876623) (lf 876623)) (node (lf 136905372803303) (lf 8707529812508821061644) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117110136316053) (lf 3424565) (lf 1153049056546455620) (lf 117110136316053)) (node (lf 417827) (lf 1117018065000661092) (lf 417827) (lf 417827)) (node (lf 134155184283796) (lf 103366106054716) (lf 134155184283796) (lf 134155184283796)) (node (lf 140203773452463) (lf 8781587004781436207116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4093911053) (lf 3408249) (lf 4093911053) (lf 4093911053)) (node (lf 94902964506261946789871642) (lf 9298113868637915480104) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135028616763703500) (lf 8190984947447971807240) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 8121131093) (lf 7305757411287486660628) (lf 8121131093) (lf 8121131093))) (node (node (lf 29140078370853) (lf 954855489308098600) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 9150666030031676768320) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 8560027915313891016712) (lf 15504023779) (lf 15504023779)) (node (lf 139105067180253) (lf 9445669799132769419290) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1138821) (lf 70927023726687) (lf 1062937480237973536) (lf 1138821)) (node (lf 125906229436549) (lf 954870334929666092) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559293) (lf 9150621013826612281444) (lf 17248559293) (lf 17248559293)) (node (lf 1062977070778040484) (lf 990866690986770440) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 918828891447050372) (lf 9482761497348356702400) (lf 1062963868517138474) (lf 918828891447050372)) (node (lf 12684992653) (lf 1116998270033264704) (lf 12684992653) (lf 12684992653)) (node (lf 14027432077) (lf 1062947927880466446) (lf 14027432077) (lf 14027432077)) (node (lf 16846266603) (lf 8117288045344570212364) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429708439) (lf 3547567) (lf 9445723872015111913552) (lf 14429708439)) (node (lf 6936804533563976614036) (lf 6346391613663047041048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 712729) (lf 130849870561348) (lf 712729) (lf 712729)) (node (lf 13577380161132188991568) (lf 7674566188674247294990) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 122606352326807) (lf 774702703288090648) (lf 122606352326807) (lf 122606352326807)) (node (lf 4094124077) (lf 9298023798844391161900) (lf 4094124077) (lf 4094124077)) (node (lf 140202699579551) (lf 5682263782215928414216) (lf 140202699579551) (lf 140202699579551)) (node (lf 2040055) (lf 8781587009179482718228) (lf 2040055) (lf 2040055)))) (node (node (node (lf 872488965) (lf 9445881518900173848766) (lf 846766893926006820) (lf 872488965)) (node (lf 11745419399) (lf 954870335063883822) (lf 11745419399) (lf 11745419399)) (node (lf 6912794631) (lf 693629117391912968) (lf 6912794631) (lf 6912794631)) (node (lf 9076870068535266394278) (lf 8707800026287440527368) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1712271) (lf 3326221) (lf 8560226102284798001212) (lf 1712271)) (node (lf 16040583343) (lf 1144030866671910996) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 1112492472791433248) (lf 14966972615) (lf 14966972615)) (node (lf 132507057823949) (lf 990868890009813004) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6789122479188201341064) (lf 3195229) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466519) (lf 9297933715856727310360) (lf 1466519) (lf 1466519)) (node (lf 8255168603) (lf 1112516665268830288) (lf 8255168603) (lf 8255168603)) (node (lf 16175177937) (lf 1062927584633323534) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214846489) (lf 1116976279800709144) (lf 2214846489) (lf 2214846489)) (node (lf 103916399665325) (lf 9372026947921477763116) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321745) (lf 6936669400828223897608) (lf 6510321745) (lf 6510321745)) (node (lf 8523849851) (lf 7674584209669826576410) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1006706695) (lf 70926889525345) (lf 1071946878650187812) (lf 1006706695)) (node (lf 15637749927) (lf 1008913530995081268) (lf 15637749927) (lf 15637749927)) (node (lf 581641) (lf 1112516660436992008) (lf 581641) (lf 581641)) (node (lf 7584161893) (lf 7674485122781442850828) (lf 7584161893) (lf 7584161893))) (node (node (lf 10403111059) (lf 3424553) (lf 1062963868517138500) (lf 10403111059)) (node (lf 16174653609) (lf 1080987068958376032) (lf 16174653609) (lf 16174653609)) (node (lf 8043744303020015894674) (lf 1062947929356861476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856897071) (lf 1062926485121695756) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214813709) (lf 3244397) (lf 2214813709) (lf 2214813709)) (node (lf 8120639513) (lf 9372080980121890029592) (lf 8120639513) (lf 8120639513)) (node (lf 6510321749) (lf 1153051258992459884) (lf 6510321749) (lf 6510321749)) (node (lf 2023635) (lf 720657308803399700) (lf 2023635) (lf 2023635))) (node (node (lf 12953329817) (lf 1026927928028200990) (lf 12953329817) (lf 12953329817)) (node (lf 4362592287) (lf 9371810779537410097204) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 8117288043145546956808) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889558109) (lf 1044919782925172762) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 9740061028098481635332) (lf 141304358904033) (lf 990895278289027114) (lf 9740061028098481635332)) (node (lf 90068884532267570048622602) (lf 1080971125435793466) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679555) (lf 936847138179645452) (lf 1679555) (lf 1679555)) (node (lf 132506789388457) (lf 693631311247785996) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7822230218758660702340) (lf 3359031) (lf 8117504250012521594950) (lf 7822230218758660702340)) (node (lf 1466531) (lf 1144039662764933220) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 1112510066856788028) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762365821102) (lf 8707854071681992327180) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6241296397) (lf 3539321) (lf 6241296397) (lf 6241296397)) (node (lf 138001528627387) (lf 9150611973642008690728) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690001951) (lf 9445363544462503018504) (lf 53332690001951) (lf 53332690001951)) (node (lf 7852564533) (lf 8707709960891962720276) (lf 7852564533) (lf 7852564533))) (node (node (lf 88253503491431971867082756) (lf 1008913530189774888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 9372062987713613070400) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 891787497708011528) (lf 1876069) (lf 1876069)) (node (lf 141304224719069) (lf 7305649331493499338784) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1138823) (lf 141304358985967) (lf 8117459193125526880288) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1026927928967725100) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559265) (lf 9298276037806919712880) (lf 17248559265) (lf 17248559265)) (node (lf 1892455) (lf 1071931485487398920) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105863866925062) (lf 3318163) (lf 891816085010546748) (lf 9961593105863866925062)) (node (lf 130304812884133) (lf 1144019867797536832) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 846775146168942612) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 8781370831999322030092) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 18143619751945) (lf 3260741) (lf 8781713142954398154832) (lf 18143619751945)) (node (lf 9002857884217955877012) (lf 8855148807692109463576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510256153) (lf 1112503470458011718) (lf 6510256153) (lf 6510256153)) (node (lf 16175194349) (lf 78069889318926) (lf 16175194349) (lf 16175194349))) (node (node (lf 105014032031887) (lf 878304192119652376) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362575925) (lf 9298113870836938735660) (lf 4362575925) (lf 4362575925)) (node (lf 9371950412022486253726) (lf 6936642379230459625480) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8658034793) (lf 8707854076080038838292) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 1409392645) (lf 70927023841393) (lf 1062939679261016100) (lf 1409392645)) (node (lf 1384489) (lf 1026927929101942830) (lf 1384489) (lf 1384489)) (node (lf 963883583311200390) (lf 1112479277041090568) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 8560280116893024223240) (lf 1908841) (lf 1908841))) (node (node (lf 1319053) (lf 3260687) (lf 8560280145480326545468) (lf 1319053)) (node (lf 11745468585) (lf 1035945575126450262) (lf 11745468585) (lf 11745468585)) (node (lf 14966972559) (lf 936847139521822752) (lf 14966972559) (lf 14966972559)) (node (lf 139104127590573) (lf 1152998479011069964) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 828750302635278472) (lf 3277151) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1368215) (lf 8264979098121896673304) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 1071971072536854608) (lf 16846135515) (lf 16846135515)) (node (lf 17248952529) (lf 8560226076996030562318) (lf 17248952529) (lf 17248952529))) (node (node (lf 53328528793625) (lf 878300893987373086) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472885) (lf 8855446057362144362542) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332555735073) (lf 8117261021547782684680) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114833147) (lf 936833390257455130) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4764852231) (lf 70926621089857) (lf 8781541981979301953572) (lf 4764852231)) (node (lf 101716168319113) (lf 1080971125033140276) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436383241) (lf 806222408020246540) (lf 5436383241) (lf 5436383241)) (node (lf 7047258153) (lf 5682263784414951669772) (lf 7047258153) (lf 7047258153))) (node (node (lf 29138736029715) (lf 3195179) (lf 1044956066809086020) (lf 29138736029715)) (node (lf 1581225) (lf 1144037459110920203) (lf 1581225) (lf 1581225)) (node (lf 51132995510293) (lf 16576446506) (lf 51132995510293) (lf 51132995510293)) (node (lf 110621361578709332567834702) (lf 8117459182130410602508) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 4093861909) (lf 3342703) (lf 4093861909) (lf 4093861909)) (node (lf 16711622837) (lf 8855446048566051340318) (lf 16711622837) (lf 16711622837)) (node (lf 123709890978005) (lf 5903588682303826657288) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056371) (lf 8560009907512451268628) (lf 2056371) (lf 2056371))) (node (node (lf 1008911880453079192) (lf 1135014319085289502) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341883) (lf 9372026955618059157562) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564942032) (lf 8781370829800298774536) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 114852675792889672658419772) (lf 7674737332057157451802) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11342651529) (lf 141304224751809) (lf 108856349327402) (lf 11342651529)) (node (lf 33538124898341) (lf 1144016569262653498) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695939) (lf 999897532962947084) (lf 1695939) (lf 1695939)) (node (lf 9150666052579048063144) (lf 7674539165976971395084) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1677910035) (lf 3506487) (lf 8781587036667273412678) (lf 1677910035)) (node (lf 93089501971846011145191444) (lf 1144040762276560998) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951382) (lf 114361222430788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129856946281) (lf 8707908114877520871436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164998020239933452) (lf 3391869) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1126004373065261234) (lf 9372026945722454507560) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105784551419033653416149022) (lf 6051171642093026263048) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16712114389) (lf 999880487445495828) (lf 16712114389) (lf 16712114389))) (node (node (lf 88255274414894044227608580) (lf 1080971124227833896) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862534689) (lf 8855446079352376918102) (lf 70922862534689) (lf 70922862534689)) (node (lf 59930162274341) (lf 1062924286098227208) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224522429) (lf 87965493968928) (lf 141304224522429) (lf 141304224522429)))))) (node (node (node (node (node (lf 286725) (lf 9445872513900345131228) (lf 8117414157129253093408) (lf 286725)) (node (lf 99517413531813) (lf 878297596391964716) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575613) (lf 9150666047623862812768) (lf 12953575613) (lf 12953575613)) (node (lf 130307497681061) (lf 8191201120230085984264) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 221195) (lf 141303956119745) (lf 129749620391978) (lf 221195)) (node (lf 59926403964941) (lf 1008911878976176192) (lf 59926403964941) (lf 59926403964941)) (node (lf 1925315) (lf 1071955127001006092) (lf 1925315) (lf 1925315)) (node (lf 1925227) (lf 8781343810401557757964) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3506491) (lf 8707908146763358076998) (lf 10268893331)) (node (lf 103916265447573) (lf 1144046256076603504) (lf 103916265447573) (lf 103916265447573)) (node (lf 712789) (lf 135804584968260) (lf 712789) (lf 712789)) (node (lf 70926084202577) (lf 666610814739972110) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 52229017165839) (lf 3408255) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026805) (lf 8264952087519248678956) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025195679) (lf 7674485120582419595272) (lf 123710025195679) (lf 123710025195679)) (node (lf 16443547861) (lf 8117459186528457113620) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335435) (lf 141304358756543) (lf 8781587015776552484896) (lf 1335435)) (node (lf 6912548903) (lf 1135014320024813612) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 806221308240166920) (lf 1630403) (lf 1630403)) (node (lf 128108608643271) (lf 8560181037701221892104) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7600842271574514024582) (lf 3383707) (lf 1062952873400762428) (lf 7600842271574514024582)) (node (lf 25841409253391) (lf 1026937276360065108) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302181903) (lf 1071938082557026324) (lf 5302181903) (lf 5302181903)) (node (lf 13429788193594314407980) (lf 8117306059743079727116) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 88520954929301) (lf 3195211) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515699) (lf 8486258962213521129496) (lf 1515699) (lf 1515699)) (node (lf 794649) (lf 1071965574978715718) (lf 794649) (lf 794649)) (node (lf 17248952559) (lf 8781496933888400261134) (lf 17248952559) (lf 17248952559))) (node (node (lf 7010483411371519295630) (lf 963877532842246168) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094074925) (lf 9298167914032467279916) (lf 4094074925) (lf 4094074925)) (node (lf 53332690051105) (lf 8191020976244990836744) (lf 53332690051105) (lf 53332690051105)) (node (lf 141303956185273) (lf 7674566195271317061658) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9463472261) (lf 70927023808577) (lf 8707709969688055742500) (lf 9463472261)) (node (lf 89464347826474012186542088) (lf 1135014320159031342) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 581701) (lf 891787500996575240) (lf 581701) (lf 581701)) (node (lf 66528037642343) (lf 8781650052977196253192) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1712289) (lf 3490077) (lf 1044943972181000260) (lf 1712289)) (node (lf 1433769) (lf 1144031966183538774) (lf 1433769) (lf 1433769)) (node (lf 15101206735) (lf 1153019921635999776) (lf 15101206735) (lf 15101206735)) (node (lf 9298240007368015970476) (lf 8560136003903971360780) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 9298113859841822457880) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 1071978764487606323) (lf 14698569883) (lf 14698569883)) (node (lf 2023669) (lf 7305604288900155785236) (lf 2023669) (lf 2023669))) (node (node (lf 10625756967207516225560) (lf 954870333990141982) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1135012671898730676) (lf 9150620984139798331438) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 70925010214945) (lf 9445426594857286320136) (lf 70925010214945) (lf 70925010214945)) (node (lf 17114816731) (lf 7674692296060883664922) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11208351879) (lf 141304359002361) (lf 8781587017975575740452) (lf 11208351879)) (node (lf 15637749897) (lf 878307492936286266) (lf 15637749897) (lf 15637749897)) (node (lf 663561) (lf 806234502648332300) (lf 663561) (lf 663561)) (node (lf 132506789404901) (lf 7674512144379207122956) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5704687637) (lf 3440943) (lf 1071978764487606340) (lf 5704687637)) (node (lf 1466419) (lf 1080989264223535204) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 127555362160682) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192058031) (lf 8191291194421656813580) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214764557) (lf 3391859) (lf 2214764557) (lf 2214764557)) (node (lf 16711622809) (lf 8264916056523206393896) (lf 16711622809) (lf 16711622809)) (node (lf 1008927827197329612) (lf 7305541231908302716936) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 2007157) (lf 936830091722571796) (lf 2007157) (lf 2007157))) (node (node (lf 15235080355) (lf 878300894658461736) (lf 15235080355) (lf 15235080355)) (node (lf 12953575583) (lf 9150593972437638709312) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214430625952) (lf 7674584199774221926408) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304224768237) (lf 8560226083593100328986) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 286739) (lf 9335178535360133824700) (lf 990879885126303776) (lf 286739)) (node (lf 99517413499013) (lf 864785690951942188) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559295) (lf 9372063005305799114848) (lf 17248559295) (lf 17248559295)) (node (lf 134706081079461) (lf 9445579717244617195528) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1269899) (lf 9482770506747171569856) (lf 1062958370958917674) (lf 1269899)) (node (lf 12684992677) (lf 1035935129564659776) (lf 12684992677) (lf 12684992677)) (node (lf 8634058124478226382986) (lf 936847138313863182) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7449960491) (lf 6936696424625011425292) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671546515) (lf 3440961) (lf 8560280156475442823248) (lf 10671546515)) (node (lf 134702859460773) (lf 1144050654123114616) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967255) (lf 135805524607044) (lf 8120967255) (lf 8120967255)) (node (lf 70926084153425) (lf 7674539167076483022862) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 88521357615247) (lf 3309953) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504365) (lf 9297996777246626889772) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025097375) (lf 8707502788712033533960) (lf 123710025097375) (lf 123710025097375)) (node (lf 1040503) (lf 8191291198819703324692) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1597603) (lf 9445881521099734106334) (lf 9445723845626832846880) (lf 1597603)) (node (lf 15503532199) (lf 878300895061114926) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910645915652) (lf 806225706286743560) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526599) (lf 8117504215927661133832) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026924169) (lf 3244301) (lf 8117459208518689669180) (lf 14026924169)) (node (lf 11745419407) (lf 1117009268907638868) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 135800021352474) (lf 14027448519) (lf 14027448519)) (node (lf 130307900350637) (lf 846753699786473484) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 101715631349909) (lf 3211601) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023609) (lf 7084324427007554584600) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 999913478498795600) (lf 6376104027) (lf 6376104027)) (node (lf 16175177961) (lf 990869989521653774) (lf 16175177961) (lf 16175177961))) (node (node (lf 8191210140627843072142) (lf 1026927927625547800) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 9150611975841031946284) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329681) (lf 5903651732698609958920) (lf 70925010329681) (lf 70925010329681)) (node (lf 1121531563521933496) (lf 6936714446720102334490) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074117765) (lf 70926889590897) (lf 999889283538518052) (lf 11074117765)) (node (lf 92919941079177) (lf 878307492533633076) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047094343) (lf 990890333439754248) (lf 7047094343) (lf 7047094343)) (node (lf 66527500754985) (lf 9445777875628221857800) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10134659219) (lf 3309861) (lf 990906273405468740) (lf 10134659219)) (node (lf 1974447) (lf 1080987063388209163) (lf 1974447) (lf 1974447)) (node (lf 14698586323) (lf 891811143516471332) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574827) (lf 990868890010025996) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 981886983751221386) (lf 3539303) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8120705081) (lf 9371954879332323426328) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 1071986461069115443) (lf 68725718605909) (lf 68725718605909)) (node (lf 2007219) (lf 8559982885914686996500) (lf 2007219) (lf 2007219))) (node (node (lf 12953329823) (lf 1008893184392585246) (lf 12953329823) (lf 12953329823)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 720650711733633032) (lf 141302345490641) (lf 141302345490641)) (node (lf 9372081034554964132026) (lf 936833390257668122) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 7305658333200028598407) (lf 141304358969585) (lf 9445804912619148918820) (lf 7305658333200028598407)) (node (lf 58827026571307) (lf 1026922978950807610) (lf 58827026571307) (lf 58827026571307)) (node (lf 876635) (lf 98415686483980) (lf 876635) (lf 876635)) (node (lf 132506789404841) (lf 8781316788803793485836) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 810731505810817156) (lf 3473717) (lf 1071986461069115460) (lf 810731505810817156)) (node (lf 417811) (lf 1135032459752079460) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 936852088599216188) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017742) (lf 9445669791436188024844) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6241394701) (lf 3424633) (lf 6241394701) (lf 6241394701)) (node (lf 94905178124558541550665770) (lf 9298167911833444024360) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232471756) (lf 8559919828922833928200) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8121131061) (lf 7674692292762348781588) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528357437477) (lf 954870334661230632) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 9298239982621621616704) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 8707601867903835865096) (lf 15369789603) (lf 15369789603)) (node (lf 139105067180221) (lf 8560280126788628873242) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1204357) (lf 115457138711704186634747966) (lf 1071944679626932256) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1008900880973979692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728417) (lf 9150666049822886068324) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099005867797004452) (lf 999873890375729160) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1171471) (lf 3162371) (lf 999920069864292394) (lf 1171471)) (node (lf 15906349229) (lf 1116999922857476160) (lf 15906349229) (lf 15906349229)) (node (lf 15906611405) (lf 1071934784022142990) (lf 15906611405) (lf 15906611405)) (node (lf 16040943843) (lf 8191075021639542636556) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642887) (lf 3178821) (lf 9445732879214366670928) (lf 14429642887)) (node (lf 9002857885867424759972) (lf 7822131139562495524888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885273) (lf 135805658841156) (lf 8120885273) (lf 8120885273)) (node (lf 132507192107241) (lf 738668408778031118) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 122608365609119) (lf 878296495538143256) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860077) (lf 9371810775139363586092) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194702) (lf 5903624711100845686792) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089207) (lf 9445669795834234535956) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1409359877) (lf 9408965512754617893054) (lf 90164517224484) (lf 1409359877)) (node (lf 15503581351) (lf 963877534318641198) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 1112473779482869768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 8781587002582412951560) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805682313) (lf 3162383) (lf 8707800054874742849596) (lf 10805682313)) (node (lf 16040452239) (lf 1008923977362178134) (lf 16040452239) (lf 16040452239)) (node (lf 16040714439) (lf 98417028661280) (lf 16040714439) (lf 16040714439)) (node (lf 132507057823917) (lf 999876089398771724) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 720660063086346376) (lf 3277149) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564839) (lf 7084360455804573614104) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 1062963873282097232) (lf 6376087579) (lf 6376087579)) (node (lf 141303419314385) (lf 1071934784022282254) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4362346527) (lf 1116999920173121560) (lf 4362346527) (lf 4362346527)) (node (lf 139100906021045) (lf 9372062976718496792620) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838173) (lf 693629113969360904) (lf 8657838173) (lf 8657838173)) (node (lf 8389615707) (lf 8117306067439661121562) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1543577607) (lf 70926889525313) (lf 1153011673150816292) (lf 1543577607)) (node (lf 12416524453) (lf 1026919680415924276) (lf 12416524453) (lf 12416524453)) (node (lf 7047012361) (lf 1062947927477813256) (lf 7047012361) (lf 7047012361)) (node (lf 62129454227497) (lf 8117206980551277395980) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14161207443) (lf 3457321) (lf 1071971067906097220) (lf 14161207443)) (node (lf 1581229) (lf 1117015862219309152) (lf 1581229) (lf 1581229)) (node (lf 1744981) (lf 1071955128611618852) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 1071933684510654476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 4093911067) (lf 3309933) (lf 4093911067) (lf 4093911067)) (node (lf 12953526453) (lf 8412490003615593103390) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 5239505895649074839560) (lf 8389402717) (lf 8389402717)) (node (lf 2023603) (lf 7674566191972782178324) (lf 2023603) (lf 2023603))) (node (node (lf 15100813465) (lf 1080971123556745246) (lf 15100813465) (lf 15100813465)) (node (lf 8523358271) (lf 9371954894725486215220) (lf 8523358271) (lf 8523358271)) (node (lf 123709890896033) (lf 8191075019440519381000) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926889492573) (lf 1062934181703090202) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 10268778631) (lf 141304358772929) (lf 1062952873400696874) (lf 10268778631)) (node (lf 90068884532266470469812234) (lf 1116994971498381370) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1794253) (lf 1112503466565697548) (lf 1794253) (lf 1794253)) (node (lf 136904835899561) (lf 6936669403027247153164) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 954862087049461892) (lf 3408183) (lf 8191291226307494019142) (lf 954862087049461892)) (node (lf 1466515) (lf 1080990367493259366) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 1071960072789655603) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372026984762097385646) (lf 8781641047976964751372) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6241624085) (lf 3187075) (lf 6241624085) (lf 6241624085)) (node (lf 138001394393243) (lf 8855473075661373751336) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 5460875831733246869512) (lf 69825498701855) (lf 69825498701855)) (node (lf 7852433461) (lf 891794094777991188) (lf 7852433461) (lf 7852433461))) (node (node (lf 88255274414894044227608610) (lf 1026913083346157608) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9371810785588751483038) (lf 9372081002112122585152) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930430971973) (lf 936823494652805128) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304224719037) (lf 7674584212968361459744) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1204359) (lf 141304358985951) (lf 8117504229121800667168) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1035935128222482476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545760) (lf 9372063014101892137072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029942616135) (lf 1152996279988027400) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9961593105864873598986) (lf 3326211) (lf 936852081955340348) (lf 9961593105864873598986)) (node (lf 130303739076749) (lf 1144021520621748288) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 98416223354900) (lf 6376005711) (lf 6376005711)) (node (lf 62129722662957) (lf 9445453618654073847820) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 2214797333) (lf 3293509) (lf 8560289170271767347292) (lf 2214797333)) (node (lf 466983) (lf 9150296712871999160344) (lf 466983) (lf 466983)) (node (lf 991317) (lf 999907980940656710) (lf 991317) (lf 991317)) (node (lf 141303419363561) (lf 936826793187688462) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 122606218076303) (lf 864774700667502616) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311925) (lf 8855401020266358947884) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 666607516205088776) (lf 1843297) (lf 1843297)) (node (lf 113643749955258445950943288) (lf 6051252716781923729434) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2483134469) (lf 70927023841377) (lf 1153011673150603300) (lf 2483134469)) (node (lf 57727112224777) (lf 1035935128356700206) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035941177349128326) (lf 98415418048520) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243941) (lf 8707854069482969071624) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1712269) (lf 3293455) (lf 8781641074365243818044) (lf 1712269)) (node (lf 12953444525) (lf 1080981571400237142) (lf 12953444525) (lf 12953444525)) (node (lf 16040714383) (lf 1112503467907874848) (lf 16040714383) (lf 16040714383)) (node (lf 130307497500845) (lf 846753700323491852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 828750302635262088) (lf 3318163) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2023575) (lf 7822284261949826400280) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 1112519963803762768) (lf 14832853147) (lf 14832853147)) (node (lf 9445818464107210014928) (lf 8707800029585975410702) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 53330676293663) (lf 837756401438113822) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472877) (lf 9371954891426951331886) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313249) (lf 8191047997842755108872) (lf 70925010313249) (lf 70925010313249)) (node (lf 16980599019) (lf 990876586591207450) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10134560903) (lf 70926620958785) (lf 8117504231320823922724) (lf 10134560903)) (node (lf 128105521160357) (lf 1116991672963498036) (lf 128105521160357) (lf 128105521160357)) (node (lf 860229) (lf 806225706555179020) (lf 860229) (lf 860229)) (node (lf 8121098345) (lf 5903624713299868942348) (lf 8121098345) (lf 8121098345))) (node (node (lf 3556941843) (lf 3244331) (lf 1062970465587003460) (lf 3556941843)) (node (lf 16174817449) (lf 1144037459983581280) (lf 16174817449) (lf 16174817449)) (node (lf 121510330785941) (lf 108863664209962) (lf 121510330785941) (lf 121510330785941)) (node (lf 110620845065368920025317422) (lf 8191246158425383026700) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6241345557) (lf 3457393) (lf 6241345557) (lf 6241345557)) (node (lf 12953526425) (lf 9150593953745941037086) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218715) (lf 6051162634893771505672) (lf 139103322218715) (lf 139103322218715)) (node (lf 1859795) (lf 738671707312914452) (lf 1859795) (lf 1859795))) (node (node (lf 1335331) (lf 1144001176099864606) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 9372062984415078187066) (lf 4228243487) (lf 4228243487)) (node (lf 1013431976714698912) (lf 738665108498317320) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 114852675792889672658288700) (lf 8117459189826991996954) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 756688309476966532) (lf 141304224686305) (lf 114354578554922) (lf 756688309476966532)) (node (lf 24741897609229) (lf 1144021520219095098) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794255) (lf 1044933529236733964) (lf 1794255) (lf 1794255)) (node (lf 1080992019110461608) (lf 8117261023746805940236) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2080579607) (lf 3522871) (lf 9445669823322025230406) (lf 2080579607)) (node (lf 93091568025198314593337380) (lf 1117024658312331376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 135803645329476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926084202605) (lf 8781695091172493295628) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 8412499018511429255212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 639585916695986184) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16712114357) (lf 1044916484390289428) (lf 16712114357) (lf 16712114357))) (node (node (lf 99517145063587) (lf 1116985075893731368) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806208975238779568160) (lf 8855464093750886432854) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 107598678076773038304280612) (lf 846751501300236296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 139104664527069) (lf 936836688792338464) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 548869) (lf 9445872513900345131196) (lf 8560136014899087638560) (lf 548869)) (node (lf 125905692598437) (lf 810742500255236140) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421857) (lf 9298240000213807661152) (lf 106115691421857) (lf 106115691421857)) (node (lf 134706081112293) (lf 8560136001704948105224) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 352267) (lf 141303419248833) (lf 130849266237482) (lf 352267)) (node (lf 33538124849165) (lf 1008913531800387648) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925339) (lf 98415820701710) (lf 1925339) (lf 1925339)) (node (lf 7449976939) (lf 9445426597056309575692) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3350935) (lf 8781695123058330501190) (lf 10671562903)) (node (lf 101716973625493) (lf 1144046259834699888) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120885333) (lf 127555362160708) (lf 8120885333) (lf 8120885333)) (node (lf 70926084186217) (lf 7674512145478718750734) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 17044242358287) (lf 3441023) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738222026797) (lf 9297969755648862617644) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862871) (lf 8117206978352254140424) (lf 140202833862871) (lf 140202833862871)) (node (lf 16443547829) (lf 8560181044298291658772) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597579) (lf 140204578824415) (lf 9445669802431304302624) (lf 1597579)) (node (lf 6912598055) (lf 1144008872681259052) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 1112466082901360648) (lf 1728707) (lf 1728707)) (node (lf 131407277777095) (lf 8707754990291166740488) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1171597) (lf 3227913) (lf 1071960072789721148) (lf 1171597)) (node (lf 34637770743823) (lf 1035944475614822484) (lf 34637770743823) (lf 34637770743823)) (node (lf 7449862223) (lf 806232304564568090) (lf 7449862223) (lf 7449862223)) (node (lf 13429788191944845590572) (lf 8560027917512914272268) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 84122774184073) (lf 3260747) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564857) (lf 9150341748868272947224) (lf 1564857) (lf 1564857)) (node (lf 8120967193) (lf 1153030368271532102) (lf 8120967193) (lf 8120967193)) (node (lf 16175194321) (lf 9445579720543152078862) (lf 16175194321) (lf 16175194321))) (node (node (lf 8191075032088930599054) (lf 1008889888743620632) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810925) (lf 9371954890327439704108) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338129) (lf 8559955857719852957704) (lf 6510338129) (lf 6510338129)) (node (lf 1153058410315284712) (lf 8117288053041151606810) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 10000343173) (lf 70927023743073) (lf 891802890871013412) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 1144009972192886830) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7047012421) (lf 1112497968739041288) (lf 7047012421) (lf 7047012421)) (node (lf 7584161895) (lf 9445732839631948070920) (lf 7584161895) (lf 7584161895))) (node (node (lf 936836692953890952) (lf 3277089) (lf 1062958370958917700) (lf 936836692953890952)) (node (lf 16174669993) (lf 1026943869671735392) (lf 16174669993) (lf 16174669993)) (node (lf 16175079633) (lf 98417296883748) (lf 16175079633) (lf 16175079633)) (node (lf 9298226494919463764140) (lf 8781496932788888633356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 837756402512576650) (lf 3359079) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8120639541) (lf 9371900836136794882072) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 1062977067421630568) (lf 16846119067) (lf 16846119067)) (node (lf 2056437) (lf 7674539170375017906196) (lf 2056437) (lf 2056437))) (node (node (lf 10805829785) (lf 963857191004717086) (lf 10805829785) (lf 10805829785)) (node (lf 1135012671898730668) (lf 9371981913024715604014) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 123710025212113) (lf 6051252706886319079432) (lf 123710025212113) (lf 123710025212113)) (node (lf 17114816699) (lf 8117414153830718210074) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13355835527) (lf 141304359002353) (lf 8191345250811324891172) (lf 13355835527)) (node (lf 128105521160329) (lf 954865384912748602) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047094281) (lf 98415686270988) (lf 7047094281) (lf 7047094281)) (node (lf 136904835916005) (lf 8117234002149041668108) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516071190675) (lf 3375413) (lf 1062977062656868420) (lf 99516071190675)) (node (lf 434227) (lf 1080989267981631588) (lf 434227) (lf 434227)) (node (lf 134154714497172) (lf 129754385449002) (lf 134154714497172) (lf 134154714497172)) (node (lf 140203907735727) (lf 8560226075896518934540) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4093911061) (lf 3252619) (lf 4093911061) (lf 4093911061)) (node (lf 1531963) (lf 8412499016312405999656) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520916) (lf 7674476113383164837896) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389599349) (lf 1153002877057581076) (lf 8389599349) (lf 8389599349))) (node (node (lf 1017911383462019235) (lf 878304193193394216) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114341567) (lf 9298167925027583557696) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 8117306057544056471560) (lf 6913040483) (lf 6913040483)) (node (lf 141304224768221) (lf 8707800036183045177370) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872510601273245884) (lf 999887084515262496) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 878307491996762156) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 9372081019704308629600) (lf 12953559225) (lf 12953559225)) (node (lf 1099008067021611234) (lf 891787497708224520) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1155085) (lf 9482770506746634698944) (lf 990906273405468714) (lf 1155085)) (node (lf 11611185293) (lf 1080969473014235200) (lf 11611185293) (lf 11611185293)) (node (lf 14832771277) (lf 1112503466699915278) (lf 14832771277) (lf 14832771277)) (node (lf 16040960235) (lf 720652910756888588) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642899) (lf 3473729) (lf 8707854109065387671632) (lf 14429642899)) (node (lf 134702859460757) (lf 1144050657881211000) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510272537) (lf 130849266237491) (lf 6510272537) (lf 6510272537)) (node (lf 13577380161132323242088) (lf 6936696425724523053070) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 105014166282395) (lf 125353654517827) (lf 105014166282395) (lf 105014166282395)) (node (lf 4094124085) (lf 8412580083304722071596) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862815) (lf 8781289765007005958152) (lf 140202833862815) (lf 140202833862815)) (node (lf 974951) (lf 8560226080294565445652) (lf 974951) (lf 974951)))) (node (node (node (lf 7158066364012550996100) (lf 9445881521099734106302) (lf 8781650066171335786528) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 878304193596047406) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 693629112828510216) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 8191291192222633558024) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1319055) (lf 3260685) (lf 8781541995173441486908) (lf 1319055)) (node (lf 16040452263) (lf 1135023667417153620) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 936847139119169562) (lf 14966989007) (lf 14966989007)) (node (lf 139104127639725) (lf 76970377691148) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101715094446217) (lf 3293521) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564851) (lf 8855211858086892765208) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 1112511167710609488) (lf 6241869851) (lf 6241869851)) (node (lf 141303419347153) (lf 999877188910612494) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8191210140077751713934) (lf 1080947482781679640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 9371972904725949218860) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332689952801) (lf 6051225685288554807304) (lf 53332689952801) (lf 53332689952801)) (node (lf 1153058410315186360) (lf 738675005847797786) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 11074183301) (lf 70926889590881) (lf 1044925280483311652) (lf 11074183301)) (node (lf 128104447402149) (lf 954870335466537012) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436399625) (lf 1112510063367127048) (lf 5436399625) (lf 5436399625)) (node (lf 7047274537) (lf 8781713103371979554824) (lf 7047274537) (lf 7047274537))) (node (node (lf 10403094675) (lf 3375401) (lf 999913472794427460) (lf 10403094675)) (node (lf 12953428137) (lf 1080987065200279648) (lf 12953428137) (lf 12953428137)) (node (lf 14698602707) (lf 936847139790258212) (lf 14698602707) (lf 14698602707)) (node (lf 62129856929839) (lf 999876089398984716) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 8043618172539877081226) (lf 3178861) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825541145) (lf 8855464059666025971736) (lf 3825541145) (lf 3825541145)) (node (lf 8389369947) (lf 1071986465699643500) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 9445426601454356086804) (lf 2056439) (lf 2056439))) (node (node (lf 15100813471) (lf 1008913529518686238) (lf 15100813471) (lf 15100813471)) (node (lf 4362592315) (lf 8855301945472603127860) (lf 4362592315) (lf 4362592315)) (node (lf 123710025113761) (lf 7305631303900850290696) (lf 123710025113761) (lf 123710025113761)) (node (lf 2072701) (lf 990876586591420442) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122313) (lf 141304358969569) (lf 103358656905258) (lf 1122313)) (node (lf 32438747488291) (lf 1026927929907249210) (lf 32438747488291) (lf 32438747488291)) (node (lf 12175328519692063621130) (lf 135799081828364) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 136904835915945) (lf 5903651734897633214476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 954846693886673028) (lf 3506485) (lf 1153051255569743940) (lf 954846693886673028)) (node (lf 1482931) (lf 1135032463510175844) (lf 1482931) (lf 1482931)) (node (lf 6376054855) (lf 1112503469786923068) (lf 6376054855) (lf 6376054855)) (node (lf 9372026984762366017710) (lf 8191345237617185357836) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6241624097) (lf 3449251) (lf 6241624097) (lf 6241624097)) (node (lf 94905178124558541550665754) (lf 8486529186987256873000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 8707493781512778776584) (lf 1826911) (lf 1826911)) (node (lf 8389566549) (lf 8117414150532183326740) (lf 8389566549) (lf 8389566549))) (node (node (lf 55528894308389) (lf 963877533915988008) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 9372026958916594040896) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 846751500763217928) (lf 15504007331) (lf 15504007331)) (node (lf 139105067049149) (lf 738678302637850656) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 1335429) (lf 115457138711704186634616894) (lf 1153009474127560736) (lf 1335429)) (node (lf 8412526040113757855906) (lf 1008913530458210348) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526433) (lf 9150666050922397696102) (lf 12953526433) (lf 12953526433)) (node (lf 1099008066820260004) (lf 1044909887320522760) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9961448981879698046982) (lf 3227907) (lf 1071986461069115434) (lf 9961448981879698046982)) (node (lf 15906218125) (lf 1135012668542779456) (lf 15906218125) (lf 15906218125)) (node (lf 14832738445) (lf 806229005626982420) (lf 14832738445) (lf 14832738445)) (node (lf 16846282987) (lf 8560009903114404757516) (lf 16846282987) (lf 16846282987))) (node (node (lf 7895918115861830975622) (lf 3195205) (lf 8707908152260916215888) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 7895918115857467949080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794709) (lf 140749501890628) (lf 794709) (lf 794709)) (node (lf 141303419363565) (lf 7674584203072756809742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87421577519247) (lf 878300893584719896) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107771) (lf 8265096202707324796972) (lf 8389107771) (lf 8389107771)) (node (lf 8265145767599913156766) (lf 6051198663690790535176) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2023655) (lf 8191345242015231868948) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483101701) (lf 2105473) (lf 891802890870800420) (lf 2483101701)) (node (lf 15503515783) (lf 1008913530592428078) (lf 15503515783) (lf 15503515783)) (node (lf 127008023109831) (lf 806232303356608520) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 9445669789237164769288) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155209) (lf 3211535) (lf 8781587031169715273788) (lf 1155209)) (node (lf 131403384938639) (lf 1026938372113596502) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 135800424005664) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091565) (lf 1044912086343565324) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 828750302635278484) (lf 3162463) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564823) (lf 7822230218754297856024) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 1112518864292118608) (lf 14967087323) (lf 14967087323)) (node (lf 17248952553) (lf 7674737325460087685134) (lf 17248952553) (lf 17248952553))) (node (node (lf 6509830175) (lf 1135014318682636312) (lf 6509830175) (lf 6509830175)) (node (lf 139100906021037) (lf 8412580084404233699374) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321697) (lf 7305604282303086018568) (lf 6510321697) (lf 6510321697)) (node (lf 8389615675) (lf 846761396367867930) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2617319431) (lf 70926889394241) (lf 7674737337554715590692) (lf 2617319431)) (node (lf 11342749833) (lf 1026927929504596020) (lf 11342749833) (lf 11342749833)) (node (lf 663621) (lf 1071931485487259656) (lf 663621) (lf 663621)) (node (lf 8121032805) (lf 8559928838321111941132) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161240211) (lf 3522857) (lf 1153035862406725700) (lf 14161240211)) (node (lf 16174817453) (lf 1117015865977405536) (lf 16174817453) (lf 16174817453)) (node (lf 6241820741) (lf 135802302988330) (lf 6241820741) (lf 6241820741)) (node (lf 69826438324271) (lf 1152998479011282956) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6241394715) (lf 3285391) (lf 6241394715) (lf 6241394715)) (node (lf 12416622761) (lf 6862999530218191224862) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 5460866824533992112136) (lf 8389369941) (lf 8389369941)) (node (lf 2056419) (lf 8117288049742616723476) (lf 2056419) (lf 2056419))) (node (node (lf 123708011454617) (lf 1116979578335592478) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341807) (lf 9298023806540972556346) (lf 4228341807) (lf 4228341807)) (node (lf 141302345474209) (lf 8560009900915381501960) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889492541) (lf 1071941381092048922) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 92919001325703) (lf 141304224751857) (lf 1071960072789655594) (lf 92919001325703)) (node (lf 90068884532267569981440010) (lf 1116999922454822970) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925325) (lf 990890333708189708) (lf 1925325) (lf 1925325)) (node (lf 136905372803241) (lf 693631312992616460) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 954862087250813060) (lf 3424567) (lf 8560226107782356140102) (lf 954862087250813060)) (node (lf 1482805) (lf 1117019164512288870) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 108863664209988) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372022478413690945710) (lf 9445723834631716569100) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6241624077) (lf 3219847) (lf 6241624077) (lf 6241624077)) (node (lf 138001528610971) (lf 9150620980841263448104) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364418591) (lf 5682236760618164142088) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980582645) (lf 936830091722784788) (lf 16980582645) (lf 16980582645))) (node (node (lf 88255274378863047984037892) (lf 1026927928699289640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 8412724220483030745172) (lf 1581121) (lf 1581121)) (node (lf 59930430971941) (lf 990866690986557448) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224653533) (lf 8117306070738196004896) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1335431) (lf 141304358985919) (lf 8191291205416773091360) (lf 1335431)) (node (lf 8412526040113757855876) (lf 1080971124496269356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 565315) (lf 9372081028500401651824) (lf 565315) (lf 565315)) (node (lf 108203214782563847118798886) (lf 7674737322161552801800) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81605370723245044522893318) (lf 3416479) (lf 990895278289092668) (lf 81605370723245044522893318)) (node (lf 130304812884109) (lf 963886881576763476) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747535) (lf 135799618699284) (lf 7449747535) (lf 7449747535)) (node (lf 68727060930605) (lf 6936714439023520940044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1677893641) (lf 3342661) (lf 9445732885811436437596) (lf 1677893641)) (node (lf 516135) (lf 9297870665461944008728) (lf 516135) (lf 516135)) (node (lf 696345) (lf 1112516664597741638) (lf 696345) (lf 696345)) (node (lf 132507192074449) (lf 1152999578522697742) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 122608365592731) (lf 878307490654584856) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362575917) (lf 8412724198492798189612) (lf 4362575917) (lf 4362575917)) (node (lf 6510338141) (lf 7305577260705321746440) (lf 6510338141) (lf 6510338141)) (node (lf 141303956283625) (lf 720660605593452570) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630618117) (lf 70927023841345) (lf 846766894463025188) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 1080971124630487086) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1035945575395639430) (lf 135798813392904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755045) (lf 8781641045777941495816) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1319049) (lf 3326223) (lf 936857579513495620) (lf 1319049)) (node (lf 1433773) (lf 1117010364661170262) (lf 1433773) (lf 1433773)) (node (lf 1712209) (lf 990890335050367008) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 7305757406889440149516) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3959676955) (lf 3342687) (lf 3959676955) (lf 3959676955)) (node (lf 9076653869361316282518) (lf 8265096191712208519192) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 1153035865829670992) (lf 14967070931) (lf 14967070931)) (node (lf 974965) (lf 5903651739295679725588) (lf 974965) (lf 974965))) (node (node (lf 4362346521) (lf 864777999202385950) (lf 4362346521) (lf 4362346521)) (node (lf 139100905971885) (lf 8486529190285791756334) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838161) (lf 8559982879317617229832) (lf 8657838161) (lf 8657838161)) (node (lf 16980599003) (lf 1153006175592464410) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208302727) (lf 70926084087873) (lf 8191291207615796346916) (lf 11208302727)) (node (lf 128104447385737) (lf 1116999922052169780) (lf 128104447385737) (lf 128104447385737)) (node (lf 565257) (lf 806229005090111500) (lf 565257) (lf 565257)) (node (lf 66528037642281) (lf 6936642381429482881036) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3556974613) (lf 3309867) (lf 1071977664975962180) (lf 3556974613)) (node (lf 1974441) (lf 1144037463741677664) (lf 1974441) (lf 1974441)) (node (lf 134705007206549) (lf 114361222430762) (lf 134705007206549) (lf 134705007206549)) (node (lf 110621361578709332567638062) (lf 8560181039900245147660) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 4093861901) (lf 3482023) (lf 4093861901) (lf 4093861901)) (node (lf 16711688377) (lf 9371954882630858309662) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 630578717441228808) (lf 139103322218709) (lf 139103322218709)) (node (lf 1859763) (lf 7674584206371291693076) (lf 1859763) (lf 1859763))) (node (node (lf 2885984291) (lf 1144021518340046878) (lf 2885984291) (lf 2885984291)) (node (lf 8523341871) (lf 9372080998813587701818) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564941984) (lf 6936714436824497684488) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672121417788) (lf 8560181047596826542106) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1138699) (lf 141304224555201) (lf 120952453627946) (lf 1138699)) (node (lf 59926403964965) (lf 954868683447631936) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925327) (lf 1112516660705427468) (lf 1925327) (lf 1925327)) (node (lf 1117020816129425576) (lf 8191048000041778364428) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5838675991) (lf 3359035) (lf 8560280150977884684358) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 1117024662070427760) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 120958292295748) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 62129856946257) (lf 9445777877827245113356) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18144022454287) (lf 3539325) (lf 18144022454287) (lf 18144022454287)) (node (lf 1126003273486450842) (lf 9150368781461153497132) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105785658228184424395685918) (lf 6936615357632695353352) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980549861) (lf 1062930883168206868) (lf 16980549861) (lf 16980549861))) (node (node (lf 125905424130211) (lf 1116999921246863400) (lf 125905424130211) (lf 125905424130211)) (node (lf 11806492703664705601592) (lf 8855464099248444571744) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 107598678058756990325784612) (lf 7305757404690416893960) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 139104664527037) (lf 1062937480237760544) (lf 139104664527037) (lf 139104664527037)))))))
set_option maxRecDepth 524288 in
private def p35941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c438e86270dd9487690e8090a44311cc23c921f85ea0bcc017521da28a1a9290dc5b30b8240a290cc627087916d62da92190b4e16cc88f52198b6a444c2cf91148b6b16a42df85b52215485e01180150932024a133c267025e01f24aac93d12a948561b0813aa42711fc2438596a423043c27d51af8f2a0fb48d748318f2a20c21bcc7c1100d0c5617883b3062e0c541bc804f0402033c017514f8f661e3441d86d510292c2604682f1229d2a5e54b8a931612215457e520f83be450a906c7350991482e2e58568925324a423751b39166241c498514f87d60de23d5c7930f55229e4b388a68f5f1e4c3d74b0181ea04da4c0cb0113012a164bb895093971e4c8a7499da3660bfa4c8c365229d06ee0dd8a851396269a0ddc1bb132226720ddc1c30375482633b91fea2df009c012801300361204085916e86df0ba409f836ea40f0ba41b75205811a022c4eec32b064e06924dec3cf07aa26f447889dca4072424900c983130147fe3c983630f5147f68fb8090922f25dc48b51fb822647e626584fca3ef22cc483891ea3eb24dc4ba892a92232444489897e91d725bc47548ff930623fa4c8c1bd1321272e0dc81c3139547ce0b08f428cdb19b48f651f1811a0ed48c551ef82c236b28f6c22d0c6947ae48583fca3d30cdc09948e99ea639840a98f42913f227c47482fea3cf18043b151e583560bfa53dc79306c629ea8f1c7930cea1ea28efc4c120c5473e3c98a7a95ab2bf4586884715a9472e3bf86b1100946963c983630eee19dc3d451738eb22022567c3f10de12a3e8b98acf15fa21745475173a34a45cc42c8a84a2e7216c42e8ace960b1dfc8e54a9b953645ca4dfc9bf10b2210c5824a9ba39e2a6a8ebc1751cf923c61f691d69147228c47842ff85ce0bfa558c7950f7620b253fcab1108a29fa8dfc0d9011a02248df808d0112477a8f0c15d1f45477e0b2815102d239f28eec2ef07760d543c18316a3b7008c00980ee9603260c4b44a97952e21444268a8e952f2c0442d8a9691ab257c46a51d9811a022c2c781a6a3af023417887c7070147567458eb302ae39ca56ec0e50aa604fc7a44a9b9536217456e51d3921a25b64b7896ca3a31dfc40449bf959e210456e41bb837626fa18dc2ef0635473e42188451509473604691b985e246e24b8c8d512be25c27a0c1531e81472e3588806835746c44b541a7834e0cdc0d551bfa37e05cc8e4c15d1cdd06be1f981aea38f3d040b08f6ea38b1e0c40451c38f061eec40451c1914624428dfc08d01123a4c7ab81591f4d46f67f68ef102a640aa8ddc5eb0c1d46e61f08378835f02340458113035d252e4af894aa36f1e4c3bc91b506521ea24b1c7930efa0d6c3d448a5914a258c3a151b58bd618d28d9c90b236325f447451af8f8e20c2479c8a511e60c8a79fc90d11a725bc46949479306251a53dc7770f5125764af895c948f05b479f4a27811a27745238a2714f604fc1c9826b1f6d46b63ad833ea3571e1c18c51a98f2a0fc441888330eb60abc19f51a78f76201414a8808a34b2a4c42f8ad4a347085430b48c382c2054c7ab48a19142230a8cac07d232906be2c981aea26f0bc489b519580e246528d0c2f10f2a1f1c3b1519f850a41ea503ca0703da07ac52a4a07943207bc50346218f1e179c310519d85de0c5218cc2ef06310db6174836ca26f1f1c89b519b850a1a2435251998f7620ba8cbcd671ac6110c6b25195811235746ee82851bd918862188620a327042c09c519183c208e28c7c4cb09cd463629e8148901f0bc41bd874f067d0c4e17783129017203c3a3880aa3170bc43e0837ea3131e6408584cb09f545a63c9877922e127f6178837893e31e4c8c449eb93e227f428c89ea8c331e4c8b446138f2e08c42f78632827b184c3a48618826b04f41958134a3130d8c3bd87aca30f2fa4604885b1819306e5f58c1b107e30728c2c7850c1d460e43a83e71061460609d8195067d45fe1ae81c90275106620c840d067d24664b38918a2fb0d7c3d748e585560c8c472896f11ed10f6212843ca2f71e4c1b187aea2e72c3456a884b152513ae8b983371065138e271874b09d545e63a3875909c145de1b09175821604ea8b9c79509f61d644164637845a18da8b8c3630f5945be08381050b2e1224017516d81d6139a8b5c3650f5d45a61b287aca2cf08d42f58632a2cb1de43d34271810e09c246cc97511b1458e2fa86a2a2c30d5420e48df92ae24d244dc89b11bd457e248802d004a12c48aec68f0919233649e88cca2b714fc3b151598e321a3c36148db92ee236a8abc09b228f451c46d51558a8612328a1c03d228602460408090a2a712c437851518e561b0a8a7c7770f55026e041809a8a9b1534353492192ea24828a6c02d003e189c21e514b91b225d4454514980b6026a89fc3f30f7644fa45ac975116904a6094833ea28f25dc45b514592aa24f4458514383ee22b4465c967119515462a8876f0fb945061e782e904d60e1c1b6513f8f2a163c4348830a27b12e437a513b8f2e08b419f513985d209ac1c3836aa26f0fb41c0513587da1f1c1be513383fe082c017513186ba074c09d512f8f2a1bac896c2350c7144ae8958c170caa2dda895c63d0c862de2894c22d0c65449e1a082e703e20e6417e5125821613ea129c26304a60cfa891c341070a0ffa30fc5e70c3d) (ReplayFast.packedGroup 6 0x4bce13e923ca58b4b14838923d8d1a077c91e52f18a8e448a977d28d0ec61a4c24652ed91f224e24c1c68f096a1c544c152eb86b61eaa974c0d109a54a5e014821881ef4a5c18b40f181ee005407852e78a8a1d8a972c4950d7e4a063fe87eb251a4a043b152e387d224da966c68f05224b32970c7f10ec54b7e24a92dd8fee1afa4b3c8b11152226c45a8966a5b71eec41a52d987da1f1c41a51e78c0e479a96bc97b08d609c296ac4ab055225ea969c47108fe1b0a8a5d14b04e14b4626584faa59f1a3c966c71b0d854b2e396861482631a3c38a86c2825304c409452c98e5a182436152c78f022022962c27d20e1488e4109222a48f17ec0ef86a7248e09c2961c00504e14b064108594a487010c2fd924286fb1f2c1be52bf867e4af60868111005d4aee45a8098a573063c0a6837b126e1d643a392b789ce15aa95ac09f2567451c13852b183be09c2957c6270871455625c9154a55b018401752ab916e026a952c3592339493e13888e11251492e313867c8c47078c311524389ae10b291ec2a904e14866480890a886b13b421a518183c200ba8b6c4db085944e602792a4a247033c0a4498d896a260e31386f0825b014c04c4125824a04b419f497d896a10ea311c6030c4617c24bdc053013525de25b8067014925d60488001013525be3e383ed06f50986033891284a30944130833e92cf026c004827092bf17ec84e4957820e46024a2c6972485250e25c924e9187056446148178f1245b2275c79509d509d604382748c3f1e3c30f4277810e09da139c08704e510b620f842c86d70ba41b5479d8f161e723c6c78d102d20663c68818902b1e3440a4435884210d204ec08301390bee17382fa85fb0b9c17e430185ce0c0204bc083012d027e041809e8133020c04c4941879e448a49ec3d7227124de178924a922712d490c4907897248f246bc91311ad23064b788c0801f241c00748e1920e238245fc907117d23e64bb88f8918b2504462492792be25123a1c97d0e8524964be897a920325f448048e39306238a491c93d1319040e4ab81028bd3259c2f4489792ce225a47bc97511ed22564ba889491f725d449b45e9928617a2237c92708dd23e6492846e91ef248c237432391f60c8a47ac8f90645230647b8322913b23d419141039182040a007c89d001d226644c800e912f225c0074895912a003a916c08d0116069a8a4c4a5010645224c8c7931321453e1ef914ea3db1e5c8f6466d8f2e19b2908c4d1242146663ca9198a3c70d8c8f151b78cce46da8dac7972369460e3ca9182a31b02348c6516b8f2645aa8b2c79322c945f63c9917ca2e31e4c8b851678f2e459a31bc7970c6d052e046814a828f02340a3414d811a05320a7c08d029d110621284408873109421c40a581160292416c79510590e06178838086ff0bc41bf48358f2a20d2417c795105d0526046814889a7109c26940938112024a3d6c7930f591ea63c987a88f4f1e4c3d348338f2a20ca18bc2ef062d18d63cb8634a25b1e5c89646398f2e18e2318c7970c61449e3b99126a2531e5c89446338f2e18ca21fc425087d10ee212843a8be310a42f841e785e6079a8a6c4b5229944963cc912489f31e6427c45018f32140227dc79909f513fe3cc84fe8eab1d5491651a590ee46924dec3d3137945a633a91689277255c49d52a9817e4a72953c62f04714a9619f812d060e03b2951c6250ec54a8625a848ca53f204c60e528d8a764a32455c8ab116d4a76700845f21394a6e238847d0ac9256649e8958a533204c36f48ab92ee22aa94bc04f043122ae455929680bb017494c5297a52e024294cc05f067d4a5e1429070a52b111484e4f61850a3d82949c289050a40ca948c77f100d099e0238266843f097419f4217843e005c10b528f832e0cfa946c5390ec54a2e92a86eca4d74a2c0b5926aa5173a440af8fa491fb0c8c48988fca5134a240b1816f1f494a2680e81551fc54a1e34186810bd618e2942c79f11253e867d08e8d1cea055c7614fa19f42054c0b68fc69f4340140b08fa0a50725dc4555281884e123293fd09f0faa42a291bc08d246d44d61789134a4fb2a1c54e8843152924d649a8957123549ee29b8564a4f31f14418437d85e20fac1be5277a4ee05ac0aa816f1cf949de93b817702c639ba93bce9302be3e9a93ac76324aa10a4246527389961d8a4b2c7a5067d1d0e4b28742a4e3012c06780f4a4df041c1f781a4a4db007c10c526b82aa39ea7a3c15502ce3d1a4a8c95112ee24b2934c4572135499e22f8e26a2ff041c8bf52658e4613228fdc79923f5498e38f84c8a4c3165427ec799022613f292fc45f1d910dee178837aa4bb387c92dc45f217d49662328e20a41714dc90548c9920e232292bd255091947e63cc91f8a4ab1a5c34a8762a4a70c1c19f525180561232927c82b0b31493641086f2a4971f041bd524988521d8a923c8d9129d4916097833e9167241c45952438e3a206c37948c792ae231a499c977126549063cc84fca47b14dc410923ca47f14dc91ec5c90b3148ee22b8e0ea4730234067918ca46700cc9195237819e150c0a4523580660242919c46b243948c63cc87950b3548be3cc87950b2948b6198875f0c6548ae23b84710c4e1c84378522984b601f2913c7250de51fd62e08e8e8fd31fa43fa8762a44b018421e522388ee)) (q (ReplayFast.packedGroup 6 0x131c34153fd86ba10729fdc10b24814fe619b832702754fde21d84c527eb12cc2f14dd99bb2117c80953f388ae4292928d251029938060088e00a3d30d748f4841ca64305349908148a7e3062409653ef9006200430753ed8abe1e0440253eb8b1e0fcc41944eb8b0e21cc27587270bc54fa624b8092a69b49049a684fa81fb1e2c1a980fd11814f9e0f084830912012402f802ea0770e7c1d2839317912e065c08389071e2e0a7b9c28b20753d86148938897173d847b94b8197020e6c5c552858fe64a1281dc281050e40ea5c6d3e717262e1c1c28b8ca7cf4f9c5c5839117054f9e1c5839d17014f96232845f08a642fa9f1cd330886347a77dc0eb1df54f8622f8453218904260848105005d4f7e01f8090a7bb128404d53dba7b611642338c3ca7b731449ecc45b1a0d4cbe99793c71c214f5e2fd85f71da14f5638b9388a7a7180494653d180a6016c6b253cf821e00ba9e6c62d08813bee3c483189d4f3a9c2fd8efaa7971fcc3c28566a793128404e53c788c2115485f532f88b211342338e0e92ff1db499748a3914625fa9e2c6470cba19845bb53c38f2e1e5437653c180d210f29dfc04f01d94ef62fa85f719914cfe02780f101de0bbc99f53bba7764ef4330865316e54ef69dd8b790cb630529ddc65d0cc6195c5b85265896249929dcc687093e23da913c821244d4ede0be84ed0afd4ed6030843aa53b14b424e88f88adb021c94e45678ace11d42b653b3902615f29d8c4a90af546ce8d984c2a5734ae40a453af825e0c1407653ad916222f4048800101314eae3448274a753004400e853d029a4634049856907d60edc49b53a7842a08643388962a74b20cc41683270d931d1c3d546c18d8211dc36453a3846a18ca9d0c33b0c69460e3dd858723054e7e2a1814aa43f161c8c18759224908be017921f045e0cfa79fcf3f08051ef63de87bf09194e761b2813a8143071c05081aca7370f7c40a53998c7e187a9cbc011003e08729cac06112254d4e01e85f726a54e4e3dd886910094e463dc92068edf1dbc2ab87dca71f1ecc40a538d8e8e1d2c2c384fb066e20c29c5c6e310654e2634786c4a70f1eec41853858e564e0e24884c8a703020c0c48535268202629bfc53726fb12e4246537b807a4de61448090a6ef1c6c25e86f0a27b208489e5375851e024a9b9c81318114dc626992fea6df2354476531ba636448a9b6c4870d854dae2438564a6d31e748e983fea6cf172496053658096024a9b1c53d02994b0625c92c0a667236c94180810d120a1447c80910a560014999814c8283236c94180810d120a1447c80910282001413a536188de237c2ac535f8322448a9aec7930cf54bf636486c30f7a4bf29adc28920e94d663fb85d70ad2121c35f52bb82fe4aec4955357917e24c2907c27d241d07de0ef81f6a6ab00cc9a9c6a3228a0242914c12f24514d462e48568a4af109492b534f8c560cfa9a6c4b308794d2e1ac8136a69322d499b5347803a01f29a2c54303594d0e34786f2a68322fc4945237833a48da051c47d0146448a99ac78726694cfe066833ea67b4bb42bd533b8bd61d8a99cc0430bf610b299bc05b094a026299ac20f23394a7634488f8a4af12d492b449ba53a02dc24d42718d1209c2999c36704e94cc60a6931902914cbe1a3879ca65b15a42b287810f7a1d8a993c7c707db0fb4417531b87d605323edc9250fb54c4615492b4a55308c42f781e6a52b044c27f4f23826e01f224dc49b1e4602ac94e528f894e23da8aac359062d42de2158a8a8347137497f41a18342068c19f50b1819e0532855c48d029a1f241bd509d8a6e158a838c0d109e6134a006c0c9001a03d417b81f8a087080c01750038d1a09c2031c06300ca0cfa7e2c19b251d3b0697f848c89373b049549003093605b48584f6d84ca01f2700c01f043533be47988cf048d33b692a915491571bcc33286f689374aa48018ec119da33bc94a90ab084a22ac24a815302ca3f147b6808d0a7a033c0a6918d2636257c24d83eb216e427402880531c02011c0179327208641c415492f3258b451c04e509da13a4a54855845f1c02018476092a9200605947b6909d115612540a98fc50a7a033c8c6814d07d64a548558425011a126c22f8e01008e4c6c04c88b711b6257c85b8ced19de00bc99392c4a16b13d4269495f884a4c42455d2952156109495490031d8233b467790b5213a00fc455800900a2014c700815302ca3f147b6808d0a7a033c0239123029a00bc1f5932720860a244af8091116222b4466891903f210b417b84d501e94c9e85981e1025e4caa859c04904ae01f2455c03f264e3db498d845f08ba38048598061122642dc25588ab01314cae093833ea65301ac19f5327a5520594801532389524c8a992c6fd0fb94c8e0c28098a6430fac1bd531f892a1ff426f856aa63b1a3c8aac08d22a94c6e954900302fa05fc91c8fc48937126c255848d0d1e42da98cc3eb126d4ba69748762a62f0d6409d531591362262989c499053a013404953118d1e4a82987c62b087d4c363fb89caa5d71df4975530b829a073c2b4818f126d4c26254818901394c1e0fe802ea60b03b43c480eea607175c2b45301916e4a0c04852ff8d264bf63488762a53f1e6c94f52fb81da03bc3c4919ca5f3085410c860d062d4b169629042a5ef1cc497ac7f70d89) (q (ReplayFast.packedGroup 6 0x32e1c383cf106e032c2a8813f13a115460e791d9245a521c57840cba722032c903426f80fe01541fb836704de2b1c2a889ab0a522ba443c83c728ed15461378ac706ae01ec77d81d5154645dc2828ab684df0d5c28b852515463bec4d5407f80aa0094009821905be01540098025043201fc50c8387079e20dc57283ff121223fc900826f158e0964a52426f858a28e4a4d914101972bc43db886915d901fe1a6834b15d226ac3be82590c31015602a82d915c901564c280890712531448688d300aa0a840f4948f05a20afc4fa8a390692088ca64824115d218eca3f4055930a53041c494c5121223fc1e7890d12da234ca658aed0f6e0db4903890b124a0fdc1748367106e0b4415f89f514720d24111826f299a2ba44378ac70aa22a8c3bd80550c7651e41e2405591a609e44c7807f0482091c01b94cf0e7e1dc4460805503f2032c4668898a99f15543ee54cd8ece197c3ce54cb906e2194574834d29920efc52a897f0cbe0b444fa54c981120a840f482d1057e27d451c865f298f088c12054c5879e20dca3954c1879e20dc57894c1131647041c49472a9871dc417f547385a20ffc1a489f4930b20dc2458479011a1cc457286bf0d861fe48c587f714da51cc57494b310ca2a2457883cf298a06c41c494c1130a262c48091c12722100409f834b13a2071c4d554c1a9360afc51c5473811a122c23c87310d7e1fe48c58a6d0fee1b0c572883729862a24a6281b1079e0d34046808907121004486890911d625b447f94c11f8e39d490381730e820bfc3ce8a550cbe51cc4fa54c1827e27440e781c729815316046808907123e82a61c48b08f21cc416a86c2a9832b1c29389aaa97f02344fe837f064e1d1c3d654bd8cee45eaa5dc35114aa281ca5cc76d05f91ebe41f885115e22ba43d387af0e8e0c9c41754b786aa52d63c1919ca96721ec1af89caa6b748149ad54a781120094009821d1d1200940098a19043a529a9adc107027540ce52a8089004a004c50c821d04d60e34819935b1d5952c6576869f072a41d2a57c3a1070e2bb48f88a6ca95b243448488eb11a6480417f824715aa1db431d88370f5e2ba2a55c107034952a6a5482891fff09f47ff54a981123a2c74cc27f1d3149be046808b24dd529e7fc8fef850a3fbaa52c5230a2e2ba44f88aa2a9470a241429038a9431464574549f84ae0862a4ec7770f4d526e36a88490f724e6aa36c08d28d952663db9206a92f0fc4419549587d20e02a49c3e90de552463bb91a6a91f0094009821d05a2086aa46c08d076e462aa45c90924022052a44c98b23820ffaa43c56f15a94b1625592c52479513645a800b01314de6255944ca3ef00fc9bc91f7267152162f984d50859520e3fd856895ab1ee43c649bf937e2b527b0c71b1ec152061ab878704120c62a3fc77d28f151f61f2841ca5af22a445a88b111364b5a0ddc1b1245a06ea79fc3491e7e0902a3dc35b062d51e61ad87aca8ef0d6c3be919ca8eb122c23c82910d8951ce245847901120d5c10282a1233a0b4c3c387830d7d254639887f90d891a964a886a4a8e309fc34682a9248d51be90088cea8db0fa44fe546b90061b12a34c0bf0271519e212842727f5519643289caa8c712b49da54618ef61862a2fc825032a1662a1bd4370af524fe45f893ea8bb169c261545b80920c0c12d8214a897512c869545790021d8a02bc537095e515a02ac05500ad5166181825d0429515e2e38598a7e312a49f85443809a510aa2ac76324aa10a49bf54538b76130aa28c4850ded513e0cd80cf2155510e14c8092a4531f9c3b150ef86b20c4a44fc89d0ee6227a871c04924511b86a2190e301564a8236dc067125e1b844ac846d0db5438e87190eea89b510404d50efa8864a82871c0b71da6438c86e80bf02da404a871d44321a63ccc25090e32886434c37c84c32886434c23185bf21de439a871d443016e24b44959283116a0b6405f90e2a897112c86350ef8e6e43baa1ac485005d438e80990d31da605947bf943520a2013c79984a11a1634348718051216648a4093816b02a642947ea830b019e14f40a69123285a51261f5833ea1c74c8c04c90e302fa05fc29b91231fa9511e8428ed305024292a22d30509c203baa21c0c31c321ce4a18526d802249b2a20c8bd12b21b7aa1fc01f0c2610f24adc6dd11c323844ad543d895a4892a1dc1ef20a150e62f58630a86f24fc45f8098a86b00f4048943384fa4212a18c46921cd062e069818b029150be1858214882b10541e5542d849a078410a542b819a049c07954298c1a18143b146e1896e24bc495895911f615f42bc817d09da029422082a30c361b82a13c5a1284b12742615423893e1274872536d88ea4db2a10c35901d604e2a0fc49f0dfe130a928c08d0a8e0dd4928541d8992161c957541b8c12126414e8130a833086410b81e3061a1d8a7c4cf89088a3e0249ac9350ab1505e30486c0a82b150c27980d709a5504e39784c8a8231fe4360530f80d64c3a994c0692651503e08385969c13117c704540d8e721a0aa05c7770d05015e02b88f2a81300a400b80f2a80f4dbc180540586f605325e6c45709352cd659a80e117993e467c884571efd4a8695094039c66115c70c52a188be11948694bcd81be2f3259ec42525412cd659a80e51679500603384b708754abe25a92aea7ff) (ReplayFast.packedGroup 6 0x61e0658a1900aa122c23c8089038608fc0c386c3035e3aec1449098835f09f413f8f02830f032c11f8a07035e2b1c0e181b915d20d4450c8055091611e417082cd098e2a2451c83d1295e0ffc486890912da48040c38a6d11e247c45788aed0d8e1d9c9c7879d0d9618ec39e4187859a28e41708a8907a2070c0dc8ae906a2032c11f8a07143252bc1ff8909240223fc4868223035e2b1c3c5805501160ba4135893d0aa2230478f818713a108fe0e180cb0026009411d82191432015424584790116076c81e8f19259e1b0c83682cd055228e20e1c0cb0026009411d821903722ba41a8878b14320154245847903864b3c36186c70e660b841668a891472217442283d104462b1c578913f11e22ac48cc89d114da161c19382e9070e2adc11f81010bca227440191b1296a52ea0e1c1b915d20d440658a1900aa070c57282e1059a2a2451c885110ba21141e8822315da2b1c578913f11e21eec4e88a6d27da0ba41c38aa3047e13ac2838ab6847f06e457481b103aa0ff44d580fd1219070e0dc8ae900aa216c426885910822a245768ac715e2460c3dd8ab727da141c55141b98196286402a848b08f2009400992eb043a06e457286c303862bb4a59877713962a241b189f5140e076c4248af111e21eec1e0880683b70224835903d050a3aaa0e1c4790916032c0dc86c315ca286402a84810d3e070c0ed89f505b60b143378a8914722b8437888550da644820edc1c30c76032c50c81b915ca1a7c02a92eb14aa1dc41d3847909161b0c0128013043a0d0c50382fd20d623b442a88d51512090416482231471070e0658a1903722b9434f847909161b0c012801300aa4bac10e917b22fa27d45448a0710aa41aa0dcc05525d629540658a190112022c16f82e1059a27d45448a390692281c1cc83d1044606e4576877105fa23b48d888d51216090411f83fd07fe18ec03781b10f5e1c9c06341b980aa032c0dc92eb05be27d450380250026087450c801b132246544d541b9891611e4363872d293906be02a92eb0a462ba2065c2d51512032c576948d14da0e2416a8a89057e28e41e882d113ea0d2416c8ae500aa06e40d78ae90cbe216c1ff81c3121a1a6446994c8835f032c57682d515120b444fa82bf035d070e1e8808b07fe41e4793890f0552257438741b981962bb416a8a89057e28e41e882d915ca0b444fa83bf14aa06e40d78ae883730d2432f876d10b64da20d7ca3907a2088c1a480550eee26443d389ab0c7606fc1fe890d11a601c412340cb85aa2a2415f8a3907a20b444fa834905b22b9402a848b08f202243e788550d7e032c1ff890d121225b490094cd229e2ba457892eb11e2523c1e282a08197122c16c84790f9e1afc16a8a8905a227d41a48ae5057e28e402a838307160e745368a5511e24bac5788ae9229e51bca644055811220dc4c2805514da23c457880cb291a2bb416882d5057e0b644fa8a8914722b94445834904460f548a789871316234c8e0947307060a84a5f81e90c760902065c05514da06bc8e68a89143251b451c808d23162bb41d08b09137a23c4578883703722954065834105be0ffc57289092402453a0dcc05514da02340d7837f0e8e27f419391cd1432009400981b9043246720d7ca1900aa29b44788af1106e022c1c1841315120f540d791f115da06e44fa834907fe2424900938f0d96070c16683e915ca0ae4368823515c1070e0d7805514da0e0c41b88f115e247c457687b308262a241ea8a19037227d41a483ff121624943b78aa30f1224344b682e30e6e51e457487670cc61e720dcc05514da47c457688f115e22614245808909020b7c1628ae50de6222c51c869f0efa51e436a90971e02096413e9068835f015453688f115e2104c54483d5070620dc0468a5506820ffc486890911d6480406582df058a2b9451c914f0daa2bb49cd87c10ff61d041c082ff066e0c9c06f91bf01b251a44d540cb951223c457883d5106e29541a083ff121a23ac04689f5140e52ec17e8ae90ee22bb43e0887700ff0e041f482e280ab01545448413130a0154544807f05aa2864012801305b60b84164821915ca28e4a5b826b296101fe02a8a8905aa01545448985082640cc1648a3880ab0d9c4c28837011a02241fb83cf00aa28641c3807f14aa0d040e180cb135606bc0d881cf08020f044e880df027e09bc73a41af94aa0d0450c8387079e20dc0d781b913a252242a840cb8386015403f8a551432261441b81d5019606bc0da89d0838701fc52a8341004a004c02a821d14320e1c1e783f706ce261441b808d01122b1c0e181b10802242447f81db13a20f0409f836b1cea09f47d6426f921223fc48688eb05fe0bec3a0827d06d9076e52a8a190112004c01181c713560f0407680df1716397a0e1c07f14aa015450c8985106e06bc0de81c313a2032c4d541af943252a4a5340cb86820e1c1e7808d011648b4902856f24de4d6c0838a3900de01ec09b81a513ea03641f98941044652b4578407f80aa28641c383cf130a20dc046808b00fe09bc4fa834907fe242447f920101962b1c0ed89d10e7e48b42b78ad515e206bc1f98ab7034a143c8b789aa8e7f071c29289aa83b70e1c1e783f70e7e05f4563813f03b64e44903835915e21edc77d8aed15462194a50473f958e06f40468089027e39bc7d582891f39)))) (q (q (ReplayFast.packedGroup 6 0x523617782f30435522617782f30e9a1d7c307821aa90f011c09380cd01dd51e612d824d067d51ce1b38276a8df137c3b1546d820e0cfa9a7c307277d4ac6344827f2561099e133934f0879509e024825b284d51ae18580f0937b022c91c80cf01ea065c0cd89bc988f311c62584491a35311e22d8443188d401625b9004a8d3117c6fa545f888a43e2a27c4451db151162129437888a3462a17d3e5088a387aa16c10701a64632a15c2991a99087e127821ea32318a48c85427860e08522bdc1810a6a15ea480c45f1ba12276480889ca84b117c71a541d819e4efaa0bc53d02954cf629685a526794a4e0429292a7c30c2c09b53cda79a111c2308e1ea79b43dc2248e30a78f3b9c2238ed8a75f0d9c1e453a988ae4a3a9cec45727231174773538f89b236827d5c68f1f5544e629e91389f4f14f48584a4782d605c47aa48c39186291c0b281731f4d291e4618a471e91410e1099042a52f005494b538185de0bcc10e537784aa0c1c10b53699fee4da40a64f4182d605947a0536981ae4bfa9afc16b02ee40729aec30b26b710441e5535988ea121c36250058f2e1e6403384409eaf06340a54f519eae05dc0b98f509eaf40140b88f56a6a7132c27052ef82be05c46c94e478b4216e472352e7852a4b8e40186c0a06316842dc90309eb740ac0b98f5aa5931e5c22052c5852a33d2801c1df20054a6624a92ee9a4711c46914e079bf20a0470352938a6a23da947c45f08ba38c293bc52d0d1a4a3a937c72d282d498e12a91f0a4a70bbc17883c89fef0bd4178814c821b043408393be9f3b3fdc0b08f9ca23f16bc2e2911ea49305ac24d52478f0a139a908c0cf009e0c2c07a52078a8e4b9a902c5af284947e64969426a273022ca279238831f063c1379138a3eb00640168214a3e30c0c10b51e388e211fc36351d98f0e46728dfc067096e10f28cac5e30ad1460e3cc8113067d46063a387570c2945de3fc9386a2df1e5c9ae4fab8c4e3eaa8b6c41905c52e2e24a8b8aa29f129c94c51218efe1852570c107026d14ae185821688d711ac570410f821e14aa85cc4ad283942a62549380a13309fc92341db9562076a4bac4a112e9425e15492c4a077125c9d44b81a0762e0283cc49526b141b6144935299630a4465841ab868e06aa835c5d128bd41a642694cca07b11a49f0503388ce4f1a7dfc047275d3eb614592929f570ad49bb40a187de02822f4c2912591108e21185e89f4301048b6455187ca15427b3c04728553c9e1a394b89e3f0124a164f19896a4f32781c10b27393c0624b93649df7125ca214ebb877652da737c879132135161ac8efa9a87042c8fc46238d2a188a69cc799242132563bc91e2801f003c64a4d2388fe1b12687c68d04e933d624a946a81ef03dc10b4ce98c12096410b86c10fee263a661c2a9030a4b12658c2650e5a012430482190d821fdc00f8c2300f932961f58c83820e06b262bc2951cdd308e4c886829717200c9054b0990062b52574c6d50af92b8629685a10d9e1b5ca1391f50af92b3e0278b8a8a57042c27a944485db1e1c30742eb959e1bb2172c049293d003e5748c831a1e00fc20f8ae11a72020c17682eb1e0632941728895112e22a445c8091184632c4007817d013212a46a28191198605b40b58d4319ea123c2e38b08801f3c0c6528c2319622ba46418d0f007e107c04182ed05d62b8469c82e5112a22a404888971172003c891852b0a863514254892919d2026a611cae919062b8469c8153018a330a172cae91906308c172805100b6014c6918c57095a50f47808d431e3232c40a98eba9e3310ec0238425011a033c29e918d029a00bc08983eb287e08c4133833e9e072ba46418d0f007e107c5708d3901060bb4175817302ca05c40ac8d43198633d4658848f0baa2c2404888a9112a014c0608c56961314f42b4880316113c060b68ebb8182330a755c5eb0cd244a2674c26d19d139be13282e29c1b14dc2e585649a9b013ca174b8b861609bc09293be961335341428ce895e30bac173803d03f12bb639786c495d32ba405e8d3895d32ba405b8c5695d3116c6874ae58ba61322570c4571a1d2b5629e856a958f0dc40c78146956f0644551c54302912a2626c93389133182410c44358c3610d42cb473f8e7e383444c80c3217129b631c867c94ab0d943d54a39821610ea50cc4b30919153699c854d11f1281e46588dc93eb039c01749d18aba12324dec26f24a526ae0299322931f4bac341498b891a261e2139248930b12c4931493d8de210041f9869711e3163c41848c18a864d7a1bec4c90abe1b120a2c14506f9226622b90a88f5f061425485a50a5a50da39fc45f21511c3e25480988deb171c26446ef8a5a4a3a2a8c1c927f9143e1db92e289d712cc25c863088031bd423f86ee835752e40d5897e86d7126404942fb819e051a137c42500d6460211fc10b026d076e41991af07ce0f1a0e1c7b70fb906e63b982fe835f02340448187a4ee3e82065c78901d6455202ac48b08f202240128013090201540658a1903722ba40c389f505b60b7c1628a8915ca1b0c51c885b038609ac0d78a6d03b623c410e8af10de647c436a8aed0d3e44820e1c1b915d2061c4fa82db15120b7c572885b08f2122c06586c3143201540468089004a004c75d8fbf21320a2c144907903b6087418581591ecd) (ReplayFast.packedGroup 6 0x55ae2f18c08aad31704a0f5567aace0a1c1409034aacf40fc13e906eaacb00f401d8f5caac7110c22c9106a20b441488b844721f1441622184592209281e021827f140d5586222845d1dbd44862148473090a1b1489086c2aabf0124a9b53c7a78e110c22c8edea38f3b147e3c1551d2d3e760ac8fc69aa305b47ce498b820e4bea357c7eb0ffa1abc4c54d4f9a9e354419f51738e9645ca7a4d1c702be05dc7a44cd399ce09f46694fb582a605b47da54e190065382a2bc445220940de2c484fa8fdf1fbca2b4fff9ffe0a241429036a23f16ec88f55318b7a442a8d6c74f23593eb68d980909ee73eb47b9545f88ae517a6e5c30b07813656a988dcb1b2947be8f7816d02a636ea977c4950ac9366e9778db302b2366aaaec78509c21d7430a555b84964a5a7ded34502993dce7b98fbc84970954125833eaab3124439686bf1cde5032119c22f04660cfa6f7cdef05020a1c6ee4dcbaa6205c46e5555785c6391e1948e46aa0b085c94b936d2a094a96011801301ea4a940774e47864e0ae2720ce471c7216b472054b1831252c2974c495263e15ac3f592e8aaab0a5436087ff25f9554e24a8fa724720faca80d2e706f624dc34986bea8230a54a08527b890e15aa83ac68d2a0141162e3927a9f7b411413e90749f6b3ef413e8fb4a0b30664aa94fffa11a09f482c4ff99ffe3fe2aa9c19f067d554630494fcaa9f1f943b14def9bbe09f46f7554d90061254363554b84fa3ff2aa4d05d2a8f09f484755458ea613828f7d1ef1ba5550e39692d2a76712ac29a818927654b8e39692e2aa834bac3d58779043554fe1f386f2aa7b0fac0d6553b8fce223a523ca47093554d61579534a9b70bd4a6d55398f2e1e4c3405501807e5402a9bc2ef05e60852a9ac2b3067d54ce255809caa6305940b58d9aa75f0c2c9d7552fa41a1eac341552d93961eac3bd856aa63348e47d3931915a9535e17794d68deb12bc37a552b809e0c2ca7e8d4d0052078c8c280f4aa53104c1e5552783be4eaaa92c7372a41464620992ea80cb01948c8552390f24baaa90c41305c51bbe05786eeaa3f1164221845b1c49281e2fd92b1140e07daa8cc17702be3f8a87fc44921fd498e1469262aa2f117c2228e28a9cb117ca7254e388be538a87ac457088a43d2a12c457284950be22b942e8ddf0314377551388be111471551eba36247aaa88c45d08be1114712538f888a378a71bc627255e4f0437682eb09f61d644184953895223da377c6ef08ae254c22f8e3692a7115ca8c95112a261bbca8b80bf04b21c8401f942f28d2189c8a689130d1219f4340801d002217cc9758215051a126c3eb86a712a6246421684d501ea117c9c7551d851a0b8aa8cc4572a2e02fca8884570c76117ca8c85fb2a2600fc040841f285e244c6fa801100a2077c04888b1115222b4466889512324ce426a800d271d546e2c386ecaa3337942229162aa23115ca8880bf2849545e05f928e9c6f02fc71b50fd888a43f2a88c45708be1a1ca89803f2a2e5404a885517817e3612a8ac0bf1bc9544e062828508be544622b80bf1be9543e030843eaa1b115ca344c5198a6314419f550ba65213dc22055098f2a1002a83c52d0ab154161da814c802f00a400b80f4831f0bbc17883c0831714f40c5818ea9fb0a34295418f809e023429e9123019e063a377c0bf0ddd53ee22b845d088a43daa7cc7930f2a2242377c4570dde0314947535d851a4d72377c0bf29f2117c22b94fb29fa5414040841f018a3794a8385d70dde38b448a9242aa0f03146f2803f23fa4ce40628de52a0a38d434384ab2a0e38b42fd803f09aa024445889550d4e1f3c2b355078bf6107c9218081123a24544aa88f70a9e1a9a377c5d90ba2175c71a8e2f0dde38b2a82c0c518963124a1794ef8e6e12d431394ef278253b412955038d0e1bfc35154fd85120a146ee54f9817e031422f845729f20a146fa54f988be0314a7c845718963124a7e8e350d0e00fc6fa8e352a0312aca7fc2a912cf259c04854fd818a0964a1794ef8e6e53ba79bc457088a3cda835d06b09ee0cfaa7dc45f018a53e622b8d84a9ef24dc4b7888ea9eb0ca415c54f3a9d61dfc34154f18c161e0c10b54ef896a189c4898681278201ac3d2833f29db0acc4118400a9d71a0c34085eb0c2d53a624785d324c9539e033843aa9cb111471154e3888a3882a70c53d0ad15076185941ca41b123c2e9920ca13b123c2e3909ca2c741849ca90568df71a1c37d9162a9bf0f841d889368d171a2c88c4b8985f22e22a6ec42903c600baa6dc2ef01e51a2e22390fa8a671a2c29988f6a9b314f40a754c9893e5322375c6eb0b29535e1aa833ea9ab117c6dc54d3888a3f6aa68c00904e1533e06884e09287172c29b8942a99b1f3c1e254cb8dce1bac33d54c98d0e1b72a62c30701e117f649385fc8ddf1a1c37754c18996449407654bf8f0a1382a5dc23b285552e61f38832937b013c4de54b788be359aa2ac7e70fe651521bfc7c906fd52c629a857ca4ef18bc22051759a7203d4077835922e914be0439276810b021429753518a6e4d42a57c81310c552b63138440a953209c3e654a5a94a086aa53c4970ad5529601480f4a94316242f1549f810a527a9a7c12f269d527e29a92ed0af514be29793b8a1331a2484c549d90421724448549b873a06aaa47c8db04e1)) (q (ReplayFast.packedGroup 6 0x3032702ce0508be4282af6c84710be2fcaaf5c85b10b221045f44e759d86397c0ae8e748be31a442f8548fa91e22da960c28520e947ee29b92c123f6241a7add5eb1eb63a5aaf5d5eb1de205947cc55eb82d205b4734458b8b16160c24655e9892a1fdc9ea55e1809a4dd2387c0530e1d57663bd87aaab93114c70c4fabaabe33ea685c3e707c21f32664d5d1028302fcaaf4007a5065664003814092f7557c6858457017e557c05d8c6d19b20bbc61e93db2b9200ccae98cc904fa024445488b512f6344496a80af190d25ee347872d1f56263464382a3094225eaae9c29104b2182410b55cf85e60bbc027821a853b0bcc177804d053a0852678c68f092a4dfa654c2f105de0a4c20883c092eb24b44959283116a25d263dcc5b02fe31ea41ac835111101e603c8077005d326e178816d02ca054c6788c9b1f4e32a2ae0c39127554c5698a93aaaabf574cae0955eab9b0224af555c5851e0134aec4cc7850a331a669c28919a55706ae081532b9a5714af095cf29b30bc417a94d8abc30cbc199934503495716ae295dc9a17115c68555c5ab82115c6558cff011a57140b98c9cab970a3c65f55c1ab82572cae6d3452b99572e05b95caab835704af495e0abd7011495655e9816e11940ab8c4cab835704ae555e7864a0ccc17782f5009603b4ae3c0b702755706ae08293016e3c040a895c6ab8302dc192833305de0bd40aa81512b82326aaf2c92b283d578e63e845918d957860ab8c7698f705f417882f518b6317c0c2814f0a8631ea9a2c32f06660bc417a8147268a3fdaaefc28120e9577622b844b19ed576e1488cbeab9f115c6555349a69222a2ae1c457016e573a681c2f105ea05f40bf81851956570c68155d984b254daaafc457196932fe12b955e994f05cc0ac8cbf2b52329a929c80324a5575e24a895eabab117c61255c9ab92116c2278cf6aba702acae8c4572b9f119461e55cd9862116c65555cb88ae31b2ae4c44b1885571e2328c2ca55b0bcc17a84252559571621282f305ea011c956499d870a26744a055c38a86053aae0c04b2b7b04ec07655b5853e0daaad4c53d1fed55a6077835901e94bf624a92fd0ffa1b02a81c28d100649baa73c6072531527e12c82910c1249bc10b86830ffa51ea042d58b010a527a7eec1531fb945168a29502a93f02ac947d3e524bb50bc707419786520cd420e4085810a065c055923788ca56d2721ce1508b2390a0cdc46721b50216ad48197010a066c055900588ae358a0cdc465032d0216055819b08ca4014ab4892d12564a0c91b928f08ae001c042500588ca02ac91b9569125a4a0c9bd925d08ae30f48028de0a4bb05ac0a98db285631cdc27b84f30c4a18ac158419b88ca066c92e528f81564a3a0cdd569125a4a0c9bd892b010202ac0cd8007007e4ee470a8de10a6a56f46da419baad224b4941937b2b32054c22b819aa51f5664942c16d1bed497623280ab02d6115c6fe419ba06a56f47dc4197ab16065c055925c832f56a405581971ace066c055923702a636e20cdc0ab1c2205b4716928f096e02ac70894e709da00fc20f8e2f094e492434385ab293e066c6dc52298b924a1491482acab7f033c1ba814c832f065cad35005a00a02ac027825929fa0a3418595970c06353426e80290fde03b41e5917f059225daaded41d24224624a0055bb8fd20ab20cbd5a9032e117ca9dc16d2199528e1b4907c855b224c44787a5104a0cfa0cbc0ab032e48dc15649bd881e1eaa158c4190b924a143b1881d2a75065e0558197055b054ca6a8fcc832f019c25b84250d0e1b2c055808b019e48e47d381970562539c21e943f09f600bc3a5875d09ba013c894863306520ab409d80f1233a0ecc1d682e30df24a3cadd42b180661a1c0b5849b033748e40cb8fa705e2066c802825300ce12dc34c94e7087a0ac427d86f90e6e199426e85e329fa159ca5187cf24390ac691c81971f4e0bc40cd900504a6019c25b80ab29ce10f427d862b0e96137415889bd29d63c0c1ad80f0ab7743448369048a6e7178c9b955b9a5a215aa88ac7870ec5169688985a5222956de1f98976ab6b115cad9c4631c2d56be2338f7cab5356a405595af08ae358cad8c1651b3956be23295a8ab5b05a476655ab88d24342ad4c0ab2b5236840b28d66ab53569c22f81651eed569e22f8eca86130c24305821685633f1419f82b10149569612c94fcab4709f46f853d38c0e4f4aad0c4451c2118de31b94390c260862acfc4671da156760a98fceab2f013c14682590616565aacdc47d0ad556661428090ab2f03d40148d4caaa30964aa8530da4de18243419377261956563498380810b384c0428db4ab271cc4ac7558bab165602ac8c27b1abd562e221958aa9c31254a70558f8fee1b02ac6cde1089e4122ac5d58b089e5602ac5c0ab2b13112c70855878b8a1c142615581888a02acac0558586a20902ac1c44508a63732ac0c4531c2155fe46d800504e155f6a7e909aaaf74bfcaa65579aa6e0a44a44557788964352251c4a3102616a4277857eaae309f40484bd585f22f525cfcb9f21a1400e2e284c292b71a344ad9002a5ef11fc23892f6aadb55c4ab68ea0aae30a24ab85575889a411a5cfc44b21892e1650481ef14352d965c28b6503de2e7aab9c10b09fd55c613f8eaeaadf112c7644d0f83be343aab6c2852069) (q (ReplayFast.packedGroup 6 0x2de25b9cacf0349203e1f2840b05f6061a32cc5f30cb2203a5b8cebd05063aba4f5c9eb16e2396c0b18e6696e3056c8eb49eb82e23d2240cc0cb06b20bbc87791d9233a51dc75d87451032006c0128479091215ac4f58b710f9206bc165840b047204925b8c9eb10320d648ec805528ee0b7463c49eb81963aec40c8479091215ac1ac91d900aa122c240919d0e9251dc31d82ef13d60b74161913b2a7e44a24f5c0cb035e075c32d89ea90330d64a3b91d910322dc46354b6f96de190432d865716ed2dbe5b7864b0c9e2dca5b7cb6f0cc6304a5b8c359233a1d24877947723b218ec16e8b71182331e46598c110cba304a659c64b0c8e305263cc6410ca6195c60b4b7186b209a403b8635084a2dc2635c2e127752dc6954822a903343bc074835923b251dc07381431d762064114823705c21f22567cfbd028d08de118823690330b6c170848508e61afc16a8093101e19645378a1b15de0e5474f46598cb219444fd480f93fe2bfc32a8aea82870d641f08143242646723e4cb7122563054b0e8c128b13155c2aa8aa0846f08dc1154145a79a385a0a1c3e106b20bbc567837b0e9e050c02e917e82870b248e6835907c20dec8d69633159e27f40a18747062e03a413782ef0e9e092c3e4875712de24dc0a293fd101e032c115823908f611cc2b588190de645042c4481985ae1cdc392943901ed16261ac847b05de092c9fe80cb0de618c463c82d50b1206b4055917e8b1322242b7858918d632cc3b38511103132ce5568b0f14462bfc52185570daa0eac85e4819958a28d44f78abd06a2206263cc24b0cce0b5407b4c6b955e2b0c2838b0a98c732cc6318c7902de31aa659ccb319e605ac6604cb382da05dc659563383922b3eb1983e1159e448c4fe4acf88fa120c567563386b20f8418b92138e8e0dea8a0c63b0c61203e0f0880e93eb410c8ec422b81d227d2114c22b04512ba61e891408dd3121c2cd92130dd20fc42e6882e9273061429684a10b7622dc4968939013a2ba4a294acf88ea2b3a9bcc0530f5d4c0601f9301264548663d391650eee1afa3f1c2a926f1081610287e2845308a40175141a28248641ff56318bda00ba4c0c7690ca21e7240cc6d510820f7c3ce898110311f0e3e1882caa9f107c297515d8e52553a576c49115d912f604584bd22b958be221849aa6d711dc9b5562d86be54b2b15c76d12fe1f6e3ed896aaa9f553c97f87f10c0e1b02aa7c6c30d8a181c300954e83f700dc03941f583f600140fa53118d1a4c42b14c5892529589e3ae87570a9158963a387570c2d588e3ae874909c15886083961f8b1e06a2b0ec64916e5586e212961a96e35874b0f8b710c7e2dd2b0fc6590c9a3042b0ec65f0c8a19445b7561b895a1232337c66f23d958663688988ac2f1b2c896499d869a1db44ce5615aa2240f470b56138daa262640a871112ba2622567c9fd06f6033c2a390aa958f2b1c56755e5a4723e9cb06953ca7734ee4af2536584fe48f25c9c781231d2e1e24c829f26c92e0e5c38b8307560e945e84b83970e2e4c1d48b82970f0e7c1d1839b170d526e32c81ef29354b6e3ab87590a020cec31c47e386ae52d23efc7df0e821f8a8f2c3f125b53dce102947697930e9c1ca8bc8957f14a42898abe9d5b1db48f2897e983f0ffc8e9897e97970e1c1d083991795306e5f68c1b183e2fba74fce091ee63a7c13f8eaca6af0ca419d813aa40b4c8c9ab9204abf3018403e551f8bf637aa981c16d02ca3dba5f6c81117d9093e24a930280cb093c03252e3852a4b8a925c71f24954f36a8f93cca06316ec81845f18c0a17c298dc0cf2635326e0b58c9a994f059465340e38eea038aab2c4992bf10c2612e8308a0e314fc8385411807e55924a1c731282106560ca8942ac171dec9a9526f852249ba834c35120d1028608380a0a833044cb054cbbaabe32ea69ac97b1a6942ae04690aa86fb12441be524f810e493a36dc4a70db50036a4694188007000c006532d890e4cb29f9c7c309194296067931b280938268528e0927e6030c24d56118952020c45a88f700164c8aa64c6ff2991099e0308266a44f12e491350a191823f02702ce052141539e30094e68be3078c31685f09c0b38145e6560f8dda0bac93c54ff850a53fa702c0c31c09583603480d30876044c8c652d188724f04968560b8b124b425a3c841168d2f865f68c2117e614445f05609a5d603b2b03c6e707e220baafac45d28ad41862228f849843307c60d8bf1983e30825f6cbf11836307c5f64bf19082212441d8bf0984321546104c1f90b6211460f4bed908220e45f64c1f90a2307a754c3330ec213ea753cea70bea17e4754504f9752192c5d64deba09e37acafa80c320c1581629e8564ab7f151cadf53038fee4c0ab01d3590ad1580638c9382abff02ccac54a198a8602342128a18abfb451c13b55fb8b7e130a9eac53f0a82121c25c88210e2e4f5436186ed0fe24ceaafcc29f2bef1fe49ea55f588ae413a6f5c45f1bd517be11885ef0c6957ce1af8779110a1eaaa4dc851293557c60eb835d047d57be17e936f0489038e1a280e3060157b669186f2a80b138c067934f011a5514af6917900920174a0280eb024e0cfca3c81e1043600bc3c28986a80b138c0679179260a507427084cd280955163a29544abdb1d843a684e0abd757acaf68be51092) (ReplayFast.packedGroup 6 0x15480380e900ea032c00683b91d9a340404984730926433405b8e13046e066a659d00700ea0c2c065800d20560d645d28c1783a6571a11bd00700ea101416d82e129ae08dc33e4c1388ae443a5d2cef31d9a17ec7524b9b9736472472e4b9b82d2055c72d40cb86b2074c0658136972f2e5c7bc816520192e5e0b681731ea5032e1ac8b6b01952db6170868296d7074c5fc40cb80ea039c0e98555011e00341d6835905de101417080cb14434eec7ce8cb3159d1bde7fc82891fdd15568c8807488133bcc13f8eb2845f124c0494229845e08a45d2422f8aae15545cb422b84561554510422b96d6154c5b642298aa62e6a03cc48b286901de2448483005d003603a835905de45040eb9077001a01e41878fc900ee221c20480cb8d0644ec33c407786b245040eb9077237601e403a830f1f9201dc29b800d00f64ffc2f14079a282075c9a54077a282075c03a83ad06b201dc858813680ef01d41dd914103ae41dc2b584731f5246ec238855106b2032c2e4813701d2039c185822f0dee01dc1148079182646f411592a90eba4d3237bc075077645040eb907708e2032c1ac91bb0b9208bc918813725d615ac239800d1f521014a6b82370cfd08be1f280ab0349079674c8e88819701d41dd914103ae41dc2b5848f001a3ea48dd84710aa20d6409b85e310ea221c204888501961e5c33c40cb80ea0c3c07380e9075a0eec1ac82ef03ca099cab98c16801b45040eb83590196450403a83bb001a08bc2e3848f224a133cadc422f86b201d41dd914103ae41dc7d4800d0f32519caf880e921de0eb4187947f243e46ec238855120560bbc20984050bc6535c02e81e50b0208dc11787cd0dee1d8c39e90710f922e7a006c07523760eec8a081d720ee11c41d6800d0f2a030c90d84750156484c0e4859aa43701d41dd914103ae41dc8dd80c30ad614dc9094d339a66115c684521383ae104c2f1400da282075c83b8075077600341f388752426171c24792790ad5484e03a914103ae00341f391bb06b221d497582ef04a201741dd907708e20b8421d93bb173f53ec5cf400d80ea45040eb8359001a0c3c09b51d7a78e3b428e6d011049b05947be400d80ea0eec8a081d720ee3ea48dd855107720eb41ac82ef049a003418c80e9080a07928e3d5611da146f6246859b091e178a0f2c42905de535c02e81e5005d43be114840529ad3ea623c91bc801b1d5c214875d009200348778fa9237b12242b551bba282075c98b424da51a305a0d7c24d035d45060e98075077641dc2b350ef88e611e47d4c04900ee4c1a115c30b03ce08aa7ced1bd1f3a3a040b68fa8a0ef0d6407581369f3b3e748de502b80ea0ee41dd82e10d813e96ace900c9f3b055c0b08e969e93116c771436f87b20dba73ac47b28a1300636a939a97f301ec09d4bf7910a1a0a3a2c49b0e8a37f25b4c63b0c6a2dba554c457214529d67e984571fc911c6238959a94cf169c90d4a4188ae3e92513ca270aa615545fc4a2797ee155c6004a2196d2155c5b64a118e7e38142d6849a8393072463549eb80d612d493b463782d6057c7d141af83c208620a1c9eb02863d240b98f9c828727ac73a40cb81ce04da03ac6370286032c1ac80750116008c24080250112023423c84890916074c16d82d505920b8463581af101e15ac2b28783296a39bc43f80f727fa0f9c4558a27144214745338aa9142221041c9873e9443006c0118b7914ea2904510826b0daa0e4c83b407585c201d25bbc4ab0d0e53fa3a2c44f2135154623b927a80eb18dc0a180cb06b201d43c1877d0f0e40ac87785511f4e1d142b381d7101e1a0c132813a903349ac24d474585aa3c022a8c0750f0e40ac87780e70efa1d1431b814305de074c16d868316ee0bec0a6855107ca31ac2418419103202cc11b91bf028944ae91b93a921a142f61298682a05701d4188900786b2074c09b407583a60d6403a813a881b35b422d8ee680eb18dc1ac8317028610347d3919d016e032c07380ab18d601d44074fedaa1e10ec25a861280eb0d647e4825701ce0bbca9c86830c064a3403a80c3208611ec239898728ce15942b5887f0f76166c2f14fc98f5652cc4428566901f203c8e38e80901f203c7e4816b1f51203e0af8153200d10361ac8317028610349fe9317016e203a7dec42529f533ce30486829983330493f8e0899831f643eb90dc85170a04145908496ef2ddc8038fc902ae42ea5bbcb771f52058c8154cb3815604ea0a2d3cd028a431422790d0881b0d64206831701ce050c09d8819815602dc40c4b7782de05547f646378c7651fc1ac82db05c218dc18b87872775206656781868c6f2064188863705c20b6c31d8b7723764eea5bbc2e116e918de17082db16ea206416d82d505c20d6466080e916ee125467986050622039c16481d30c76032c1778797251a15ac3fb93fd066a18dc659863299e718ec3e48219259e184a660c31723ba1e1c3604b7785c2074c16d93bb035e33045bacb77278a192c3318b749983206430280e90622039c17082c90c76032c1778637196609bc3194cb38c5e1a3c25a8c130de518de3cb860505c20b2416a81d30c6e46d4347833527fa489c898957327ce134c3b187e5103657b263cc6c526b24dc2635c3e516e5305e26987cd0ec5304e3ca83e729ad2de657e8aff20852dde9e28c170c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x9f413d8c73093602dc6548b87189209a465d8ca1026608f408d8b2516522c9c36c884516420b2c59142d785820a7469a85552b860b5a2aac2c11a6a0a742aa8cc718c9155614e8d3504fe0a2463342d7999e09fc66f42c1853a09e465f85550e5a571469a82c11892309461e86ef2abd0b06160845b05ad15562aa861127b234c22aac5550c230a7413c8cbf189232fc9ed455588ce155216bcc6d050a3362160cc73050a337a14ec29d01560b5c4bd8d45058234d43968d3120660b5c1608d35053a28843968c7885af313c14e86110e720b5a308c699053a02ac51082c10e7a4f6c14e80ab18b233ea16bc0a7015e021465d42c181660a766278a210ebe1d6c3a6832f064a0a745b787390e661cec3aa882f0f5250f41608cbf0c220b5c5e08b7f17522ebc5d686d9108a2df41658b8e85af351c69084470dc10b065b7829d14421ce43aa943d064a1d3439d87a9065e1d6c4178733189e0b0416b8b671926354c6a38d210c3a2da41548ce696d32ee45e3884517892d9e5b78739177e0a74399874d0ebe1844627873b14421d54a1e8b6705a60c943d4833116d22eda5e0cd4b1a4e111c68b4bbf85a62dbc14e87391a552ede64882a919c92d9e16982d705822dbc14e8a210e721d54197875b0e7620bc3998d2b0ebe1d343088b6716ff4ef46098dea96cf0c943a687a916ce2edc5e08bc3177e21143268d4a96df0a746648b6f016e31ca5b7ccc9191a0a7462786f919be0aa45b78ccf25e6226c4588b7f26f634d25bfcbf71992337c6278c8d05520cbc510833105721d34192872d0e6234c43d48d3f0f362dfa5fbccc9191a313c66f86f9053a0aa45b78ccf25e623644a784ab12b60cbc510833105721d3419282d717ee34d439687311a621ea460b4bf7811e0bc41778699233653341504b6f8d1a576c12b8cbf1a6a2fdc14685f309361a8c4a788d904e60da40bb8caf2b5234a25b5d2f3228e4b5214ecc4f19922dac646829d18e6337c83a8cfa96d71ccc39c8cc916de2dac6a34b6f8e720cc4197832506662dbc6598d0696df0a746278b6f08c231b46439235115222d496a8cd896df1d3439c87330ebe183c192873b0f5228843aa8c3d0bea2dbc169904e96d71b842308d44853b332462786f9053a1cb439c95c5191a33ec69a8ccf0d0e17ec351894f11b248f466f429d853a02f467d429d8ebe1d3414e81e916d60cc4192829d03d209a43a68c590f5228843aa8b6f06620cbc19283331967117c628429d98b228846598733199e0b7c14e4d4598921ccc62a4cb3817a1cf262cc73b189211846984c4f9442313c62c8a21196634ec6a28c852b9a34942218d109a8b557c4bd86ef1a2134ae024957899ab18445b74cb399661ce4192874d0e761ea41978333066228843998d4f1a921d543af8d2b05a6095c3088cd50bee413a695ca210e661cec39c8cb3064a1d343d48d490eaa1d7c5b785ed0c2132ce5108c5914421ce46a484611a2131e63aa91be98274ef46094c4f9442117c6884c178c82192c5bf86b517812fde024948c944328845fb4c138bf6341a510c0b714412ffe8a393dc944328845fbc7270e424f6c5cdcd310aaa3122510c7270e3634d439086f9144233246988cdf0d1241b466782d9197d2886af18c728bdb0124a44455588c233ea272c64b15d508e62c983f3022620c43ac8500846316e42de900a801b0034898422b8b2249e2006c1d3001901d67bf8ed302ca404a006c07506b24f8400640e9807e47f421640e7884e11cc2b484e8801b0b84006405f8f9a261a006c359001a46ac07380e91a8a01ec2aa878700ea0ee41dd82ef080a017c340953929ae08ac02e8231005e01e423c86c51735017e03a8359001a155403d8d45080a46ac3c384e500be0b2430a85eb0bda08e2272c78707720eb41dd84e529ad1d462a190b089cb1e5c3a8953916ea13945108610973753ac09e4493892647540f281571ce209fc7414b6ba596185a513c4730d8a185a510d35921623e744c7c55119e90db613583d706d908aea33822a918739dc22b8e7a8ea71e1c30b44e5970e185a249cd5102da058413e8f9e8813406c7ee8eda880f3e94766423787ce20c2115c42908e631e430b4229972e3a3cad68e608393230c5cd8e7d1cce054474941298f8a456a065ce771d9a0574730400d8196508403a83b9019635140758789001a0d6417781af026e101c094875309c906be02481ae8337066c8f08f528337055c0b48f428197032c1ac8c16828b05149e6932e8197066c803807501ce00341d683bb06b22dac0658a2708264bac1158b6b03a610141708a2081970d64803807506162dac0cd80cb001a40ac1dc83bb03923a8476993d70452104c115c22b03a617920e4d02b00ea401c18580cb03923a9a115c4c717ee08da114c22903da08aa11bc4c7131d07261ac8b6b05c21554341419b80ea401c07480cb001a40ac1dc819b03923bcc0498493182507260e480c30392074c65980cb001a01d420982e1016e3bdc2f28e931dc617143858bfe8393066c065800d0392029c6b480b31e9107260e98cb300ea401c18580e70196003481583b9075a072417d82371d4a3a4c72a8e7d02fe10245aa423780ea401c07483b9012611cc249819b196601540068c4f1c5a34ac23082372219313e0cd8cb300aa003422d8459189e08dc71d419b9966) (ReplayFast.packedGroup 6 0x3f8a63bc16502b203145204c719f9611447e94c6788ca05940ac8a41018a319a634c7990f2e10e2633c45f1f99319639584ad2705318622b8fce80ff0a5496292e70d26520403f4c5f8e364e2262ec49122a1316e19583270359316607282fe86f30e0c1bc8b8098ab1aac35c848c98a3200c4c74c4f8a72122423e94e6989b14dc2e491fb0ac5310e5fa86c498731a2413f86a2986f0e7452d4c19a662462a60bc3471d59304e3c084e08fe31f943f8898697ef18745464bf58fda1ffc4c34be180962ee25e3c27d212d2f16111958497870f940d64bc18a5a129c9b04bbf8d1e124438c921897730a5c1b54bb78d0e128414282a912ce00140008bff04e12ebea918cf2975b14f491c931b03592ea61a483fe971f21c441746f78f6e0dba0f2c6f703ca3a2a5bfc0d116f52df6279844096f7013c18584dd01e92dbe257853f09192da6267942896cf3ff422b8ffa8347121c98f81a296c312448ac4b5780d618bc21e4b558e321bca5a2c72925e92c9e31392d08213042409b4a419f462c9c5204b398826222a59bc68f0e364b12594c28924692c9e0618dad08be3e8a4e8c68f0bba179425c87172499254e04189528ac315844e84b2590ca4e1a591c35f0f512c861af88852bb12a1620e947d07c2052a48cc30b009e52921f7c3ef257d23e61f7946c901b1dc41ce82fc81ef0d6c3be80f728ed1d7e3bd8a548eb701c4091474d8efa51ea37ac77d06b60c6208ac115279d13163bd918e848b1dcc0f7940704890b5e265934c85831f0c55886c4853b0a7c4019602831f18ec36588370e02204c5588c190c96193c60e91ff16f504e60968141018a574467d412d828204b414e845f017a3092096c29d016604e4096818f011e0b02096c18f053a04b424881390266152c3ad86f5194e0ccc19781ad05ae32620c7c0c5053904b60968141031d04e609681410272063e22f8c5482730a74062875f00221d6c027801900260a7424881410e9a0c943b0833305de04ec07884e1031e156c2e385d3098a3aa49fb848d0d1e04e20c7c75f009e0a740598491028204cc26480c5095a12c409cc18f02711d7e14e8141064a0ccc17782f501da031409d475b81660a72179c74d0ec208462af84e0831f11246668c8b19ba2dac692412d853a02f40a0812d164104e661b832f06660bc417a8153159e30c2096c1412baa0a74099875f025a02cc11e8211058104b63af8211053a12b409c812d0d323aa4a00843b0022063c160d3450391063e099874d064a0bcc177920d0f56063c16d821529d5063e3a683250f563aa43ad818f100e0b023afc33302820844192813b053a12b417782f50ebe3aa421d801101d91d7e14e81330e9a1d843af823d09c11d7e199814104220c9409d82ef01e108460a088f8825b050447c875f0e9a1a640968617042217cc13c8141064a0ccc40680e909aa04ec22f94db09b230b2406c1412ba904b6096813982820cc419783250666117c22e8c50825b04b412c828d2b9e117c09c81411b2a309209cc69902821d6c3a683250ec20ccc17882ef0dde30946338c6918ba04e4273811f09b22cdc59c839106d22d1462f95a9101904b60a0812d11f31bbcaea412d84f20a740a081330ebe1d34198832501660b4409688f9007e0244456867d123218e4258952f150904b614e814102661d3419284ad249654bc096803f012222b448c8a858282117c61c92431899153634384ab125104b620f8c2518ca318463b8c5b190a17ec63d80830d0e12ac09688b7150a245c2a64b2188be111462148f9984a1124638455584b2085a14ec1411992117c62441418282030c47c95db1a6a02dc2aa829d015632345918c7291f302dc0618555053a02ac59088f90dde557c6468b23a582337a590c0b7053a02ac061855512f632346398ccf19be288613e907491f3030c0a08c728e7b0aa4308c03d04fa259a14ec29d0aab030c05f8faa853b0a744bd80c30aaa34ea2f6c17d269115562f688f8853b030c34c855501561d7c3a6832f0666184405f955f1976323466f873d18e6572c30b8ccf0bf609fc9a281a5195e0a740bf849b05262d5239ec0bf2abe337c0558c8d05e20bd401f9599115222d439e8543029e05f499b8d19272a23e622e8d308e7b32ecaaf8153195d184669d955f0dde3214ae684431a4917b69ca94368aab02fcaaf85550bda34b43088d1c8bdb1554aaf85ed0e7a23e405e8c7091f3557c2aa85ed0c221cf663995cd1a3117b639e8555066602ac19781ad2abe030c69d8fab191a34640c2939519be23e4aed82570bd923e669881330ebe1d34667861503be09f42fc91430cc22d8239ec555197632e4308c061095a3aa421d4555888a030c7d542d7994653640a98c9685831d6c197883102662f8464d8cc4853b323465d832f06660bc41778caf034a05fc1b48b572bce0be4650407991f24aaa036c1330ebe0cc4179833305ea18d403680790de109a65f68c2117e908f624786f482670a740998733047a09a41608c8104fe319a160c29d02661ccc13481e919a509a609987330e720a7413c82df058209a46f542c182661ce4192874d0e761ea439387550e660a7413c875f05be3354134c75f0e9a0bbc3078216847b02f4099c29d0eb61d34198832f064a0ccc16082d70d321cb438d873112f61d5469d882f0f5234fc66f8d31199e)) (q (ReplayFast.packedGroup 6 0x1ae4b0d84ad0ea9333e2ce8cc508be05cc7be4cc59de239a47688ef90a5a24d626d89351f4113fe1f8804f0092013430486b90d6213fc6628bb1199e3b9c0628f5a999f333426484ad199e334e87f90da999f333c7be8165018a4042667c1730c6533368868cc982e63e3a662c4ff176b0fc40278049009a18242328bb19c7635b40b98da697471e5c3c98b749737358c0b98d9c905721ec59144ff87e2013c02486090d561ae43bf86b109c620ac3c987ad24320cac19287e528522e6c5b48019002600542648b6f08fa12b427f84d29737182402492369057012410586090d721ac441549098f2e006400986050c121aac35c84eb091a1ef429f94288eab242421d44378a8250a21f8c0490416182435c86b1086e0fc43aa882b96ea20ac91b8b69a75211a4708482b899212b425894388eab10dc02486050c121aac35c877f0d621a645cd87970eaa2da400c8013091a1324415928c9737012400886090eaa10f45b4c4ad225520ae4bd8d308eab012430496148b2316443aa8ba710822e8a319cda708923e1a21bc7f70c121aac35c86b124321ac4304860504161fdc00c80130d5615845b48b9b1056157c2ae87eb16ea1e5c02480150c0a182434c843709a618cca144437886e4e8427f4b9b89d645945ba4b6990560124304912a9057006400986ab0ac21fdc024820b0c121ac425684b1287245945ba96148eab211c42c8bb48b232ec45d9884317410fc63fb86090d561ae435892188253082c35d86b102520fc4435859123ca0b8a2c8c3f110d2012430486b90d3249942c8863392f62e6a2c8c3f110d21ae493287bb0f2a01243049429198a05121f8c1290f761e5402486050c121aac35c86bb0d6220c419783f1285104a63dd80490032004c00886050c121aac35c877f0d32162c09484b910562084b00848d16d216444bd8cfb08764f32094c6ab0d72006400987bb0f2a012410580110c0a18243bf86b102521d545ba8cc923320cbc31994288eab21948e78327233104a63ca801900261d54275812909193326412886b0fee1fe435586b90032004c2c5804f009a18243588cc929ee084c35d8b80999342ec76281731ee1331e19a863505d50fc61f883350032004c0088633058233140a2863522a533160098011096a10ec267895e8c670cd44158b6f0c660514279843e96d34e1c00c80130f2a20bc094937c92131e643df8b688f1b10a4b18474190920d041ff890d121223ac90082ff0e821e3265fc6150522183a02ac0550ca6195c57e4cb993ba51f265ac07b242932ce3dd877710ca201a657c66728fd32a68e98c4e994f04e40968cb499473d4447c8e5d02ea3a4a650cffd050a408a64dca4510a2290a64cd42700524d3a4c7c359042923e647c9303131e3b0a47ccf511d191dce14292c32b311d6e26684e08643042c083859a86030d741f188f9067e042c2cd4245868a1dcc0f7865b06020914477832111421d6a17ec77103d60bf49b794c6992f221452a4c9190aa0ffa645c113206d319e976857c840b0efc1024c4f87a20ffa5fcc65f03d606aa0e3c107038e2fe261acc950d8130ce29b856898631274a2e4179a93205e4462890482f74ca422040a582f201fc0bd406380c60292617c0711829265e07280e1132d2ff609f81b7148123a6474807f17fa3a3a60ac77303de57ba5fec1511ced08d637682350de5263e0b4816f1cbd24e601e8287012117be2f78635085200ba367c4571dcd1b3629684a1010616ec49c929d0d9e1b3404e893f0af9247e1e88223069233ba48cc68f0e2a1bb2459c4dd09be49d22fac7292b1d153639487e50d7d07de02181f6884717d4a8f410598ce36e40628104882b1fe4185829b082904166338db9186a30c403f8d93148247bc0b58db3084604146e0829b0e6614c6401898e820b14c46da803f020a1354216891f116656646d84105851a0c2c027946b01ea005c0829215042914c65bf8db5186a30c42f9853109be14cc6e085f52b4a36fa299c29b2af514c62f9830b009e51ac07a8919020a4852211cd931b6636d42478a41186a30c46d784230a6217e42fd8dbf1b821cac40186bf03461542298cdb50a623704144853309aa03a2299c289091e4114299845d088a36fc6db84ad241a3714074851d0a0a147c2a686fd1b862d3e48992af114b00448ba454d97fa2d3c7818c148a67117439c8dbe8a63123c40185330aa214c2299c48f186a30c40d185318d7e11743958dbe884736d46d98c351862364c2f98423189e13540d180e904f21ccc67a44239b6a36bc2f980b31aee00fc20f848f186630bc0408dc1027a0a249bd80e9116222a445688b309aa233445a90451b7a12a40c29301266e00240288db7228607e448984ad087a0d0c3ba8dc30c360bfc343854d0a66108c47385311149313e2478c351862200c2b58483189e11746df498f99ea068c4c74c85899e10ea63bc4a11f59319e22b8db480ff03640b28159007629046338c7718c232146cd8db9191601fc3e788030ff637146d88dc119221c2c344921c80ff01fc6e086ef1b69324e6028c0710a22f8a648c2851b6101fe20882950e5a4d6c03f83c69917319c0ac8c77190a36fc2318db898f7175ca41424f849e1ca463d4c8783aa01f2642c15902ca02fc5204c819136549a63dd3d320f131e638a938898c305cc0ac8c7718c2) (q (ReplayFast.packedGroup 6 0xac0bb815f26623f3a50cc0c3084a3734229900892a70e5c2428473084e1b0c36291e70f76559c50f8a2b1092211c4208a0f142e57cc511491b8c92287248ac5230a162b02484c4730852109c3f78ad491f300640108f6c905319848a1442d890611eca33859a872f10b406183968dd318ec21488f913f2195432f8ae310522bda1cbc6e9084a544c1cb48f988521914324863d13fe20a44fb48df8df2121423d86f115ee0aec32f89f890531de465f46e98dd210b23aac22d0c711ba606184252a26432a367c48300560ea460c8a988d5b29341c88a648d5342dc54045cf95ce27dc32f8aea872b0e541c3838b14490e565078395153115662ac8a0f071a29322acc387070a2822297c515150512ee2428473052a310a251c78909cd10b6212842d21fa435a216c42508ae112c865440d884a05121f8d2eb01e50e5e2298e1c86fb2a845568251884e1094293850d13424fec54f420d9fb211147f0420194ca0e5c54c419d84a245b20c8c201041a00ba0c6c02f0f1a410c0f340c19cf639940ae8ee2815b023429e95d6815323e476880a91df206340568829032102b60ce85f31f42247444d80ad1bd61a140608eb706ce077c13b82a312ee57fc76f4191943255820c6cef9052a395c4148543011a02b46f58c7f18fa17cc0c68bf518aa12bc367418d9f423adc0ef891d113603041b3819104ee1a340c641918552063662f8efc818303642a58190815317cc76880a908ea3adc7d089151236237c26d842d083e14bc77e84571dce1c6414a93888163117c6b640a982d23a5c0608e57015202c420640c18be63e84296808d122a107c4a984450d0a3b7c75b852f1dfa20a459e40ad8be61824306860518fa3b4463f80c11cd2173c3549429015a3be41be8ef11f4214b448a88fb02d23a5c271859f02ba3a041f885450292134c0be818d09da4ec472b442d8a5a1f3c3fc85590b463bfa1bec6090c0a173c14d8ed1092a4fbc1be8efd27121c64367437d8b9e181430493ef18fe183463e928d092a0304734837d1d0215a476881511d2e1754367437d8b9e181430493ef092a02b477c8c7f18fa17cc30680c10d5250a47348ed107e2538456a8eb7231a1354265817d06fa3bfc2e986ce86fb3b44020842d122a22d447d87550946500476f40ad8c12173c768837d1d0202b477894e10b8e1b3a056c60906fa3a042e78c7f0be6183430280c10d520fc463e8987285212ec75b8e691da23e8448a88b5015a1d5477e931d092213fa056ced1011a067405644bb82fa2a8a056c4ff092202b45b78d6d0976112476f44bb897613cc374897686fb182463f8c7d0be6183430280c10b9e1aa4a148e691da2057477893ef0d5a132c22b837d1dcd20a624886ce8eab395c15495328d533b4473487ed1d6e1d543548ef11f4224544148ef902ba3a040c8cf5b03224e7a414c8fb0d26553c77e88290f9a151c47cc15d1d0120a60b48e970a5a20443e2881b1dfe168c0ae8e811eae052c72b817d095215f2354cc7f18fa4a3435447559cd21f2c1ba8e8102ba1aa477846ada13a1b3a355c68f09622d52354c4950eb21fac95b45d987e24c822e7c6090b9e031427f45cf8c123b140608e6902ce3a5a1bed56108be518c6b640c18c1203048e340d189220a4439986c48183182463f86050c1a31f4060928d0b9e124421284ad1d6e0df4aeb961b18aa4a640688efd0d521ab426e8b7b0ac6427456a8ec50ba63be41608e8106fe0da477f916510262f745ed884d17bd0df600d8609018231fc302860d18fa4a342e784ad092210f4148837d06163b142ec93830d6215a22ecc08d1d0217547e3437d89160094011804f042a3aac38c837d01e903062e786091da21834ab0845f1ada0304a318e9726a63bc402785d9061605bc76245d99de203d406781571d01174607894cf01d9173e30484ff8d9e3b42068c02b01a23b02275c82926850fc617a80d72851082e63091f31ef104a61f8804f0416013400c80130022181430486ab0d721ac427f85cf025217442ec83250662473c5ba84eb236a12342c0843a8bb31ac4026820b009e0fc427f85cf0252174430486ab0d72242466245d18ff217440c741298b9e13fc1f8804f009201343048b9b02521fe40c785d916d1063e65188f902d605bc0b38e668253173c0278049025233340c78461088e30b43aa8d9e831f173c02780491b3a327422a87551ee904a62e78049009a3324094818f1ac631b422a87551d91063e2e78049009a11842238c250eaa3592094ccc90b9e04a402486050c121aac3588ccf08c2111c09687551c461dfc5da86311c56063c7144ccf9992173c09480490c0a1824355877f0d62334c5da8631199e115470e8e15031e386a667cccf2185334e1f8875502e633fa667c77f176a18c4865818f219133265cd85cf07e2013c024804d199e332423081731c59333e6b384611d95333627f83f10bb5332686681731eed331690c8b74976b12c45d8c235236a1bb25cdc5cf009a01240278bb108ce11645cd4bb18b9e0fc40248bb108b2384a5d8c4670b9f2ed427f83f1009e013400c80130c121aac35c8bb1198a173c63e8c7f1dce2dbc25787bd2851173e66485cf1eb533161f880490c12350488687552c292ec627f859d07e2013c024804d0c121f3c2f98cc5199a2ec46678d4119a61d5600980110d56) (ReplayFast.packedGroup 6 0x27fc32490e891bf0e5c0e8806d0866254c24284730d8a1f0421284290c622bfc57a8b0714e621145488745059228fa3a2c26b0db2421a219c429197e1aec3bc8c7e866343a484182a91e610aee51f8a43109a2912036c23103a20e5c242847308f6109438d93c3057601b46838331176210345ee433183a20aec0368d07046211ec242871b278611cc21480270d864b9435f829716aa3b4215dc4850e3611cc90c406d88f6121438d93c3046211cc036861b0de21bb44b784330c92191431e8aeb13fe29dc15d82c318be288c1988a94886711ec38d806d0c3608c424286ed12de1bc49e1847315fe29cc31f864d15ce27ec15d82c318be287c5488331881a0e1c675406d8e360744214842508661d14059823103a210a400c847b084a237c17782f1064a0cbc198813919d605040368635083a0afc2ac8a7091bf11ec242871b278610a421288df23da18d432c8235184a19844ff48df88f6121438d93c308e61bb446f8c5f081a4b3a612c397109a197c4fb840d14011d1621281d104622dbc3a2847b090a1c6c9e18c25186e10345d84c3788e610a4242871b084a1b0c46f91ed277530961cb871b090a11cc5eecc7f0d891d1638d8429084a10ce57f8af523da198c4fd440d890a11cc214802708f64a043dd91d0846307441cb848508f608c4684840d1a2a1c6c9e1440d884a33e43ca8793067a1e5c241847b005618743808af515ee2bec3998839108a204c57c8a8d1a0a10441d892312b1631aa118c1d1072e08c420682df08651aae3a28af888670a542428473046204cc5fa86c7085218543bc84250e3618c439986f9028a02dc05580bf0866475c8688deb1e624044841803d0b8a113613e8c768867109422a86ab08663b242268eca8d571094aba904888ab288c50e864d13c110ce212827d20fa113483d440d852a0744118813317ea1c6c399802d003211549d38425085218c437c83970032109c010840d015601f417093fb0d561d144ca8433107220fc54a499593d221444ff474595ee21445464433884a193c87490c521063cc434684330fc51aae2128af914022b0c3278431218911562128257028908c621284bb028230f467b84551a0d07461cb848508e617a439681d1258a08c425d8ca716de33fc05e816d18d908c614a87930f2a332c118895285f31abc5838aff108a2a42118c29508e600640498cdb04fa31ba0e8c72d072e1214241847b0d5608c419683390f261e5467e93c31a2a1c145838aff1026210c4228d0515a62a4491881d1083908c63558b6f0e5a121423985e9072e10a4013847b184a0be4824849b1d960a5c05b86c30d8a384405d8607250208c480583f920fa09ec63e8a17141e19d464b89e100e2265217ccc250d561cb424284730bd20e5c3a282971d7a0be435f8bdd05aa2c0c5cd8a9128ee30da5eec48508f61c1476a82d517362ed633382bf0de10be661283970d561d1414b8ebd090a11cc2f48ea116de1cb4214802708f64a0435d8ccd0e0a3b5417c82bd059e4d0ca0591a685f33af47508279090a11ec6678bb505f2398466986f30a1e0aec5ee89e903de2a2a669c01900561eec96380f4999f0e5c8e294770f761aba5dac397176a2932666c279072e2b9c6668a91199e2bfc4228b070f7625bc8e28bdd14b5333ea3b877714b6261c3e08bdc999b0b3c75d8cc593f607bc52d474596de1cb424284730bd2109c36186c523ce1f043a28cc5143e29cc1c3838d15223aec52d4cc5890a11cc39686c5084e1b0c8f387bb08f61c1466286f31232199c16486ae99933a8413d8eae998b109476a90c9016e113c70d4745884a3af405b8744984b1aac23d847316de10a42428027184a4a045aa4c7d890a11cc21386c312a61eec8f34231846243342e2900c984b3094355872d090a11cc2f48483084e1b1435f860718fa4adc1cb8019005631fca3b87ab06ca03b2651c48509060d7c685841c98ff0b545cdcb9b16062bfc4288a9098fb2e5c1cb8019084e00ac2f284e118c229540774c61985a2b5c56c884d15a5310e2258e0e985b30b45818859161530b6429884f15fd30963558425017e30669f28bdfab12383a5eec397070a282c539884910b629f4a488a76976b212442d8a632922297a5b7c1391f551aae05e8bb50d560bc409c8ceb16de31b25dac0bd01861cb424284730bd211ec6378c3f19964f0c68a8cdb16d602cc64449539456287c4208a228d57030c21286ab1d92114c6b146af97ba212442d8b0e8d571cb424284730bd20e5c214842512a61abc4b78bb50d76143c3e089370d56261c19a87770c720b4433d4bb58e5a28645da82d515212ed63968a19176a20ec16a8a9c976b1cb450c82d51531286650c884910aa2c4250ccb07107e2c0a357c48508e617a439680c312a60e5c50c8a730d5e1afc581860705aa2a441c588511bfa2bfc33a8a5513f601c44d846af890a11cc2f4872d12a6120c013847b0d5d286624284730bd21cb44a98483004e11ec50c8bb50d5f1abc5aa4bdd953a210454a4bb581861cb41cb848508e611ec35f8607057e0b541688b9b0cce29543788bb507f221546fe8a0117b701c44db4bb593d22a34518899f0da601c470d4b9b97362a644268a949737216c42a8b0a96f7216c56b4b6f890600ac0a686369433031450c4b55890600ac5aa9331213e05847e04b558906)))) (q (q (ReplayFast.packedGroup 6 0xb401583ad029a2dc431a8d4d11d11d1624982e109ca01b4214842505aa287c1648a3f05b627ec4a98355083a0cd41f383e119a62c1c53986390e8a2bd24a9ca1f19aa296c0f59051207e0a0c81a48d5805a00641af9540892723542498cdf19ca0b54036880b05c233644a94cdda52219ea4a9c39712a633741f385c7270d339666f849311aa0b84272806d072e120c00c802b017a0ef41d883bb19aa053431a895319ba1eec47493ed01e9337ea5988d489272354170806d072e121423d8fab199a4f0c2498777130e1eec16486f289272354170839700da33346698c9708f612149e18fab09ca120c21484270056337c1de83b10fde33545b8814d0bca3374249840699bf0b841cb806d199a334c23d848527863eac46a84e5083a0cac66f82bd0de61eec403877f2179337e27282e1072e01b46668cd3083a098c46a8c9719aa53ca66eca1710b2288a64bc3bb22c12356170806d072e120c2398019005623541aa8cdd199a334c20e83b9075a024c0a68cdf140a325c185956d03ca3f540a98ed299bf4bac46a4cdd91aa4bac46a82e109ca01b41cb842905aa0b6c502940d19b21e1c30b830b192d336605e828a8c6b55b431a4cd584b247d2669c48508f60f8e1f1953e999f0d7c1f386c9105d3336666870b0dfa4352666d0d30e0a43b2664c0c30269331e34d8a1a91ab00640158cc911aa331c3af80f491ab1214239847b11aa33241ae8483150a4944015814d075e05247fb82e109ca01b41cb8429005a00646308c9701ea45fc06182650bca085426f861722de261a46accc905c2139431d806d072e10a400c84270056333406c80f50ebe333c26f88d5109a20ec52f8b0f07ce46849fe83c9059e0a344ff861715d61a6ca1d48d5872e10a42138a6116160d1c420876d16220f9c8d093fd07920e0c16782bd051a0bfc50082bb0c2e23b457788d503de2f12667cb71003200ac66680f5030e45e4202838105aa0f22666cb7111d1332600c802b01da325c663cb71090611ccb168228992f2dc4170806d072e120c2398429084e00ac474822900ea05342b582d5140a1a7434f8aef16161e1442091a116212dc6239801905aa024a502ca251237288c4268a1e8cb700ac241814d14fa26e44ef813f0366290231ec58f235d18d6769943320a1173e21484250cb5139616a82e105b6173c036839708521094164863d16e202cc06280bd0516278450284e50c62246c19844e5890a10a423d842509ca1bc431a841c96e32dc4383870b21a12dc6873870d21a518f62128a1f051602f431e428ba88e2dc4142828b20dd196657386a11605173e2088c9700da120c239801900560b5404982e1081e0b6c105830d12c62c8c8e7877b01ea15ac114430d8cb2173a105c429005a006409e860f061a0852065c20b0195326e07684e6992f104416a84730032024c7688909a022341c68491cd02a605b47e990db2b7e242426f89868c6b0ca431a4899805a006444c46e588521094372912c863b126ca518fcc849304fc7e0424384920c741214b85970a07ac0f68a5698ff25bc53b4c7d92de292a46fc8df1616217456c4c6b8a0e2ad257bcf7315ed08463c08210986f14445414c25961e20fc5854bf7872e237c428883f27d62c3a5eec39715322a5441c884f153a4fac5434b55890a11cc33b86750d7d2bde24284730cee19d436149f98a0e2a024cac84f150d237e428885715ad20364da8851133d196e37186308ca3196c3318aea8c9b10a42128ae323da27da30ec58709f11396242842908f61094663445583b23182206c7950f76261a16eca950c7e2a2a169c341101908c632084e483a3326c518406d881a0b7c16e840d05a61ac435a842503a210a4036863104620e5c32182e10dd2115485183950c3a193450788511449193621484270ca229e454c8399108a29843268b108ca310a421383a7074220e45268a65153a19363c391a08c3b1944511445588aa187432686508dd32654500465196160e8454a461d884a426c30e90a685bb103416986b10d6a10940e8842900da18c41cb82dd0c860b8435542dd872e325416e86aa8c8710a40168019274e10ce3bc861485a707441188425085201b4318840d08660b4c32146458cae2bda321cae305be196c4fc4433805a006421290a3218a0b7c16695ff05b20cc410c9083140a09ec6f542d3881a121423984330d8e0b4c320864f13ed10ce0e8840d0c861ccc11886b7086600b421282e50289190e39984250c7b02dc0a244338c82286cab38cc91d7910360e8823100da10cc21284290c620e5c2428473004e11ec5aa840d0d864b9435f82970ca2237c31e8ae70c7e190c57f8a7b13f518f631e86e90c8a29ec5754651890a11cc0e8823100da10cc20686c3052e1afc1cb8b55004e11ec21492e5084a18c457a8ae30ca2237e85190db02ee3b42328c6e90ca229ec57b4433884a10a43188397064a0cbc09c8ca719d633dc6838d11083a0fe45fb440d890a11cc1cb81d100da10cc362912116aa08c42139429081a237a5aac425085218c467c8d091a2a18743808af491bf07441cb84332242237c016801912c629c664a821491bf1214239839703a201b421986c50f82109421486310462254c46f86af16aa29c45878a7d0c8a0e4c8514a71908229c453b82c30e8a290a5aacaf710822bea538c8410da2) (ReplayFast.packedGroup 6 0x2adc1144ce58126032a4dcc63d226d0c6607b8397063226e454a8a991072213c54e8a870c7a44dc07b831913722a641cb8a9510722a740368b9b0dc21f5c3e887d5109e2a1c31e8d4713822f742c7871f19c9351e532848308e6109c09f836f1f823f3c48283c50ad6231405281b3102e267a4dcc39701ee0c645cd84730032353c4dc4ce5839e178a4dcc3970632237c612863d226e26e418c80f7078a351a4dcc3970632237c612863d01ee26e41878d4719ca0f1a6a3c3970632237c612863d01ee2e6c698872127d534c6698885114ee09244ec4d3194f209244ed430f8852109c89a830f234118f6241802b029a18f40a44c25984a21444228b109373120c23984270196128e251856a863303dc0368397090600ac69886cf05de1e0c69f814d081a1abc31b8d47108a34845838d5101960c642af89b90a422aca6a8c4730032353e16c80929a8f0bbc3c1840d01ee01b41cb847300322a744218a871a6a024c1df880b22aa157c4cf8521150134d607b839705de1e0c2068a9d10862a1c015848300da34fc0a68427084a032c47483190abe172c4cf8a8109f21424541463780da34fc07b839708e6006431b880b077e0c2c6a380930c6a2114507463785de1e0c206802b0906053423980191a6a2a745328843150e157c0778637077e0c2c50780930c6918de1ac8a8708e600648ce93751a9e075431b8e8f02aa39da6a7cfc11d7a04fc0a989c10396400269ac2ef0f0610340158483029a11cc00c88451a4229f42af838901de0d646a38fc10492467469a89de9a8f0bbc3c1840d08e600641df830b012618d451546cf81ee0e5c00c802b084a1b3c07a80ed0f02350c675855f1a8e217442d8d2115a61e543dd8133130d351e541850d150d33ae00c802b01ea339e3c0842709c11b3e07b8801149a0e3c2718cea871f0e5c07b8c9d19ce2a744218a870abe2a0407289531ed20e3c3678a64993b120c7fb8c9d195605446534ce78f761e5424184730852109c01587ef130e1e04540856501ca44fc7b48149071e44d45324801872e109c422885b19ce01b423980191002202c6a38d3b1a9635141144d4b890600ac6a4814d156e46ba6a3c06d101611cc00c8d4700da3dfc405848308e60064015814d06e20edc7b180930452398455b8285270e28aa6a4c4730032351e0658d458526024a400c397090611cc2b288011a8a3da41fc839b07123d4c5318a4b0b9646ba6a2c483005634ec89f8149226a27541248a4b01ca29a2124c389049127564dd80e51389200624184730aca10a4213802b1002254c69d8795227e46843f78149026632ac4ea813f14e534ee55980e514c5254e2148427193e254a698c0f7072e10a400c842700562a546928d310abe2ab40708a5f01ea0e6c0728c9f193a3502070c39701ee2a54692855f155a01b42418429084e00ac1778d3f029a29dc1c48d3b063226d40708c9f1a831fbc7b443198f060bbc2398429084e0d648aa83190fde510c6568c9f02b231ba69dc019005634ec0774d3f8f061f041da88069a770d643c18d25090611cc015814d14ee0e24493919d1f8204fc4ec8d3583964004af081531d79249e2398019124d34c62138c131a61249e1df830b0126249a698c06d10160e5c07b8a951a4a120c2398019005634c457f86af272644fc3c1814901ea066c06583b7012534c6036880b072e03dc54a8d25090a11cc00c847b1a5a1f04928819b077e024c51180cb2b2e18d20cdcaad003200ac52f80f501ca066a696caad00da202c1cb80f7152a34940168019005620148e5878315d6297c07a80e503360edc10e8a231a5707c47ae419b9ef2120c015814d14ee3d0c0cd813f039e2762692c48308e600640158d2115ae1e543dd8d250266261c3c087830aca03d45568a5f0aa634a60728f7885db10a41764d2788521de4338860e9a3b347442f884915bd29c6016801914e20872493c63514451a86350892696f734945bd8ad29a4b217c42e8afe9a43348456f884515ad348642e884b161d3476583884b15a5345e3f78d11864a272a685cabd0a0a2aaa4f7c9ed0a0a27ba683cac910ba2baa682caa519eb141455c492785b2288a2ffca8b03d210a40168019084a293410d8f270cda23b454689270c7e179c2ff4cef8a3a2a52675c51d1501187621384250c3907ae21481eb03da29843a98aee99cb0b645cd4cdf8ef62abc213842527f614145614cd388521de430b44938852183c30b867523e903de24981d901ed333657f8b0710722c0a07bccd319be124c170806d072e120c00c802b039a074c89180ed260a0bbc8dc80f715a629cc4ea813f1faa32b47e089870fae2c0c3dd92eb160e13964218afe81ef121466f849319a6006401581d301da4c1417782e109ca01b41cb802d08f633ac6728795130e0b6c3dd80c505aa0b246308ccd01ee199c3784ce5a5d6124c036839719ca03146664ce599be0b840368ce5072d33ae05d849299a7337c036848308e6109c669880b0aca339e3c084e699cb11ec24286f3057a0a2c2c84cd38056120c24981cd029202ec6694cdf8822124a66cc4830ef6039a669c48308e615a40654953993a1fba3a2c1d90ad1075e1cb8019005603b407a81d70ebe3182249c2e109ca01b4249874505aa0b6c50f842513f6254c66a8a5b0c6a07ac82380bd016e56324a9ca1f0906)) (q (ReplayFast.packedGroup 6 0xefc1d1806d072e006421282d31f323dc473486330faa56d405c910485a7111c23084591cc6367c05c8f82837302d41df84e300da10940dc82d3071f3e142238f9885a701b421285890aae0584559863d1e8a111c7a641b9816a0efc271839710aa10940dc85890aae05845558ab30cd618f430e8aa71e8a10c454f41b9877e01b42129060833711246d140b5816a4bac1cb885100da037c0cd84d91559066e213878909d1037e2418473084e128a05ac3a3072e21441fb806d090611cc2148427084a02d42a585690ad60efc5cd8c2514be18f417383410ee2037c4068d431582139c3c887470f0a581c57581d107a203dc374866d06c21aac113815d11e623f44738979129a0b4c2fd85f90fc2187c3db86cb07da29da0aec0f9020204dc0e589d881ef0f443c8834105ce07bc11182d311ce46c4479890b01f204041fe89d903620fccb0f40b587460e5c42b8855005a0064212844f01ee138c05a80e106ca039431e861d14aa45ac0cd8779297a5504335855702ba2a7c5528a4f13da2a9c0f784311f61039652980e51541066e070806d14aa45ac3b28779297a18ec33584d9084a2a9452789ed154e0d04a7181ef044a01bcaf740f790a2297c07284e3155903864cb8a4f01be268205acaab01ca296a036c39700da03841c7819b076e02d41df80f714321b840dc8b110faa3de4227c4e31a7506e603680e1072e0e3c05a80f71432349c0cd883f07aa298457783410736113c4db81bf01be47ac0dc444f81c202d466f8a5481ef038405a83b7077e066c1c780f700da0e5c54e8a99149a20ec54886e10faa3de406f80e5133e1d7c54040b5876e0e3c070879301ee0e5c241847308520064213802b0eee13c405a844f193a261c3f787c1029a154c04982d90493347454e8847152102d627880e10f2610a42138d17016a13c42af80e11cde1ddc1db819b01ee01b4241802b100e1f040a685530baa09244e545d59ed23d0c0aa8f52849300ac241814d0492029c4ee45538aa601fc75e815b1ced154e7b48f4302be3982227c4f1076e066c1c780e10f2603dc1cb848308e610a42138565150e294c3af8d1d073626a409980df1a8102d627880e10eee0edc0cd879301ee120c2398429084e00ac2128e6f0abe17540e7952d02920c944c387ef0f8209247ba8f691e863ddc0af844f1cc202d46ce42498056120c0a48b3513aa092452580df133513c60708777076e066c07b806d090a11cc23d880b100a49443e083c10526032a1dbc19b01c2006401583b6871f066c070801900560e3c1dbc0f50ebe03b21c7c0f7076e0e3c5268a9901c201b41cb8429084e0efc66083c523421dec54085571a510ede070806d090611cc3bb87bb081a2014192952c871f03840368397090611cc00c802b03360e3c3af856b01ea13c442a83b70dc243742ab8aaa89e300640cd802b01c20e3c3af80f508e6120c2b58a61155e0e6c0728f691ef2154c56c863d1a910e3e1c780e10336006401580ed077e01b41cb8855076e1b847bf8a5b01be26c21dfc48308e6109c2b5877b09cd0ede1d1819b01ee49fc6a583cb052608a21c7c19b003200ac07680f708e626dc53081bf01be0e6c7b48f53078a46bc55b920b1a910e260158483029a29e456c8bfd13b50c6618c8b0310be2b6218cc85510ae2b4a16ec6f528861d320cdd2eb01c303dc036839706320edc1c782dd077e03845cd8b0b0dc2066c17686a115d5066e46f8a77071200ac241814d084a0f14698909b2c52163c56084ef1c09038616e83b7077e29dc1c4838f0056120c0a683971a4a17fc89f89d9027e32ac20680e10f06066a1dfc2dd071e13c41df880105de1e0c20644f185ba0e5c428838f063203dc5cd85cf0d56192c16e83b714f20e2418c839701ee2e6c46f8d510056120c0a68fd31da2428c09f8909039e276a16ec38f0056120c1db814d063203dc03683970852109454a8a650f160ba431b8b9b1532080437085cf0ece1f443ea884f0d562a1c6a389c117ba0fcc11c858f0d961b9c541883103a21d1c113860f15160b742f3861f218a43844a484f10e8518de07b8a95071e0efc64e840d0f061b3a1dfc6370d9d0e3e0158483076e053407b83970d5e0efc54a8a91153a20e454c8d510c7e0e3c67580ca871f03dc1df863f149a2a541cb8a9d10722a644dc80190056157c07a838e8c7f0e5c07b86af077e2a446a88a95153a20e454c86371a690efe1cb80f70d5e0edc18c8c25077e211453e8b07071204cc3b6863f0f36428a31fc429084e1fbc9f787971a122bcc31f8afa8edb1db467588008edb00ac24183b7029a354431b80ca877f0e5c61280f713721abc0158483076e05340368473003229dc57f8389026617fc070819b077e249c672419b884e304c0cd40e188520064213802b01c2157c3f78a5f01ea2ab40728c9e8bff01b400c802b101603842af8a5f01ea2ab40728f68876f03dc0368397003200ac4ca86af13720edc61287c11a7e4fb407a8801155a297c57f80e5073634b44a98f68876f0e5c07b899513721abc036801900562a545488a9d10722a643e08d3f27da293407a8a810eda0e3c072880b23960e0c1db85ff151634ac50749b99a4249f24cac0f7072e10a421391a1235e26e46a788df152a265454c4d4f80da120c2398019005634fc3c080f50aca202c1db80930196) (q (ReplayFast.packedGroup 6 0x1b2c37181d10d560f7411388f512964e642838a8b0f0a2a0207cc0b505962a741cb8a95109e2a1c2c7802b09060d9c0a780b513820e5c54a884f150e02945cd806d084a0f1409f8fc3098e58ba052c2cb016a2a741cb8429084e4bac54a884f150e03f48d08201150603e42c789c1014a06cc4cf855313f103e605a842708520b2c54e80fd2342299417480f725d62a541cb884f150e18f43c58b9b047227045ee83f302ba069c36586e70dc606a44cf809503a21aac07c835307ae089c4724239884e10a416580b5153a03f48d080f725d62a541cb884f150e2e6c241847302fa02940d9899f098e154c2b585e08403109c21482cb016a2a7407e91a125d62a541cb884f150e10942c38239224a270405281b3133d03f605a806d0f121e1c35440f7816a0e5c2418473036203dc07e8201150e214c54882bd0ad24bac12242bd858e2a2c036875f08562a02122ca4d072e214c548899f048a146c5404245858e2a2c213877b09d2482406c89e900e20912100c0fd016a03dc22782cb153a187454181d5150214244cf40fd83b203f20e5ca1710a6287a07ec0bb072e0b2c17081d7081603dc1af80fd0d922e3a07ec2e101ee1214239847b084a03f415e86f1236e1afc07b80fd059e104446a82a081fb072c07e41d7960e214c56f41cb81ee4bac53840fd88220b2c242847305c21b1407b9477039625bc241856903ae03f20e5ca2b14c60e9c74f40fd890600ac0a6814281ef0e5c169839708aa213c05a8a87039e02d422a8397109e2a1c07e899f01ee0b2c05a8a9d235e161c29740fd872e115442780b5150e0b2c54e81b1039618f489b80a481ef06c4052c02b0906053c05a89c114ca1edc100836f027e240c48288eb118a02942a58557150203dc4cf8553149a138c1a380d9298503de1ec82e9059602d454e8397173603dc07e44618a9613a222ac0b5152a0e5c169c2e108a90b2e16580b5072e118441c8a9510220b4c1708ccc80bf1214241833907c2017a2a9c427102d11862a98aaf0596118458545538596147458542d3908220ec58542cb80da0e5c2f382cb05a6113c2fc85fd2be6154a2fec39705960b4c227883b0bce01b4af983b68bf32abc41d8aaa85a70b4c41d883d15a50b4e581884715b10b2e16382cb089e2a941698323a8ce33d2169c2c7089e0c8a165c2d30bce0d7c408802d0032109422792eb149e17e48b582cb297a519caa0866b1cea28cc4f68a9f154e1b640f7843120b517e6227835f149e2684036802d0032008421294bd2a8227b403e81ef00e24e3a2f3c0b500da0e5c54c883b089e2a4454082c7216d02d60368397016a204441f8c251432113c16385d5955e154e2158aee88c310942948461136d03fe2c38318816b03fc05a8b0b0a5214444db9467158513c68d08a78894719942e744619a860c662888ac281ff02d458883970852109c2128461192a1de48db82c71402468457c831916060d241128a790f1e192430e8a5505d20f3c56189b701fe23cc4678bdb048d118605a806d15de113c2158aae889f0064213802b0ebe1decaec835b19350fb633585ce871f144c54f430f95e610ac55942c7858e0c3a1a5c07d2a210c8e552851f13590c3e64a86710c850b4e215806c858f1ad469341b9884a50ba0bcca3b085628ca091c9d30856271207bc0f70dc61b9c355822703a103de1108397173610a421286390d56089c11281d1058e1ba205ac39710a20fdc00c802b074602d406c81231736237c612863d037203b44da930501de0c3c0df8a77079e05e44ec83f30b1e4e2c07b4179884e04fc0bc854b09c106e61cb812311be309431e80d9074621440ae89d9036a06e41e980eb14be0d048f594c2837306d406c83a3003200ac07a8aad061e155c53b83cf027e05e2091c0190056048c3af819ba5d603d2091c0190056582207bc6ab01ee1e3c1cb88df184a18f41fb8b9b01b20e8c428806d0852109c2a584df234229dc17483cf033603ac4da834b037e05e409f89d917ee50643738ac103a203fc11383231142048a0cdc0d9074600640158a5f01da0d04a6188e711fe1bdc4ec815d87e6072cb1040f78f1e0e5c61288df07ee2e6c428842709c245e43c4938d2c0e297c56081d105ce0d04a6183d1044e239c479810113b2037e1f988f0816b0e5c428806d090611cc21280b50336037c2b58aad0372155c1c740df872e214427180f701be297a07bc39711be309431e83f717360e8c4288429084e109417383412986239c169880d1a862b0427387910e8e1e14b038aeb03a20f4407b86e90cda0d84355815d044e23ca169c3a30682530c47788a1072e214446f8c2500da109c0df84e7271a2b0407f812388be048a0dcc39711be309431e83a310a2120c239856b155a155c7b781b90392399c2128f85072e0fdc5cd806d05a63e6c39584431f150b4e377806c837311cc00c8d44833702d40dc82d30c764bac1df84e307460e5c42a83f700da0fb40cd866b0cee19c422787d50fa6155c5278aa713da2a941a094c30bce07bc2fe88ec889f3dbc73382930795066e2128aab0aae066c7c243ed877e138c1cb885507da02e473387d50aae39ac3958aaa87db0efc271839710ae215400c802107da01f422781d50bc9113e036839706322a8433883fd88562b221f6c06d192a19dc1dbcae708562aaa169c1b9016a) (ReplayFast.packedGroup 6 0x39e3c280e68947294c2918a5e880729a42158a6e863f01f4a1741bd837a2a1c2918a94837b04cc21484270c420e5c43381bd15ae2b641a68767063e173c564879d085625cc55091c10bce29ac8d0878914a6526c16f89f2863f2b5c1cb886715b21d9c1a681330f2a128c565864b08061e744b58973236247042f38a6b0f8e19dc529839d01ca530a0dec31f037a148c3e889d88b9f18ec33185ce8c43237c20686d30efe341c2158aa110ba2ab218fc1330fa62b5c18f84a31596192c201851889fb1dfc206440395ae0d3421484270da61e1446f8ad923421d9c535879d23a6179a18fcad7069a04cc564842b0ed2195c55086d311be100c3ce831f07a60f444b489cf146e251c27e86e5156a188456547d38a46149448a94671369173e2e786448fa313f448a46e1826621b437080b48f1f21e44e5478b955a10ac5754775885626b23b6c77f0f06295a3b5c40d064a51923b2c2ef0f061d8a3afc79d0ed645e455547558732282a3a9ca7314fa3004517474394b6298c21484251802205451686cb0da244b452c46f787aa0f3c53e46e988521ac430b46e796f62a1c54a8859152109261248d1d150d1466128837d28ce146463546e38852109c3f48763090600ac3e087e7029a061a272c4e5108e210456b44e589ca2b4a370c7770819084621382108da71e0420646cf9082216456f45ef885210942f786308c6f1b3c31b8b068d9f1b5436c8af48d93109c3c484e08d6b2abc34d8aaa8d5f083c34546ad89c22a7a355c48508e61afc99a86c488c3029441b848508e6109c34c86bf0c0e11843ef43af890a120c2398429084e11ec015814d24a20ebc33787628d43121423986c5041507be34e81ef14b61a6c530469d94021a6c4fd45ef890a0064013802108f600ac21282350bde1bb2345c4290ea519de214842705de445230ec96f0c3919d6507839d1411187630e86ac8cdf1e4c3ca888a886719d42194521885210943aa451b8a52144c560425186fa0944290851b15ad09464d48251136919b6241842708f6109427c924102261662335c56909c1197e3b8876714bd19662128b9e8c8b08c4322864c8cab2c2c2918ad888070d34201890d12da1e743b3876915dd13f6213842509f902d605a80a515310b2e05282cb1621192622890be88671214239842908661de410386c50c1d190e3218a25198e287a321c6590d3e1a7457746418e8e20ba31fc4250bf34f942fc463d820e2f0a2b9c573158917fe1a885fe8c6f1b4c57d46338da228f230fc973238217f230ec39d0716292a2ffc24712e241a22fec349079e0e2c64845f9a85e2f7a2f3c3cf07160ffa2dec3d52c3110ce21484328aaf10a421283d513125864365912d15f10f7e1ef961283d707a40f542e7aa060b9a169c33305a5017e1f3805e8493167412444938ef2124a128c51904a11536349854c8aa71dd462c452f8cbe2f1228ac29512a113a60308fec86c30e845e4424587ee091211cc8490471071e1b081c688ab0d948c943fd8962580215bc48f2089019615b806487db04b45b743dd8eee20aa1ecc4b516ad02963e780a4855b53e4156436f896a38da1a9c53923290bf623a93d485cf1cb4a4f42d38656542a167c47726590af6a9c9286848b2fb461042398df22fc2112c5c923f5080624f9586810b06c404241f1892a54020c5d5a9031507b6ab1868a83af121c9b441d18e3e42e207cc0a5016a2a641648397014a2b6405a8a9905c230b4581848508e600b400c847b084a1bc48db8aef0d7e03dc500865505aa289410c869d03da37ac4c291de81ef10a4212866e814b02941cb80f701f20b8463041b38a2a26c207cc0f701f2074457f8397059606cc052806d090a11cc21282c905760b5448d86c50d3e075c53b826b211a11242218dfb0186424a0ebc3e70f8e18f41c041d1814a0e5c16580f701f206cc42681d1243e144455e41d1872e213429489b083672c3c4268b0681ef0294170844f014a0d7c3c980f7059601b40d98ca3083a0cbc1f389870ef20c3a0e5cb8513ee27940f889e08367057422780a5059601b40d995f3061d06ce05282db0706121423d842505920b548be863b199e06cc8db86f08367113c03692eb039610ac51d89f7143606cc52b41cb93da28cc5098a4f03670d0c17e415d814a0b6c0ae8cd9072e03e407b80a50596075c1af83e7083a1e4c036812d097605743af877b164606cc00c802b01d906ce00c802100fa109c214877b234211ec23984c9090600ac21283b9029a15a40738b7103960c2c0f28cd30cfa44bc0d989a913e629ac51b807104d647bc8ea41b390a616f42e28ae72a922e920aec39701f203dc052835f0596075c3c983e7083a01b409684bb090611cc016856302ba334c1468c951a9a1de42418429084e00ac8d0814d16e207220aec06d072e0edc429810187fa2a8207cc2e1014b0b2c05a806d072e10a42138a9d014a293407c8101150e214c54882c707da0af45458a8d133e0d14215864115021dec8d0920914ca27a41c88225185d040607c80b505962a7430e8a83089e141454040f9816a109c21280f9020213e45414101816a144454a40fd8312290207cc0b5072e2a544278a87014a29341a382e705962a742c3858f1506270407e8a65072203e207ec101016a2a543c5839717360b2c54e8429084e1f1c8d093272c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc054830f076e21041cb887f0a310d1e0548425063217bc0f686d115c50c6634185210cf10bfe3c583b70356121423984250d7e175418c867905fd0c663c580a9061e0edc4208397111617bc16d868285ff515c34d82f38a3a2a920dec7751341039e0738449088638ca073ce2708b643e2054c0a9090a06f423980e70d7e109417995110d060b44321844524cd0bce05481bd084a030c07294fa841f1094a2f40ff86322c2a073c0ff05e603fc434839701ce02a40de83b710b61e2a07fc0e707ee02a40de879508e610a4213847b09921b9c1cb80ff041e1b4c3f483b70202130424d838512de100a107c47b037a11cc264820b884a5774a2240ff8f2a1eec11780a914ae10ac07f8a4e81cf1e543dd822f015206f410580e714ae29342158a4f05e621ac107839685e70bcc369422f8852109c3b2420f94b62164529420b81521e2c07fc12d0da5039e17b87bb015206f42418019005604b436983b70d5221ac11b839710b2040489f81d901ce08f407f83b1077a053c07a822f039103fe242847305aa1b0c40540e7815206f421294fb285e03961328682815302a409684fc815306f4214842704160bdc07280e701fe0bfc0548aad0f0a46841e240a985fe03fc1c181bd041603940738b9b084e06ac60b80a901b2491c55741ab8852109431d86630c96197410789fa815306f410580e501ce2e6c07f838305fe0e441a3897f0356305c4b5897303d224948e080a9189e0e52054c383090a11cc09e86990d8a0a7c3ef817301510e564bf896b124a305c06c81ab03d210a421283950c2e1e14519912f058a1a021cac429084e1a6430384610c3e46843db8a68872310a454c8a91150219743c2897f0356305c4b581e901b2249430b84610c290bfe0de820b01ca039c677820b037a039407380ff173614741a083830a3e26d417f890d11d6154a17fcc4f07fe290c1e989d90b1e02820e1c51f136903fe0de820b01ca039c2f980ff04f20bfc5858a9903860e144b78a7885ff039c05a8427084a0bfc54a839d179a174c2e684f915820db42828aac86db109ca5f42ff84f20bdc2f9861d0387109422b849b088a117c28e8dff01d202e475f40ff837a082c07280e7090a11cc36280ff05fe38240e1831f95fe1a7c51142ff85ee0e9c33a41c3837a082c07280e701fe11cc24286c517360bdc214802d003210940e18215027a1a0489782e2838710a421281c30c76192c32e820fa3da2bd20e1c473090a1b14704842912fe06ac60b896b03d22494513878503861a7c54882bb058a28fa0e1c7711426136c0e1896f141503fe5cd8b0316162a64512834d0cba0e645fc8c1f14020f441628a4481cf21d40528b0b10ea029417b848508e60b5436280e701fe08da073c4290e8e589466a860e81cb19540de8c61072e224c105820f15ae2b4c32e80e505aa2b4c24284730d8a285c34f83a71c1103964bf896b23620d1c3b882f707060bfc06c80e701c9083e0de820f0a462bfa107c1bd08f611cc264820b0982148c107849b072231fa107cc61072e104c44940e78906039a105c20b014a083c43a84a3037a082c052820f10ea1e5433b881b08260d543c3847b08e613242148019004210948ce86ab0412183c15e833b001a0c7a107c20b014a06f43ca852f0742293433b87c710362994107836d072a179a107c7870852109410743a18a5e082c1d08a5f037a082c29783a114b6197431043a1814a06f43ca8429084a19dc3c3881b0742083e10793350d4218521d0c7950cee1f1c0de836d0bce0e841c58a0a8d430ca41ab82bc8c43082c29781bd0c42296c24284730d8a282434f83a11c1118860528837069a1d9c3ce862105a22792310ca5b12e647042fe8c7c8a5f06f410580a5106e0e0c2978a5b149a297c32e86210dca1a8415d82bf14591b9652d865d0852109c3724621837a296c52f865d070610a421386210dcb1b943db8a4b23421e1428e8a4e8dcb0e0c05288370c3e1a7c1688a088c43297c052883708521094340912f057628b2297c383014a06f424284730bce14ba30fc767069a1f6c3ce45e7814a1e5433b881b106e10a4212912f0c6218ec2f38a9115fe0aec51f45e7814a1e5433b881b0a421094214912f0f8e179c5188a43145e278c30f90688bcf109421480a50f2a19dc40d86310c7618e41108521103a4b6c3e387b10bce30dc54a45e7814a20dc15d8a7713fe0d242fe8ae9121a243c51188d312ba1abc123869908b61c4a15dc767069a32a43ce420b837a1e542128b0b14c219dc10580b5103a206c15d85cf25b60c622e7c48508e614be1b685150d5d0aee3c3842905760db410793350c2a0d5c340436d8f0e121423984290d8a289c30782090d010aee3ca8677016a206c2148425225e18e42908329266a0b8a105c7950cee1f1c53c835504160e0c99a83931449082e1aa83e70f2a19dc3e38a790f621e1c58581bd1606121421484250b9e0e5c1058c61225e076415d841d07720b6c5028a2714020db40f4890311a614ba2e7cb0308e611ec43a8ad909921304209849a84170d54177839718c2076420e83b909760b6c340820a837b0b840de439b8a5226820dec133037a21cc05a840d0da613f489f878302461e2c354834d07a60e6c28e8a4f154a06d42e782d91425173e8f5912687371e0c2e7842b0736293a2e7c39b0ed9) (ReplayFast.packedGroup 6 0x1f3437a886f10da207440f85690d7e10cc03e8817024e06a421283890b12111420441c18f260bbc21484270efa1d8c1ad8473003200847b9933500fa1eac2a68618832f01c423980190126065c989829f28ed065e00c8473012601c416e879305de10a4213877d0ec6121424180210056065c03e80ef1ee608141dc83b3016a1f34437866a832f006423980930d5e01c416e877d06b6120c23d812701d600343d5820f28ce1aa40cb85d50ad607541db88810dc204042ca858914ce070480e41d58d3634120cbc0710f260bbc21484270efa1d8c241802b10ee1fa43f387c12a460edc0a681010982039a038c1ed018202a403840e7a512126a054c2d905be1cdc398813d05da47d2038c207018207b42428473085204b403886c50fe21dfc05480e70c2a095c1d040e7818204b42398207090a01c436287f101ce02a43fb842504ca0af462380bd18c502a62128ba32a720e5406193e280e304b410380c1106e07b40548429084e1094105819703aa1e1c176868b0c7654e434081e90ec61ec4038888b05c61f9c3e0912d0d9608441a8824111ae08ba120c97312c21d7c22b8710845f117c1214211961e2a545118a770dee0e1c40a9203175101c60f6819703aa1e1c0968429084e02a4060820b05da54e43b187b10d161a0431d8837090a0064010847b0056109416486f30c720cec006807d04222de45878a43136a1b541ef8071088638a2108c427084a14a428892411349065e05481ed0182082c0968207106e1214214842708f6065c4f089ff140627ec3c382ed2a721a043b1822f11162804164869f0de6278c36a8210845f1ec40d589fb106e1f044f3822f10fe0b244f989e309820f7a117c3db13c210a421282e313d244b41a683870d96522c1ff420b88520b6c445877f0c2e09643074197805a00644f0821513fe279409e81ab29e628041d3819683ab081c07380c103da02a42428429005a0064010847b084a08ec10a813d0c2e1a04a798785111622240ec82c90de618e419d820b03aa01f4a1780bd0ba6063a105c425085208ec0f68207005a006410a813d0d0202a423d8485018253cc44582c90de618e419d86170f0a00ac07981d5a262030c10781d50415081e06081ed0852109c117877f0d76185c30782072a7204b43b187e722f203040f6822f0efe10a435d860f01520b541c882bd084a185c103868108f6121415f86f30c720ca4110833b2a72109c09687630f821f9c3d8828f0c7607a435780e7106e0064010924105f21734a17807d026e036418f824115021414541431f93fe279c4f4899d13c9090637b83490482233c4699201121a1d4c4a0874285f30e4400c802b0bba030c09d80f3031d0af621280c5017e50ba117c0c101520b5444540e7818202a40738b3884231094222910884170c7c58541d5884e109428e851124822a7a0cbca01140627844f289fb0f661a7cb1540e7818207b4214802d003210943bf87f90c2e183c0738259051a549409686812a725164a9a912c81cf10a42138333067a1fa2060c0a9072e030417c82db01520e5c06082f90422076409681ed05961dfc21480190042109407386150c1e1aec8fa8c97066e00341a540e7872e084417c81d90596121423d84252a72039c16488ab032e0af2073c77f085200b400c83bd07762fd48d140c183da02a4165877f090a11cc214802d08f6109435886e90c1e19cc10581d52396202c928944305b235340e480bf01ce1bbc8cb845b0181075605482cb045e00ac0f686b10efe1ba4214860f0ce6082c0ea8b050f824d8c23984252bc250bc196c0bf08ae20620eac2cb0abe04cc2148019084e008421287ef067a0cb4623807d03aa565c09b422f81520f42105c1ed01520b2c3bf84290d621ce430741ed8416030c10581ed015211cc23d822f073213241e9c55f0ba60b2a1ccc20b0152131c1cc83d1872e0b844dc43a1884a54421ccc20b084a1cd4a8843959a3e1124629422f888a082c11881ed0152121423d842508be38941ca868306321bcc1178ce70586222a1cac735045f339c165420b884a082ca17421189ca2c3c3678b0684173ef410587970cfe01ec1ca420b841607b41178781015210a4213876304220e644dc83970fce339a1cccfbd072a01ec5b6439591f23ef2108c1ed042208ba1c8c6e711220e5a118c429084a18ec32882310c8a19348f6865713fd0e1631e830d21e90d1e1a18c14861b0c3456f857313bd0c3618689cf0ae22722186c5750aee2ad2179caf3157215dc4e942cd888a3fca117c0a9059608bc44584250e6e53ea117c22f090a11cc05482cb110e1afc21282db05aa0c34341864328ad08be05482cb11120b8444641ed81520c3c11782f3068e0b2c214802d0032109416c82df0e761cdc39882cd043218c488281ed02f2108c36c8ae2868f1e2c1178347072e21f428c4347845e02a4187878b108a0bfa179c22f01520c3c3c582f305ff0b8435442f3884a21141cb871d0e4653ea117c0a9061e1e2c242847b076e210417f83850d520d341ea83470d964f0c37982f3085626044b4896b240246c440a87b10f7208bc2018a4f0a1e449c509434781520c3c3c583b710820e5c1c288910356109c21283190bde0d1c2e684f90a3a10945538a9f0da210c4883434781520c642f783b7061e10941a381ed08561b4455343858f16)) (q (ReplayFast.packedGroup 6 0x304052888300e104ce0998196818304cc013815d161603040cbc47308f6132400640c181820d7c44195d882bb009c0998ad9084e10940cb8ac327f605720cbc133004e143456c415d8a4e26da099c0c1164201c207cc81d23cd038e4d8869b135903060388133003200ac438819b004e04cc3ca80f90c7621c4052812d02ba03042088cc90019030620882d5144a070416d8a0103d60b245228aaf090611cc4db80c1069e531c46891b101c629843be89870ad62dc40cb415d82ba072a07cc0f90265072e1f3835f10e2107207cc0f9014a21c403840f9804e04cc0ea80f910e2072a0eac87522fa01c20e5c519161503e61f38027072e0b846308b2301f219020aec483005607340a491350032074c07781d910e21d340ae8483005605242398563155e29e456c89db15ba29820e0c48508e60b8416a86c48267009c1658133110a01c2099c027059611cc23d8071001a220c26440c1803200ac0774027804e01c2054c427084a14641be825115ae140c9fd8ac0804f52cc3bb876b02660e5c01387770f26003421484270f560c943f78ce70182131c16380a8818304cc9758429004e1e4c21387770f560c943f78ce7072e030410381d4804f009c4e5813382660032013c00d016603140608cb303da0064015832b064e0d6c1b281331016009c1e980ed042104ce239847b10f221dc2644027818232cc1cb813304920b1c01341338182202c1cb8365001a02cc06280c3196607b4242847b084a131c2e381d529ca316c8db86ed0cb6204ca8b40c1801a121423d84250182131c038877710f20e5c2278133081a0704194832706be0d8c0ea91b70d761bb417180b305710706060878f00e104ce060807110f23442060c00d08e611eca0980c1001a00b400c847b084a1e4c0f69383270a04cc35b86b1234a0f744b18bf5274e072c0e09041088e37aa0f6c2f10f8207b2108c483084e11ec0158425029a2dcc2cc8501061a38141078a4102b63d62107c16702aa3d2a105d58b1db107b63c98777130d07062ac8a650eaa292a0dcccc515cd03ae49780e79246218a054c10101521aa2006c00d017e06e2070c0710eee1de42ea4027872e0c3c080884710960bfc1db400d80e21e4c2418429084e00ac21280eb0eee00344328879004e1d8c3e0814d090611ec212942f0cda02ac0e04027aabe50da006c12d004e01c40758777001a1e4c21484270ec610343e080e1040e039c0f682d90781081e669828d092507b61cb807101ce113c0ea40e7a96601c2070c07101d61ddc2068027001a1214214847b084a03841af83dd05920b8416d82d5083a1bcc249833514d90386015848301d601c43c987770852109c3b187c1029a10340138397001a006401080e714aa113c07680e103aa334c0f68c9500f907b623984252bc22064221845b1b3d075635483b710920c3a073c0eb004e01c43bb800d179a0b641bc4027825a01c40758777001a1e4c242848308e610a400c8427004e11ec01584250ec62fd494087c1029a295422780ed01ce03842218f451f0a058c7b540eb80e21e4c07581d5059602d41f3835f025a0b8425d841c83ab03ac242848308e61094a7d87290d8a1afc13c85f303aa15ac26a80e903da081622b944e83db109405b942e83ab1094a7d807101d650bc00c802116aa01f43cf87a5001a1e4c21484270056138407a813706661d8c05b819681d7109407594fa832f1214239847b039249440c740eb801a03ac03887930852109c21287a50f3e50bc0558197016e1cdc09688f90ec607548d081ed040e115c10242078906006423d802b0b920c848bc8b00840b1094a1780710bba0efc093953d090600ac0a4881883db519c241847b084a16541c2888e83d32a641d48a4c83ab01c4242848308e600ac0a687cd10de15a422b80e68383165487a81a70619065e1c18071001a03ac212942f01563cdc9f2820f0f3e18ec3c98429084e11ec39b8265082604b447c83cb078a1d8ca3382bf051a0ebc8d08373128a334c33e8639067608840d2842d21ea0bcc2fd869d059a0d1c0c289ba81d701c42148427014a0b2c05a83e706be107416a8493079217543bd91a0801b1094006942e8153212c187400d80e21e4c1778429084e003405487e925d502a60068197015201c43be835b084e1eac3d6820f106e104c39b88f904ca205c24184730ad601c43c982ef0852109c3be8763090a11ec92883830f620724acb8cd30baa1aa41db86430d360ecc4fb8a6f154a17f4488876e801b065c05480710efa0d6c010919d0e9a42cc09380eb001a07040ea86af0baa1aa41d18bcc83ab065c038874d004202a43be835b233a42cc0e087ab0c321cdc31d883728ce083c093800d01d6095c3c982ef0852109c3b187b1005a0b941718caf03aa21bc0f681e9143e28ac50e8a0f08ae16f20f6cb1116062a6422b855683d31a7c68541d580e21d3401081970efa0d6c8ce90b303821eac30c8737024e00342148427090600ac44791a1029a0cb20e0c0710efa0d6c3d5879305de1b8a054c0710f260bbc21484270efa1d8c1ad848508e60704054919d03aa2bdc10489630fca1b1a0eac019004201f444c8618815301c43c982ef090a11cc5fa86c70d8a02a416341c1832e01c43c982ef0852109c3be8763090a120c2398019004211ec0e08bf524a20ee41d9829b016a) (q (ReplayFast.packedGroup 6 0x2d403e82650cb100b6013800d00da00b4054807b10ca19b2016c027015211cc23d84c9016a1964006806d0f3e00b205ac00d084a118c324402d8f26009c239847b09920304006806d084e10944c3802d103a13e403dc07b0a2e142c54f407b956a1414550407189de04ca016c47308f613240608793130e0034036888f06be1eb40e0802d00be0b244a2402d801a01b4447835f0f5a11cc23d84c901c200b433382d50c8500b6164802c80bf00342129577219100b631b8a3f0c6e18cc524402b830a1b32013c00d084a009c05a80c1005633e42258cfc805700b421380e309ce036403880270a9600340368837003200844c387b10fce03dc02f802b16062af403d807d13f6205c52d8771033501ee219807b03662bfa02fc00d00da009c07189870fce120c23985688057009c0718987001a01b43f3802d084e139c0388429003200ac02f843300f603b41ab8209233a1854334800d0b9e01b202fc02d004e038c4c380f7001a01b43f387b1084e139c06c807100de152c00c802100fa04bc40b812702ba039402f833f044203fc006806d106e197c0bc819713fe066e1a18101875204020cbc00d00da20dc0d583a9182d05e652f89e5035617fa072c00d00da10a4213888b234205e40728a5f0a2229420bcc00d00da20dc5858a611532267453c415d801a01b4242847b084a2c8443794610cce1bb40ae80e515862c440918af881cb1dc4072415d801a109452c8a5114c6048e21886d121910396006806d106e0394080839d03d104063ee88a3298503961a0834313d100b60718071004e02d4006806d01ca00b42258cfb19fa261c07b8abd0a1613bc56985c9219d00b6006802d0032109c2128cf919ee261c07b8abd0a2626c403d8817043606e482340e5804e02d4006806d090a4b7c07080e308f6109406080e519f242fc4c384630dfe1f9c32c90c90202190a072c027016a0304006806d090a4b7c07080e308a2112c32c8cfd130e01c4071800d00da009c3f38021084e139c32180e501ee02d42418473085200b400c847b084a0b4405f82bf015601f433e8945102e049c31c821b0ad24d4419a904910de433c0d681ef05e5040615f894481ef0034036842708f6109427c92410226207491f40e380e2009c05a800d00da121421384250f021e143bd92df0462196418c8683044a01ec27c80e10a36038c4db40e1801a1094a2540c1801a2dba038c027016a10940388144816b0034036847308f62b92038c027001a01b423d8425241a3062013c00d090a11cc213842519ce0db427086bf0ef6009c03880a5ab92431a038c07105a2190a038c42527761a0cb0a4027884e13843bd8473090a339c1b686bf0d920034016801900421094013807d04364eec34193fb1bd6439c0f78aeb0a222ae2013c4e3084e138400c802b00f64c12006c0c103aa009c05280b5084e01c4006877b0ba61382060c1d501c2030401380a5016a109c21280f700f606f4006851f0a26173410840f783aa038408080c1004e029405a848508f6109403883b701ee21bc0f586ed061e1b44a8b40e18202065c0708027014a02d4038879f084e048c0cd84e08247009c05280b500e221bc0ae80e10c7604040608837039600341878123076e175425f85cd0f660f7c0508178839703040de815d084a072c4e29629071d072e28481ca82bb04040cb81ed02ba038401380a5016a01c43cf87a502020304213847b084a0034a9785cd040d084627c8a9e82bb009c05280b500e221bc0be815d01c21e7c23984850182040435f8483084e11ec21284ed0b3600342e984e1061e11142bb9102840f13e435641ed8a0a07540e5c027014a02d4213842503da072c27c41ed818210ac55c41d58202065a0aec027020207540ae842b0d690576060815d03aa0c8c55241d581c2009c05280b500e21e7c2418473084e13840cd856882bb040401380e1014a02d4038879f0cde109c212815d09f249041998987103a223c0e5c5cd0019057608080c102ba038c0ea869b0395075608085131579072e2898ab882bb030408080270c86029405a80e100e21e7c31d8837153228044db8aef02ba072c2fd81bf1e7d072e214842707aa0f3c2788b1082bb009c5008223057e2912070c1010182009c05280b5106e00642138021084a01c40068197097e21bc2e683a10bde13e403e861928c203844f783b70d5207ac18787b30cc216f2080c15d03aa009c05280b500e2220406081cb0a4a04020f5c0c1154e10ac57141cb839627c403841d5839601c40ae89f102ba072c21280c1037a01eca88415d82ba072e01380a5016a1cd4006415d804e029405a807111021b840608483085200b400c802108f61094006872f0e4618c4336947f2a22165410d807d28c20c3c080815d084657d20aec42513ee2ae457184310ae2193c88040c181820574338807082bb05740608027014a02d423d836d241a00320cdc5d300190576060800d00e2199c01380a5016a065c43785cd0f3e12fc337863b106e057417889870f62066c0e58a81154e16f455941cb884e109427c81cb0a0a2aea0e5c427084a13e401380a5016a20dc2828a830b7a2b120cdc427084a13e4685415d890a03040388027014a02d40cb886f0f3e19bc24187cd025a261a099c05b0f5d030600c8021084a01c4a8887790c3245c403e40a58266) (ReplayFast.packedGroup 6 0x3b9a246c45d090702dc2414485aa763b2a241c427219a11cc0b68eca88f7117480544738862109c05f900b272a11748104427816e109a223c49d0b5e15ec276897c884f115c2188427015a4e54223847308c6054c7e9442788ae109a230c047074d11260238460884f11242189395084d1126224816d08e710942184461a5520e9a227c1df04fa31dc32988288893115c223c431272a02fc21ac463202110c605f8431016e10d2221cc5b28f910d602d8ed92032016c0b690f3166e4922218c0b7086110ce02893008863016c05f83db0e2a1a3c21992c5026610c40b683de886702fc02d813324d205ac1ef443188ae4302217d395272110b6773845d1d9510ae4f5833e8853118c798442788c6436a212d395081b118c76843df88ae3b221edc05b07a70f4c87b845d217d0f4e231845721890f462d38c76877f077402e83a6877b118c6f542fd8d1e12e417e81aa877346041d0883117610ebe112833e869b12541874207853647c202dc05b016e0f7a02dc44b077e1c6c02d8207075e0964ae9860912864bac67942078896126c02d868f07b60ebc22585e9092a4d7a02dc3cf0d1e1c6c10392c5089610bc1de83db077222a445a892107a21a3c38d92c5094a016c99b914902fa0a8c4e883d30972150c1a643b987723fd4204c16d20b90ee601e83b9012205b4aa343bd8d1e1c6c10392c507b60ef4225901d02a63f8a103c44b040e0efa1e8d5810849081e103844b09360f6c9af4207879e102420684950a7a081c1e8440d87b61024225849b02d6291c7fa9239050e402c0be934927bd0f6e22580bf07b51026225840d0811109679b8f2a881b112c24d815f079d10267e6842f29a5100e0b18e7a87ff117c82443ef85c2479c098431b892a0c6c3c487fd0ad50bd617a82ef06660c94ade40fd830a03f21efc44b07b7114cad043d380b6112c222900b2646433a1e8c44b088a3caa120c2e104810f3e22583bf888a3b2a1dec16102da29021dcc03d2a9602421dbc28120f90ebe225842f08a253ec86843a9ac4e15243a58614874f0234067802e874721a49c340b181623b421d0c335236a0baa1cec2590e4254741cdc411018d0dce3f78763067e0dcc1e4439982fa22dc99b4397851a54aa00bd185002d0e460d8816b1c120a341c881e31a990e560bb816119ae3edc97887628723343403a8153070e3f521c7c17702e6058470290a11ed10e2624a8b0880cb0a345bf830b0fde54a2031c2b509721c8403282592a3a103c202812300c50e1e5bf92112b7e51ba1c2c8370bc5065699891e28327065420d94f901ca241ca4e81930f4a54d48c1862905e10b2e24a871705950df62d0950686f3115c76a436d9ae202ac72c436382be38121abce0b01563c921a8c68f2bd24b1439f434f8b721c2c63b434d886a1bc21a5c12700f90d269798df0868f08940d64341852a5482196d2c5214d0abe15787a523050ca694e91f886471f9444543218e16400a18fc36727550c662328d62862b1c2c2d68c76861f14f495c430d9c2a2e2c6fe42ff9bc217dc70c42f989b2368a179d4c5267d0b8625c82e085e31c9489e42ed853614aa172c3f326850b862a0869703550b7e0ee947285bb0cf419c81a5246103060608eae859b3a1491c8e6c84a3094470c41c1897214dc91784970112070434b88b326d50b2e34792dc858f1c2c3ea86a528a50af60558f1484a302ac7994249819e4c6c0de4243802a4d1a120c4b92786456c0d542338e1616fc63b41918e360642118c28d2a41064614a87ed271102d605a86f0801b00340c8418d801a0632117c00d18a908b60068560844b003495e4221801a0fba10dc00d046504560068114821300340844211801a27d2103c00d097907be006931c83db00342c541eb801a33c20f4c00d29cd07560069042839f003489c41cb801a4a620e1c00d0f790706006937e837b003485541b9801a33b20d9c00d226506ae006848c805f003401741a182c229020cdc8210bb9065e818902c82f30a44304926f252e4db4998415d84f648f2099c44b08ae4022091c7972a11041e14993e881ff2dac7fd40c184f6030207bc86b270d018e0d0806281cb14dc9b340e38e161f542dc92330985038635395c103f103061548bff247902d61168669236902a615493c881471e14939407b9e02022429e806d801a033c02590b102924c6c0d68c5b020e0444982831501d9017e006853d019e4cc498d9239092e012c8558569014616340e78c5b131606b2016c49516124c62013c35704124762010cb7522ce4eea00cc00d24f24fcc418400d801a01b400c873b016a003400c806d0e6e0064006806d0e76196200cc027084e109400c802127f600b41cd8aac805b14740e14021804214742828ac080432ab42888a9e803300b4013800d00da12142398425110a21bc43c80191a1600845578a8115662a7c1ea87b300be17bc333863b0d7e2a9435a90c7089600340368837085210941ef89892c2e28ca02fcab3001a121423d84250dda048c5534021801a01b441b850515862b1454187b307aa008425f805f1576191cb0c405f958a0f54006806d106e10a421285ef0c760f7c4c4961714690086561848508e602d432c80210cce1afc55c869b01c10086562848508f61bb455d86d100bd0066006806d005a00642138021084a13e49fd85cd0c7e)))) (q (q (ReplayFast.packedGroup 6 0x3de07d931301ed045625a8061060e012403e897d03fe0454a3c44bd9702126a0cdc8930336222a25dc4b500c20c1c04692ad0975045e27a811689770234263448381f6100c0308473809201f222cc96f292627f2218cc930862302c42d8be688632154429884d17c9106e41d885317d10d161a28268880748dc5b4912a87c3126c2318aa886471504a5443078f324b22161c32325c2222a125c45721d508be09595f8843b3fac0af8eec82eb224c40d92e0825304a424d40f781ee08bc0ba849a832f3bb488981731f2905d60cb8ee302ea39920cbc17702e23e2a07bc3ed096a1a3c38d93c301f603dc148822f093617c40cb8129aa32100c77140f781ee08bc24d84b50e3603ec14881290566102c9a1896f170104a607b822f07c2092c07d849b07da0a4425a82c3043a24dc1838128843b0a4438d9359043a050a094c291126e04a420d8b80843b08740a442c3893607345c089371705092e07d80f7052208bc24d84b50d1e1c6c9e183ed0d824e5c10b893704962e0420d82c326860f1c9c343e181f603dc14884b50d1e1c6c9e183e085cb1c6c25a82b306c20b944bb442f821613a2213d20702910ffe030835d216503de07b818e876f0edc765430785b62e0207bc4b50d1e1c6c9e183ed060e0cd419382b306c225dc7e280f6860f03ec117849b096a1a3c38d93c307da0a442f88307032e49aa183c0fb05220fb425a868f0e364f0c066804f01da0c1c64c8f1f26550c1e07d804f05220fb425a868f0e364f0c06680f5060e18349a99401018d070e9a9811682531ae409491d103860fbe012821487c3013c1f680cd01da0f6409243c789ee10ea1d4c4f5087508be188822e87371e049a9438dabd6461c602884517c50dee38d82b32686208c8e1430781f612d41bd422f845e061a066c04f003a00a4066824b042a0c1c19f9535254d0dee347871b27860fb414892cd26ee11e41b580cd2ab50dae027826f021d0d8607d82910352095c063410f867e4ca4087843a845f0c44117818e844b08945c6836117a20e345eb434588ce116470e42699c9a116c875423997da09a460d8239109a2fca188c0bf246d0876347871b27860a4400a802901a6035c10a821d28520954125953509d50bf603090b2845f12d4347871b27860fb407d82910be248dc0cb822e83531c6c15981a8845f03ec12b85f107da12d4347871b27860a4410b860d240e07f2115d4091ece4912112c3f717962e320fec0cf009e429407a41a9a6860f9c1714197819e02341888307240e4c6c998932903aa1b0207bc2b512ee1c6c25a934301f602bc0458483009e0fcc14881a9044a043410181fd0d8203dc1714131a23e065a07dc05b01f604c425e40fb81f608bc11542a7853e0c9c1f091ab07950a7e1e483c706aa46aa117c3ed053d08ae07d80890932257c25a868f054e1c54313891905d608bcab2822b255d08be07d80890932257c25a82a70c4e24643e287150d1e4f0c14b83ed29de08ba153c42702620a9c9d48e10854f109c234912a854b4ea486b4131884e04c402d923b27ca04c607d8089026207ac34c897b09321a3c25a895f0a7212ec38a82a7278607a4165429f811212644af84b503d61a3c38d829718be4f0caf492810c5a583a0a3c7cb06f504c634c897b028e04c407d829f097612643478089097206ac29f871527860fba098c0fb028e559414f8b870932109c02d82fd1c820a947108e231b3e14b42188e25026231e470785f30f9e24d217ed3e5054b03ec1528146854f12d434787150c4e583a152c0890932257c25a9565053e1a3c38d92cf18be583c3ff86270c5a18520a3c147085d08be36191d126b107ee025836a828f03ec34c897b011212d4347871b2786126414b895f26b2070c361877f10120bf405380bb1772485c00881470a920ea426794ac828f1dfc25a93c3240e17ac78c82eb126e2b3c089814683e711a46f540fb845e11cc21383ff1bc9036e1c18053010200dc0ef827d246a22c445488ad25ae233444a88a705460a9c15280db04760e6c17140db84fa077c01b920f03e607ec06d834501f6227a117c22f08e6016c25ec4271c3e016c92d422f845e11cc21395a71acd08be260822f097a109c1f682950e2a12d4347862705d624649e18913255e53bc9e0801d00364ca41158253081e2cf433e8681018e1ae41ad836f07862adc4138380898f481c4af422f897a11cc24d82870e2a12d4347862705d624649e1898307da25bc1628913255e53bc33e8681265208ac975835f003608bc59e86bd1719130613084bd897a11cc2138e1108e656ac25ec4272751128e6da815f1bf911ce213846508e6115c6f0444f807a113a239c46308ca128c239803d085e109c25e84a10982131c70b8983054637c413e8091115222d448980510135131e2b784b50d1e1c6c9e1869912f64ea4a77836e8983109c2178465096a1a3c38d93c30d3225ec22b8e171306189c95782b31c2a24649e084f3104e094c8f3867c897b115c6c044bb884e48da251c42f084e124e1309236891b13b42bc44838b265002239c465084e4012218c4591c1d10be22b842700b611947074427816e11cc2188483084e12340569395085e054c22e8fe4891b11cc2188483015a109c7e681531d95120e05b8483084e10c49ca848d08ba4432246c473084e10c49ca848d02da) (ReplayFast.packedGroup 6 0x10448b983dd29be2ac42ed84110b22073405f82c9029603ec0ff8bbb17b22d6c135813f0726050c83983951ce508d617193a30f910896014802515620a44112822b94f6555c8e742258b6a176c1c6421d8b7216b486c40fb8e1a1c14874845b1c9500a6937802901f6125414893590e8900a607d84950522009416080bf038600a2010c2c5004103ee0a280bb0522348c6348d2301f6087420b840b265210ec69c840b082e51d4360860d0c0a348c0e6842706d6050a10ec2910439087e419882d064e1d1c3d4421d8d82183407d8025017e08748ff802701aa08e496c82251422176c218421d817e1b04306860526b203ec01282e3292e4e8c10f832707d21ea411c873f044a0c5c858821d16ea09a210fc0250d820b8ca4b80bf0c1a087c0144145817e051210fd4f50f5103ee14d86c10c1a00949ae8411017e03ec41987a7005103ee20886c1064e1ea407d82e329024d6a07dc327066e10448d4802984720352012c0250d1e00a407d84950bd1084e1bf8458841311f4b074207ab520e1a010c63b0041080e42882ba83a7494c29841c3a2ca080a095c4b3025506ee42a841a836712545a240a38f32028a0d4cbbf0051066e25982d282f71a5c19141758e4a53b207bc3d50e8102b6344877280b712ac9884025804a016c01480fb0c121c5412c926f10f61a0a02dc02901f60a443049543004a49bcae983bb06f6325c05f80ac804b03ec014869900b6009407b86090e2a05d412f916f24de0a440bd87f924da012417195d30d061e943a6834b2a6905ee0ba80fb0052182412f82910e2a49bc087868282eb016c012928e822f116c6ff410fa5d6272c12e8216815b00a407d825905221824aa181a924de24dc02d802528361a3c2f48495022e4a5c38a936d029a02b40bb810e822f4964879410f82c639e207bc97b1a3102b675f8fc302c242b203bc133203100be03b84d280530f6c012c0fb004a00a401782ef2ba500be25a862712321eec38a868f05d64f0c30485f1005e0b4c410821f0cf64bac3bb8e0116fa1d8a017c715096a1a3c31382eb12324f0c30489830be24e1c1d18b2510d6532c0ba825d043e13d40bd4029804a49bc07d40258806050425a8025080601841838029005e1fac3fe80fb0be20eba017c02901f612547b04025896a100c030830701f6012401480ad092a17c4347871b052202dc59b80ab04ae576c05f92cd1ec200bc1b095e905c6069c30687eb25024e1c2f192190ec6008c0128a9b06a203dca9a92f9024e045a07bc049004a08541ac81bb1482057c74e402f892a12d4347871b05222cdc96693c307c657a4306841d04aa17c41928355251a575c00983ee8053100c08780f7005e00a4066840301f601241768327066e066a017c403005e043e12b80fa805f03ec07b829b080600a40d784b500c20c1c0249381040e0cfc51c8482805312d42018061060e03ec02480f70be2183401484bb019a00bc12b829b0d1e54dc1098b3d004a02246a681c8805f03ec201825701ee00bc202810e83370184791413182620d142159531203d065e08a8f2f201e05fc7e8411581fa3c440c08f0a821f03ec07b829b005257dc20180492a6e183401780cd0be212ec25a8061060e1a3c38d80b7081e064411b8235021e0722017c0fb0806095c07d80f7053600a420184b5035203ec2f8860d009212ec017829b2a6e12d403083070d1e04543f686b122ee50a411a83a9067d04567b080fa805f0184024829b096a0c9ca2d8303004a00bc4af87ed190a1522066c0bf080500be14d8215078600941c087cb12bd00a607d860d096a100c0308307009203dc347847908ea1acc35c9221005203340cb89d10bca208411a802f0f5a066c1f183010229065e14d81d9032e08241e5419780c2012464340cd8d1e12d435980f7080600a407d80bf005e03341f1804900c2488418382c90de218bc1e3833e819b03ec024806124421acc24c847505360332095c4f7281d033625a8061060e03ec12b82e305ca54d427b86eb05a500be07d80f70806012403086b90536096c181812b079500a60d981970d1e12d4359802f07c603ec201804900c24884306830701ee0a6c055825700520c2c0668d4d1e3e0cfc1158127038650740d3402981f6100c0cb802f015606cc024849908ea11e40e9863d021200a40a481c883a703ec17e8402836703ec201868f096a1acc01783e300920184910847903a604520cbc02f01f60ffc201412b86ba01f2017c0fb0806012403092210d721acc23a84790c1a12d418380f7086e1eb409585db0bba222c20a802f1036208c271802903c250a485a833e825703ec2018257025603ec306843701ee100c3d686b30d72224c0248061244211e425a830705361a3c24181970616049c78f83c3067e46bca494197809204dc2178108825703ec306843708061eb435986b9112616d4218849908f2018425a812b036634e421d412b88e604ac0cb44378d7203ec07b829b06060f2a0cbc1970497118c12543af8ec613cc21d42138a7e10da101c96322f6085a020c3030406084c1d740398072010401f8d56826304c42d29026885716c42d1901c868b171481885ad20510a964b191ff042d03561a282a480ff3a1c03f8f4e805f206c4119429265200bc06a84d1085513066048c07107e2f8a0ffc5ad0b72447423385ad1c85)) (q (ReplayFast.packedGroup 6 0x9b475c414b9d3602dc11541178b5a20dc08b8813181220cc96c882d07e61f145ad814b032d08e60078115004a08e20adc09502b509560538ed484731c1422b811683b7116c0ed80b7044f3bd40b78ec683b7382c0b78e3e830735c471f8b8702d236aa08bced521be40540b78169214e2e1c7c04115801e0454113818303b6025424e85ad004a02ac11c958b05a6130c12d816b022e12dc0338813093a16b415d4239893a08ac12d816b04a9076e0c18227022a12742d6800f106e009413488132b160b4c261892b11f608e41728067096e076c15286da85cb05ac84d4239892a08e2169c813093a16b40998067096e130c15dc92b03b61b6c47d82a58546186c4bb93b7088109a680a8d1502d605948538f8104bb0a540e9425588b60d5a113c115001e060c11382551026125424e85ad106e0094261892d25064f7c13c823684b70a5401f84c3125a245c11a4255801e04540c182271026125424e85ad001e20dc012825504b6130c49588fb02ca09740b58f2084bb204c41b93b302d63f047b48fa7264e55aa12dc49d004a4004261892d250624e47f88291039a0a047fd4255902612542d6800f106e08e60128295046f0b04ab542278b5a009422b8226846b4b9ca428c50844f405479a8d15240a00040b5816518ee429c7c0827903a508962f194e08307115c382870d022a003caaf8837004a40548748183036b05ac8534183804a34540c0c49510064b14973869306a6479a08ac5ad001e20dc01285e1044a204c3828c09019220cc96c94b9105a2ac4a4b8337066a0f341f98bd908621d643ab8c0717762d6c174821f071604544bb81330a0218e41fd818303022fec60194990f22089c44e41158b5a1c145ec8c070716204c60483f316b61f140a5811501fa116c0da8f0f18ae35e2115c45b1bb50896007802508ae405410ec16d21bd07fe0bb849a83b712dc03387050b5a129c409892f12561b6c4ac88fb0c36453c220846d091907361608bb282e3032460483f715624e94218415b814e039e22d836c801f02bc00740db88b638e2064cc0929722f8a007c0bb001d030622d8e44801f02fc06d80c11dca00947758e53106e04e40108ea3001e039c24d8d6700a603242d48eb10952077c34682a904f64ad403c817d247239ea064c83702720084007802501ce036c0608e531ace014c7518e651d96010c20f8083004a3bac24d8eb103be09ec0ad923d1cf623741a680c9112d04a6189947706aa57aa060c0db004a003c0948457017e3b540738ebd1ca2358c02980c08253036c41b81390042115c75040db801e20dc09c802101b604a40e680bf02e2117c6c24171804a039c0ec8171004a039c24d849502be535491c80cf0a7a4c2a0b8c1711b422dac7b2417182e2126a0e6c45f2a2904a605f88370272008406d8f2b004a412486a81291c21036e22b8025001e039c41b813900420734012800f01ce20dc09c8021017e16b4a1181db0e0a204c06d81ff1e4246cc49c41ff807a1c142d6956718ed036e81f8f151bc200cc06d84c283b7119470d41cd9e5e3814872904d050e24e4458889b247a4202073c83710064b1414a841126b61f0c975823881b731dc49783ab073e039a04fc68d05524bcc47086de8103115c872400f817e003a03cc4ab03124ecc49f809e801f036c20f800f004a02046b38ee31ca63bac772852d010612ac0298eb10d1a0aa403c4081804a20dc09c8021001e036c04081cd1c6a36145108df4839b117c06d4143a7e204fe49f93b28103107c8328de520be3a8c78b905d094e0204296903901d71a349a092d481b7003c41b81390042009409f400f906e04e40108025001e0fdc20880db03b607fc382849f08b639046b08d6b1ad2130c3ec881301d5036e10e942301b61c14261892f1246050c0e68ebd1d9a3b3c3ec94ae83ff127c382883708b63904261892d250637bc9ef41db83b6116c70581771c7d003e22b800e83b7116c6b841d9804a5092007c83702720084012821d2846003c06d8705098624b4497892b1266248c47d8143039a3af47668ecf0fb214b4409837d10c2141c2bc41cd898624b4941803d2ace024206dd0a721be05dc76a400f804a508c10e800f098624ac45a80db1ac6394476a805327ba03ee1548eae81b7009441b813900420874a11800f098624b4941892b116a03ec14a803d012209f40ed821d106e421c84088130bb63022007c295004a20dc09c80210e0a003c6898f351c363b5482981db210e036c13e8a0d109228a20a2ced108ce358a0a1d03f209605dc750413f9d9638448248f2b21aa04a65b5907c81f740d48298f1525aa3782010c0bb004103563bb810f054900a675784571d61009eaf5838d004e21744258c1c804f0e34af58bef10862faa010c029052200843048259021e33ca010c0d5005200841ee80fb1006009455880bf246e126c14881d90b224ea41db4021805203ec24a8291004a02fc11580210d861a440139129182244aa013c0bf046a44aa010c291017e200c094831109360084171802717010086012822b004244aa094c8030fd6462c49b853d0672176207dc0fb01ab02fc06a40fb804a00a4558822501f6176c14892d307ba102c20b8411137e0b6c10b9297238a47743a7836b028903ee01482250822537c14880250c0a18348e887bf01f607340a5812881f7) (q (ReplayFast.packedGroup 6 0x1e601880791dca003c80f80a102d63812050c031001e01e480f8ee51a5e009c14a81d302ca3e3203cc031013e009c03c8837001e0894702845702d63b3a04fc031001e027a03cc0270062003c0128079014238140b581551cfd02860138495001e20dc401829526b2465203cce95205e403c520849f0e0a16fc12d8362804f00c40138297019201e488581fb02d23e3203cc29703f601e414b81fb016e02840b480da8143116c6d24079a1b205a47bd40278062032403c80c90062009c702816b02de3bba013c0250062003c41b81310bc203240408705052a02840758eef10221c1441b85e102622e845668ad1093e0804495802705922eec75a86d704d623dc5ec854f0762301a075c031001e20dc09885e1019200940408705052a02844088ba102ca05b47cb802705b60b245dd90950db209f460190672aa2184c6a64027906e2f8c2608027037e26445a540c9801e00c480f809f88ae403a03cd10b02da3b92018c09f00f200c40078837004a032424d83f901d60a5c08b8813014e1254012829705823c0424d81190a7a578490b831b231a316ca3e8b95074a2f4a08ccf470935045e78081671f2503ae03c8031001e027c064849b07f212542d88837004a03ac4098117011602ac08c816b0416359c25b8115039e399408d85e317d247a45a64117806201e404f800f070a045a08cc0c91031045e01280c9093603ac08b8279052205ac7298ea319863ac208bc0250192126c075881307f212542d8883705822fa40b581171ca503ae0b58eea819320dc01285b10192204c2f18495106e0a54160880326b24b9c0508563181e1e1442681bb137a3032064c295004a34f40e98f930bc60094a7081511fd1027e03c8031013e126c1fc800f106e17842d880250192126414b82c101d644444098be9014e3ce408bc18508862d7a075c16f0935032603c8031013e126c0b7816b1dc5027e00788370bc201e42d88031004a0a5404f80a11026444486a816d1dd602dc0ec40a1906e032460483f71562525c2188c3505c5027e14a800f106e01e40188025013e03ac24c80b7170e0b040ec80a70142423c0b48f64814320dc2f085b110262b6c08b8f391c5a3e2c0c282a902362d7c5de80a11699045e34684a7083e14b4237893b02d215f40c28f0681d7027c00788370bc201e40188025022e03ac38081190156562ca5b87010b6220dc09480ab28d104a6012816d221a43cc0948833292e56da094c295174e09f482e955102ca3e2a08cc5b10232423c0b68eb08233129c20f80870d1a04647718e530a5a06146334119823204a45108408825305b479c411982ca05b47c59551221903ae01280ea822f204c075d11102da3baa04fc079006243342428b8702d23dda03cc00f0062402c0129025102601e404f80b71ba2029c78980531ffa0094812868d0fc5027e41b8025204a204c0758079022e129c2d48e91092a0094812811905223fd47fe809f1e26562c0458077096e0454ab5411989361254012814b0399045e24a8025197a32ec4018295258a4b9c0738ffd039a1a4c748827d1fea0d4ca14407981d6009481288370e02408408b81190b52029c41b8495004a0a5c1608f131ffa02dc6e88053052e3c047aa849b092a00948128813055201e4520853d2bc23fd418d827b1711046641b80eb004a40943809021022e204c2f185a91d22126c01290250e02125441b81190116562c03b84b7022a056c1488ff502be29040e78f5502522f520adcba702970a047fe4119893640847898e91004a409408c827920ea3ff208cce91092a00941608ba7050e031c6588ff4822f32f465d818081d7407441b85e1026200948128813022e2b340648c0907ee4b645588bd9180e10c41c5821f093649bc14a80eb1fea2e84aa58e90822f407441b85e1026200948128813022e126414b82c115b603ae05b8dd10a5a107c0129025094e029c78980eb1ff9045e80e8e9103fe045c0558900822f3a4401290250e02408480e8f13004a40940b98f552aa23fd45108ffc822b1f0c41687c50355039e2f18182806300c4053800f022a065c0a5803101ce20dc012815a8063052c0cb8117092a16b40078837004a046414b82c126e60a5c78080b7093a16b411584c3125a24ac48b88b5006205c40ed81671e11076e4d581671b5505c679289ab1c1500c614b8107006208d208cc14b032e045c08a800f106e009408c815b9026178c2d6883702e1046624e85ad1d3639642619205030a24b449880510002014c48b88c91ae2056c76383f9038a059c0aa81191cda0b347428047245a316caa980cf04224efc97d415b852a08d20a5c025001e04540cb883702b6178c0a5415b804a003c2d68115022e056c4098197092a20dc0ed8297046d076e409849d0b5a20dc7288e8f030a076c75e83f90192089ca5c93eb16b1089e5b1844317dd076e9628eaf0d0a0aa4a2080a8832f045c08a800f004a1c1422b815a81cf025401280e68307125414e415b9daa405414b8f011f02112c0a890c91fae14f490b80a7029205341f581ad2c1a059c23f832c822f04540078837004a178411c8117029616b441b818302b5052e2d688370306095208bc5ad106e045c0a58183902605c20a5c14b032e02dc0ed845b0305065e24e85ad098624ac45a8ad1159a3bd472c8227065206149e482951742) (ReplayFast.packedGroup 6 0x360405d8dcd1c2a06142d7941f125622d40548df0818311946c080311c26019470d80c11c321cb409e93131bc104f605d8dcd1be20a5c0ef80c9242e04f2064cdb5019205fc6fe827b212d030624b80c12bc23782060c0bb1b9a1704a0f892d11b64d946f8406588ca310c23280311c2612fc1f680c10926119403295b282b348140008c7680cb11946b184bf07da00c470980c1018e12fc0128e191be20a1434486270e42360425084b5187e01946ce803b12ce0a8c91586f1090e1a540af8e1502b20c546da8e1d0bae31ec16780d7061d057e25f80251c3237c414287210b96064c1198e1c80cb37c46c084a1097e009470c8c3f02be3784311818b043e24b41138e1d00ca128a113c70b2bf5057e6f882850d12189c39084b5187e4dec30881df116222a4151889b11f648ac378840104ea122c243869710220d9c4598fa71c1a15946da8e150b3a52c2060d2371c36358c11380c11c32057c6f080af2a0637340b58dfc82bf089c6b1815f1b3a02bc0b28dcc82bf358c25f8df104fa00f4396815f1b9a0244458889b1a1e0d9c7d381531b69030670d8227097e0302113c49f1ac636041278d9d0076089c6f8868d055218444b38de10502540c6fe4227844e358a127cd631b02127c61f84bf044e12543968df10d1a0aa43088de1052217a430492fd0bea068c70e9071001d057e6b18c3f049e3874007856f11820c340af8db4844f089c6f84145828a393a0c4c1890a6a169c37f84a1010630c49dc944d1255097e25a92af122631a4a77801d207652848c6425b8c4e1c8424b84b50112012c780810705a20afc4c681230802121c34b88b30aa24dac659886919b90956a47809a81ff03fc7f842398c6a48d211bc1431ced08d639b85c908320ab20c1c799030508be8b792a30cf908ae2b58471060e4a3207ec0fd0e1d089669c84fb0a8a0522077c8b501dd087e003810481df06140778062830300f422641459bf637b4092c68d0e7903be23593c880d703bcab4935712ad01062a18248806300c402084650176029c6f88dcd1b02049470c8be100d504f6154868d0a862a8c0a6817d06ce57f4054412585521a342dd849f283e055c496892b1b6a236c45a8063013602a470a800902fa51cc9cf40cb91b651ca020c4bf07da00c405384651c3602ec6c08dcd02ae36d402080cb1bc2112c70784bf004a38642508c3f052637c4344827f058e387439294ef1c32385c09e82ff0e122eaa020cdcd0082032e0b78dfc80830a3c0268dcd0896383c044944308ea48dc020811b00d705a46ce40638a5a5842020c4770972096439086270c4648ac9e1804105d61bb4220819b104e13cca9a83090ec501062a1801d003e01ac9368aa3029a08541f5804080630c6401884bf07da11946f080631b02032c70d80e3807a038cad1809081c722c444d83488197378401e844b1c1e30fc25f80251c320a249bd834f116238744aa94ef1c32378470b87090bee30e46f840c1810a0892031c0af02da3732018c319006211940bb8dfc8063030425f83ed019606c406384bf07da0304065844b009e038c764806700623b540428ed32aa2055c0c08e768063112c76484b700ce0c2c027814500c600c2071c4bf07da03040b680cb851a152c0658d631d1e4d742088dcb0f820494a4a822b2b3d032e071822f1b9a3fec788821f202a2edc80995510195087e78884a11b9a00cc25f802520261a24142846712ce087c808422f851a10446e5812508ca05846da422b851a08aa092c44b0a9612fc092928e84570964aa894f12a4a2012092c04f011a4844067941d06e209bcaa2812481c7038c112c0af1b99038e185828d0066038c0578ffb019655442aa90130be60a148a2959883030e9c30991be81c700cc25f80af1ff6405401282b520260a14acc9283125a038c80b84130e4a547412c80cb88ce4042060c54b018206c411440c18632032c11280c1015e0602060c0c108ca089e6c08bb71c3108960c084bf019602bc0b98f7f1f023c146ce8f630d120a14250803308ce259c7be821f85460e72065c0cb042205ccad78d9c84230a34937872d0c120964a8240cb8a96032a107c30b053648440fe94052c46481c1b887ff079107f618581fc84170c2c64c912326363c7c086833e8237046c891420189664894030844883ff14dc90585cb097248bc3f741f180c24894a8782d72535076e982875b01dd04fe09f930883b3202cadf8804839f118c84141cd88ae118c87441bfa9f256ea0ddc047045d065e0248116813f027c41a41838f2e10fa0c0c4651b9905c6172813282b7112c2128ec8825314f4094414b819e53741034119823248e204cc0fd013104c622583de825348e408dd31b1906507208cc53d011a013c98d8346822f097cafc40eb888a01da073cba10a4a142c28b8b2f173a46245cc40db88960f4a060c4651be102861519255131900c631380310881027e44983e7111101e626784d1029900c669c94c101e9009e1e084bc801f00c40078837004e01e414b8f01013e407c7c680e702ce381204fc079004e0a5c78080b7092a00c40078837004a027c05080db0a7a578490b918d014e4d8c62d83eb03e246ac0738e05150a0fe4060870517220e945e740db852e3c04064820f1c09032614b8f0110064b149738efb053e0a9caca40a180f202dc01884651c29))))) (q (q (q (ReplayFast.packedGroup 6 0xec0228c8904d23c442e084631e624e5479a8f1b093e507c0b6892d1e5a001c0b2816b1e163c1479080ad811a052a040c03b08960202031c03b00620af4022806308964dec941892d010202ac01884290b824e54a0f8f34810300c40558f2880c700ec134803101563c4201dc457008a018c01d803101ae02fc9ca80c90092045c030818304ae0504250814f024e02040ac908721ca1a24142818502a605c49d68fd70df21c2c44d808d019e43c4056826f08320a8ca8e81b482b317040188049176e507c840892b01de062483f8fb902d602340a5906e810300c4031803b0092035c08b80450282053c09380bf272a03242e08061030612cc9da843d04ce13cc315862502b2421c344828502e21c2c8788081043905c60188257047e17cca7e81b482b3186c0188257176e507c497895902d6532483782a329fa1014332951c829f00c405f9395019204cc5db80e6826705947b140e782ca3e0206bc04500c601940188257097e035c06dc16b072e0f8206bc04500ca118c126406388ae018a040c4190e6e48a2031c03b008a035c03180db01ce04cc9bd9283125a22a445a88b1113606c4018939504ca02542e0941f01024c8c0b6800921be054c7eb853d210e4eac1b3941726c642c462d8ae1048504ce225904d032616bc37f815881cf039c9bd9283125a00c49ca8133283e02fc80a41338062169c05f900e81cf00c4132844b209a3fc40c981bb0dfe50441e840db80c6035c01d804500ca039c01e937b115223ec45a88b1113600c403085c108c6036c870844712fa4c8c0b68fd31a72002486d853d21060c7c0a640e7a09a37ac2d7870902b103960b590a281af00c401d8141008a018c06b80e500620184259843d0c4a18ac9da84f709e64e54183844b0b82039c0998091046631dc45886f90dfe226c0c9908721e202b40ef8413037e1fa415193ab0b0e322c59c836707ea2592099c03108961284000803d2822064c100941f25763eba073c0e7007a044e0b5903e81cf1704018939518ee1bfc0da40e5808a00ec018806301ae05042e080e501ce00f41de40e78062039c03084b3060e1284048823318ee22c412584630df2226c2098821087610f41ec8deb210613cc27b862d0d12077c30893ab0fd20a8c1b38b39111e05ec645876307ea1e8419f40e781b600f481a8bb720a5039606b85c1008a00ec018806300c212cc18381410942023c25f82a1077a00f49bd823318ee036c458824b08c60f8437c897d07b2208444d908302aa13dc34481df0c224eac7e9841905460d9c0ce819f07e9036e63b86ff0399035e01d8031008a01949ca826901933fec5db901480cb09a421a4063808a023c31a403b80c600ec22b80450896019406d826920f62edc86487210942112c8618133030a4eb444d907b015a0a8c0188257097e032414682312196178c38580e6815b02b413588a88193112c0b84065808a112c8cf403b8062018c0a08457008a09a4099844b20f60a14344803104ae01943858233047e06dc8cd803b0be61f5cabe8f7480cb011422580db04d204cc865806502da4302032c44b20f62edc8648cf900ca1fec0b84065920e039408985c910421c8444482350c520322031c06508ae01142258fff0062411c861907b26f61a240ef88b11152226c05f93ab02660d9c0319611218214d47e58fa702ca3dd2032c03101b6050422b804508963ffc134813300620994250808f208e33e483d803d26f62edc34481df12ce22c494190c90546226c496872127560c841b390cb244e20841788477090e1a5431485c100ca43040ab8fcb01ae53cc445841903324e7a06bc79f0f4a06e406b9059029d01962e48c4d0ff61fcca7982a10c2e01920c9c031208e4e548294045826201120adc5350325011622b815b008a3b3c1348e8f0b5e00c40558e512ade06149ca8ed5283e24ac45a80a91d5d056e22b80fb8262103206dc4bf01b501160988457089600c405580451d9a394476484a1096616cc20693951daa489434386ff283e186c497895901f61b72022c045026302dc0184045808a115c0ad8030808b00c41368131008a041a143c2570156103c93186651c8e5472098c37904d204c425984570062489430d80ab0fea3944a0f892f12b203eca64426d806202dc1bc826908ae00c405587f51ca2507c495828b1d5e0aa4135c8b511b253449ee4269817e00c2130d31b030d08fe35181b78942255449793ad036e130a084c23f090212cc8c484e928b6042211fc061087650fca2d823e83c716cc2e08e92802f0a64a15830b03c6005c10b425f899a06aa018c4570061096e31384b5255e4f0427d424fa626017a124c8030e5a348c21d422782a6041210fc2612751075e8ae84cb0711064e041868725da4eca035c4d500d5062e29e8248827b14dc25c82dd0b9203944838725104213dc27981a528aa04f2010c72d24de1fdc0104175850e56420afc6ef254104f61f2888e819712e427986272515032648380e505e205d415740c184fa077c8a593de80cb51dc5b2403180ca029c91b846500ca00c470984bf07da030425f8025017637342258e0f04b636740a8825f1b6903062328d810062384c0328c3f097e386c05d8dcd018238540c2813d1c320a5c396800f1c3a1fdc0d985f524de1a143038de11be2077c06482a90152075c06588b6827b) (ReplayFast.packedGroup 6 0x2c88642cf80163b92166c00b1c5d0b1e0058e108587002c86942bd801642fa15dc00b21990ad600590ce8563002c86b42af80164342156c00b20150a9e0058f2a854b002c7bb42a1801633f214ec00b1ec90a6e0058f928533002c6d0429780163992145c00b21a909be0058e3484db002c888426b8016338a134c00b1f99099e0058fba84c3002c786425180163f9a126c00b1fd1092e0058fb28487002c6dc423f80163f6a11ac00b1c6108ce00590208463002c6fa422f8016423a115c00b2115083e005907c83cf002c84841e380163c720ebc00b19c1075600590fa839f002c7c141cd8016415a0dfc00b1db106ee00590f2836f002c68d41b5801638b20d9c00b1ba106be0059048834f002c6f241a180163fd20cfc00b20710676005905c8333002c7af419380163a8a0c4c00b20c906060058cd082f7002c7654171801631d20b1c00b1e0d056e0058f1282b3002c79d414f80163c5a0a5c00b1e71043e0058c8c81f7002c6c240f98016394a072c00b1e79035e24a85e903464bba064cdd708be4042058c46908ba3732054c0b100cb11a422e8d62808b002c23d403b801610b2018c701253d003e25585a902b5002e22b800f001612fc01d8025006202ac79a400f806202ac22b800b008a003c796826902da3c42007c4570062003c01d8cb1008a002c78d8f15007a09f41348f1102a6024478588b11136343c1b38fa702ca3c12022c0310156115c0058031016e3942007c457006202ac214800b801e115c018800b00ca00ec022808f0151019625f803b004a073422b800b001e00c401d80b7008a0194054ccb10151019622b8045001600c405b800f00ca02a60d8803b0d3225ec018816d02d6101c5cb8d01041e427a032c0450076002c148800f0942118c68485c1049a019426186f903a60392032c4bf0076009404a80450662420c018800b04ae01944ba94fd0502428a032c0450076002c148800f094224b449588db116a01940a980c90d1a0aa40548975013605f4140800924723f0413b8803275d032601880610076181430680490d3225ec66d928d1f72023491c80cf040e09bc0ea8c990bb24c6c08691ac80cb003c225907b015205f40bf92391f95011622b803b00160a4401880b704ae003c0d880490d3225ec637956f01f632c4304926f2ba61cb408b9543035e33cc9b68359276a042c4c8833f026e250c130400f88ae09a406b8031001600ec12b829100ca32c4304926f0e5a403494b868326da043c4a193310341002e22b80450016032437c8159097e00ec012803120a6170401e80f9001e43948788185210e09f4227809121d222a413288b502d64f2485382a3068103e602284bf0076009400581590896432401880f91f0208040a0c1531fad03e60ac8165008b00c401d80b7001612fc01283788017115c005815902da002c07c80450942049483f40f9801601140ac80ef82da412a015c16d20fd002e22b8031016e05640d8804503c612fc06487050df202547668ed7028255bc03080ef0bba3b3c0c2802b001627343d78169034e13b4730930f087e118431281e681df00c40308265007602dc637869912f612cc9da843d09ee13cc312862b083203e441282c30cce1e7c4a1822f25fe3af43f285410f9a058c1bb8e76808b115c077803b092a032438281590896128434c897b00620114092814f20f6336c844815300c23ee40a5829503ae09220a5c159026305ac837404581de0114064870302b2112c0d88095006237ac823826500c205947ae804700fa049c0a98bad1f5d011622b80ef01921c1438184a100761a644bd8031026201842598307029604940a780452111052e018806109660c1c01d869912f637ac0229054826303bc22584a1208e049483d40ef826203bc06487050e06056422b8ed102e23b5a077c457006202dc75040c988ae00ec0ac84bf004a032482984bf0076009401880b71daa17040a540c9819200ec0ac84a103121cb4077812502da41fc0ac85c1007a056401d8c7704f2059466d81811ec503be0ac844b094200c482385c1098624ac0b28f5d02f6412c0ab80ef1f5e08048264189819212841de8125039d06060e9956682f724ac45a8159206a02a40be817f24723eba064c03b02b200c405b8ea101f61cb4ab7806118de128434c897b097e05ec0b88ed7001e12cc9da843d1d5e13cc30d82a9019209e413d92fd1d7a181c97f92c482f705640d887f52ade12840188ecd0986055c4958e7701de3b3c100822882e300c401d80b70e5a55bc0308c6f0d3225ec24a87f7008a3b3c7578185212e09e413d81b30bea4bdc75e86910c0e4ed40e9918f045503e6018826500c200ec34c897b09664ed421e84f709e6189420c833f0f4a1a0c07c82c282b3115c13480d7094212fc01d8025202a3fc40928ffa829f128438181252105052e0c09086828312fc01d80251daa1c0c76840d784d2115c01880b71d1d032625f803b004a3a84757895b1da9018e1858b7f06e500ee22b803b02623b4c134901300c602060b690dc80c700c401d806304ae09a480981311da625ec0b283911efd018e01d9051007604c4769803100de094422590c70942018c9ca90ed024a4212031c03b006201bc1288269202617040988ed321ce113c8424045896610f4158843a8077115c01880ab0062020403080630092)) (q (ReplayFast.packedGroup 6 0x3fa102c20104090c8604a800f01fe0a5e0b48296822f0d4c99c40d781ae02f408b80d7819a035c2014199812a092c0da40d7816e4e72066c0d7018602f46b14021818a033422f8331019a066409c81b101fe0084150816104d20234067845302ee0af45638308819b031406640319c2e38740188e14819b06640d8833101fe00840668083017e0b1c166841f09ae167c118868d02ee2f041b98308833303141908021066205cc0cc4321818a008419880bf02e60a6206bc17b016e0b1a010c0c5017e0c841b0813901ae06c404a80ff017e03340104321818a02fc15d81b1012a033406b80ff16de0086010840281af031406b415f88d2436a06bc0bb066e02fc22f835d05f9033605d80c5036203fc05f813901ae033430482590522574c39685f924da33cc33e954326da54e421d92eb06b618ac83540d78642035c05f815e81af04e40d8832101fe02fc1bd82a1066e035c15d83512aa205cc15243518ade0e3a06bc2910c121cb49b685cb01ae0b9a19bc321017e0b1c01982c306fa56641074249852a092204cc4a90131049625581248413121c104424f970e093a0c8c35103210b6e16d934283370cdc0cd439586a24e221c9c35125990e461a8895e871b02cc012438b96c200921c3c3fd004907be1a881ee870b457c012437f8e320092036c08d00d9021e043931486fb22a445a92d5041d0dee062840286f3117c2228d6486ef117c17e43738f9e4d7201dc4ab00750dc628a85de869f0d3c806436d88be356a1b5d1e718b90d8e6b58d731ac614b43ea841f26c10d8622f81b486bf348c9da432d82fa0cb219cc45d057506860618dcc81ff06841af80c506720d8422f80fe86c30ce46e68dc7144237221afc1a10672027c1af8b6b08be083a1afc09f09560494118435da8061bbc163435789b247da0d0c0c3034202fc19c84ab024a2d9a1aac2dd0dde083a0d0c0c3017e06820f8c48f03e10d46248802485b712c4012429f82ce0c22125c339001e02dc05e824b053e3c04149805e853f0a7c0838015231a4d8c0be8367013e0b6c196c4ab0d1a0aa40ef95fd01390a7e1848167053d092e125804b020e0c24183845f06330554134430782aa090a16dd50d041d092e125829f854a0a1e22f82988497092c22f827b82a209a2125c151048508de090811d0531066622f82a482eb06640a8824a828711441e9413f88ba0a9a08ac45d05850406234845d1b01027e0d7845f034d010e22f8d68801f003c16d8ecd08be030c6b4403b8552455c9b2400f867200ec021800f0e660a446748101001e030c365809f05221ccc24780650229027e14887330ba61fdcac98aed0c1a1a4c04f91690f5a0d7caab41159ad635b436582c1038600c46b9400f801e030c196400f822a12b4061848f03621b2c08081170e724834264800f0b3a048422f8ed31d9e3b5c37e8143102639dc13d95e50269040608081178186019408b4137825a31b208bc0c3022d0456061832680c706140ba404380760ce4031832d00861ccc24781b1064e12b409b813f047a4e14906859d022a579422f8ecf046e3b5a0bac17f1cfd045609081b10d9604d422f8ecf1dae39844d58185102622ec474816704f6231c0468ebd038a0454401885516a504fe032813780860c9c25684ab0e6606c46ae81371ad606142d58117241a357c6b9868d0552077c84b809d027e09e40ba88b71ab2358446d95e525ce200c13b8367053d04de399823c80870cb42478327015212b439c920d026e003c029845f1d42010c769400f83621b2c6b78d6b1ae61bf440982872bca358c6ac841f001d0a1e0d881351aae047413dc9af022a2d420f8c73b15c907a65a49295163504de08080a880cb117c0328ed0822f01946b641018e7208f2031c0c30075016e2e38c32808755b47578ecf03be061402d403b863e0ce401d830702e20994021804902020f3c0df811700c2438c09381e106320a3418594fd1e3e182c3018062820300ec0bd804904ca06c43658297088a06fc08b806102ce0c241468151118650b409b82871c8e10f40f8952527e9010e19c803b01f205c40c981e900861cb40808029212e09e413d81d3061104060be817f06a1010e0c981e902f6010c20f80d909560c0434385fb00520aa40ef8a0728e209fc9b2924f0f6a237446c88cb129e07e461c83430ee21bf408041e9860e05c414b8355092a1cb40bd81670612200c14a92c525c6348c24581e9088a06fc9da84cb15aa05444614355852e064c180817b15120d4e48e889b26ca00a21a8d23911850c660d8831883c3118491c8fa703c251221a7c45f1ba50d3622990c0869706d41a4c45f05750d1e6b4845f1d990ce61988339017a02dc1a2c1b30683117c156433fab06373c22f900886730bc406183359ab6117c747433181760c82196cd5508be3942190c0c506410c9e193832988a6497a193cd65088a358a191cd6b08a63b72190c0bf063f0bf4013c45f02f5002e0058026863b002c650431b80160c7218cc00b10310c5e0059162862b002c62443138016446a188c00b22310c3e0058c4a861b002c69b43098016126a183c00b18e50c0e0058eea8603002c77442ff8016409217ec00b1acd0bc60058e9085df002c7c742ed801634f2174c00b191d0b96005911685c7002c83142dd8016424a16dc00b1dc50b5e005910e85a7) (q (ReplayFast.packedGroup 6 0x1ce4107809508a608f483d84ad02a605947dc95e51ec500ae00b800f08be00aa026c00f009a024404d846908be420a04dcb6b03e50246007804d08be005c077809b0e72024407f810916d6332c828829503a605947ae410999b6421414a81d3026503fe0078017009a04c45b581128123026c019808f000255b404888a9047a22d44d5908081df013422f800f002e01340158b6b01dd03560078005011e0084066c095018d0126047816d080d00ee22f9430800b01bc02680c3001e005c0b682570092003c01d8005057608bc22295df258206ec18482d72bf21824937872d1286308a002c00f002e00ec0248cb1000a0b0c04e82dd061a0184aef830902a6094405681651f210016007801700920014000826b045601840b5830902a6059413380ad053900062558000800b003c222820f0552001201dc049001e005c01086cb00760b4c69981e7055e2e7c83a95df2582018413c830905ca42cc0a98a75071202b4084403b86721174024803b00c2003c00b82a1019a0c240a9816504d202b415240cd801e05ac00b4005a2922ddc142957f116d00061548b77050a00140008254813b517c161404d801e005c026809d018605b46f38df71442035204ec04d001e005c0b6819d024a08ba026c00f002e008404a804d019a1ce406180ff013a11145108df3047a12b40a98db12bca045e0b28d9881ff1b2c02680cd01861ce400780170956377461d809d2582577c83a81451bbe09e40e981651b2d033602680cd001e37ac0618df91442385a026c0cd001e005c07f804d034e08c4510809a809b003c00b8021012a099408b804d013628840b2829d008e57e40a1815304ce48e46528fa6828708040a98266809b045c007801701361114026411787da003c00b8181033e045c0e6806102860b8c396809b2bbe41d4184827925c64b1412481d30c021a4c051838902e9050e0cf92c10135045e0078017088a026a07fcdeb024a079a06bc2e505de108c14480d681c7054c53a40d789b203a2066c00f019a030c22e80d581c63782066c00f08ba06bc092820e813b37846f88bc702fa05fc6da92392b61026e0d7820f178e05f40bf8269247201960b282a4809b2884115403b8c76050a014c5c30f362d7200bc00f004203fc032804f002e00a406b845f2022096401d90130522124430495510bd2086480086851ff6077414092d505524aca01dc021001e005c22f8033013500a6066801781fe008400b803b0052013201dc01700ca003c07f8021055a08cc01d8b672aa2577c184406581fe008404e80d506821ccc08b845f2022019412c815daba649bc5d78c64822f11a406ac09d01fe008406b80d500531ccc01480c3095a375c9c282592ba62ebc93740d5852206cc11982570e5a1824ae9926f0d061d343fc80d481af008406b80c30161035e0108044813b003c010804d00de00cc22f8dd901372ddc7fd406580de0cfa026c00f004200ec0d080c31bb24b046e4403b801e0084156831d20ea2d9a014c0c3067d005e010845d03420ab2007c00f00521264af0800f017a00a40078017007607f422f8be10331003e00b803b00520254007802708be1ccc0ab8e77009a3a8404e8259042205e2026c01700760254007845f0956055c73b80290042009c248854b00a601bc0328eaf0d1a0aa40ef809b116e236c0ae82771d7a0d9c1938c65045242c43a8848706e100ee02680bd01ad00a601480bd002e01bc9508029002e014c255868701ae04840e3811708be055c134820f055200ec04d81af116e22e4af088db114e11d4858836704e609dc141800503ba0c24a5d807283fb02541258348838f005c06b811708be06660b482a4822f005c01480950692125caf0824a81af005c066c021068100a60148095001e152c00b8137004e013422f81571cee027412c80cd095a035c0e3816f1d79035e04a800f08be00842a58228819b0ca400b409d802e01960378064809b0084747845f002d00a600b845f1da6005c22f80531d4200ec757401781ae00a400b80bd013a0254007804d019a152c09681571ab2045c12c8327095a06640e3c28d242256fca7e8d4d2c46028c00f843a833305bc6b04117802e02f404e80a881af027404a8017017a003c06b804c813b030c00b404d802e02f401080c31ab5005e014809d009a06645f08199022e02dc2a5828f0042025436581570486578423a9123263605bc184941d2b7e0c2c0e3935722fe085c00b82b907965474a9291ca809b027401480b7051e01349f481b482e305bc184409d80520bf412b8049012a003c01082f1019a152c0b8812d02ae230c046809d040a033c14b81bf00c253740b7830903fa53f43059206852f11140664205812a003c010829705e102769ce80cc805300a405e8029019a107c2558083012a03fc0078205018635746af868d0552055c6ac82cf1ad606142968929117e0272167c0cf0ea22a8c1b3832c840b025400780ff0052030c06bc1691aad00a60668029040a035c26b80b7034e0b3c5f09402859f4ce448e889b26ca08c2102c02901ae066608b80b7032705a414c4117804202dc0d940d7805202dc0cc402981ae033420f84ab0106025407f800f03260bf42db84d70642045c180872d066e0c2414a80290d1a055c4618205059e06142228bc1267a06fc3e784ed06bd0cde04a800f02de) (ReplayFast.packedGroup 6 0x1f422e845f00b20414393823d012a111422f809d001e03fc39382590121027604a816502d6367c0948dfe812308f404a800f1226492c08b80510be60a1498080e909b2369202cc727047a1174222845f00b236fc6db8daf1b7a244c144843280b312c424780950e4e13242ce823d08ba111422f808d0a7a06ac3428059001e024407f4059988231146f18fff29ca37cc9bd91f70bf603040c29301115e147c9078059118e247c0e24091847a02540078913022e014414293011bd20d5c6d2407d800601d4015812d08ba117c048807d02da36ea048c44508be4a14048816d1c750246142812d04b202440b68e2081231c9ca9c8627255e244c92594ef0d02007400885f31e06582c97580e901e6135c17c407d888a117c04e807d1c7602446f5409d9c42378c048c4d723ed01f639384b118d2189c489805102da379c6fb828923ee17ec344930109aa483c0608e39282a08ec151924b0d0248ac3bc81b880eb00ac00180650002025422e845f2a2e370c7258739001e01ae0b28daa80cb000422f816d1c7d00ae0308003005601940a98db5195a32ac393803300ea3ebc7dc959908d2114c4548fd31f9622d412c8627255e244ca7780fd24961a0400e80111fa2182c78192eb047a4d4c079806a80eb00cc0908053195632b49bd8453116222a44568fcb08d2226c45a88a71fa603f40398627255e3f4411d8fb90cfa1a0427992b10ef20282032c02b00020502015c0610056000c032806b2b6101b6393823c80d705b40b2803300a63de43938f632b3222a411e88b526463dea032c00101cd00ae01580618186000a015c08d000600ac03284b102da01847098c3f091e14f40c582070d2a06aa030c4b100c2057c247923903160e5c185941d021a32d2030c0330e4e013c04a863b04b201841a6809100d65662030c727019e189c957800f2a721a0467f806080cb000470d806508d243a2032c0330002025431d873902da437c0489599001e01aa015c00300561c9c032816d00da384c6f08fa705124dec1b388b1190237c2036c09500da11a400790da80cb000c015872700ca05b40368e131bc2383c91c85ed26f501b6035808f047101ae02988a9116a4c8c22990c3047a4302032c727011e02543138913001e0144ab6816d1c26412c83f923503be22a496b88b505464c8c915840103a24362030d4ef009b3c0cb0583f080570004015803f9c36114c864402b8006000401590e908d2386a015c0950e72003c000821c801f12b411e95e4800700040018313022a027417293952541000e001800f009a0332001c00f000600ac22e8445007e05940e7403f807e4e540b282ee807f0004018c165053500ae22f81650531000e001800f07da000406680cf009e00fc22e84450056018411581b7050a1a24acc88b1113605b40188fa724724d3c1b383eb077e09d2030c257009e01840c1939521c601f41cb8127061207840bb82d280570bb418881d5032e0184093812f03c200260b6826c8007003c00480030056013622e8445009a038c9ca8153047d0136000804182a60932015c45f002f054c12140098002002400b845d088a0c5c8fb80d709b24e540e7401785360d5c0c44009813e47dc22f84d90531000e007816d0002025400b802b008e01bc067816d007e1174222831705124dec8fb85fb116222a445784d50a2e147c28288cd116a231c5788031247203d4001817d05ee07140fa81f90012077c081809703ae247a018c2d3272a06ea015c017031209b422291f7247214f40ea84d52636521c10081ac802f0fb4a1280cf08ba117c11a942f034e0c3c0da84b5122647dc91c95e5002201aa007c06505860334007801704ae036a010c16b0611005e06681af05124dec45888a9113622d40b682bb002e054c1344017808e3e9c91c836702fa4cdc15e8061074e07749d5820e801f0b0c066800105164e5415e820f084212940a98269019e05b415d923926660e62002c1fb049e2e1c24c80b9000a12bc0074005819e012c03681db27f2320c002400f970e0102002c0cf0292051c17d4001802e18ec03a80d5091e00ac0268005001e1b2c228845d1c1e12b40f88df1000238641488733038608f41608030802f031c010802b000a003c00b80ff82ca369a063c02100ea00ac0268005001e005c173811700020422010c0d500ea00ac002800f0042385c6298df920ea000413c8e071c921ccc0e9402181aa01d4015804d000a003c00b8021012a1ce4077823d018e000470c95df02a638240948dc0818f123c04a8df1088a054c6f98db1095a04a40c5407580ea0014015800f002e11740b68e1280eb031c04a8021001e005c002804d005601d40b680fe821300ac002800f002e05946d440ff9c7638f4077c73904b20a4430495d324de124467995432a461322063c00f002e001401580012509026e0968c3c80eb023c063402b809a0014007801700421b2c0298033024200ac34692d505522ddc45b88b91176117c46d88a7118e114c234816d00e608ec04d80cd091e01d481e90e7095a0a4439984c903e208f42ce90eb03860b04870816b030a428c0e28803048901d604780950e7208f403a80ef01fe0a4498640ff82a63f5203ac2e700e903be08c82df1f4d033604780cc81370aec86e90c121b61ce40ae402b802e003c010802b08d2024622f9083041e)))) (q (q (ReplayFast.packedGroup 6 0x320c3b180ed0f1a01d61d9954c80db00c42568057000205947c440358a7a000c24a8005011a000404a81ab0d2201b47d39239031600b498f934529c213740d1941923420cf41769463006a2eb2036c005018600c6000803106050016002807900050016002816f000a000c34780250922023425881ab0a7a018c0b58346800b000c012809500ea0014031807b00da05b46b0845f1d7901ee001868f004a124404684b1035614f403185450a8e07bc04a807b268a1a3c01284b106fe4f0c2488515052a555410483950efe4cea03dce0308be427a03ac00300ea01e605e802480eb000c34780250922023425881ab0a7a063c036c0030d1e0094248808d096206ac29e81ef00060094258849106fe1a3c28a85df2705018e00180c3004901868578445214d017e0008d7108be3b5202dc48f0a7a3e9c5d6931b126e016a02bc0011daa1114770404d98e211742228fde80973f842298dc48073123c15b8b9300b500d62e3853724c2015a015c48f0b8e261200ac4b104b64abcb0680792a7a0892005c001001e0a2a001c0030016005405e802a802b000c00580b7017a003e00094248007002c00180011daa0004181845f018635c2005c00b001e04b400a8039017a022424b84b90a6e0b8405b803500963c040e081072bc20b4415f82d90b92048c45994a7100e1ddca7984028073005405e800b002a003c04a80b70072012c03d81070612117c1834039801e002c00a8035816e4ea401a829f050d00d60838011122617e200ac00b006a1c9c11e8039006a0054007800301520de40268b4e8087123c258808d0a7a033c91c8fa7263606f40d6837519060cf4459806101e22b542e98d3e8073030c01ac00f00060ddc0018071001d00560078003002a01c418f40158186003c001801508be35640a88d56802b003c001801508be35840b38d56802b0234258800b091e14f40d586970d0a003c01c8003008604d4393809500da117c6b78d6b1abe355c2d5818509b200542228d5d1aca0a3401a8c5b00be2b542b28b410ff6272c06f8d73168e2d0a02fc0a9009b12c4593403596262c6c58a8b190d3e157c58f40158a7a17ec544827f03be24744aa88cd11361a9c0fc93ab0f9e0bdc1b39417029a0f140698bc2801f002c0078497002a02f402581072bc20c2402f8318802b003c05b804d0016003c09a82a5058e0b0c01a8015041d00d613d82a4802b014c01a8237092e578404f829f04fe077c1c18107052600544c9918d26c605f41b380872756037444d8b2b117a1bd41da83ad012e2cc45998b2d08d2080a026c0bd001d00a658e8b150a0e2c5a007c00f00060132007c00b0006018c09b817b064e02a4258800f0c4e244c95792d11149003e6b1812118de123c04a85c70a6e2614768800f1cee05fc03a93f90256069409d890706ca00a476b407598de003c73b84b1091e3abc2e3872700ea084c75e836913322cec09e85c31dad01d629b85c718de123c15b8c3309be13743fd92571dae170c4d3400f8b8e123c258808d001d018e001817b00ea23a202cc063008604d49e883230952026445d88c71276071402c8e7902a2398a03ac00b091e1c9c11e84b1099253a40018095011a0c9c63483d9026e02a4313914d12264abc9e08011044a316c110893c80b30c8c22984ef1ae615fc42481e8808704740908d568017000c005812d008602dc001800b025a010c02c800101860c0a02cc003001604b4021805900e3111422e81bf272a13fa02cc003001604b4061804380b2010c05e836080b3000422f805900fa01d404080bd02e2117c05e82cd061e012c149809308ee01c492e840329de1c841b7408189ae16dc09a84e3017a08dc2ee8b3e80fb02f41374075817a05c422f8075017a0c3c02584b90526024c23b942f0806189c489922b255e1c84175801d26520b14ab4960b0d0101d622f80bd0325016626b845f0b6e00040418d6f1ae201646b584a9064e02a46138d5f29de1a241b140598152117c6b780011ae2016417e87270962309c1bc86271abe0f6401d94ef255e066c23b922b1ae654d417582a30faa098c84c86811aba582c78182f280b30bf439384b1184e135c2db813509c6355c08e8b3f168217346b987071ada0c9c01d92af0c4e11dca8d400b801602dc001800b009b030c0bd400b80160b0c05e800b00063b4a005c0030016013405e8ecc809b002c05e800b0006000409b8ed51ac60134767937908a613b476492af0151013611480011daa1c9c2588c6f064e02a495789130c4e53bc27b801d002200ec23b82eb04a60134340403b9226006c008801d255e13dc313872703a2032c20082b3058a086c3d186808017000c1f6802b02f60aec0cc8403007617e4390804b09720aec1508627033605c4149809308ee488c91586ed05d60b24a9a8827060a002c1e5838103b21e04938403b857616dc16380950bba0ad425489ab0a5a05a40ab816f116e0a94134830900960a4c10780930ada11d450a811b04fe027a015c0010515003e1708060800700ac001803b00b2030c04a844508be00047278e270e4e054c0b28dc1001e36a202cc03b0056000c061845f02da38f201dc0030186054c02c803a80c314f404688b32c09016601580a5000600ac02c8739012a3f5400781651efd00ee015803b1c310166040802b80c2054c015800300ea) (ReplayFast.packedGroup 6 0x1e05f8002800b05ec03882fc800700040018005202a000c0008005002a000c0008009000b001405e800c800b004c0028003194e0034003800b067e1c9c258868f2786124463294ef0035004e00280130006329c00680071bb2079400c8e8f196e3fec6e68ff11652077c96b82a308d2404419f801fa9de48ac4c2801b8076177a00cc013000600146ec8007069e135c00c845f23ee371a00cc00306d9004e002800d000e000c005833f04b2329c39384b10c4e244c3408439003a004400f8c6929de3c0cb0592eb042a03cc146818e800f00040018013202a0004001801305fe001c05c80148027006400980030681004e0098003000e006c0038003088a02f403b81b3272a08ca00dc2ad01723732009c0070006004c05c80b0803302f4003401380060112003c0010006001c80a80010006001c009801588be376a009c0010006001c004c0c305fd001e00380050016000c004845f00560ab2004c003005606ca003c00500060cfc005800d0e3e123c0048005000602544c289130ba601441b786850d1e376400a8a410026117c8078ffb095203f400388b6802737346ea841f2151003600280030689002e00180050192001400180b08013000c19a80058186000c156845d04664e540754003800a000c0048003000a0004006805f0016054c6e1400b8002117c0a04009817a000400480b70015003605b8001000a000c061800980820c0a001c003070e000c01280bd000600640028009006a0e2a004c003004a00642e38063096212441bf868f006218043038009091214fc2c085850b06090427086ed06660c94333813b013604b40908d030051002600180310c0e006401285cd0b8e12c4248868f001206ac009800d25d629542e8400d8006009400c85c7000a061c0318003004a00e435d84b109221a3c0d58385006218242f9803f0032171c00283830322011c2c3858f001a13541938fb501d20122006c0130036008c347802509620dfc9e1802f001a0dac0bf812d1955011e00180250962124434781ab007e00642e685c70ade018c1bf93c300120364002809505b60b24159804d2c520e6c8ed93fb02161d84a9a8359008e05fc025805514ba2a4c58680f715f9015628e8a7e809b2afc2cd94ab136614444d14031807e006400180250b9a171c258849106fe1a3c00480051762209c2c385830b1e07b41c2801300721aec8e880312aba0c2c10a82c5016900c6018800c807f000c01280bd0032000c1bf803f0b060b6c02682bf07150136001802509621a3c1bf8019007e160c376862705b616042a085cd0b8e00249fb82bf058a007c1ca91d11a9a016201fc019000600942e6837f0722006c489803f07164fdc15f858705b500fe001839100721dfc35d801300360e1400c80250b9a171c03184b106fe00249fb843d0b0e4d4c27b805905b6476c09d82c5131d00e60018019000a0dfc1ca8035804a171c14a81868033000c01280bd00060e1c01c85df006a000c0048019007d011e4e1851d13ad00fe012868f092212c41bf838b0d7e0b442af822d2ab2476a00cc0390bbe00d403180030d1e0094258837f2786002430080190aba157c116801305ea45d49744019800a018c0238327007200d4001837f072a015c16a82bf05b600640a98a9704190066347802509620dfc9e184910356006419793d28073000c01c8386806b011c001802509620dfc3478005070e00e42ef81a9007e2cdc116803500aa203a01cc03900b5011e001837f0d1e01341b7804713060afc1ca404d80060e1c02680630006002402d85df004a12c4248837f0d1e017435f83930ffa157c952822c80bb177c01284b106fe017400d801309124c7c9fb843d22ea18b42af8cbf072901762ef8025096212441bf868f035608b429d855b04120e543168cbf0f0e03c49fc8831057e0b6a02dc005000600942e98186809b000c1c3800300722cdc2ef403182fe0132006c9c70a0a270a004c009001a001405e800105360544126400d801200c4061800c80b31dfc2f586148013000c03c80050012072202bc025096212441bf868f072a2ed435f4047804a12c41bf868f18ca189c43486ec8073000c01284910d1e145201acbb107424e1a004c003004a12c41bf868f000a025401a853703d6171c9628009056e00e42cb89dd19725764547873f02aa01fa01ac003166e002401a80030d1e0dfc1b7800500c60e1c2ce8f4100b100fe01284b109220dfc34780d107721afa01ac003000a018c59b8f4101510026012849105961fdc2e985690ace4f2c26684e6800b001401a8009017a002a01ac0b70013001400480350002017c032821c806b000c00280090016124401a803f095e171ca70818a807f00d404a9345000200140048003001612445d6833d005a12b401f80012a2d00b629e808d0356068c0164035800a0024006c00100be039c000845f00d50026061800d000a00040048302801b001404680030002025429e805d070600d402b80cf2472011c98d8061095e016c62d8c830676044407692fb031a00340ca406182d60c0a02bc031095a05ac02b405d8a7a001404680030002025401a847f00da033c7d39239008e4c6c02e84ad095e2eb4641833b022203b40c6807500c101769a2853d263e4c6c02392391f4e033c23f808d05da0c24a7083892b7e3efc2c684dd00ba)) (q (ReplayFast.packedGroup 6 0x2600b8008802301bc008400b803a006c005401d802e001a00dc017000a117c01d8165006d000600080178186003600680548017016c00c4009802e003c002805b08be002a003c45f000b0084002940301660162002c021005a001417e800706ba00f2002c0b300720074012804b0072007c0048739004a012c062803d091e00b40078023000a0084014822702ca14f40198043175a3e9c02b8051065650b48d786fd2a5a006a012c02d001e017c016800f0042017200fc009241a12b400f4005805a00c40078025050a001402b805b007a001c01c93df1162255437d802f0e7208f4030400580b600f400380b30046011c02d803d000e1c9c01a803f0072111422e804d000a00ba01fc05b007a08f4003403580b600f4016800f000e1c9c0198173047a012a018c05b007a02cc0034025846202cc0184021804a00f400380b3004a00f40038021008a00e4077801c804b0314057800880430084003804e80430084062803c804302cc010801102da00fa010c0b30042009439592c5007e0124062816b0079009601c841f00421cac012847f0d0a018c00880b3007e015c01880c504fa111401e823d009a00d49ef84a711524a4c02095e502ca00ca031c0b3007e031402fc16d00790096012838d007e1a3c1bf80c5007a017c02492c500c305b4025405f804a0e34062803d02d600fa027c05b0079008620180b3009d0026004802080b7031402d405d80b21bbc01c405b815e02fc010845f00a9014601480351026015a027c001005d010600380b300a100e616380b3007100fe00b803e807b06cc0598040806f005c007402d814e005a00ac45f0029007e222804c803b11740174017817a023c1988036801f00f4007845f007d003e061801e801705b400c4007801e06c40108007014e002c02d8002800f007424a830f00420c5400384b7009e029c016801705f9013e02f81b100060174010800700ce12dc00e849501160c54027830900c61e14030825f09cd018e00e92e32751018634986910f0a028c124861480bf007424a804f0612200c56a82430042029c0a982fc80bb007402783092a0608d40d8845d0005013e0078021014e013a02dc21f285d013e0b582fc806f000c006c00908be0082001c00300ba05ea001c2ad02ca0a940278309055a023c01b828b000606bc02d805501160a845b7958b010a0af416184b7003a137426f800d0395013e0b582ac806f01540558003035e0ab4163805f006e3bec0bd82a100aa05940a982a504d2013c10380ad0c46019c81e403785760ab402a80a702da05ea001c20f00aa02ac163803700c209a4001889b1162029cab8817a80c3015415680a702a605ea001c05503be0ab403082a5014e05ec13e816d05763e9c1b393ab1a1e000a030c2ad00ba05940bd405f86120ab402e816b02f50176053805480b70154053805b02f5000e001828a80b7016c134805d02a60ab202dc05500b602bc156405b80b6017c161816d02d60aec1c4830880bf023c02a8085055a0176057805480b70a2c00785f900aa46fc31384028003000408040598002363202bc0011b1d015600082a680a700047854051800235da026c0011b05012e0008d86809300046bf4047800230aa022c0011af501060008d78807f00046aa403d8002394201dc0011e0900e60008d80806b00046c44033800235d2018c0011af900be0008d8a80570004798402980023642013c0011e59008e0008c288043000407d401f800203e2007c0ab0013000400780e5016e03e400f82e900460564396800902ca058c12e80208047000409f400f8002003c0a78001016e03e400f82e9021e05940a9816b02da058c1308309029614f4146820a801f008c44d800e8047000405b80f911624dea007c00f000202dc07c816d003d003e00088cd12aa02dc07c82a70bf600f4144802300020a9c00780010c7602dc07c8289007a0a9c03781e3000223344aa85fb0d12077c0fb827118724eac35381f906860f5c11187b70ee2091c46788d111c6249499282aa8047078c34481df01c1007e00080bf02b500760008008803730742948b5080330004788401580023cba009c0011e51004600080110156030c0a54011800206d40598d86801b1d743a486050a6500260068009054e117c05b80fa801b00240a580f9001a05b40ad400f88ba0562006c009054e02fc22f80fa80130024055834a8013029c004400b8156500c042826e80130024055831e801302bc055800902da06ca004c16d015e0d02003c0ab2b164972002c913003a1c9c25a89130c4e007c0088069087254d4a7782c50d02582c1b283f080070094161400180120004001828b000e003c001c005000603140124005800a02ec0014005800a00260628002800b0014005845f05420b0c0018139006601bc1aa8689050a566445888a912aa226c45a800d080617e448992af229a53bc3908627056200240d781df25624eac1518367245626342438695216209a418d93f102c20ad415d84f303fd0026008872104b2002434085f325d61a9c10a87d7051a0c22006c0332b3222b445388b112aa0a1434482a1000604e4029806f054a047c03984030bf208ec95787210c4e53bc340867d05624bac26284550be61de49aa86a70f56215420b8b348017009c00240098cfa19fc700871d25d50016002800306ba) (q (ReplayFast.packedGroup 1 0x5c00380090002003405e800f018a003401580c3000a1ce4005823d0029002e00c800b001a15bc2298013095a57940a980528013002401380070022) (ReplayFast.packedGroup 0 0x4059805b0006000405580068003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35941 : (runProg 6 (evenMask 217) (s35941,get4 s35941 0) p35941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h36 h38 h44 h72 h85 h88 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35941 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3203,(R Z7434 u98 98),(R u1 Z3 1)⟩,⟨Z914,Z4308,Z914,Z914⟩,⟨Z1629,Z5841,Z1629,Z1629⟩,⟨Z2568,Z6831,Z2568,Z2568⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3307,(R (R Z7592 u85 85) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1103,Z4520,Z1103,Z1103⟩,⟨(R u101 Z1897 101),Z6090,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2698 u100 100),Z6928,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u27 Z531 27),Z3591,Z7787,(R u27 Z531 27)⟩,⟨Z1331,Z4714,Z1331,Z1331⟩,⟨Z2222,(R Z6548 u98 98),Z2222,Z2222⟩,⟨Z2864,Z7034,Z2864,Z2864⟩⟩,⟨⟨Z728,Z3880,Z728,Z728⟩,⟨(R Z1499 u85 85),Z5431,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2409,(R Z6738 u98 98),Z2409,Z2409⟩,⟨(R u121 Z2978 121),(R Z7255 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3245,Z7464,(R u65 Z27 65)⟩,⟨Z936,Z4358,Z936,Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5872,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2618,Z6850,Z2618,Z2618⟩⟩,⟨⟨(R u72 Z334 72),Z3337,(R Z7692 u98 98),(R u72 Z334 72)⟩,⟨(R Z1146 u85 85),Z4596,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1962 37),Z6202,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2771,(R Z6949 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u44 Z583 44),Z3642,Z7852,(R u44 Z583 44)⟩,⟨(R u27 Z1374 27),Z4938,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u44 Z2239 44),Z6590,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u88 Z2892 88),(R Z7118 u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z768,Z4088,Z768,Z768⟩,⟨Z1515,Z5490,Z1515,Z1515⟩,⟨Z2437,Z6756,Z2437,Z2437⟩,⟨Z3091,Z7296,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3269,Z7513,(R u1 Z44 1)⟩,⟨(R Z1011 u24 24),Z4410,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1817,Z5993,Z1817,Z1817⟩,⟨(R u36 Z2650 36),Z6873,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u72 Z397 72),Z3427,(R Z7735 u98 98),(R u72 Z397 72)⟩,⟨(R u88 Z1231 88),Z4640,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u36 Z2028 36),Z6328,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2801,Z6984,Z2801,Z2801⟩⟩,⟨⟨(R u14 Z628 14),Z3763,(R u14 Z628 14),(R u14 Z628 14)⟩,⟨(R u27 Z1395 27),Z5025,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),Z6658,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2915 57),Z7177,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u14 Z793 14),Z4212,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R Z1547 u78 78),Z5574,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u44 Z2453 44),Z6776,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R u121 Z3138 121),(R Z7343 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3285,Z7542,(R u65 Z118 65)⟩,⟨(R u88 Z1032 88),Z4464,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u36 Z1834 36),Z6042,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2666 36),(R Z6907 u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u14 Z472 14),Z3525,(R Z7759 u98 98),(R u14 Z472 14)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z4674,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6419 u85 85),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2831,Z7007,Z2831,Z2831⟩⟩,⟨⟨(R u14 Z680 14),Z3832,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u91 Z1428 91),Z5299,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2369,Z6720,Z2369,Z2369⟩,⟨(R u121 Z2944 121),(R Z7216 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4256,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z5731,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2485,(R Z6796 u98 98),Z2485,Z2485⟩,⟨Z3183,Z7369,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3207,(R Z7444 u98 98),(R u1 Z10 1)⟩,⟨Z924,Z4320,Z924,Z924⟩,⟨Z1636,Z5849,Z1636,Z1636⟩,⟨Z2580,Z6836,Z2580,Z2580⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3311,(R (R Z7596 u85 85) u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1114,Z4530,Z1114,Z1114⟩,⟨(R u101 Z1902 101),(R Z6132 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2710 37),Z6932,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3614,Z7794,(R u91 Z546 91)⟩,⟨Z1348,Z4722,Z1348,Z1348⟩,⟨(R u44 Z2227 44),(R Z6556 u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2871,Z7051,Z2871,Z2871⟩⟩,⟨⟨Z739,Z3884,Z739,Z739⟩,⟨(R u14 Z1503 14),Z5442,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2415,Z6743,Z2415,Z2415⟩,⟨(R u121 Z2982 121),Z7263,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3252,Z7474,(R u65 Z31 65)⟩,⟨(R u91 Z964 91),Z4367,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5958,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2627,Z6854,Z2627,Z2627⟩⟩,⟨⟨(R u72 Z384 72),Z3372,(R Z7696 u98 98),(R u72 Z384 72)⟩,⟨Z1164,Z4606,Z1164,Z1164⟩,⟨(R u37 Z1973 37),Z6250,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2780,Z6956,Z2780,Z2780⟩⟩,⟨⟨Z596,Z3670,Z596,Z596⟩,⟨(R u91 Z1380 91),Z4951,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6606,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z2896,(R Z7128 u98 98),Z2896,Z2896⟩⟩,⟨⟨Z773,Z4096,Z773,Z773⟩,⟨(R u14 Z1519 14),Z5494,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u44 Z2441 44),Z6761,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3100,Z7303,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3273,(R Z7523 u98 98),(R u65 Z64 65)⟩,⟨(R Z1015 u24 24),Z4420,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u36 Z1822 36),Z5998,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2654,Z6878,Z2654,Z2654⟩⟩,⟨⟨Z406,Z3475,(R Z7739 u98 98),Z406⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4652,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R Z2058 u100 100),(R Z6362 u98 98),(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨Z2805,(R Z6992 u98 98),Z2805,Z2805⟩⟩,⟨⟨(R Z666 u78 78),Z3786,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u27 Z1399 27),Z5032,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2325,Z6694,Z2325,Z2325⟩,⟨(R u121 Z2932 121),Z7182,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z809,Z4224,Z809,Z809⟩,⟨(R Z1551 u78 78),Z5587,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2464,(R Z6780 u85 85),Z2464,Z2464⟩,⟨(R u121 Z3149 121),Z7349,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3293,Z7564,(R u65 Z129 65)⟩,⟨Z1039,Z4480,Z1039,Z1039⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6058,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2677,Z6913,Z2677,Z2677⟩⟩,⟨⟨Z499,Z3564,(R Z7764 u98 98),Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4682,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2168 u98 98),(R Z6441 u85 85),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2847,Z7013,Z2847,Z2847⟩⟩,⟨⟨(R u14 Z684 14),Z3858,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨Z1455,Z5383,Z1455,Z1455⟩,⟨(R Z2379 u78 78),Z6725,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u57 Z2948 57),(R Z7238 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z883,Z4272,Z883,Z883⟩,⟨(R u91 Z1590 91),Z5737,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2511,Z6801,Z2511,Z2511⟩,⟨Z3188,Z7375,Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R Z7449 u98 98),(R u65 Z19 65)⟩,⟨Z928,Z4334,Z928,Z928⟩,⟨(R u88 Z1646 88),Z5853,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2589,(R Z6840 u98 98),Z2589,Z2589⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3315,(R Z7608 u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨(R u88 Z1134 88),Z4540,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z1934 101),Z6154,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u101 Z2732 101),Z6938,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3619,Z7806,(R u91 Z555 91)⟩,⟨Z1353,Z4732,Z1353,Z1353⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6562 u98 98),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R Z2884 u24 24),(R Z7072 u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z754,Z4054,Z754,Z754⟩,⟨Z1507,Z5460,Z1507,Z1507⟩,⟨Z2420,Z6747,Z2420,Z2420⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7269,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3260,Z7482,Z35⟩,⟨(R u91 Z977 91),Z4380,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 Z1773 36),Z5966,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2641,Z6859,Z2641,Z2641⟩⟩,⟨⟨(R u72 Z388 72),Z3378,Z7706,(R u72 Z388 72)⟩,⟨(R u88 Z1182 88),Z4618,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u101 Z1987 101),Z6285,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2790,(R Z6963 u85 85),Z2790,Z2790⟩⟩,⟨⟨Z608,Z3696,Z608,Z608⟩,⟨(R u91 Z1384 91),Z4963,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2287 37),Z6614,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u88 Z2900 88),(R Z7133 u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z777,Z4108,Z777,Z777⟩,⟨Z1530,Z5503,Z1530,Z1530⟩,⟨Z2445,(R Z6766 u85 85),Z2445,Z2445⟩,⟨Z3105,Z7311,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z88,Z3277,(R Z7528 u98 98),Z88⟩,⟨(R u88 Z1021 88),Z4440,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6014,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2658,(R Z6891 u98 98),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z441 65),Z3509,(R Z7744 u98 98),(R u65 Z441 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4659,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u121 Z2106 121),Z6372,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2811,(R Z6997 u98 98),Z2811,Z2811⟩⟩,⟨⟨(R u14 Z672 14),Z3811,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u27 Z1403 27),Z5053,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2341,Z6704,Z2341,Z2341⟩,⟨(R u121 Z2936 121),Z7191,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z813,Z4230,Z813,Z813⟩,⟨(R u27 Z1558 27),Z5606,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2471,Z6785,Z2471,Z2471⟩,⟨Z3160,(R Z7357 u98 98),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3297,(R Z7580 u85 85),(R u36 Z161 36)⟩,⟨Z1065,Z4496,Z1065,Z1065⟩,⟨(R u101 Z1889 101),Z6066,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2684,Z6918,Z2684,Z2684⟩⟩,⟨⟨(R Z508 u78 78),Z3570,(R Z7768 u98 98),(R Z508 u78 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4690,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2181,Z6510,Z2181,Z2181⟩,⟨Z2855,Z7023,Z2855,Z2855⟩⟩,⟨⟨(R u14 Z688 14),Z3862,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1476,Z5404,Z1476,Z1476⟩,⟨Z2388,Z6729,Z2388,Z2388⟩,⟨(R u57 Z2953 57),Z7244,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z901,Z4286,Z901,Z901⟩,⟨(R u91 Z1597 91),Z5750,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2537,(R (R Z6808 u85 85) u98 98),Z2537,Z2537⟩,⟨Z3195,(R Z7401 u98 98),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3236,Z7453,(R u65 Z23 65)⟩,⟨Z932,Z4346,Z932,Z932⟩,⟨(R u88 Z1650 88),Z5865,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2593 u98 98),(R Z6845 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z322 u8 8),Z3325,(R Z7631 u85 85),(R Z322 u8 8)⟩,⟨Z1138,Z4548,Z1138,Z1138⟩,⟨(R u101 Z1941 101),Z6174,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2753,Z6943,Z2753,Z2753⟩⟩,⟨⟨Z565,Z3635,Z7813,Z565⟩,⟨Z1357,Z4930,Z1357,Z1357⟩,⟨(R u44 Z2235 44),Z6570,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2888,Z7094,Z2888,Z2888⟩⟩,⟨⟨Z763,Z4074,Z763,Z763⟩,⟨Z1511,Z5477,Z1511,Z1511⟩,⟨Z2432,(R Z6751 u85 85),Z2432,Z2432⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7279,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3265,(R Z7493 u85 85),(R u1 Z39 1)⟩,⟨Z985,Z4398,Z985,Z985⟩,⟨(R Z1812 u100 100),Z5974,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2646,Z6869,Z2646,Z2646⟩⟩,⟨⟨(R u72 Z392 72),Z3385,Z7711,(R u72 Z392 72)⟩,⟨(R Z1200 u85 85),Z4628,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1998 101),Z6314,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2796,(R Z6969 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R Z615 u108 108),Z3752,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1389 91),Z4993,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),Z6621,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u88 Z2904 88),Z7146,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨Z783,Z4120,Z783,Z783⟩,⟨Z1537,Z5537,Z1537,Z1537⟩,⟨Z2449,Z6771,Z2449,Z2449⟩,⟨(R u57 Z3118 57),(R (R Z7322 u85 85) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3281,Z7536,(R u1 Z99 1)⟩,⟨(R u88 Z1028 88),Z4452,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u36 Z1830 36),Z6022,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2662,Z6899,Z2662,Z2662⟩⟩,⟨⟨Z459,Z3517,(R Z7754 u98 98),Z459⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4668,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u44 Z2132 44),(R (R Z6410 u85 85) u98 98),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2824,Z7001,Z2824,Z2824⟩⟩,⟨⟨(R u14 Z676 14),Z3824,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u91 Z1423 91),Z5264,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2350 u38 38),Z6715,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2940 121),Z7197,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z823 72),Z4244,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u27 Z1565 27),Z5689,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2481,Z6790,Z2481,Z2481⟩,⟨Z3174,(R Z7361 u98 98),Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z181,Z3302,(R Z7587 u85 85),Z181⟩,⟨Z1095,Z4508,Z1095,Z1095⟩,⟨(R u101 Z1893 101),Z6080,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2694 u100 100),Z6923,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z512,Z3577,Z7773,Z512⟩,⟨Z1324,Z4704,Z1324,Z1324⟩,⟨(R Z2217 u108 108),(R Z6536 u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2859,Z7027,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z694 14),Z3873,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R Z1494 u85 85),Z5412,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2403,Z6733,Z2403,Z2403⟩,⟨(R u121 Z2974 121),(R Z7251 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z908,Z4296,Z908,Z908⟩,⟨Z1622,Z5805,Z1622,Z1622⟩,⟨Z2557,(R Z6814 u85 85),Z2557,Z2557⟩,⟨Z3199,Z7408,Z3199,Z3199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3204,Z7436,(R u1 Z5 1)⟩,⟨Z918,Z4312,Z918,Z918⟩,⟨(R Z1631 u24 24),Z5843,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2571,Z6833,Z2571,Z2571⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3308,(R (R Z7593 u85 85) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1104,Z4524,Z1104,Z1104⟩,⟨(R u101 Z1898 101),Z6093,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2699 u100 100),Z6929,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z534,Z3593,Z7788,Z534⟩,⟨Z1344,Z4716,Z1344,Z1344⟩,⟨(R u44 Z2224 44),(R Z6550 u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2865,Z7035,Z2865,Z2865⟩⟩,⟨⟨Z731,Z3881,Z731,Z731⟩,⟨Z1500,Z5432,Z1500,Z1500⟩,⟨Z2411,Z6739,Z2411,Z2411⟩,⟨(R u121 Z2979 121),Z7257,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3246,Z7465,(R u65 Z28 65)⟩,⟨(R u27 Z941 27),Z4360,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5946,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2621,Z6851,Z2621,Z2621⟩⟩,⟨⟨(R u72 Z335 72),Z3339,(R Z7693 u98 98),(R u72 Z335 72)⟩,⟨Z1148,Z4598,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z6210,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2776 u38 38),Z6951,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z586,Z3661,Z586,Z586⟩,⟨(R u27 Z1377 27),Z4941,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6593,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z2893,Z7120,Z2893,Z2893⟩⟩,⟨⟨Z770,Z4090,Z770,Z770⟩,⟨(R u14 Z1516 14),Z5491,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2438,Z6758,Z2438,Z2438⟩,⟨Z3093,(R Z7297 u98 98),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3270,Z7514,(R u1 Z45 1)⟩,⟨(R Z1012 u24 24),Z4412,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u36 Z1819 36),Z5994,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2651,Z6874,Z2651,Z2651⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3437,(R Z7736 u98 98),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u88 Z1232 88),Z4644,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6341,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2802,Z6986,Z2802,Z2802⟩⟩,⟨⟨Z656,Z3769,Z656,Z656⟩,⟨(R u27 Z1396 27),Z5026,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),Z6665,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2929 57),(R Z7178 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z796,Z4218,Z796,Z796⟩,⟨Z1548,Z5576,Z1548,Z1548⟩,⟨(R u44 Z2454 44),Z6777,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u121 Z3142 121),Z7344,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3288,Z7543,(R u65 Z125 65)⟩,⟨(R u88 Z1033 88),Z4468,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6044,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2667 36),Z6908,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z475,Z3536,(R Z7760 u98 98),Z475⟩,⟨(R u88 Z1249 88),Z4676,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6420 u85 85),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2837,Z7010,Z2837,Z2837⟩⟩,⟨⟨(R u14 Z681 14),Z3833,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u91 Z1429 91),Z5309,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2376,(R Z6721 u98 98),Z2376,Z2376⟩,⟨(R u121 Z2945 121),(R (R Z7217 u85 85) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4260,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5734,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2486 u108 108),Z6797,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3184,Z7371,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3208,(R Z7445 u98 98),(R u1 Z11 1)⟩,⟨Z925,Z4324,Z925,Z925⟩,⟨(R u88 Z1640 88),Z5850,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2582,Z6837,Z2582,Z2582⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3312,(R Z7597 u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1115,Z4532,Z1115,Z1115⟩,⟨(R u101 Z1903 101),Z6134,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 Z2714 37),(R Z6933 u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3615,Z7803,(R u91 Z548 91)⟩,⟨Z1350,Z4724,Z1350,Z1350⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6558 u98 98),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z2873,(R Z7058 u98 98),Z2873,Z2873⟩⟩,⟨⟨Z751,Z3886,Z751,Z751⟩,⟨Z1504,Z5443,Z1504,Z1504⟩,⟨Z2416,Z6744,Z2416,Z2416⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7266,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3257,Z7475,(R u65 Z32 65)⟩,⟨(R u91 Z970 91),Z4368,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u36 Z1726 36),Z5960,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2630,Z6855,Z2630,Z2630⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3373,Z7697,(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1173 u24 24),Z4608,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z1974 37),(R Z6254 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2784,Z6958,Z2784,Z2784⟩⟩,⟨⟨Z602,Z3689,Z602,Z602⟩,⟨(R u91 Z1381 91),Z4953,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,Z6608,Z2276,Z2276⟩,⟨Z2897,(R Z7129 u98 98),Z2897,Z2897⟩⟩,⟨⟨Z774,Z4098,Z774,Z774⟩,⟨(R u14 Z1520 14),Z5495,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u44 Z2442 44),Z6762,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3101 u108 108),Z7304,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3274,(R Z7525 u98 98),(R u65 Z66 65)⟩,⟨(R u88 Z1016 88),Z4424,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6000,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u36 Z2655 36),Z6879,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u1 Z417 1),Z3491,(R Z7740 u98 98),(R u1 Z417 1)⟩,⟨(R u88 Z1236 88),Z4656,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u121 Z2093 121),(R Z6364 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,(R Z6993 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R Z668 u78 78),Z3789,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u27 Z1400 27),Z5038,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,Z6698,Z2329,Z2329⟩,⟨(R u121 Z2933 121),Z7183,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z810,Z4226,Z810,Z810⟩,⟨(R Z1552 u78 78),Z5596,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2465,Z6782,Z2465,Z2465⟩,⟨(R u121 Z3150 121),(R Z7353 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3294,Z7565,(R u65 Z130 65)⟩,⟨Z1044,Z4488,Z1044,Z1044⟩,⟨(R u37 Z1880 37),Z6060,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2678,Z6914,Z2678,Z2678⟩⟩,⟨⟨Z501,Z3566,(R Z7765 u98 98),Z501⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4684,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6494 u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2850,Z7014,Z2850,Z2850⟩⟩,⟨⟨(R u14 Z685 14),Z3859,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨Z1468,Z5388,Z1468,Z1468⟩,⟨(R Z2380 u78 78),Z6726,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u57 Z2949 57),Z7239,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z894,Z4278,Z894,Z894⟩,⟨(R u91 Z1591 91),Z5747,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2516 121),Z6802,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3192,Z7376,Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3219,(R Z7450 u98 98),(R u65 Z20 65)⟩,⟨Z929,Z4336,Z929,Z929⟩,⟨(R u88 Z1647 88),Z5854,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2590 u98 98),(R Z6842 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R Z298 u78 78),Z3316,(R Z7609 u85 85),(R Z298 u78 78)⟩,⟨(R u88 Z1135 88),Z4542,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u101 Z1935 101),Z6158,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u101 Z2734 101),Z6940,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3620,Z7807,(R u91 Z557 91)⟩,⟨Z1354,Z4922,Z1354,Z1354⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6563 u98 98),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R Z2885 u24 24),Z7074,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z757,Z4063,Z757,Z757⟩,⟨(R u14 Z1508 14),Z5462,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2427,Z6748,Z2427,Z2427⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7270,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3262,(R Z7490 u85 85),(R u1 Z36 1)⟩,⟨(R u91 Z979 91),Z4388,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 Z1775 36),Z5967,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2642,Z6860,Z2642,Z2642⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3380,Z7708,(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1183 88),Z4620,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z1995 101),Z6308,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2791,(R Z6965 u85 85),Z2791,Z2791⟩⟩,⟨⟨Z612,Z3743,Z612,Z612⟩,⟨(R u91 Z1385 91),Z4964,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2290 37),Z6616,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u88 Z2901 88),(R Z7134 u98 98),(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨(R u14 Z778 14),Z4110,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨Z1531,Z5505,Z1531,Z1531⟩,⟨(R u44 Z2446 44),Z6768,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u57 Z3106 57),Z7312,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3278,(R Z7529 u98 98),(R u1 Z89 1)⟩,⟨(R u88 Z1022 88),Z4444,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6016,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u36 Z2659 36),Z6893,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R u65 Z443 65),Z3510,(R Z7745 u98 98),(R u65 Z443 65)⟩,⟨(R u88 Z1240 88),Z4660,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2112,Z6390,Z2112,Z2112⟩,⟨Z2813,(R Z6998 u98 98),Z2813,Z2813⟩⟩,⟨⟨(R u14 Z673 14),Z3813,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u27 Z1404 27),Z5056,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u14 Z2342 14),Z6706,(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨(R u121 Z2937 121),(R Z7192 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u72 Z820 72),Z4232,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u27 Z1559 27),Z5607,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2475,Z6787,Z2475,Z2475⟩,⟨Z3170,(R Z7358 u98 98),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3298,(R Z7582 u85 85),(R Z162 u8 8)⟩,⟨Z1066,Z4500,Z1066,Z1066⟩,⟨(R u101 Z1890 101),Z6070,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2686,(R Z6919 u85 85),Z2686,Z2686⟩⟩,⟨⟨Z509,Z3572,Z7770,Z509⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4692,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2207,Z6512,Z2207,Z2207⟩,⟨Z2856,Z7024,Z2856,Z2856⟩⟩,⟨⟨(R u14 Z689 14),Z3864,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1477,Z5405,Z1477,Z1477⟩,⟨Z2389,Z6730,Z2389,Z2389⟩,⟨(R u57 Z2955 57),Z7245,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z904,Z4288,Z904,Z904⟩,⟨(R u91 Z1598 91),Z5751,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,(R Z6809 u85 85),Z2541,Z2541⟩,⟨Z3196,Z7402,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3239,Z7455,(R u65 Z24 65)⟩,⟨Z933,Z4348,Z933,Z933⟩,⟨(R u88 Z1652 88),Z5869,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2594,(R Z6846 u98 98),Z2594,Z2594⟩⟩,⟨⟨(R Z323 u8 8),Z3326,(R Z7688 u98 98),(R Z323 u8 8)⟩,⟨Z1139,Z4550,Z1139,Z1139⟩,⟨Z1958,Z6190,Z1958,Z1958⟩,⟨Z2764,Z6944,Z2764,Z2764⟩⟩,⟨⟨Z576,Z3637,Z7815,Z576⟩,⟨Z1358,Z4933,Z1358,Z1358⟩,⟨(R u44 Z2236 44),Z6572,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u88 Z2889 88),(R (R Z7097 u85 85) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z764,Z4076,Z764,Z764⟩,⟨(R u14 Z1512 14),Z5479,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2434,Z6753,Z2434,Z2434⟩,⟨(R u44 Z3069 44),Z7280,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3266,(R Z7498 u85 85),(R u1 Z40 1)⟩,⟨Z989,Z4400,Z989,Z989⟩,⟨(R Z1813 u100 100),Z5976,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z6870,Z2647,Z2647⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z3386,Z7719,(R u88 (R u72 Z393 72) 88)⟩,⟨(R u88 Z1228 88),Z4632,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u101 Z1999 101),Z6318,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2797,(R Z6970 u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z616 u108 108),Z3754,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1390 91),Z4995,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),Z6622,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u88 Z2905 88),Z7148,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨Z784,Z4204,Z784,Z784⟩,⟨Z1539,Z5568,Z1539,Z1539⟩,⟨Z2450,Z6773,Z2450,Z2450⟩,⟨(R u121 Z3132 121),(R Z7324 u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3282,Z7537,(R u1 Z101 1)⟩,⟨Z1029,Z4456,Z1029,Z1029⟩,⟨(R u36 Z1831 36),Z6030,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2663 36),Z6901,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z462,Z3519,(R Z7755 u98 98),Z462⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4669,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2135,(R (R Z6412 u85 85) u98 98),Z2135,Z2135⟩,⟨Z2827,Z7003,Z2827,Z2827⟩⟩,⟨⟨(R u14 Z677 14),Z3825,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u91 Z1424 91),Z5294,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2356,Z6716,Z2356,Z2356⟩,⟨(R u121 Z2941 121),Z7198,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z826 u78 78),Z4248,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u27 Z1566 27),Z5704,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2482 u108 108),Z6791,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3180,Z7362,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3303,(R (R Z7588 u85 85) u98 98),(R u72 Z184 72)⟩,⟨Z1100,Z4510,Z1100,Z1100⟩,⟨(R u101 Z1894 101),Z6082,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2695,Z6924,Z2695,Z2695⟩⟩,⟨⟨(R u27 Z515 27),Z3578,Z7774,(R u27 Z515 27)⟩,⟨Z1328,Z4708,Z1328,Z1328⟩,⟨(R Z2219 u108 108),(R Z6538 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2860,Z7031,Z2860,Z2860⟩⟩,⟨⟨(R u14 Z695 14),Z3874,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨(R Z1495 u85 85),Z5414,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2404,Z6734,Z2404,Z2404⟩,⟨(R u121 Z2975 121),(R Z7252 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z909,Z4300,Z909,Z909⟩,⟨Z1625,Z5819,Z1625,Z1625⟩,⟨Z2560,(R Z6815 u85 85),Z2560,Z2560⟩,⟨Z3200,(R (R Z7413 u85 85) u98 98),Z3200,Z3200⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3205,Z7438,(R u1 Z6 1)⟩,⟨Z920,Z4316,Z920,Z920⟩,⟨(R u88 Z1634 88),Z5847,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2574,Z6834,Z2574,Z2574⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3309,(R (R Z7594 u85 85) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1105,Z4526,Z1105,Z1105⟩,⟨(R u101 Z1899 101),Z6094,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2700,Z6930,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z541 91),Z3595,Z7791,(R u91 Z541 91)⟩,⟨Z1345,Z4718,Z1345,Z1345⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z6552 u98 98),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2867,(R Z7043 u98 98),Z2867,Z2867⟩⟩,⟨⟨Z733,Z3882,Z733,Z733⟩,⟨Z1501,Z5436,Z1501,Z1501⟩,⟨Z2412,Z6740,Z2412,Z2412⟩,⟨(R u121 Z2980 121),Z7259,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3247,Z7466,(R u65 Z29 65)⟩,⟨(R u27 Z945 27),Z4364,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5954,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2623,Z6852,Z2623,Z2623⟩⟩,⟨⟨Z352,Z3341,(R Z7694 u98 98),Z352⟩,⟨Z1160,Z4600,Z1160,Z1160⟩,⟨(R u37 Z1971 37),Z6225,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2777 u38 38),Z6953,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z592,Z3663,Z592,Z592⟩,⟨(R u91 Z1378 91),Z4947,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6594,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u88 Z2894 88),Z7126,(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨Z771,Z4092,Z771,Z771⟩,⟨(R u14 Z1517 14),Z5492,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2439,Z6759,Z2439,Z2439⟩,⟨Z3096,Z7299,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3271,Z7519,(R u65 Z62 65)⟩,⟨Z1013,Z4416,Z1013,Z1013⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5995,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2652,Z6876,Z2652,Z2652⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3456,(R Z7737 u98 98),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4648,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u72 Z2046 72),Z6346,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2803,Z6988,Z2803,Z2803⟩⟩,⟨⟨Z660,Z3780,Z660,Z660⟩,⟨(R u27 Z1397 27),Z5027,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),Z6681,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2930 121),Z7179,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4220,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1549 u78 78),Z5578,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2455,Z6778,Z2455,Z2455⟩,⟨(R u121 Z3143 121),Z7345,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3291,Z7544,(R u65 Z126 65)⟩,⟨(R u88 Z1034 88),Z4472,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6046,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2674,Z6909,Z2674,Z2674⟩⟩,⟨⟨(R u14 Z478 14),Z3539,(R Z7761 u98 98),(R u14 Z478 14)⟩,⟨Z1254,Z4678,Z1254,Z1254⟩,⟨(R Z2166 u108 108),(R Z6434 u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2839,Z7011,Z2839,Z2839⟩⟩,⟨⟨(R u14 Z682 14),Z3835,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u91 Z1430 91),Z5320,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2377 u78 78),Z6722,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z2946,(R Z7219 u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z872 65),Z4264,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1585 91),Z5735,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2487 u108 108),Z6798,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3186,Z7373,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3209,(R Z7447 u98 98),(R u1 Z15 1)⟩,⟨Z926,Z4327,Z926,Z926⟩,⟨(R u88 Z1641 88),Z5851,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2585,Z6838,Z2585,Z2585⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3313,(R Z7602 u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1132 88),Z4536,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1904 101),Z6138,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u37 Z2716 37),Z6935,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3616,Z7804,(R u91 Z550 91)⟩,⟨Z1351,Z4726,Z1351,Z1351⟩,⟨(R u44 Z2229 44),(R Z6560 u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2876,Z7060,Z2876,Z2876⟩⟩,⟨⟨Z752,Z3891,Z752,Z752⟩,⟨Z1505,Z5452,Z1505,Z1505⟩,⟨Z2417,Z6745,Z2417,Z2417⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7267,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3258,Z7478,(R u65 Z33 65)⟩,⟨(R u91 Z971 91),Z4372,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1737 u38 38),Z5962,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2632,Z6857,Z2632,Z2632⟩⟩,⟨⟨(R u72 Z386 72),Z3375,Z7699,(R u72 Z386 72)⟩,⟨(R u88 Z1180 88),Z4612,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u101 Z1985 101),(R Z6256 u98 98),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2786,(R Z6960 u85 85),Z2786,Z2786⟩⟩,⟨⟨Z603,Z3690,Z603,Z603⟩,⟨(R u91 Z1382 91),Z4955,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),Z6610,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u88 Z2898 88),(R Z7131 u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z775,Z4100,Z775,Z775⟩,⟨Z1527,Z5496,Z1527,Z1527⟩,⟨Z2443,Z6764,Z2443,Z2443⟩,⟨(R Z3102 u108 108),Z7309,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3275,(R Z7526 u98 98),(R u65 Z67 65)⟩,⟨Z1018,Z4428,Z1018,Z1018⟩,⟨(R u36 Z1824 36),Z6006,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2656,Z6880,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z434 65),Z3495,(R Z7742 u98 98),(R u65 Z434 65)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z4657,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u121 Z2096 121),Z6366,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2808,(R Z6995 u98 98),Z2808,Z2808⟩⟩,⟨⟨(R Z669 u78 78),Z3792,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u27 Z1401 27),Z5041,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2335,Z6701,Z2335,Z2335⟩,⟨(R u121 Z2934 121),Z7184,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u72 Z811 72),Z4227,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1553,Z5599,Z1553,Z1553⟩,⟨Z2469,(R Z6783 u98 98),Z2469,Z2469⟩,⟨Z3155,(R Z7354 u98 98),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z139,Z3295,Z7566,Z139⟩,⟨Z1046,Z4490,Z1046,Z1046⟩,⟨(R u37 Z1885 37),(R Z6062 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2680,Z6915,Z2680,Z2680⟩⟩,⟨⟨(R Z506 u78 78),Z3568,(R Z7766 u98 98),(R Z506 u78 78)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4686,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2170,Z6502,Z2170,Z2170⟩,⟨Z2853,Z7015,Z2853,Z2853⟩⟩,⟨⟨(R u14 Z686 14),Z3860,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨Z1469,Z5401,Z1469,Z1469⟩,⟨(R Z2381 u78 78),Z6727,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u57 Z2950 57),Z7240,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z896,Z4280,Z896,Z896⟩,⟨(R u91 Z1592 91),Z5748,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2523 121),Z6803,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3193,Z7384,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3233,(R Z7451 u98 98),(R u65 Z21 65)⟩,⟨Z930,Z4343,Z930,Z930⟩,⟨Z1648,Z5857,Z1648,Z1648⟩,⟨(R Z2591 u98 98),(R Z6843 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z300,Z3317,(R Z7618 u85 85),Z300⟩,⟨(R u88 Z1136 88),Z4544,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1939 101),Z6161,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2738 101),Z6941,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3632,Z7811,(R u91 Z558 91)⟩,⟨Z1355,Z4928,Z1355,Z1355⟩,⟨(R u44 Z2233 44),(R Z6564 u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2886,(R Z7085 u98 98),Z2886,Z2886⟩⟩,⟨⟨Z760,Z4064,Z760,Z760⟩,⟨Z1509,Z5463,Z1509,Z1509⟩,⟨Z2429,Z6749,Z2429,Z2429⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7271,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3263,(R (R Z7491 u85 85) u98 98),(R u1 Z37 1)⟩,⟨(R u91 Z980 91),Z4392,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1791,Z5968,Z1791,Z1791⟩,⟨Z2644,Z6861,Z2644,Z2644⟩⟩,⟨⟨(R u72 Z390 72),Z3382,Z7709,(R u72 Z390 72)⟩,⟨(R u88 Z1184 88),Z4624,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u101 Z1996 101),(R Z6310 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2792,(R Z6966 u85 85),Z2792,Z2792⟩⟩,⟨⟨(R Z613 u108 108),Z3746,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1387 91),Z4980,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),Z6618,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2902,(R Z7135 u98 98),Z2902,Z2902⟩⟩,⟨⟨(R u14 Z780 14),Z4112,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨Z1533,Z5507,Z1533,Z1533⟩,⟨(R u44 Z2447 44),(R Z6769 u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u57 Z3111 57),Z7314,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3279,(R Z7530 u98 98),(R u1 Z90 1)⟩,⟨(R u88 Z1026 88),Z4446,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u36 Z1828 36),Z6018,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2660,Z6895,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z447 65),Z3512,(R Z7746 u98 98),(R u65 Z447 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4662,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2117,Z6394,Z2117,Z2117⟩,⟨Z2815,(R Z6999 u98 98),Z2815,Z2815⟩⟩,⟨⟨(R u14 Z674 14),Z3816,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u91 Z1421 91),Z5216,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u14 Z2345 14),Z6713,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨(R u121 Z2938 121),Z7194,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u72 Z821 72),Z4240,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u27 Z1560 27),Z5637,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2476,Z6788,Z2476,Z2476⟩,⟨Z3172,(R Z7359 u98 98),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3300,(R Z7585 u85 85),(R u72 Z172 72)⟩,⟨Z1067,Z4502,Z1067,Z1067⟩,⟨(R u101 Z1891 101),Z6072,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2688,Z6921,Z2688,Z2688⟩⟩,⟨⟨(R Z510 u78 78),Z3574,Z7771,(R Z510 u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4696,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2211,Z6525,Z2211,Z2211⟩,⟨Z2857,Z7025,Z2857,Z2857⟩⟩,⟨⟨(R u14 Z690 14),Z3866,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨Z1483,Z5408,Z1483,Z1483⟩,⟨Z2392,Z6731,Z2392,Z2392⟩,⟨(R u57 Z2956 57),(R Z7248 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z905,Z4290,Z905,Z905⟩,⟨Z1603,Z5752,Z1603,Z1603⟩,⟨Z2553,(R Z6810 u85 85),Z2553,Z2553⟩,⟨Z3197,Z7403,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3240,Z7462,(R u65 Z25 65)⟩,⟨Z934,Z4352,Z934,Z934⟩,⟨Z1655,Z5870,Z1655,Z1655⟩,⟨Z2600,(R Z6847 u98 98),Z2600,Z2600⟩⟩,⟨⟨(R Z324 u8 8),Z3327,(R Z7689 u98 98),(R Z324 u8 8)⟩,⟨Z1140,Z4552,Z1140,Z1140⟩,⟨(R u37 Z1960 37),(R Z6194 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2766,Z6945,Z2766,Z2766⟩⟩,⟨⟨(R u44 Z578 44),Z3639,Z7833,(R u44 Z578 44)⟩,⟨(R u27 Z1364 27),Z4934,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6582,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z2890,(R Z7099 u85 85),Z2890,Z2890⟩⟩,⟨⟨Z765,Z4078,Z765,Z765⟩,⟨Z1513,Z5484,Z1513,Z1513⟩,⟨Z2435,(R Z6754 u98 98),Z2435,Z2435⟩,⟨Z3074,Z7293,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3267,(R Z7500 u85 85),(R u1 Z41 1)⟩,⟨Z1005,Z4404,Z1005,Z1005⟩,⟨(R Z1814 u100 100),(R Z5990 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2648,Z6871,Z2648,Z2648⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3388,Z7721,(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 Z1229 88),Z4636,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z2000 101),Z6320,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2798,(R Z6982 u98 98),Z2798,Z2798⟩⟩,⟨⟨(R Z617 u108 108),Z3756,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1392 91),Z5003,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),Z6624,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2906,Z7149,Z2906,Z2906⟩⟩,⟨⟨Z787,Z4206,Z787,Z787⟩,⟨Z1541,Z5571,Z1541,Z1541⟩,⟨Z2451,Z6774,Z2451,Z2451⟩,⟨(R u121 Z3136 121),(R Z7326 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3283,Z7540,(R u65 Z116 65)⟩,⟨Z1030,Z4458,Z1030,Z1030⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6034,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u36 Z2664 36),Z6902,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u14 Z465 14),Z3521,(R Z7756 u98 98),(R u14 Z465 14)⟩,⟨(R u88 Z1245 88),Z4670,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2150,(R Z6414 u85 85),Z2150,Z2150⟩,⟨Z2829,Z7004,Z2829,Z2829⟩⟩,⟨⟨(R u14 Z678 14),Z3829,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u91 Z1426 91),Z5295,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2358,Z6717,Z2358,Z2358⟩,⟨(R u121 Z2942 121),(R Z7205 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z830,Z4250,Z830,Z830⟩,⟨(R u27 Z1570 27),Z5706,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2483 u108 108),(R Z6793 u85 85),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3181,Z7364,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3304,(R (R Z7589 u85 85) u98 98),(R Z191 u100 100)⟩,⟨Z1101,Z4512,Z1101,Z1101⟩,⟨(R u101 Z1895 101),Z6086,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2696 u100 100),Z6926,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u27 Z518 27),Z3579,Z7775,(R u27 Z518 27)⟩,⟨Z1329,Z4710,Z1329,Z1329⟩,⟨(R Z2220 u108 108),(R Z6540 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2861,Z7032,Z2861,Z2861⟩⟩,⟨⟨Z724,Z3875,Z724,Z724⟩,⟨Z1496,Z5425,Z1496,Z1496⟩,⟨Z2406,(R Z6735 u85 85),Z2406,Z2406⟩,⟨(R u121 Z2976 121),(R Z7253 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z911,Z4302,Z911,Z911⟩,⟨(R Z1627 u24 24),Z5824,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2563,(R Z6829 u98 98),Z2563,Z2563⟩,⟨Z3201,(R Z7415 u85 85),Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3206,Z7440,(R u1 Z7 1)⟩,⟨Z922,Z4318,Z922,Z922⟩,⟨Z1635,Z5848,Z1635,Z1635⟩,⟨Z2578,Z6835,Z2578,Z2578⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3310,(R (R Z7595 u85 85) u98 98),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1112,Z4528,Z1112,Z1112⟩,⟨(R u101 Z1901 101),(R Z6130 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2703 37),Z6931,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3613,Z7792,(R u91 Z544 91)⟩,⟨Z1347,Z4720,Z1347,Z1347⟩,⟨(R u44 Z2226 44),(R Z6554 u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2870,Z7045,Z2870,Z2870⟩⟩,⟨⟨Z735,Z3883,Z735,Z735⟩,⟨Z1502,Z5441,Z1502,Z1502⟩,⟨Z2414,Z6742,Z2414,Z2414⟩,⟨(R u121 Z2981 121),Z7261,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3251,Z7467,(R u65 Z30 65)⟩,⟨(R u27 Z954 27),Z4366,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5956,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2626,Z6853,Z2626,Z2626⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3353,(R Z7695 u98 98),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1162,Z4604,Z1162,Z1162⟩,⟨(R u37 Z1972 37),Z6234,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2778 u38 38),Z6955,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z593,Z3666,Z593,Z593⟩,⟨(R u91 Z1379 91),Z4949,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2242 44),Z6598,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u88 Z2895 88),Z7127,(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨Z772,Z4094,Z772,Z772⟩,⟨Z1518,Z5493,Z1518,Z1518⟩,⟨(R u44 Z2440 44),Z6760,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3099 u108 108),Z7301,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3272,(R Z7522 u98 98),(R u65 Z63 65)⟩,⟨(R Z1014 u24 24),Z4418,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u36 Z1821 36),Z5996,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2653 36),Z6877,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u72 Z401 72),Z3472,(R Z7738 u98 98),(R u72 Z401 72)⟩,⟨(R u88 Z1234 88),Z4650,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u72 Z2057 72),(R Z6350 u85 85),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2804,Z6990,Z2804,Z2804⟩⟩,⟨⟨(R Z665 u78 78),Z3784,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1398 27),Z5028,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),Z6690,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2931 121),Z7180,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4222,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1550 u78 78),Z5580,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2463,Z6779,Z2463,Z2463⟩,⟨(R u121 Z3144 121),Z7347,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3292,Z7552,(R u65 Z127 65)⟩,⟨Z1035,Z4478,Z1035,Z1035⟩,⟨(R u36 Z1837 36),(R Z6050 u85 85),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2675,Z6911,Z2675,Z2675⟩⟩,⟨⟨Z488,Z3563,(R Z7763 u98 98),Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4680,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6438 u85 85),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2841,Z7012,Z2841,Z2841⟩⟩,⟨⟨(R u14 Z683 14),Z3854,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨Z1447,Z5334,Z1447,Z1447⟩,⟨(R Z2378 u78 78),Z6723,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u57 Z2947 57),(R Z7226 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4268,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),Z5736,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),Z6800,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3187,Z7374,Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3210,(R Z7448 u98 98),(R u1 Z18 1)⟩,⟨Z927,Z4328,Z927,Z927⟩,⟨(R u88 Z1643 88),Z5852,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2588 u98 98),(R Z6839 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z247,Z3314,(R Z7606 u85 85),Z247⟩,⟨(R u88 Z1133 88),Z4538,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u101 Z1933 101),Z6140,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u101 Z2729 101),(R Z6936 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3617,Z7805,(R u91 Z554 91)⟩,⟨Z1352,Z4728,Z1352,Z1352⟩,⟨(R u44 Z2230 44),(R Z6561 u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z2881 u24 24),Z7071,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z753,Z3951,Z753,Z753⟩,⟨(R u14 Z1506 14),Z5458,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2418,Z6746,Z2418,Z2418⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7268,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3259,Z7481,(R u65 Z34 65)⟩,⟨(R u91 Z973 91),Z4376,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,Z5965,Z1765,Z1765⟩,⟨Z2639,Z6858,Z2639,Z2639⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3376,Z7703,(R u88 (R u72 Z387 72) 88)⟩,⟨(R u88 Z1181 88),Z4616,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z1986 101),Z6262,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2788,(R (R Z6961 u85 85) u98 98),Z2788,Z2788⟩⟩,⟨⟨Z605,Z3694,Z605,Z605⟩,⟨(R u91 Z1383 91),Z4962,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z6612,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2899,(R Z7132 u98 98),Z2899,Z2899⟩⟩,⟨⟨Z776,Z4106,Z776,Z776⟩,⟨Z1528,Z5498,Z1528,Z1528⟩,⟨Z2444,Z6765,Z2444,Z2444⟩,⟨(R Z3103 u108 108),(R Z7310 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3276,(R Z7527 u98 98),(R u65 Z69 65)⟩,⟨Z1019,Z4436,Z1019,Z1019⟩,⟨(R u36 Z1825 36),Z6008,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2657 36),Z6881,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u65 Z437 65),Z3508,(R Z7743 u98 98),(R u65 Z437 65)⟩,⟨(R u88 Z1238 88),Z4658,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u121 Z2102 121),Z6370,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2810,(R Z6996 u98 98),Z2810,Z2810⟩⟩,⟨⟨Z670,Z3810,Z670,Z670⟩,⟨(R u27 Z1402 27),Z5043,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u14 Z2339 14),Z6702,(R u14 Z2339 14),(R u14 Z2339 14)⟩,⟨(R u121 Z2935 121),Z7187,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u72 Z812 72),Z4228,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1554 27),Z5604,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2470,Z6784,Z2470,Z2470⟩,⟨Z3158,(R Z7356 u98 98),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z141,Z3296,(R (R Z7578 u85 85) u98 98),Z141⟩,⟨Z1053,Z4492,Z1053,Z1053⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6064 u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2682,Z6917,Z2682,Z2682⟩⟩,⟨⟨(R Z507 u78 78),Z3569,(R Z7767 u98 98),(R Z507 u78 78)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4688,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2175 44),Z6504,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2854,Z7022,Z2854,Z2854⟩⟩,⟨⟨(R u14 Z687 14),Z3861,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨Z1470,Z5403,Z1470,Z1470⟩,⟨Z2382,Z6728,Z2382,Z2382⟩,⟨(R u57 Z2952 57),Z7242,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z898,Z4284,Z898,Z898⟩,⟨(R u91 Z1596 91),Z5749,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),(R Z6807 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3194,(R Z7398 u85 85),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3234,(R Z7452 u98 98),(R u65 Z22 65)⟩,⟨Z931,Z4344,Z931,Z931⟩,⟨(R u88 Z1649 88),Z5863,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2592 u98 98),(R Z6844 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R Z321 u8 8),Z3321,(R Z7630 u85 85),(R Z321 u8 8)⟩,⟨(R u88 Z1137 88),Z4546,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u101 Z1940 101),Z6170,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2740 101),Z6942,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z560,Z3633,Z7812,Z560⟩,⟨Z1356,Z4929,Z1356,Z1356⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6566 u98 98),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z2887,Z7087,Z2887,Z2887⟩⟩,⟨⟨Z761,Z4072,Z761,Z761⟩,⟨(R u14 Z1510 14),Z5474,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2430,Z6750,Z2430,Z2430⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7278,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3264,(R Z7492 u85 85),(R u1 Z38 1)⟩,⟨(R u91 Z982 91),Z4396,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1808,Z5970,Z1808,Z1808⟩,⟨Z2645,Z6862,Z2645,Z2645⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3384,Z7710,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1193,Z4626,Z1193,Z1193⟩,⟨(R u101 Z1997 101),(R Z6312 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2794,(R Z6967 u85 85),Z2794,Z2794⟩⟩,⟨⟨(R Z614 u108 108),Z3750,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1388 91),Z4982,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),Z6620,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u88 Z2903 88),Z7137,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u14 Z781 14),Z4116,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨Z1535,Z5536,Z1535,Z1535⟩,⟨(R u44 Z2448 44),Z6770,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u57 Z3112 57),(R Z7321 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3280,Z7531,(R u1 Z91 1)⟩,⟨(R u88 Z1027 88),Z4448,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6021,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u36 Z2661 36),Z6897,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u65 Z450 65),Z3515,(R Z7747 u98 98),(R u65 Z450 65)⟩,⟨(R u88 Z1242 88),Z4664,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u44 Z2128 44),(R Z6408 u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2821,(R Z7000 u98 98),Z2821,Z2821⟩⟩,⟨⟨(R u14 Z675 14),Z3823,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u91 Z1422 91),Z5235,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u14 Z2348 14),Z6714,(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨(R u121 Z2939 121),Z7196,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z822,Z4242,Z822,Z822⟩,⟨(R u27 Z1564 27),Z5661,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2477,Z6789,Z2477,Z2477⟩,⟨Z3173,(R Z7360 u98 98),Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z175,Z3301,(R Z7586 u85 85),Z175⟩,⟨Z1068,Z4504,Z1068,Z1068⟩,⟨(R u101 Z1892 101),Z6078,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2691,(R Z6922 u98 98),Z2691,Z2691⟩⟩,⟨⟨(R Z511 u78 78),Z3575,Z7772,(R Z511 u78 78)⟩,⟨Z1307,Z4700,Z1307,Z1307⟩,⟨Z2214,(R Z6534 u98 98),Z2214,Z2214⟩,⟨Z2858,Z7026,Z2858,Z2858⟩⟩,⟨⟨(R u14 Z691 14),Z3868,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨Z1489,Z5409,Z1489,Z1489⟩,⟨Z2401,Z6732,Z2401,Z2401⟩,⟨(R u121 Z2973 121),(R Z7249 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z906,Z4292,Z906,Z906⟩,⟨Z1606,Z5796,Z1606,Z1606⟩,⟨Z2554,(R Z6812 u85 85),Z2554,Z2554⟩,⟨Z3198,Z7405,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3241,Z7463,(R u65 Z26 65)⟩,⟨Z935,Z4356,Z935,Z935⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5871,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2616,Z6848,Z2616,Z2616⟩⟩,⟨⟨Z326,Z3331,(R Z7691 u98 98),Z326⟩,⟨Z1141,Z4592,Z1141,Z1141⟩,⟨(R u37 Z1961 37),(R Z6196 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2768,Z6948,Z2768,Z2768⟩⟩,⟨⟨(R u44 Z580 44),Z3641,Z7836,(R u44 Z580 44)⟩,⟨(R u27 Z1371 27),Z4935,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6588,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z2891,(R Z7106 u85 85),Z2891,Z2891⟩⟩,⟨⟨Z766,Z4080,Z766,Z766⟩,⟨(R u14 Z1514 14),Z5488,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u44 Z2436 44),Z6755,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3089,(R Z7294 u85 85),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3268,(R Z7512 u98 98),(R u1 Z42 1)⟩,⟨(R Z1010 u24 24),Z4408,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1815 u100 100),(R Z5992 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2649,Z6872,Z2649,Z2649⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3390,(R Z7733 u98 98),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4638,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2011,Z6326,Z2011,Z2011⟩,⟨Z2800,Z6983,Z2800,Z2800⟩⟩,⟨⟨(R u14 Z621 14),Z3757,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u91 Z1393 91),Z5022,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),Z6626,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2914 57),Z7173,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z789 14),Z4210,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨Z1544,Z5572,Z1544,Z1544⟩,⟨(R u44 Z2452 44),Z6775,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u121 Z3137 121),(R Z7331 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3284,Z7541,(R u65 Z117 65)⟩,⟨Z1031,Z4460,Z1031,Z1031⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6038,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2665,Z6906,Z2665,Z2665⟩⟩,⟨⟨(R u14 Z471 14),Z3524,(R Z7757 u98 98),(R u14 Z471 14)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z4672,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2162,(R Z6418 u85 85),Z2162,Z2162⟩,⟨Z2830,Z7005,Z2830,Z2830⟩⟩,⟨⟨(R u14 Z679 14),Z3830,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u91 Z1427 91),Z5297,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2367,(R Z6718 u85 85),Z2367,Z2367⟩,⟨(R u121 Z2943 121),Z7207,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4252,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1571 27),Z5707,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2484 u108 108),Z6795,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3182,Z7366,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z194,Z3306,(R (R Z7591 u85 85) u98 98),Z194⟩,⟨Z1102,Z4518,Z1102,Z1102⟩,⟨(R u101 Z1896 101),Z6088,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2697 u100 100),Z6927,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u27 Z522 27),Z3589,Z7783,(R u27 Z522 27)⟩,⟨Z1330,Z4712,Z1330,Z1330⟩,⟨(R Z2221 u108 108),(R Z6546 u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2862,Z7033,Z2862,Z2862⟩⟩,⟨⟨Z726,Z3879,Z726,Z726⟩,⟨(R Z1498 u85 85),Z5428,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2407,Z6737,Z2407,Z2407⟩,⟨(R u121 Z2977 121),(R Z7254 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z913,Z4304,Z913,Z913⟩,⟨(R Z1628 u24 24),Z5839,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2565,Z6830,Z2565,Z2565⟩,⟨Z3202,(R Z7420 u85 85),Z3202,Z3202⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35941 ok35941)
