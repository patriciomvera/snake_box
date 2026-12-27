import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s25670 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264916051025648255006) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608610) (lf 87970057289736) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117661972979858) (lf 10335256602) (lf 117661972979858) (lf 117661972979858)) (lf 70926889590897)) (node (node (lf 1155085) (lf 9372062981116543303732) (lf 1155085) (lf 1155085)) (node (lf 15906250925) (lf 693631314737446924) (lf 15906250925) (lf 15906250925)) (node (lf 139103322218653) (lf 1153009474127904800) (lf 139103322218653) (lf 139103322218653)) (lf 3195173)) (node (node (lf 10671546503) (lf 9932529684) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 87965628104718) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255283307) (lf 770108) (lf 8255283307) (lf 8255283307)) (lf 3514795)) (node (node (lf 121506572230805) (lf 14764703795) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 8707583860102396117012) (lf 1581121) (lf 1581121)) (lf 16980549845) (lf 783720902826508332))) (node (node (node (lf 1335443) (lf 7084324435803647606824) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 8707655911099364409352) (lf 3154452519) (lf 3154452519)) (node (lf 14832803989) (lf 10335535130) (lf 14832803989) (lf 14832803989)) (lf 9482770504547611443392)) (node (node (lf 97316510998665) (lf 8855446071655795523656) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702695) (lf 8117360102938608271372) (lf 11879702695) (lf 11879702695)) (node (lf 69825364418591) (lf 882795694300626980) (lf 69825364418591) (lf 69825364418591)) (lf 3408183)) (node (node (lf 10268893321) (lf 135800424218656) (lf 10268893321) (lf 10268893321)) (node (lf 3825639449) (lf 882802288551657486) (lf 3825639449) (lf 3825639449)) (node (lf 131957302001836) (lf 1153029265337073732) (lf 131957302001836) (lf 131957302001836)) (lf 3211631)) (node (node (lf 52229017165839) (lf 17181892736) (lf 52229017165839) (lf 52229017165839)) (node (lf 1153027620231119024) (lf 81368558567444) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8523849851) (lf 1008922874427998292))) (node (node (node (lf 13221568645) (lf 7084360466799689891884) (lf 13221568645) (lf 13221568645)) (node (lf 10920724719606218145800) (lf 1062924286098456584) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14295834777) (lf 8707655924293503942688) (lf 14295834777) (lf 14295834777)) (lf 3260685)) (node (node (lf 10403094675) (lf 882780301741817864) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333661736) (lf 9396011020) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1843361) (lf 11811651632) (lf 1843361) (lf 1843361)) (lf 3260741)) (node (node (lf 85232590957989897410068490) (lf 1062946277069520944) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 67624059232283) (lf 6308806670) (lf 67624059232283) (lf 67624059232283)) (node (lf 62129856946225) (lf 17180917830) (lf 62129856946225) (lf 62129856946225)) (lf 3375485)) (node (node (lf 35736342749209) (lf 74771488423944) (lf 35736342749209) (lf 35736342749209)) (node (lf 125357748953220) (lf 990873288190951444) (lf 125357748953220) (lf 125357748953220)) (lf 114852675792889672658419772) (lf 7084261376612771282968))) (node (node (node (lf 91269532549255) (lf 9298185928430976794668) (lf 91269532549255) (lf 91269532549255)) (node (lf 12483674284) (lf 1152996279988371464) (lf 12483674284) (lf 12483674284)) (node (lf 6376087579) (lf 10737991712) (lf 6376087579) (lf 6376087579)) (lf 3408153)) (node (node (lf 99516339658901) (lf 16577036300) (lf 99516339658901) (lf 99516339658901)) (node (lf 417827) (lf 9932275726) (lf 417827) (lf 417827)) (node (lf 130307497681093) (lf 11811930160) (lf 130307497681093) (lf 130307497681093)) (lf 3342675)) (node (node (lf 51129237069837) (lf 13153894451) (lf 51129237069837) (lf 51129237069837)) (node (lf 95509714830349899516968988) (lf 6051225691885624573972) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 2023603) (lf 15838593132) (lf 2023603) (lf 2023603)) (lf 1026904287588679704)) (node (node (lf 8265006124671624773776) (lf 6051225685288554807304) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646729) (lf 87971265249306) (lf 1646729) (lf 1646729)) (lf 115457138711704186634747966) (lf 9371657643955939688476)))) (node (node (node (node (lf 286727) (lf 8265006123018195828766) (lf 286727) (lf 286727)) (node (lf 99517145063587) (lf 6493992579054663139336) (lf 99517145063587) (lf 99517145063587)) (node (lf 46734814781461) (lf 107762474844186) (lf 46734814781461) (lf 46734814781461)) (lf 70926621089889)) (node (node (lf 9887652997285959254020) (lf 8265096213702441074752) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 720652910220017676) (lf 97318390243469) (lf 97318390243469)) (node (lf 138553499295900) (lf 792723700679311396) (lf 138553499295900) (lf 138553499295900)) (lf 3326245)) (node (node (lf 18143619768341) (lf 84666422288410) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515671) (lf 1062937480237678606) (lf 1515671) (lf 1515671)) (node (lf 68726792478821) (lf 990899676335620164) (lf 68726792478821) (lf 68726792478821)) (lf 3457381)) (node (node (lf 121506840682637) (lf 135804450881628) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221944865) (lf 7231862348601457147924) (lf 35738221944865) (lf 35738221944865)) (lf 991351) (lf 1026915282704957484))) (node (node (node (lf 1409359877) (lf 9371720700947792756776) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 990866690986704904) (lf 15503515811) (lf 15503515811)) (node (lf 1761367) (lf 1062934181837635610) (lf 1761367) (lf 1761367)) (lf 3252619)) (node (node (lf 11879456909) (lf 9150666047623862812768) (lf 11879456909) (lf 11879456909)) (node (lf 26941189365801) (lf 882782497342455820) (lf 26941189365801) (lf 26941189365801)) (node (lf 1843297) (lf 11006427172) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 101715094446217) (lf 16577200160) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639529) (lf 1062946276330831886) (lf 8120639529) (lf 8120639529)) (node (lf 69826572574823) (lf 1062957271581818948) (lf 69826572574823) (lf 69826572574823)) (lf 3482023)) (node (node (lf 52228882882575) (lf 6493884492663606050824) (lf 52228882882575) (lf 52228882882575)) (node (lf 1153027619828400288) (lf 882786895523250196) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 17114833147) (lf 1026943870007279712))) (node (node (node (lf 11074183301) (lf 7379562415175108132908) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 120955406614536) (lf 101716168319113) (lf 101716168319113)) (node (lf 1117015867253227720) (lf 990879885126238240) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3211535)) (node (node (lf 1220629) (lf 990866692798906376) (lf 1220629) (lf 1220629)) (node (lf 132503030849681) (lf 9396142092) (lf 132503030849681) (lf 132503030849681)) (node (lf 6778806307) (lf 107763951239216) (lf 6778806307) (lf 6778806307)) (lf 3211591)) (node (node (lf 102265185861787) (lf 135802839924796) (lf 102265185861787) (lf 102265185861787)) (node (lf 16845856923) (lf 120952588042254) (lf 16845856923) (lf 16845856923)) (node (lf 17248952557) (lf 14764720220) (lf 17248952557) (lf 17248952557)) (lf 3383707)) (node (node (lf 53328528777241) (lf 5903624711100845686792) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504451858498) (lf 9445723839029763080212) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 139105067180253) (lf 8855193843688383250456))) (node (node (node (lf 9740205143286557491204) (lf 9372062976718496792620) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538393350181) (lf 990868890009583628) (lf 33538393350181) (lf 33538393350181)) (node (lf 1810525) (lf 990879885260718112) (lf 1810525) (lf 1810525)) (lf 3244315)) (node (node (lf 7822230218758660702340) (lf 4698038286) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466531) (lf 792718200033984526) (lf 1466531) (lf 1466531)) (node (lf 130307497435301) (lf 11812061232) (lf 130307497435301) (lf 130307497435301)) (lf 3539291)) (node (node (lf 51129505521685) (lf 107764152909892) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341871) (lf 8117261028144852451348) (lf 8523341871) (lf 8523341871)) (lf 1859763) (lf 1080949682140479516)) (node (node (lf 2617548835) (lf 693629114103578632) (lf 2617548835) (lf 2617548835)) (node (lf 1646737) (lf 90170288537626) (lf 1646737) (lf 1646737)) (lf 140754603131070) (lf 8265006121918684200988)))) (node (node (node (node (lf 286739) (lf 8855337962174994251806) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 90169080578056) (lf 125906229436549) (lf 125906229436549)) (node (lf 12544308438262509879316) (lf 990876586591436826) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 116061638510497148122693696)) (node (node (lf 94567664820356) (lf 9298167925027583557696) (lf 94567664820356) (lf 94567664820356)) (node (lf 1062946280693858444) (lf 720652912501719052) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 69825498701915) (lf 882795691481989156) (lf 69825498701915) (lf 69825498701915)) (lf 3178801)) (node (node (lf 31337759285257) (lf 12013748250) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466519) (lf 90163980304398) (lf 1466519) (lf 1466519)) (node (lf 13429734148749317144620) (lf 107759522070596) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3457383)) (node (node (lf 990879889489084556) (lf 15839158380) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 70922862469153) (lf 7231916391796985692180) (lf 70922862469153) (lf 70922862469153)) (lf 2040055) (lf 1080962876280012852))) (node (node (node (lf 2483134469) (lf 9371810772940340330536) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 882780300064096264) (lf 22542605918217) (lf 22542605918217)) (node (lf 135254360342678) (lf 738678306127511584) (lf 135254360342678) (lf 135254360342678)) (lf 3211529)) (node (node (lf 11879587985) (lf 9372063005305799114848) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446959) (lf 76973196410892) (lf 62126769446959) (lf 62126769446959)) (node (lf 70925010313249) (lf 990882085357715492) (lf 70925010313249) (lf 70925010313249)) (lf 3309885)) (node (node (lf 12416458905) (lf 11006828580) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 7382466574) (lf 16711622837) (lf 16711622837)) (node (lf 69826438324271) (lf 1062970465587003462) (lf 69826438324271) (lf 69826438324271)) (lf 3473779)) (node (node (lf 87971601793174) (lf 630578720930889736) (lf 87971601793174) (lf 87971601793174)) (node (lf 811075) (lf 8707745989688981749780) (lf 811075) (lf 811075)) (lf 68727732019293) (lf 1135030261064368224))) (node (node (node (lf 1006706695) (lf 8265042159511796252716) (lf 1006706695) (lf 1006706695)) (node (lf 792726454291169416) (lf 9127575560) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1117015867253129368) (lf 8117450185926272122912) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3326223)) (node (node (lf 46732801155093) (lf 12013600776) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607913) (lf 720657306387382286) (lf 132504104607913) (lf 132504104607913)) (node (lf 126459139874978) (lf 96763332050992) (lf 126459139874978) (lf 126459139874978)) (lf 3408201)) (node (node (lf 18143888236565) (lf 491571) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860085) (lf 770062) (lf 68723570860085) (lf 68723570860085)) (node (lf 140753663525040) (lf 140752253354076) (lf 140753663525040) (lf 140753663525040)) (lf 3309953)) (node (node (lf 10625756950164884652056) (lf 7231790284410349322248) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1646665) (lf 129752305074196) (lf 1646665) (lf 1646665)) (lf 1153060609606975724) (lf 8265006119719660945432))) (node (node (node (lf 7379382255801213173892) (lf 8265006131814288850990) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 6493920523659648335884) (lf 59927477755949) (lf 59927477755949)) (node (lf 68725987057693) (lf 10738188320) (lf 68725987057693) (lf 68725987057693)) (lf 3178785)) (node (node (lf 2080579607) (lf 2023438) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593337364) (lf 84668703784974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1062975421309026468) (lf 990899676335603772) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277149)) (node (node (lf 33537050976269) (lf 7986724934) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575583) (lf 6051252713483388846100) (lf 12953575583) (lf 12953575583)) (lf 8389566549) (lf 1008893187614048286)) (node (node (lf 15235063971) (lf 693629116787933192) (lf 15235063971) (lf 15235063971)) (node (lf 16175079569) (lf 8117360110635189665818) (lf 16175079569) (lf 16175079569)) (lf 70927023841377) (lf 8855446047466539712540)))) (node (node (node (node (lf 1204357) (lf 8855446048566051340318) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 792708305905909768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295916693) (lf 84669777887258) (lf 14295916693) (lf 14295916693)) (lf 141304224751857)) (node (node (lf 1215997189164187654) (lf 9298239982621621616704) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 61027123601455) (lf 7231862344203410636812) (lf 61027123601455) (lf 61027123601455)) (node (lf 69825498701855) (lf 90167335944228) (lf 69825498701855) (lf 69825498701855)) (lf 3375413)) (node (node (lf 88520954929301) (lf 882793495881351200) (lf 88520954929301) (lf 88520954929301)) (node (lf 1368215) (lf 11006148622) (lf 1368215) (lf 1368215)) (node (lf 139104396091621) (lf 990899677543759940) (lf 139104396091621) (lf 139104396091621)) (lf 3260781)) (node (node (lf 52229017165851) (lf 974958) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115288670369) (lf 96766955749396) (lf 106115288670369) (lf 106115288670369)) (lf 2039929) (lf 1135012668878323776))) (node (node (node (lf 4630814725) (lf 9150666016837537234984) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 9445615746041636225032) (lf 31338833158153) (lf 31338833158153)) (node (lf 16711868617) (lf 792721500045443104) (lf 16711868617) (lf 16711868617)) (lf 3326217)) (node (node (lf 1812111379) (lf 792708309194244104) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446953) (lf 1152998479011299340) (lf 62126769446953) (lf 62126769446953)) (node (lf 17248821469) (lf 11006754852) (lf 17248821469) (lf 17248821469)) (lf 3547567)) (node (node (lf 50029859676187) (lf 11811577904) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622825) (lf 1062957271447273486) (lf 16711622825) (lf 16711622825)) (node (lf 13503584177088541573166) (lf 129749620604998) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3449251)) (node (node (lf 1318945) (lf 666607512983814152) (lf 1318945) (lf 1318945)) (node (lf 11953940559313576148996) (lf 81370169262100) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 70926889361469) (lf 1144052853481914492))) (node (node (node (lf 4764852231) (lf 9150593961442522431532) (lf 4764852231) (lf 4764852231)) (node (lf 12550774947) (lf 9127706632) (lf 12550774947) (lf 12550774947)) (node (lf 8255152219) (lf 882793495277371424) (lf 8255152219) (lf 8255152219)) (lf 3227925)) (node (node (lf 83418980840616371454885892) (lf 1112477078286237708) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8855301943827497287824) (lf 882786895388639246) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 64328745918533) (lf 990888681353740336) (lf 64328745918533) (lf 64328745918533)) (lf 3244363)) (node (node (lf 15944730714125) (lf 107756837699635) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570745373) (lf 901134) (lf 68723570745373) (lf 68723570745373)) (node (lf 2007267) (lf 901214) (lf 2007267) (lf 2007267)) (lf 1008905279020490804)) (node (node (lf 10625756967207516209176) (lf 81372987424776) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 180324806475784) (lf 1153002877058138132) (lf 180324806475784) (lf 180324806475784)) (lf 1153060609204256988) (lf 7895918118056491204636))) (node (node (node (lf 7379454317793767399556) (lf 8855401024664405458996) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 5903651734897633214476) (lf 59926403915789) (lf 59926403915789)) (node (lf 12839492374438441861148) (lf 129753110380576) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3359011)) (node (node (lf 10671562903) (lf 882786898811584532) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319140) (lf 738678302235164686) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 13208400238163494748198) (lf 573500) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3211615)) (node (node (lf 88521223397525) (lf 974918) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325179) (lf 720657308937617428) (lf 17114325179) (lf 17114325179)) (lf 16980582645) (lf 810740301567524904)) (node (node (lf 29139809902627) (lf 7231844327605877866504) (lf 29139809902627) (lf 29139809902627)) (node (lf 5704933395) (lf 792718204194914330) (lf 5704933395) (lf 5704933395)) (lf 70927023808577) (lf 9372026939125384740892))))) (node (node (node (node (node (lf 155653) (lf 8412490003615593103390) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 8707583853505326350344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1744981) (lf 84669777805338) (lf 1744981) (lf 1744981)) (lf 70926889590849)) (node (node (lf 1206980094170578948) (lf 8855401027962940342330) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11611185293) (lf 84671790792716) (lf 11611185293) (lf 11611185293)) (node (lf 139103053717661) (lf 7231916400593078714404) (lf 139103053717661) (lf 139103053717661)) (lf 3227941)) (node (node (lf 14429708439) (lf 12013699092) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 990879885126008846) (lf 1515699) (lf 1515699)) (node (lf 7449960547) (lf 15838576700) (lf 7449960547) (lf 7449960547)) (lf 3342691)) (node (node (lf 121506572230797) (lf 14764925020) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356162593) (lf 720657311621971988) (lf 35738356162593) (lf 35738356162593)) (lf 16980549813) (lf 810742500590780460))) (node (node (node (lf 89070240841860) (lf 8264916056523206393896) (lf 89070240841860) (lf 89070240841860)) (node (lf 6912548903) (lf 792708308590264328) (lf 6912548903) (lf 6912548903)) (node (lf 16443416773) (lf 84669778083866) (lf 16443416773) (lf 16443416773)) (lf 9482761497348356702400)) (node (node (lf 9731940489) (lf 9371954905720602493000) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 792710506539778060) (lf 12819243183) (lf 12819243183)) (node (lf 12913288357932669026390) (lf 9445615761434799013924) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3424567)) (node (node (lf 88520954912905) (lf 10737836064) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543145) (lf 96761721257998) (lf 4362543145) (lf 4362543145)) (node (lf 138554573168812) (lf 129755526299716) (lf 138554573168812) (lf 138554573168812)) (lf 3285391)) (node (node (lf 52231030448159) (lf 5460866824533992112136) (lf 52231030448159) (lf 52231030448159)) (node (lf 1153027620231119008) (lf 990873288056471572) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 8389615707) (lf 1135023663994601556))) (node (node (node (lf 10000375941) (lf 7379508371979579588652) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 74774173237256) (lf 92919941079177) (lf 92919941079177)) (node (lf 16711852185) (lf 792721502729797664) (lf 16711852185) (lf 16711852185)) (lf 3293453)) (node (node (lf 14161191059) (lf 74771488727048) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783081) (lf 76973196689420) (lf 106114751783081) (lf 106114751783081)) (node (lf 17248821409) (lf 882802288686039088) (lf 17248821409) (lf 17248821409)) (lf 3293509)) (node (node (lf 102815008792731) (lf 1112518862144634928) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624193450011) (lf 573454) (lf 67624193450011) (lf 67624193450011)) (node (lf 70926084202545) (lf 129749754937414) (lf 70926084202545) (lf 70926084202545)) (lf 3391869)) (node (node (lf 53328528793625) (lf 74773099036680) (lf 53328528793625) (lf 53328528793625)) (node (lf 1026937276696404100) (lf 120956211920916) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 114852675792889672658288700) (lf 8264852997332330070040))) (node (node (node (lf 1122313) (lf 9371972904725949218860) (lf 1122313) (lf 1122313)) (node (lf 12483657890) (lf 720652908340822028) (lf 12483657890) (lf 12483657890)) (node (lf 6107586587) (lf 1062937480237989920) (lf 6107586587) (lf 6107586587)) (lf 3522841)) (node (node (lf 6641530511650192507012) (lf 90163376324622) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 417811) (lf 1062930883167813646) (lf 417811) (lf 417811)) (node (lf 130307497681061) (lf 1062946276331208752) (lf 130307497681061) (lf 130307497681061)) (lf 3391829)) (node (node (lf 51131384569883) (lf 13154803780) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592303) (lf 6493947549655459119124) (lf 4362592303) (lf 4362592303)) (node (lf 2056419) (lf 140753327095916) (lf 2056419) (lf 2056419)) (lf 756690508969213980)) (node (node (lf 8265006124671624741008) (lf 6493947543058389352456) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 876635) (lf 6493992588950267789338) (lf 876635) (lf 876635)) (lf 115457138711704186634616894) (lf 8412471988117571960860)))) (node (node (node (node (lf 548871) (lf 8855301933377975222302) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 738665109706276872) (lf 99517413531813) (lf 99517413531813)) (node (lf 64327672045637) (lf 8707745992987516633114) (lf 64327672045637) (lf 64327672045637)) (lf 70926621089857)) (node (node (lf 95118293082253) (lf 8855401031261475225664) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 7231844329804901122060) (lf 130304007577765) (lf 130304007577765)) (node (lf 138553297895580) (lf 96768029491236) (lf 138553297895580) (lf 138553297895580)) (lf 3375401)) (node (node (lf 18143619768329) (lf 990876586591281178) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023609) (lf 87968312459278) (lf 2023609) (lf 2023609)) (node (lf 62129722662957) (lf 107758448328772) (lf 62129722662957) (lf 62129722662957)) (lf 3359079)) (node (node (lf 121506572181645) (lf 1466462) (lf 121506572181645) (lf 121506572181645)) (node (lf 70922862567473) (lf 8117306064141126238228) (lf 70922862567473) (lf 70922862567473)) (lf 1040503) (lf 1080958478233501740))) (node (node (node (lf 2483101701) (lf 8265006128515753967656) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 9127297032) (lf 11745419399) (lf 11745419399)) (node (lf 52232641470535) (lf 6493992592248802672672) (lf 52232641470535) (lf 52232641470535)) (lf 3547567)) (node (node (lf 97317584773257) (lf 9298240000213807661152) (lf 97317584773257) (lf 97317584773257)) (node (lf 62125695688749) (lf 76970512056332) (lf 62125695688749) (lf 62125695688749)) (node (lf 70925010329693) (lf 1062939679261245476) (lf 70925010329693) (lf 70925010329693)) (lf 3522875)) (node (node (lf 10268876937) (lf 135800692654116) (lf 10268876937) (lf 10268876937)) (node (lf 12953526453) (lf 107756703416334) (lf 12953526453) (lf 12953526453)) (node (lf 62129856897071) (lf 1153029265337204804) (lf 62129856897071) (lf 62129856897071)) (lf 3539313)) (node (node (lf 52231030431759) (lf 630578718649188360) (lf 52231030431759) (lf 52231030431759)) (node (lf 565315) (lf 8117450179329202356244) (lf 565315) (lf 565315)) (lf 16980598971) (lf 1035951069262037088))) (node (node (node (lf 13221666949) (lf 8412580083304722071596) (lf 13221666949) (lf 13221666949)) (node (lf 101716705222793) (lf 8707854069482969071624) (lf 101716705222793) (lf 101716705222793)) (node (lf 1008923978503880856) (lf 10737909792) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3244303)) (node (node (lf 46730922074131) (lf 74773099339784) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751766697) (lf 140746884644876) (lf 106114751766697) (lf 106114751766697)) (node (lf 106993846205060452603936802) (lf 8707746005082144538672) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3227975)) (node (node (lf 102265051635858) (lf 120952453562419) (lf 102265051635858) (lf 102265051635858)) (node (lf 1126004372998078618) (lf 14764703758) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141303419347121) (lf 120953661800540) (lf 141303419347121) (lf 141303419347121)) (lf 3441023)) (node (node (lf 53330676293661) (lf 6051198663690790535176) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027664485213765386246) (lf 9932881940) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 141304224719085) (lf 9371702677753190219800))) (node (node (node (lf 9740205152082650513412) (lf 7896017207143898185774) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 9395355660) (lf 26941055082509) (lf 26941055082509)) (node (lf 68725987057755) (lf 120957017227296) (lf 68725987057755) (lf 68725987057755)) (lf 3277083)) (node (node (lf 7822230220957683957892) (lf 417806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466515) (lf 84666422083598) (lf 1466515) (lf 1466515)) (node (lf 134705543946405) (lf 140749300564016) (lf 134705543946405) (lf 134705543946405)) (lf 3178845)) (node (node (lf 33537319477261) (lf 120952453644339) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341855) (lf 693635712783958036) (lf 8523341855) (lf 8523341855)) (lf 9224480056518695862450) (lf 1134992877669023772)) (node (node (lf 6644080675) (lf 693629115714191368) (lf 6644080675) (lf 6644080675)) (node (lf 1843345) (lf 738675008666370074) (lf 1843345) (lf 1843345)) (lf 140204511772862) (lf 8855301932278463594524)))) (node (node (node (node (lf 548883) (lf 8855401012569777553438) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 738665113061720072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12544308434414017740820) (lf 84668704145434) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 116061638510494949099438144)) (node (node (lf 94568470151309) (lf 9371954901322555981888) (lf 94568470151309) (lf 94568470151309)) (node (lf 1433647) (lf 87970325725196) (lf 1433647) (lf 1433647)) (node (lf 53332690034719) (lf 90164651589668) (lf 53332690034719) (lf 53332690034719)) (lf 3211569)) (node (node (lf 10330428900450345598996) (lf 792721503333777440) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564839) (lf 882795691481792526) (lf 1564839) (lf 1564839)) (node (lf 13429788193594314407980) (lf 990899676470018116) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178861)) (node (node (lf 990879889489035404) (lf 15838666860) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96718788228421268288241696) (lf 792714902975676436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2089207) (lf 1135006071808557108))) (node (node (node (lf 4630618117) (lf 8855446054063609479208) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 107761266884616) (lf 26940786663433) (lf 26940786663433)) (node (lf 16711868629) (lf 90170691190816) (lf 16711868629) (lf 16711868629)) (lf 3227913)) (node (node (lf 792721505079361672) (lf 9372063014101892137072) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35737416605737) (lf 107761535320076) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843421) (lf 11006623780) (lf 1843421) (lf 1843421)) (lf 3326269)) (node (node (lf 12416393353) (lf 16577232932) (lf 12416393353) (lf 12416393353)) (node (lf 12953526441) (lf 107756837699598) (lf 12953526441) (lf 12953526441)) (node (lf 69826438291503) (lf 120953661784134) (lf 69826438291503) (lf 69826438291503)) (lf 3506547)) (node (node (lf 104464343359642) (lf 76974940848136) (lf 104464343359642) (lf 104464343359642)) (node (lf 1613893) (lf 882786898207604756) (lf 1613893) (lf 1613893)) (lf 68727732019261) (lf 1144037460319125600))) (node (node (node (lf 4764803079) (lf 8855337969871575646252) (lf 4764803079) (lf 4764803079)) (node (lf 828759099802173576) (lf 1062924286098653192) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1117015867118911640) (lf 882793494203629600) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3358995)) (node (node (lf 83417800140907063963435012) (lf 9127780360) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7084346957107568115856) (lf 738671705165299726) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1876069) (lf 11811733552) (lf 1876069) (lf 1876069)) (lf 3457353)) (node (node (lf 18143888236557) (lf 1466428) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221912093) (lf 7382745102) (lf 35738221912093) (lf 35738221912093)) (node (lf 111830139851395718072385586) (lf 1062970465721352284) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 123154966773827)) (node (node (lf 87046201075363972919820312) (lf 666607516339306504) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 40136939708425) (lf 9933013012) (lf 40136939708425) (lf 40136939708425)) (lf 1153060609606975708) (lf 8855301930079440338968))) (node (node (node (lf 7379454313395251101828) (lf 8855446057362144362542) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416781) (lf 666609716973174796) (lf 59926672416781) (lf 59926672416781)) (node (lf 68725718556701) (lf 1062937480238186528) (lf 68725718556701) (lf 68725718556701)) (lf 3211553)) (node (node (lf 5838675991) (lf 7986855950) (lf 5838675991) (lf 5838675991)) (node (lf 93091568007182266614972436) (lf 10334978062) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1099004218327990436) (lf 13153894460) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3293533)) (node (node (lf 51129237020685) (lf 16576659526) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114341567) (lf 6493974571253223391252) (lf 17114341567) (lf 17114341567)) (lf 8389566517) (lf 1026907586123563038)) (node (node (lf 1368227) (lf 6051252706886319079432) (lf 1368227) (lf 1368227)) (node (lf 131956429357200) (lf 792718203121172506) (lf 131956429357200) (lf 131956429357200)) (lf 70927023841345) (lf 9150593952646429409308)))) (node (node (node (node (lf 1335429) (lf 9371954882630858309662) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 8117360100739585015816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510330785941) (lf 120956614574106) (lf 121510330785941) (lf 121510330785941)) (lf 141303956250817)) (node (node (lf 1215997190170861578) (lf 9372026958916594040896) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 61026184060943) (lf 90169349013516) (lf 61026184060943) (lf 61026184060943)) (node (lf 69825364451415) (lf 8117450188125295378468) (lf 69825364451415) (lf 69825364451415)) (lf 3391797)) (node (node (lf 84122774184073) (lf 990879885126164512) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023591) (lf 1062939679260966926) (lf 2023591) (lf 2023591)) (node (lf 132507057823917) (lf 9445723865418042146884) (lf 132507057823917) (lf 132507057823917)) (lf 3309933)) (node (node (lf 18144022421519) (lf 17180917811) (lf 18144022421519) (lf 18144022421519)) (node (lf 141300197695649) (lf 8707655917696434176020) (lf 141300197695649) (lf 141300197695649)) (lf 1693419988264583224) (lf 1144019868133081152))) (node (node (node (lf 9463472261) (lf 9372026945722454507560) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061833) (lf 990866690986786824) (lf 31339370061833) (lf 31339370061833)) (node (lf 15101239497) (lf 8117360113933724549152) (lf 15101239497) (lf 15101239497)) (lf 3178765)) (node (node (lf 5570207763) (lf 1112485874110955528) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681343016) (lf 990868890144440332) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101304993) (lf 140748495257636) (lf 15101304993) (lf 15101304993)) (lf 3178821)) (node (node (lf 85232590831888008332066826) (lf 12013928496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 107759522054158) (lf 16711622809) (lf 16711622809)) (node (lf 13503584177088541540398) (lf 7382745158) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3473785)) (node (node (lf 18144022470681) (lf 738665108095483912) (lf 18144022470681) (lf 18144022470681)) (node (lf 11953940565910645915652) (lf 9932685332) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727329366109) (lf 5829873772398985314328))) (node (node (node (lf 4764917767) (lf 9371954890327439704108) (lf 4764917767) (lf 4764917767)) (node (lf 12550791331) (lf 140746616209416) (lf 12550791331) (lf 12550791331)) (node (lf 6241869851) (lf 9445615759235775758368) (lf 6241869851) (lf 6241869851)) (lf 3277077)) (node (node (lf 83418980840616371656237060) (lf 135799081762828) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8855301943827363070096) (lf 81368558239758) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 59930162274341) (lf 120958090969136) (lf 59930162274341) (lf 59930162274341)) (lf 3260747)) (node (node (lf 33537051025429) (lf 107760126050372) (lf 33537051025429) (lf 33537051025429)) (node (lf 95507501207548606221221916) (lf 17180917774) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 2007251) (lf 17180917854) (lf 2007251) (lf 2007251)) (lf 1008916274136809539)) (node (node (lf 88521223381137) (lf 8707529810309797806088) (lf 88521223381137) (lf 88521223381137)) (node (lf 1646789) (lf 720660606801412122) (lf 1646789) (lf 1646789)) (lf 2089087) (lf 8264852999531353325596))) (node (node (node (lf 106507) (lf 9150593965840568942644) (lf 106507) (lf 106507)) (node (lf 59927477723149) (lf 6493947545257412608012) (lf 59927477723149) (lf 59927477723149)) (node (lf 12839492372788973043740) (lf 10738319392) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3391779)) (node (node (lf 14429659287) (lf 1112496870032703508) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296319124) (lf 792721498568917006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16510673122) (lf 7382548540) (lf 16510673122) (lf 16510673122)) (lf 3277151)) (node (node (lf 88521223397517) (lf 2023494) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819226783) (lf 8117288049742616723476) (lf 12819226783) (lf 12819226783)) (lf 16712114389) (lf 864783497096069160)) (node (node (lf 55528088969251) (lf 720650711867850760) (lf 55528088969251) (lf 55528088969251)) (node (lf 102157552558725185994768402) (lf 882790193923850266) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 70927023743073) (lf 9372062967922403770396))))) (node (node (node (node (node (lf 286725) (lf 8264925058224903012382) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 720650714552205320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 51132995625029) (lf 8117450182627737239578) (lf 51132995625029) (lf 51132995625029)) (lf 70926889525345)) (node (node (lf 1206988890263601156) (lf 8855446063959214129210) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906218149) (lf 693631315811188748) (lf 15906218149) (lf 15906218149)) (node (lf 138553499295956) (lf 792723699068698660) (lf 138553499295956) (lf 138553499295956)) (lf 3260709)) (node (node (lf 14429642887) (lf 9933086740) (lf 14429642887) (lf 14429642887)) (node (lf 1564857) (lf 87967238717454) (lf 1564857) (lf 1564857)) (node (lf 8255299691) (lf 901180) (lf 8255299691) (lf 8255299691)) (lf 3375461)) (node (node (lf 88521223348365) (lf 16577691740) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222010417) (lf 6493992585651732906004) (lf 35738222010417) (lf 35738222010417)) (lf 16443547829) (lf 864785696119324716))) (node (node (node (lf 1089541) (lf 8412490009113151242280) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 882780298319200264) (lf 11745435815) (lf 11745435815)) (node (lf 14295802005) (lf 129752707727386) (lf 14295802005) (lf 14295802005)) (lf 3162371)) (node (node (lf 97317584773261) (lf 8855446079352376918102) (lf 97317584773261) (lf 97317584773261)) (node (lf 104465417232550) (lf 96766418878476) (lf 104465417232550) (lf 104465417232550)) (node (lf 12913153249393756520478) (lf 990882084149575716) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3473719)) (node (node (lf 101715631349909) (lf 12013797408) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543129) (lf 96763331870734) (lf 4362543129) (lf 4362543129)) (node (lf 138554371768492) (lf 13154238532) (lf 138554371768492) (lf 138554371768492)) (lf 3309935)) (node (node (lf 34636696870927) (lf 5682227753418909384712) (lf 34636696870927) (lf 34636696870927)) (node (lf 1153027620231053472) (lf 9932603412) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 8389615675) (lf 1008923973939626070))) (node (node (node (lf 11074117765) (lf 8264952087519248678956) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 1152996279988043784) (lf 97318121824393) (lf 97318121824393)) (node (lf 16711950537) (lf 882793492458733600) (lf 16711950537) (lf 16711950537)) (lf 3326221)) (node (node (lf 10403111059) (lf 74774777217032) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 1152998479011495948) (lf 132503030849705) (lf 132503030849705)) (node (lf 17248821409) (lf 8117450194722365145136) (lf 17248821409) (lf 17248821409)) (lf 3342661)) (node (node (lf 837756402579759250) (lf 96765010100272) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11585104751532957909018) (lf 129749620408334) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70926084186161) (lf 1153051255569743942) (lf 70926084186161) (lf 70926084186161)) (lf 3416479)) (node (node (lf 53330676293663) (lf 9126920200) (lf 53330676293663) (lf 53330676293663)) (node (lf 125358554259588) (lf 8707854076080038838292) (lf 125358554259588) (lf 125358554259588)) (lf 141304224768237) (lf 8855148807692109463576))) (node (node (node (lf 40134926082057) (lf 9150666019036560490540) (lf 40134926082057) (lf 40134926082057)) (node (lf 12483674274) (lf 76969840590860) (lf 12483674274) (lf 12483674274)) (node (lf 8255135771) (lf 87968312770592) (lf 8255135771) (lf 8255135771)) (lf 3162395)) (node (node (lf 7822122132367603810436) (lf 107756703342606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482931) (lf 81371242594318) (lf 1482931) (lf 1482931)) (node (lf 125909316706469) (lf 96764405989424) (lf 125909316706469) (lf 125909316706469)) (lf 3490133)) (node (node (lf 18143888187405) (lf 13154312260) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523358271) (lf 693635710502256660) (lf 8523358271) (lf 8523358271)) (node (lf 2056371) (lf 17180917870) (lf 2056371) (lf 2056371)) (lf 810733704497758236)) (node (node (lf 8265006124671490523280) (lf 693629113432489992) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1486246157188874250) (lf 8117306067439661121562) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 140754603163894) (lf 7379472334386467536924)))) (node (node (node (node (lf 155659) (lf 9298023791147809767454) (lf 155659) (lf 155659)) (node (lf 125906229469349) (lf 738665110377365512) (lf 125906229469349) (lf 125906229469349)) (node (lf 51132995510293) (lf 882790196742488090) (lf 51132995510293) (lf 51132995510293)) (lf 70926620958785)) (node (node (lf 774704907479523460) (lf 8855446067257749012544) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130304007577741) (lf 720652910891106316) (lf 130304007577741) (lf 130304007577741)) (node (lf 1135030266232471708) (lf 8707655926492527198244) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3408169)) (node (node (lf 18143619751945) (lf 990876588403556378) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564851) (lf 1153009474127265806) (lf 1564851) (lf 1564851)) (node (lf 68726792429613) (lf 13153910852) (lf 68726792429613) (lf 68726792429613)) (lf 3408231)) (node (node (lf 720662262378037388) (lf 2023518) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 70922862567457) (lf 90169885884436) (lf 70922862567457) (lf 70922862567457)) (lf 974951) (lf 1135001673762045996))) (node (node (node (lf 4630585349) (lf 9150449844055423057960) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 74774173155336) (lf 15503581351) (lf 15503581351)) (node (lf 52232641372183) (lf 7231862355198526914592) (lf 52232641372183) (lf 52232641372183)) (lf 3383707)) (node (node (lf 10805715081) (lf 9372026976508780085344) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622121) (lf 990868890009960460) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332690051105) (lf 90167336026148) (lf 53332690051105) (lf 53332690051105)) (lf 3178813)) (node (node (lf 12416393365) (lf 11006271524) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 120952453562382) (lf 12416622761) (lf 12416622761)) (node (lf 69826572574767) (lf 120952588042310) (lf 69826572574767) (lf 69826572574767)) (lf 3359091)) (node (node (lf 88521357615255) (lf 7231754255613330292744) (lf 88521357615255) (lf 88521357615255)) (node (lf 581699) (lf 882786897133862932) (lf 581699) (lf 581699)) (lf 17114816699) (lf 1080987065535823968))) (node (node (node (lf 13221798021) (lf 8855301941074556616748) (lf 13221798021) (lf 13221798021)) (node (lf 6789194545579406164104) (lf 990866692194926600) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1117015867253227672) (lf 87968312688672) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3260687)) (node (node (lf 46732801122323) (lf 74774777413640) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833321) (lf 1152998479011627020) (lf 132503030833321) (lf 132503030833321)) (node (lf 15504023779) (lf 882802291370393648) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 102265185853586) (lf 135804450734140) (lf 102265185853586) (lf 102265185853586)) (node (lf 35738222026805) (lf 1062970465587003406) (lf 35738222026805) (lf 35738222026805)) (node (lf 16175177905) (lf 129757136912476) (lf 16175177905) (lf 16175177905)) (lf 3178881)) (node (node (lf 53330676293657) (lf 6493920521460625080328) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736542807803314182) (lf 1062930883168419860) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 141304224653533) (lf 7379472332187444281368))) (node (node (node (lf 92918464454791) (lf 8264952088618760306734) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416805) (lf 1152998479010840588) (lf 59926672416805) (lf 59926672416805)) (node (lf 68725987057749) (lf 8707854082677108604960) (lf 68725987057749) (lf 68725987057749)) (lf 3293467)) (node (node (lf 7822230220957885309060) (lf 1466382) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 882790193923571726) (lf 1482805) (lf 1482805)) (node (lf 1099008066820260036) (lf 1062946276465541168) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195229)) (node (node (lf 51129505521677) (lf 120954265763910) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575611) (lf 84672327663636) (lf 12953575611) (lf 12953575611)) (lf 8121131061) (lf 864777999537930270)) (node (node (lf 10699552943005363372067) (lf 84671522357256) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1974417) (lf 7231916395095520575514) (lf 1974417) (lf 1974417)) (lf 2105473) (lf 8265105201110486532124)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412724190796216795166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 792708305234821128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14832804051) (lf 10335338522) (lf 14832804051) (lf 14832804051)) (lf 141304359002361)) (node (node (lf 94568470126724) (lf 9298185939426093072448) (lf 94568470126724) (lf 94568470126724)) (node (lf 26941189316623) (lf 720652913575460876) (lf 26941189316623) (lf 26941189316623)) (node (lf 69825498701911) (lf 990882084149493796) (lf 69825498701911) (lf 69825498701911)) (lf 3309873)) (node (node (lf 10330428896601853558792) (lf 135800423940128) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564823) (lf 990882084149297166) (lf 1564823) (lf 1564823)) (node (lf 13429788191944845590572) (lf 120959433146436) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195245)) (node (node (lf 1302559) (lf 901171) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 8117360107336654782484) (lf 106115691323553) (lf 106115691323553)) (lf 2023655) (lf 900825488254632000))) (node (node (node (lf 2483200005) (lf 9298167911833444024360) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061861) (lf 8707745983091911983112) (lf 31339370061861) (lf 31339370061861)) (node (lf 14430150809) (lf 738678307201253408) (lf 14430150809) (lf 14430150809)) (lf 3260681)) (node (node (lf 1204243) (lf 806225706286743560) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 76972122750988) (lf 62125695672361) (lf 62125695672361)) (node (lf 17248821469) (lf 90167336222756) (lf 17248821469) (lf 17248821469)) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 90167940333604) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711688377) (lf 107758448312334) (lf 16711688377) (lf 16711688377)) (node (lf 13503584177088541573222) (lf 1153042459476590662) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3539315)) (node (node (lf 104464343359638) (lf 630578722004631560) (lf 104464343359638) (lf 104464343359638)) (node (lf 55531042054213) (lf 9445615752638705991700) (lf 55531042054213) (lf 55531042054213)) (lf 70926889492573) (lf 1144046256412147824))) (node (node (node (lf 1543626759) (lf 8486511174787770613804) (lf 1543626759) (lf 1543626759)) (node (lf 828759099802157192) (lf 74774173433864) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6376104027) (lf 107762877497376) (lf 6376104027) (lf 6376104027)) (lf 3391763)) (node (node (lf 83418980732527781374738436) (lf 16577003528) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855234388183685070992) (lf 792714901499052046) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 59930162520133) (lf 1062946276331012144) (lf 59930162520133) (lf 59930162520133)) (lf 3162443)) (node (node (lf 33537319477275) (lf 974908) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311901) (lf 140746079059982) (lf 68723839311901) (lf 68723839311901)) (node (lf 2023669) (lf 9445795936206219739228) (lf 2023669) (lf 2023669)) (lf 1008893184392585246)) (node (node (lf 10625756967207516225564) (lf 8117233999950018412552) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 180324806475844) (lf 140747421515796) (lf 180324806475844) (lf 180324806475844)) (lf 1153060609606910172) (lf 8855446045267516456984))) (node (node (node (lf 7379454317793297612932) (lf 7379562419573154644020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124849165) (lf 81373255860236) (lf 33538124849165) (lf 33538124849165)) (node (lf 12839492374438441861204) (lf 87968312967200) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3277089)) (node (node (lf 5838725143) (lf 81367887405076) (lf 5838725143) (lf 5838725143)) (node (lf 101716973625493) (lf 1062934181702746126) (lf 101716973625493) (lf 101716973625493)) (node (lf 1099008066820014244) (lf 107759522054204) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342685)) (node (node (lf 51131384569877) (lf 573491) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819325103) (lf 720657308266528788) (lf 12819325103) (lf 12819325103)) (lf 7852564565) (lf 1144001176435408926)) (node (node (lf 1859747) (lf 6493974564656153624584) (lf 1859747) (lf 1859747)) (node (lf 5839167571) (lf 96767358402586) (lf 5839167571) (lf 5839167571)) (lf 70927023808625) (lf 9371954881531346681884)))) (node (node (node (node (lf 1204359) (lf 9372026940224896368670) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 792708307516522504) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14832804037) (lf 8707854079378573721626) (lf 14832804037) (lf 14832804037)) (lf 9482770506747171700960)) (node (node (lf 9961448981879698046982) (lf 9372062987713613070400) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 7231916387398939181068) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232909938719) (lf 882795693226885156) (lf 52232909938719) (lf 52232909938719)) (lf 3522869)) (node (node (lf 10268893333) (lf 990879886938439712) (lf 10268893333) (lf 10268893333)) (node (lf 2023575) (lf 90167335747598) (lf 2023575) (lf 2023575)) (node (lf 139104127590573) (lf 13154107460) (lf 139104127590573) (lf 139104127590573)) (lf 3342701)) (node (node (lf 52229017165847) (lf 17181335680) (lf 52229017165847) (lf 52229017165847)) (node (lf 141300197630113) (lf 792714905660030996) (lf 141300197630113) (lf 141300197630113)) (lf 17249018101) (lf 1008916277358231624))) (node (node (node (lf 10000343173) (lf 8264925065921484406828) (lf 10000343173) (lf 10000343173)) (node (lf 10920724719606218145828) (lf 74773099495432) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15101239449) (lf 792721501656055840) (lf 15101239449) (lf 15101239449)) (lf 3195149)) (node (node (lf 82814444134824463330082835) (lf 74770817638408) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124826914795126824) (lf 120955675049996) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 141302345474209) (lf 1153011673151160356) (lf 141302345474209) (lf 141302345474209)) (lf 3195205)) (node (node (lf 85232590957989897477251082) (lf 11812134960) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 1153029265336860686) (lf 1531963) (lf 1531963)) (node (lf 1974385) (lf 15838576710) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 35736342749213) (lf 74770817335304) (lf 35736342749213) (lf 35736342749213)) (node (lf 125358554284229) (lf 1062930883168223252) (lf 125358554284229) (lf 125358554284229)) (lf 68727329235005) (lf 7084252369413516525592))) (node (node (node (lf 10134560903) (lf 8486529189186280128556) (lf 10134560903) (lf 10134560903)) (node (lf 102266259734690) (lf 1062924286232985608) (lf 102266259734690) (lf 102266259734690)) (node (lf 6376087635) (lf 990879885126320160) (lf 6376087635) (lf 6376087635)) (lf 3227927)) (node (node (lf 99516339626131) (lf 1112510063635562508) (lf 99516339626131) (lf 99516339626131)) (node (lf 434227) (lf 990873288056143886) (lf 434227) (lf 434227)) (node (lf 13134604257418382426148) (lf 8707854091473201627184) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293515)) (node (node (lf 51129237069845) (lf 107758448312371) (lf 51129237069845) (lf 51129237069845)) (node (lf 95509714830349899919622172) (lf 129749754937358) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 2007219) (lf 129749754937438) (lf 2007219) (lf 2007219)) (lf 1080973869248479299)) (node (node (lf 8264866511433774596240) (lf 666607519023661064) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13490495625) (lf 7231844337501482516506) (lf 13490495625) (lf 13490495625)) (lf 70927023726687) (lf 8412426952121298173980))) (node (node (node (lf 122891) (lf 9371954894725486215220) (lf 122891) (lf 122891)) (node (lf 11879686309) (lf 693631312455745548) (lf 11879686309) (lf 11879686309)) (node (lf 12839492374438441811996) (lf 140748226822176) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3457315)) (node (node (lf 10671546515) (lf 81368558493716) (lf 10671546515) (lf 10671546515)) (node (lf 9002839869819446395028) (lf 87964957016078) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135255434215590) (lf 14764703804) (lf 135255434215590) (lf 135255434215590)) (lf 3318163)) (node (node (lf 121506840682651) (lf 129749620408371) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325167) (lf 720657310548230164) (lf 17114325167) (lf 17114325167)) (lf 16712114357) (lf 1008898685172187176)) (node (node (lf 55528357437477) (lf 8117288043145546956808) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430150867) (lf 84667093450778) (lf 14430150867) (lf 14430150867)) (lf 70927023743041) (lf 8264898036627138740254))))) (node (node (node (node (node (lf 155655) (lf 8264952079822667284510) (lf 155655) (lf 155655)) (node (lf 88255274414894044227608580) (lf 9445453616455050592264) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 51132995624981) (lf 882790195668746266) (lf 51132995624981) (lf 51132995624981)) (lf 70926889525313)) (node (node (lf 1206988891270258698) (lf 9298185936127558189114) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15906218125) (lf 9445426597056309575692) (lf 15906218125) (lf 15906218125)) (node (lf 123160135106716) (lf 8117360116132747804708) (lf 123160135106716) (lf 123160135106716)) (lf 3309861)) (node (node (lf 1253401) (lf 738675004706947098) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 10737680398) (lf 1515687) (lf 1515687)) (node (lf 1941613) (lf 17180917820) (lf 1941613) (lf 1941613)) (lf 3391845)) (node (node (lf 121506840682645) (lf 120958292443228) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222010401) (lf 738671706776043540) (lf 35738222010401) (lf 35738222010401)) (lf 16443416757) (lf 900814493138354220))) (node (node (node (lf 872488965) (lf 8486276985408123666472) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 74771488800776) (lf 11745419427) (lf 11745419427)) (node (lf 121510330671253) (lf 10335666202) (lf 121510330671253) (lf 121510330671253)) (lf 3227907)) (node (node (lf 10805715085) (lf 8855473106447699329120) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 792710507613519884) (lf 1450033) (lf 1450033)) (node (lf 12913288357932669026334) (lf 90166262284324) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3522871)) (node (node (lf 10805780629) (lf 10738393120) (lf 10805780629) (lf 10805780629)) (node (lf 3825541145) (lf 11811553294) (lf 3825541145) (lf 3825541145)) (node (lf 62129856929839) (lf 140750642741316) (lf 62129856929839) (lf 62129856929839)) (lf 3342703)) (node (node (lf 52228882915343) (lf 5903588682303826657288) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445602264933327044768) (lf 81371242922004) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8523833435) (lf 1144031962760986710))) (node (node (node (lf 13221601413) (lf 9371756731943835041836) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 990866691121184776) (lf 97318121808009) (lf 97318121808009)) (node (lf 16711753881) (lf 87965628334112) (lf 16711753881) (lf 16711753881)) (lf 3162383)) (node (node (lf 14161240211) (lf 990866690986631176) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 129751768203276) (lf 132504104607919) (lf 132504104607919)) (node (lf 6913040483) (lf 882802290296651824) (lf 6913040483) (lf 6913040483)) (lf 3162439)) (node (node (lf 86871888846994) (lf 107764152565820) (lf 86871888846994) (lf 86871888846994)) (node (lf 12819325083) (lf 7382548494) (lf 12819325083) (lf 12819325083)) (node (lf 1657395039200723052) (lf 140746079191110) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3359103)) (node (node (lf 35736342732825) (lf 5682263782215928414216) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687899719) (lf 990873289264693268) (lf 56630687899719) (lf 56630687899719)) (lf 141304224768221) (lf 8486258962213521129496))) (node (node (node (lf 9740061028098481635332) (lf 9372026947921477763116) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 882782497342078988) (lf 1417261) (lf 1417261)) (node (lf 104576584825608357357961242) (lf 1153009474127577120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195163)) (node (node (lf 7822230220957885309074) (lf 107760126033934) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1532083) (lf 738675003700232206) (lf 1532083) (lf 1532083)) (node (lf 134706081079461) (lf 129754184122416) (lf 134706081079461) (lf 134706081079461)) (lf 3408215)) (node (node (lf 33537319477269) (lf 16577495108) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228243487) (lf 7231817312605183361044) (lf 4228243487) (lf 4228243487)) (lf 1859795) (lf 1008892088102420508)) (node (node (lf 1335331) (lf 7231817306008113594376) (lf 1335331) (lf 1335331)) (node (lf 1974473) (lf 738675007592628250) (lf 1974473) (lf 1974473)) (lf 1153061709118619838) (lf 7084360458003596869660)))) (node (node (node (node (lf 286731) (lf 9371810767442782191646) (lf 286731) (lf 286731)) (node (lf 125905424130181) (lf 738665111987978248) (lf 125905424130181) (lf 125905424130181)) (node (lf 64327135043605) (lf 9445615755937240875034) (lf 64327135043605) (lf 64327135043605)) (lf 70926084087873)) (node (node (lf 85771571798148) (lf 9150593972437638709312) (lf 85771571798148) (lf 85771571798148)) (node (lf 130303739076749) (lf 8117288045344570212364) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332690034775) (lf 792723701753053220) (lf 53332690034775) (lf 53332690034775)) (lf 3457321)) (node (node (lf 31338296188949) (lf 84670382063642) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466535) (lf 792723697592205326) (lf 1466535) (lf 1466535)) (node (lf 13429788193594314408036) (lf 1062957271447289924) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424615)) (node (node (lf 990879889489084564) (lf 15838576691) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35737953509409) (lf 738671710131486740) (lf 35737953509409) (lf 35737953509409)) (lf 974935) (lf 1008901983707070510))) (node (node (node (lf 1409392645) (lf 9298023796645367906344) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 882780298453483528) (lf 1384489) (lf 1384489)) (node (lf 12618104422856248672278) (lf 738678304516898848) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178761)) (node (node (lf 11879456905) (lf 9298276029010826690656) (lf 11879456905) (lf 11879456905)) (node (lf 62125695688745) (lf 9395732492) (lf 62125695688745) (lf 62125695688745)) (node (lf 70925010329633) (lf 120957285662756) (lf 70925010329633) (lf 70925010329633)) (lf 3277117)) (node (node (lf 10805780617) (lf 12013830180) (lf 10805780617) (lf 10805780617)) (node (lf 12416622745) (lf 491534) (lf 12416622745) (lf 12416622745)) (node (lf 61030076833839) (lf 14764703814) (lf 61030076833839) (lf 61030076833839)) (lf 3391859)) (node (node (lf 105014166282395) (lf 630578719320277000) (lf 105014166282395) (lf 105014166282395)) (node (lf 680003) (lf 107762072190996) (lf 680003) (lf 680003)) (lf 2072701) (lf 1117015862554853472))) (node (node (node (lf 1105927) (lf 7822320301741961707564) (lf 1105927) (lf 1105927)) (node (lf 828759099802173604) (lf 9445723832432693313544) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1117010369560772760) (lf 882793492593016864) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3293455)) (node (node (lf 46731190542357) (lf 9127223304) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607917) (lf 693635708220506126) (lf 132504104607917) (lf 132504104607917)) (node (lf 15504007331) (lf 990888681219342384) (lf 15504007331) (lf 15504007331)) (lf 3375433)) (node (node (lf 1286173) (lf 6308724787) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 120953661784078) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248952497) (lf 14764851292) (lf 17248952497) (lf 17248952497)) (lf 3211649)) (node (node (lf 10625612834976808796184) (lf 666607515668217864) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12027736550504384708614) (lf 81371243200532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104664527069) (lf 9371720692151699734552))) (node (node (node (lf 6198790635083801870468) (lf 9371756733043346669614) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538393350157) (lf 5903624713299868942348) (lf 33538393350157) (lf 33538393350157)) (node (lf 53332555767837) (lf 990879886334459936) (lf 53332555767837) (lf 53332555767837)) (lf 3326235)) (node (node (lf 1677910035) (lf 974862) (lf 1677910035) (lf 1677910035)) (node (lf 33538661720085) (lf 84667093172238) (lf 33538661720085) (lf 33538661720085)) (node (lf 1099008066820260004) (lf 107756837699644) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244381)) (node (node (lf 51131384602653) (lf 6308806707) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953575599) (lf 693635713857699860) (lf 12953575599) (lf 12953575599)) (lf 8389566565) (lf 963857191340261406)) (node (node (lf 1351843) (lf 8707556831907562078216) (lf 1351843) (lf 1351843)) (node (lf 15101141137) (lf 792718201510559770) (lf 15101141137) (lf 15101141137)) (lf 70927023841401) (lf 9371909845535072895004)))) (node (node (node (node (lf 1106053) (lf 8486511167091189219358) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 7231916385199915925512) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295916741) (lf 1062934181703106586) (lf 14295916741) (lf 14295916741)) (lf 141304359002305)) (node (node (lf 1215988393071165446) (lf 9150666030031676768320) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 34637904994319) (lf 9445453618654073847820) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332690001951) (lf 11006345252) (lf 53332690001951) (lf 53332690001951)) (lf 3326257)) (node (node (lf 10330428900450345598984) (lf 882793492458659872) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2023615) (lf 90166262005774) (lf 2023615) (lf 2023615)) (node (lf 13429788193594314358828) (lf 8707854102468317904964) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3244397)) (node (node (lf 18144022454287) (lf 1466478) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197744801) (lf 792714904586289172) (lf 141300197744801) (lf 141300197744801)) (lf 2023639) (lf 1008911879311720512))) (node (node (node (lf 4630683653) (lf 9371954888128416448552) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 882780301137838088) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101255881) (lf 7231916398394055458848) (lf 15101255881) (lf 15101255881)) (lf 3293449)) (node (node (lf 1543675923) (lf 792708304630841352) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 9395814412) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101304993) (lf 129753378816036) (lf 15101304993) (lf 15101304993)) (lf 3375425)) (node (node (lf 1269787) (lf 1112510066051481648) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 13153894414) (lf 12416524441) (lf 12416524441)) (node (lf 13503521126143666995246) (lf 770118) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3252619)) (node (node (lf 104464276209814) (lf 9445363544462503018504) (lf 104464276209814) (lf 104464276209814)) (node (lf 11953868501719538221060) (lf 990873288056553492) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 70926889492541) (lf 1144050654458658936))) (node (node (node (lf 2617368583) (lf 8855446056262632734764) (lf 2617368583) (lf 2617368583)) (node (lf 12550791341) (lf 129751499767816) (lf 12550791341) (lf 12550791341)) (node (lf 6241869907) (lf 8707745996286051516448) (lf 6241869907) (lf 6241869907)) (lf 3195157)) (node (node (lf 83418980840616371656237074) (lf 74774777544712) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8855301943827497320592) (lf 81367887151118) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 55531981545509) (lf 96764405792816) (lf 55531981545509) (lf 55531981545509)) (lf 3195211)) (node (node (lf 51129505521691) (lf 2023484) (lf 51129505521691) (lf 51129505521691)) (node (lf 33538661785629) (lf 15838576654) (lf 33538661785629) (lf 33538661785629)) (node (lf 2056437) (lf 15838576734) (lf 2056437) (lf 2056437)) (lf 1008901980485607470)) (node (node (lf 10625756967207516225560) (lf 666607517949919240) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1477220814650114056) (lf 1062930883302752276) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1139548161054703836) (lf 7084261378811794538524))) (node (node (node (lf 7379454317793767399558) (lf 9371846808334429126708) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723173) (lf 666609718046916620) (lf 59927477723173) (lf 59927477723173)) (node (lf 12839366271999406669852) (lf 1153009474127773728) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3326241)) (node (node (lf 84023517438318590189256710) (lf 882786895388893204) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 828761849185206420) (lf 84669777526798) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 13208400242012121219110) (lf 120952453644348) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162463)) (node (node (lf 51131384569869) (lf 1466438) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325087) (lf 7231844334202947633172) (lf 12819325087) (lf 12819325087)) (lf 7852433461) (lf 774711504548495400)) (node (node (lf 1351717) (lf 720650711196762120) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 8707655920994969059354) (lf 6107603027) (lf 6107603027)) (lf 70927023808609) (lf 9150666010240467468316)))) (node (node (node (node (lf 1335431) (lf 6420241649148895789096) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 96766150443016) (lf 2751782947) (lf 2751782947)) (node (lf 16443482325) (lf 990876587799576602) (lf 16443482325) (lf 16443482325)) (lf 9482770506746634698944)) (node (node (lf 88520417976457) (lf 8855401035659521736776) (lf 88520417976457) (lf 88520417976457)) (node (lf 61027123585039) (lf 792710504929165324) (lf 61027123585039) (lf 61027123585039)) (node (lf 69825364451359) (lf 107763145932836) (lf 69825364451359) (lf 69825364451359)) (lf 3359031)) (node (node (lf 10805780631) (lf 1112510064977739808) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361316282518) (lf 1153011673150554126) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 138554573168868) (lf 107759522267204) (lf 138554573168868) (lf 138554573168868)) (lf 3162479)) (node (node (lf 34636831121423) (lf 17180917879) (lf 34636831121423) (lf 34636831121423)) (node (lf 869299194036617376) (lf 882786895388966932) (lf 869299194036617376) (lf 869299194036617376)) (lf 1153058410315284664) (lf 1144024266179592264))) (node (node (node (lf 11074084997) (lf 8412499018511429255212) (lf 11074084997) (lf 11074084997)) (node (lf 10920724715757726105608) (lf 9127378952) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16711852233) (lf 96767761055776) (lf 16711852233) (lf 16711852233)) (lf 3244301)) (node (node (lf 10134659219) (lf 882780298319126536) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 990868891218182156) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 2105569) (lf 882802288551755824) (lf 2105569) (lf 2105569)) (lf 3227973)) (node (node (lf 85232590957988797898440714) (lf 1062946276330856496) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34638710399003) (lf 120952453644302) (lf 34638710399003) (lf 34638710399003)) (node (lf 70926084202605) (lf 901190) (lf 70926084202605) (lf 70926084202605)) (lf 3219847)) (node (node (lf 53328528793629) (lf 882780298318823432) (lf 53328528793629) (lf 53328528793629)) (node (lf 116561655931012) (lf 81371243003924) (lf 116561655931012) (lf 116561655931012)) (lf 68726792364093) (lf 8264843990133075312664))) (node (node (node (lf 11208302727) (lf 9150611975841031946284) (lf 11208302727) (lf 11208302727)) (node (lf 11678351522) (lf 9445795890026731372552) (lf 11678351522) (lf 11678351522)) (node (lf 8255168603) (lf 87967239028768) (lf 8255168603) (lf 8255168603)) (lf 3375385)) (node (node (lf 117110136283283) (lf 12013633548) (lf 117110136283283) (lf 117110136283283)) (node (lf 483379) (lf 81370168852494) (lf 483379) (lf 483379)) (node (lf 13134604253569890156580) (lf 990888682427482160) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342667)) (node (node (lf 33537051025421) (lf 107760126246980) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714816837451367415836) (lf 140746079191054) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 2023651) (lf 140746079191134) (lf 2023651) (lf 2023651)) (lf 900803498022076440)) (node (node (lf 8265006124671624773784) (lf 9445399573259522048008) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13490495625) (lf 8117288053041151606810) (lf 13490495625) (lf 13490495625)) (lf 69827243663455) (lf 8855148809891132719132))) (node (node (node (lf 221195) (lf 9298185932829023305780) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 8117261023746805940236) (lf 11879686285) (lf 11879686285)) (node (lf 139103322218709) (lf 1062937480372518944) (lf 139103322218709) (lf 139103322218709)) (lf 3178789)) (node (node (lf 14429642899) (lf 81371846983700) (lf 14429642899) (lf 14429642899)) (node (lf 1098977826827436180) (lf 882793492458504206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7449976939) (lf 120953661784124) (lf 7449976939) (lf 7449976939)) (lf 3342687)) (node (node (lf 86322065875085) (lf 129750358917190) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325151) (lf 87970862596116) (lf 17114325151) (lf 17114325151)) (lf 16980549861) (lf 1026913083681701928)) (node (node (lf 88253503491431971867082756) (lf 720650713478463496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430134419) (lf 990876586591354906) (lf 14430134419) (lf 14430134419)) (lf 70927023611969) (lf 7084324430306089467934))))))
set_option maxRecDepth 524288 in
private def p25670 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cf433d46258e7a189236cc73d0e3d1b5e39e86f68aa71cd42a946d58e66154a352c7310aa5132e38184ca88cf1ba423343fb8dc20fea1f2c6db07c91a8e36c83e48d431b5c1f2467d8dba0f9233dc6d507c90c0635283008cf31a8c180465d8d420c020f6c67d03d9195633c81ec8ca719ec0f640f78cba03da05ec6530179189e32a80bc802b189c00a46258c4a00526bac07d1ae936fe02083c09b4f164c6df45958b2a369a2f2c5930bc917ae2c985ea8bcf164c2f345e98b2617a217dc2e505f513ee2ca84fa89fb165427e44318b2e10c22b0c5611c31376e30c8dda9d130a142ea47238806121a37dc7230df537ae03d8159017237ac0444259804209640a54e8784fa1752092c31f024a0bd40714e858d7a18c2741c27d042d3a0610985851ba539fe25b8e268e4b1bf43924e7d84fa085273dc5dd0a7107e60fc80d29cf3010420e8e7787be0efa732c1231cc939d61cc8e689ce7012410b409980b201f41d686310c921b24034806b012e02641e580f306ce08846bd4e71806609e426d86289cdf16ac1314e6d80fa18c43248069012e041c0ca81dc9cd301747344e6b814a062413f80929cc3027c7304e6980be0c7a732ce6501c9399e27f85389af7385c03483271af5399600e806e8e171c2c11e4e639b5e1442730c1891cbf00ec0474e5d8806397231cc6b50c7139762148107089501e60be814680ef01dc00b80789cb715fc2e84dcd883a01341df4d7f8b7e11e25edc0531c2d087618085531afe1a8210ac21d00360852556c39b0a291a9e18086b90d4d199e39f86668ddb37343764a7d97b62a2453e815715592f6e5ed815302da2ffa5edcc4902c22f6a72cc6310c7b1cfc31e4e57872216d43cc4e55809a0f02725c3911a0d1bc637887230d812f7e2df8512951f368c15f4a7f86e2392c0da434b85ce0ddc1a54a7994f205ac0aa816f14fd29e6547817702c629e2547ca8f02be2f7a729c5bf0f3139462d7835c9c9f12c423c4e4d85ce0d2a725c309073d392633a81ce9c8f0e2415f4e45825e078a721c1ef04c51a5e35a86968e5f1cbc2a940eb808605fc06080ea9c83007c10b46578e7e195a71fc315073d38f619e835a9c77036432cc7370cb11996332873d0d7538e60f782189c6f12d424446778d6a19da71ac38903a91cb602083df07811b8e39686e29c67041c0724e25808a3892718c2830ba938be0f782129c5b12ac23c4397872e078a715c3dd084d38a61418db09c4301140f78e208d5f1c8c35746458d6a1912713c41d090d389614180948ceb1c8c33a4e238e7e1bb2387c70f0e721d2a710c2830425387e0b784789c3b06240474e1b804e021270cc30f0ad213f270bc02700d538560a98e05017237aa335c7230cd5384e70480849c2310940724e0f8b7e09ec0bb85131ad6021a706c51307371c6c3794397872e0e6c18f4e0b85d60ba40114e099ad6144a703c23703fd1a5637e86949bd300cc6f444278096109c1df4e0580f600bc0b2808289ef088c27b4e03805e0224700cd6b0a211c6e37e871a878701341e14dff8b5617426fec04107be0f0a6fdc0690c8f191c39e862e9bf3049c0f24df786120c140db46df8dbe0f926fac051010a18fc03586338e6e18ca6f9c40309091c5639f87148e8f15ec2cf46b78d6e1d243a3459f8b220ce42cf4df188c2069c09d43a7862a0e9a6f7cde7010937b632486bd8e7e1af26f5c13b1ade18ea6f4c083076e379e32286b50d89379636587370c95378e2c684f69bc304ac0384ddf8b22167a2bcc5910af1377620a856a9bb7164419c8578836715fc0d94d7b847a0c046bd868a8d3b05dc5d2462b8c561a72178c2dd05e137662c985a90bc9375e3a286e29bab322c64b826f15351cee2bf85d285ff0b9417f468f8d1e1ca439d4dd385ca0cac17d4dd182a62d920d9c5190ba106c60d883150365373e31e8dcd8e7e19ca6e5cb6502c22e8a6e4c4b3090d1c4639487109b8f16442be83310b3d1cb63a286608c5b18b439685528d3719843a2869a8d3f18b434f83009b8b044c6e1c3011af6197a2bcc5790b3d0be617282f885fb0b9417e4dc1825601d2385c70b0e921a2a6dfc5a90bcd196e25b81270bb3061c0f245d583de097a2acc7230cb50bde17282f689eb17642ab85d489e315fc2eb84cf8ac613ba114c5950452133c27e43a989e2156427a43a587520c141d2482d906220ac2fb882c9b7b224c456860b116136ee06081469b7306246dbc047011d06160c28db58086023a6d9c28f1b6301140484daf8e2e1afe39b86be9b5b010c0c5808e9b57011c1e04da9808e0242199c333066e078a12ac28901210946128830704a9369e11684cd09f9369615e8da38c7a1cfc3494629810a18fc31486bf0771368606883609b3f11e46cec6411b371c8c3784d998756136c1dc4d978756136c01c83b89b2b0a1c2904d9380720eac1dc82051b231b0c343c6fd0d0d363e14d8d849ad300c46b4808580f602126c6c01b1b1702a46c14d89807208dc1e9805300d5361e14380909b0b01f404c4d8384fe02426c0c42f0aa61b9c6bfc7450e5d1b1e39e86c69afb15042884d7b8e921a7a6bcc24700e535de08681d09aeb016404c4d738c7635c639e86469adf1cf43324d6d8cce1cfc3244d6b8e361bf43214d698406359e31f86838e6e1a0a07dc43101f6114a27bc4c709ed) (q (ReplayFast.packedGroup 6 0x1a403583cd064e13da6c0c05308aa36027a2cf451b753e7611e8f9909b93e6e0be84869f331b743464f978086062c04a4f0d80523c327cac027026305b4041411f8262047c18f4f939d3218ba7c8c3e51b3611d27c7c0150c7d3e361ce81e49f170e7416d4f898e3614427c3c6890e39189e313865c9f0b014c232c02708c93e0e2e684849f0335ac042466f817219ba7bfc02f01093df60de82be9ef70af404d8f799ae21a427bbc1a101353dd635d8f739ae23d6203ac01d00e93dc635e83b69edf1c5c38e86330d061a5c10182c10012071c0334f6d8ca21b7a7b5c02d07a61ce47b4cded07713a3e1e9802d1d1d3d9e77284a49ecb16ac7264f6384da13fc33e8f2e9ec3008c06e821a9ebf08bc16a4eab9d560ee2747cd8909b63a3a7aec00700cd19f638d867c9eb700e426d83ba9eb3016404b4f57805a0edc7ab80689b03116422b802d07a60f2c03480f31b013d5e2018e329b030edc1dc83cb079a102c2638d809eab0c640da4f538536026a6f9c5af1be5360e01d8d829ea3060c0474f4f881a3b043788eb29e9b16d4258847c9d0b00dc02983d31d093d2e20183b69e9302e43724f4780a200dc742cf0d1d0a3b027a2c37702953b0601b8ec08f3b1e743d283c70f5502860508f43851a02427a0c1a1095a3c8a79fcd9b07c93cf632487151af93cee7598f1d0ca21bd279cc5371e6f1c943274f3580520144786862f1e3f35c478f4f33832e1ce2066c0cd04093cc60238d838142360a797c4db1af93cb632280889afb13fc6be41218266048418f4f2b8c7a3812794c32f05f53c9e0a182649db707bc76d4eb3895a3aca767c1810182052a385c6310c7a1cf2373c19908c21c02355c6ab0aa51b960cc846102751b5625a848483f307e4312446582ca3b3c786446388c61194208868b8dca1b5227bc2230e1613da217c3f5085e10446eb86e6825304a47344241803e0862096c69f0d16090208ec12d023a0c7a792c04905f13c8e78e81d11e4319d43264dc1807a3702399c1810e653c7e0cb80969e3b068404b4f1b818200f478cc4210256039278bc059032e054c78ac0971ae6020a789c4ff0a561442741c1ef1d053c4602880689e1f3bcc0414f0d821a01a2785c25f04c608941ba82a49e1312ac23a4f078076027c0474f05851e011404a4f03850e0252780cde707f53bfe2ac86409dfb09ac04246b9834e1ae277dcef11ae93be6150825e9def069c04d41178d3e197c08b4ef58842039a779cde707713bc6324863d01093bbe07180e50b0e0be2776c0b902b2166a775c1f509e53ba6109821709ce0bea773c6450dbd3b9635086f89dc70d240a54e1180963842770c2810a413b7e70c864700cd3b767538d849ce713a472a40ed9ce60bea073c0ed0032039a76dc285042d3b6613582371c36396470b4ed78502097a769c4e709c63b4a76ac5c90ad53b4e24484870b923772768c16102793b3e72c80829d9b09ac6c48e591c353b2e0b9840d0e053b260d380969d8f0a142904ec59ae635d2761c24500dd3b0620683b69d7f0a346d44ebd8c76022275dcd73011116b631186210b5316a42f5437986f216b42f54711899a13f237bc4dd0dee1a92180c71106013ae633583e49d6f134c290466f88c21b7c337813a9d6b105c211856a9d67115423b4eb18d8a3abe32280829d5b0f2c1db8eab8d8e1aea754c5ab072a0e74726817d0ba53a9e1498e889d4b0dd47264ea38082109473b4ea18d9218f40414e9f8b02174a74ec1070806035273ac0371ce9057605c815d02753a6e18f80fd81fa04040114e999ae2025a74bc66b0c9a025a0f6c4d503d91426284847a9d2b00740384e93884a0efa748c5b50a8a144a747ce8507713a361e983b69d1704bc03b408d808a0232052c0a51ce139d62888daf07f50236141808c9ce309fc6d44e1980a2363a70ac6e90e19380e0bc8dba9be30a8c18f4deb88aa1b7a092c179024937a61498e869af7116c09e475182e600bc04444eb82f21cca272c4e509d615aa1fdc40d077502ee203842b01760fea092c04902491d266b7845b0e9204ea3a5c6790e951d26009867a8e8b116c09fc0b9027d1d0e01f824700dd1cfe1ca8e748e7b009c041473980a2025a39bc2731c351cd60288d848e67030407241ed83da0c02398c29b1ae91cbe0d3859b0e53001c04b471f89fe0a6c29c4245848a092c18f470980a218ec6b88d848dc31b842e14707804e35ea381c07b1bd11c0603f8e148dfb01ec7014629806618a207dc59701f51ae60178dea8d6b0eac738459b80fe37c227bc58d09ed13e62c684f8876f0eac1db43bb87560eea1dcc3ab07710d1616f8344885f163c21745898b12166a2f1c58b0bc517862c585e0879f0eb41e7414180fe050209fc07f027d04f603f813c87930eb41e443cd875a0f3209dc07f0275026e03e809a85e70b74179409d80fa027204bc07d012d0f2e1d683ca810701ec041408780f6021a044c07b01111aae35c86aa8cc71ae433146798e7219e2359c6b50d651a2635a86888cdf1ad433746518d6a1942350c73f0d411a0639f86808dcb1c0437241ed8e5207b237bc7290e111b4e39486d28dd31d1439746538e8a194a313c7450c4d1b863a287428dbb1d1438346558e92195205ec74901791b6e37e87508d631bf435840f78e6e03da00ac73700291b2e39b86ca8cf7) (ReplayFast.packedGroup 6 0x189400a8f8f0c76192c0a78171010a35d404b890104ea0a4c0ca8dbb1d12241a16fc1811e35050671d8033075601f417182df05c243340a7815902be24044a5894f034e11840a086690cd60054320864d00a222f401e80851dee099c149825f00423c62866cfab0c761cbc03e83ab1f1e01644b750cb82fa1222864c36f0549431e2a08536894b115425250c58a62129a861c5271b09430626081270162077285fc4ab1f8138ee4ba90bf1c7600cc1d5807d05c60b8402c80151f1e192c0a7816d1eb2065448089230982049c05681dca17f0eac03e88cf00a23e3c0bb89509af300fc6bc50bd807a048c2754f8f85c60b840198f8f1f5541fe01f907e835f06bc1ca81e0a17700bc04150b985c60b74017817301b138ee01982e305ba3ebc2068e3a9e0300cc7808fae9c7705cc71d863ea16f38548128faaa16b0eac38150b38a92148a858c40d1eb542be0c08dba9c0f0b8416e8e069e5f09b47974f4f82d23d3a856c4ad08aa3f3a6bcc0af1af11d0e0918742a15700fc6bc42918522097a854cde70ea1429e143904c9cbf028c72f50a58d761b146b886391f65428e0288e6ca143014478e509f88aa11e27abc1811ead170e31687410b8503ae7cb818b0086030407580e50916160c197828305f13d260a88f48a13b0f6c6d54f5f85263d7a84dc3ad2109426626983bc9cff05f473f509781523afa84ac04b07b63a4a849c45508f542462018fcea11f029c7fc508d84fe3db2845c3d30e894226023841d077d413e0d084ad08aa413a843c3db084d421622a867aa10709ac0444f2383423c8a0d6c0b90b3505160608144823305e408c81ad0982077253ec17302e228a253cca7914f915ce210848485e315cc178432b865642062c182f8a0ff091c10b507d86fa17a22f1c5f30b4316842f1507b9fa61cf2822c15720893e0e0198f831bce3d6a6b3cd6704091c2e01380510e1601aa83cc4d31e1d41de02a80570cf10bee19882faa0eb0cc42be82f89b87370c08a50738d5e1902351c6bf0d45368e15f8da3011141c60c181b0a09b028c826506f8842112a6f0c03d1bc141b61608da3010d08b611682a4a09f413c252506b8ca21bfa2cdc1a70b3635b47f250698136419e7bc82bea0cb0e2c2dc8610a0c705b404342bd857a0c8c15f506184d2391a82fc18301293bf60188efca00b12c41c890049b6b05fc6da505d9c320a6c82dcf790579023e053808e830b029c0c24d7782d235da825c38b20950bde19782f6a0a7414c6c2505981563a2a6e2c7350442014404b802700d203c41b38dc4a0af01540cd8096a0ab04ac03b4e419f2601a200bc0171c81414e32787250a71414601f8e8289f7133427d504f8dfe194404b504d80760242825c5b906b94126324863d1f5d411e0c18e5ea08b065c0ea86711ae2026a821c0070275031606281ad028d41060b78e34a07f3674043503d848e02ac16d503b89ce138c2b550398b7e13fc7045037844640d626384f8a06706847f95031833e1ce2722c0ad09823912721c2851c8540be27f85050ded40b605482549cef00ec73b502b82de12b422a8d7ea05305ac0444e1580660eda6f1c4c70a0238546f143cd80a60f32813c273010940960a78722a0471bc423a50218d861c6c287501f897e0fca80ec0a71c51406e0b68eaf88f23abc37a501981620fca80bc0c7080140567e68088a0273f340434fa386423e8a792c0e7018215f41988f2501c940460c18486a01f1cbc31d4dc5864e3712806c15f0e5d0f1602383c4a0170f84095845281f703ec224468f8042006c0744589847a1a3c2c4500987a23c3a803c3f50821401608681d8a007054c7d54241802e0902800c0b90b353ffe0d387389ffb05c40414ffb84ea02227fcc18901253fde1bf85e89feb2c6459b84db16ad3fce0288f9300d53fc65a181a718293fbe73480229fdb00cc0424dfb80a237ec6c24feb89da0a14279472f9ade35c43974d918772364410349af80a201644d74f0f80663c3a7f4c6bf077103fe07f80229fcf014404e4fe580b202727f1c0331bde0eda7f0c05900a228627efc05100d53f760af80868c530eac3144e0b80c2382a7edc0b91fad3f6615f8f791ae93f5e77b8fd59ada166a7e9c0511d333a6431d4fd184e6150428947298e5204ea04fc03b013e01c27e7c1731f5e3f366ce84769f9701641e64fc982a609cc0434fc79dda2fa2080c10101f201c27e2c5ab06953f0e0198130814300ec0504fc18bba129a7dfc3db193d382670480888e8b01641e543518e8a03641a8847a9f7b16fc23d4fbb87b63ee602383be82bb116c0ae4fb78de211ea7dac6b30de93b0e3788476817f048c01e839507323bbc73480bf1d853ece01380510e6a025c70b806906ce03c415482210e0d3b0e0558ec29f63190c32780850002025a7d7c02f02e6020a7d6c05307953eae01980828a130eac019840d02e6020c31d863f0c8219ec35f8d9b0a120eea27ec22d09f9089e0118e0b044e0c7a2f0c3690bc13ea60c484869f4f0db47264fa58b0616ac726830506ea3a2417c43938be60d941c94fa381a2044a1a5c14306953db605480929c5b11547164d9980fa069c2308f6d012d13de31f863d0d7e366427b83b89f4300c47c1c279010917ae1bf85ea896b12d47c14f9f8b5e148a364c67b0e26144a12ac04504a913de02986310d92))) (q (ReplayFast.packedGroup 6 0xcc03d83ab00a2386c89586291fc618ec065811109aa033c312870b043e0fec346823c92a300cc5e98ba50a7e16dc4ba8f4b178516065ad8ae116b2450c59743e782721d2416c913304f6099c0fb82a7006625544a881ef1a0a02c42c0814f1bea28ac01f824720fe084c2c28f291ba601dc1f3903c8b032e9428385810ca633f22c0c1ef0976455c24385810ba216ac8a24df586ce020a287c8d511a20c7a09cc74905b204e4287862903ee0a9c01984d31bea35944cd899f2216296c123913b0e8537d62698df50b5e16dc7f9474381561d0a6fac04903de09f4019821720fe08bc7c08df514b13e0601984ff227214fc38e8e090c8a386c8a78f4b89763d2a287c1390e920b645ad8b2f16b2012401984ff0a7e25d47c08b4b21ea2bca09cc74905b209ec8998d0704f600cc1d581ef1a0a13fc29f813909a60ee4361871b0a1e16bc7f9c5b5229633f209cc95112aa099c02481f700f641fc10b8a2b045e45243858ff30d42065409c8e031801456627f853f0a1d455e25d8488a2ab16dc28b515382e233f234ec69d17854546683817117a945365e981711a0939060288e408e930b643a4914d0c51453e51581771491453601984db1976325c04285b70c861c6c89c8cb8a29712ec0c38488a29318c43248fb2a207049c0c38421220644827a5c0330a7e13fc2898e090e2e053c35f8f4b090d451e29f8974a28b09f413144f7806613da8a1c53f228313fc89fc5b702e2382289ec0331c2543d606090f4a27709f400b51398a7e43da89bc4bb030e121a876c53f21d944c60b88088a257386c72c8f10a2170d9c70d4f818b6e057c7044df98156091c74545938b22164c31042d985b20f84891474984f609e464b462f84f22842035c06b04ce0b6c16b822f052618ba16cc54f05b10d9e028863b0c7e35c431980971b0a0d9c03442d985b237e235cc0331f010b6689882d904f6099c1ce80b1098a0b6c16b822f052628ac317c0510e16385c0a7862f03c235c489542d9a2620b641ce8033207202c4262806b13b2296427f812703ca078c0a78179032a02244f687490c750b66898839d01621314891806b1492294432d89d90d72442c4f6406b8066386c028863b0c7e35c4319806900d6041c11782d89bf344c48998df8a2630f44891c54f226137e61ce803307562d64058854f098a44c427f8df916962d4432d8ae122462bcc885c17d221607926fcc4ff00f60eac81c8ae11bf242145a84df9806618ec044814f1bf144d63228feca26709ec597513181623f9e26283f28bb3048c2ec497582ee25d216cc1e305b206541498fe686cf03c41b38707853a1c1a897c4db0a2944b631e86bd216d44ae0ca809c9bbb107c6ee512982da393a893c1530332438a727c5b51c9d379e01984850912100c0a78de6a24b162c2c685348ae712cc2b9512382b23f7475e509f895a427a231c45b08c505260be81489f7b103422a8fbca24312dc210848ca20f049c25b8187091a077c19580e6a1eb049c210910697b70f4c5ed45e3a1ea01a226ec4c90bc61c1426e511f872207620ebc4af0722075a88ec2e501d11416282845f0cf5446e0e082be889f10a422751198206445e1fe84309b4b36948135115825610842294cab84d632aa889c39b0a2d444622081e4872f130c1cb510f84e243ee03f845b21f5443613885bf0a2d442e2208486a213100c2465107830e0392817c503205d185e30b8da6a20b16442285103a102039a6c9c02d021a0bbc0b391031b250d761c0835c9c670ee4372cdaf0a29073e27f9084816b06640aa86e5039e02d471951038022034a6c0c3ab0d8e360433d510189fe19ea87fc4ff0d4143f613890fb8b7e1b2287cc3730bd113467a48be883e307c426850f789fe144a87ac0cb0c4943ce34a8e47155d086627f8541043143c6361871b0a2d19be03f866e8487136c61942198072136c136814081ef0b94174855d0ad213b410c40b78492090c18f405b816e016c084842d01ed43be07c831e9c8f09c472350eb833243aa876c4ff0281437601f824921b943ae0aa8e34a1d30bbc1ad4bdf84e22f7a364c4ff0a821b22359c6b30e39439e00880d8a1cb060c7124f6388c20eac7b150e3872212bc0ea50e18dd640aa86fc18309153e1e01c84db1e5e3e1c10150dd85ea084a86dc71b0a293ae603f84611d723d2286cd0d90581383681585bf1c19436638a8692a1af05a42068eb2a1ab060c0a44f6788aa12b47b34fdd80fe3f72869c4db04da1442868c4ed0b0a084a376c16f095a40ac3768e34a19f12c4866c38d03a910ee245843b091137460b581651ba142a66ce8088a0e731340bb8c6e9d8710347618ec0938f057c0b889c69bcf02246f383b68ccb3b04332815ca07342a4760502998d605cc5bf4ffd82da3aca7eec4610cf53c6e230819902793c6617582e702953b9e044907306b53b2e0f78e6384c63a9412f4e3b8a623b9a17cc58505f1383e2ab856309e5381e1318e431dd5005600a88ea92eb09ec81c474980fe1d2235cc4610d7102ee1d680ba8e3f150438f494f80f6383a4a5c02b1c0d241e01b8ffc917b009c814465584f63f72329c3ab1d9502f617180bc89970ec426545e385c219521fdc2e10ca50d9601b83fa842b0d942f141419cc60ee200ac01512e903b60768214802b25440a08033075601f417182e100b2) (q (ReplayFast.packedGroup 6 0x8c030810508321002055c42f01c609d458c84ed1422255c13a816b186602ac13a892f1266053c1ac835302be05dc05f8be9195e17643cc847f217913b613a82670066153477084d307723c3c0b584ed1865048e01e80ab02461cfa6fac16b1cc913b601980b11d9d10be071827501ba00cc1d982a7131e264c5ab8cb7009213b46b08a5700a237d48a4815f02ee1af46128d4d215e10bc0ca8f929bdb16e423e42f9a0f22552071c0e305f22cbc6f6805919f137b62a680331dc2134c68083b91bda3c724abc54d1cc90be606e8d0281c703741d98f5f189602bc01e82670246340c4ab89530a9a1cfc123824b1dc2148c707857f09e60be40fa8e63018205e40714f5f9896099c06e8033016228ac5978d030a9a3b3c75b83b89eaf02c4019913708063b3c1db4f4b8772134c7704e65a0f23b82037c03d006602ac09182d500de0a4c0278d850c9218f435e8083076e053c2018e648e7f01bc39f82da9e5b3c3c041870b0c7a07f48a44ecf8d761b146b886391fbe3d7c39a411b81ce3e9413180210235385e23081a71f8114ae41988370bfa20aa08dc01b01c9037629580dd0066046c70b8ecf02d6022431f86bf07723bbe26989549d9f00cc5978cf900b2021431d8d711e3a340270bc11b0a56141c01983b31f0205ac044863b0c7e35c435f83b91b2e3fd46c0cd811951379e0d08f589b03016478e8cb2823714ac06e80af027200cc625811b1b022dfc81c817118d602241f084b30c860fcc38d8c7b0a9e162463e4d8181ba141c1d984ed84fa13b208dcc4b0066090c1dc86c50c8a02240a7817702be05c46358be116fe42bc76780c1007a0ddc0da830902363bba276c247007e18a44aa81ef042643742c284ed0abe158c731825f01820a8c7f7452b806604e406e827904f6312c5978c9712aa134c7878cf9077205940a9816d0d762e946008cfd1ae214aa094c03d00e604a403b492382ca05ac56b4901a0ea03a2383c2eb22391a2e0b280888c530b9417482128a5742bc0ca8f588a17153c80f44f787c241521fbc16502d6273a10dc17713ed03761fb81390066142c50089c5010a19046cd80dd149228ac8158a5081bb00cc09c83f71402021431d86c71ae203744ec81650966379c2d78a5909fe382451f8d750a563f2a06ec13907ee280427b862909a63f8c2018a2b009200cc042863b1ae2190c38d827d03de296410d858914b612e4243818101ba27b40118197009e025a317c16b02da28a2285c27b07ee28aa27bc4f707ee00cc317850b1b2e1b14322808902d628aa285c3f7142113de7a583f78066142c042863f0c6618ec6b886b5054e0fdc491870700a244ac232810b120a24045dd868b09ed1c1e5708f8516851a2e02890310e0e36121fbcff30066142c04282a7019201246c08033010a18fc35f86330c7618a426a84d909a63f8c34584ff0d8e00cc47588ef07ee2d0a6c0c4f71a7d248e09c82a70066249c4918b071e5a3182345c0511c2e08bc741442f81823d5a1fbc05307ee3eb4079806887ef1b1c03d83ab22023eb42178d8107ee401c282868a9fe700cc28580850d6a2c6435a892d12620a9c019836719713e4625483f28a173e4413d82a71fe62cbc2858d049fe73fcc13d8165165e2e940199025045e40cc68050258066012474184d307721aec3628d710c723c440dd87388a1713fc02886b5006601ec1d58f8f01063c3c28590249fe709ec7f950258c861c9489283669fe704e46254f9184f63e0635a8c96885f1b1c1e6858d0d8e01ec27f8fad1b0210ba7a5c1390d6a27ca73ec2ed1cf93cb688584f69e5307bc024821305ea0e8a745c5b7071a0d82719c0f9026937e617382e904c91ae61ce854f05ad16262db913886530ca42c4458187020b4a16cc4db1c6504e609c83d10b0202c426083f30a7a1ae416c80331aca25d468345818d7204e41e882d90b0237e46f9ca5b07a635022c0c0b102721ae42c082d91ba635441e884c107e614f46b284ff1e5214426e9c4db19751ae609c83d101621ae46fc84c107e614f42c08dd30b6e37a61fd8a2a9ba7374c52c8a5109fe44e438986d91bd239ea6e9c3d31e5a34fa35cc0b102720f4426083f30a7a160435c813907a2160405884c107e6374c29e80331be604bc82c82d103ca053c04486430e36353c65784ff1c03136c2884df382720f442c080b109820fcc6e9853d1492353c3a48cae9ba70fcc29e80331c02053c0448e8b0c8618fc27f871b0d7e374c1dd8df30a2d3cb670d8d6b22713ca601987170e3a1afc32283bb204a022235cc5b51e5213fc6e986b90a2d3ca62da913c9d1700cc04486430e36382428885b709b6325a700d1570b5e1ae428b91391ba7136c65c47499c3613fc3a4499f8b6a44e24cdc6c10ab2036a4a8cf2508a51d2626d8e008d1b007c00d80708b0309ec13c826702720f440588c9703de1604515803f048e255403b821302461614794458182720fee1e98cf887cb0f941f3cd9b08f508f62da84ff00f60eac2558455210a3e4438983b522b104e605883e702721d240fb82d9054e00cc2c0823d1aca266c4cf910b14b6091c1f08e8a847b02c4153803312a240e434684d3047a14f429f914d1a9e022425d83f307c234fc27b8a58847b07dc1538033047a0fec4aac24720a11a3601983b921da1b148a68f2c87f728ac8a08a58847b) (ReplayFast.packedGroup 6 0x32a2035ccb3163230cc0d08f2914221ce47208649021a2e348438c9f00d6359a794cc331e52018473c8c9e9e5332cc58c81a11ace19246eacf591951359e040863d1baa02121f7cf2907de359c1e8808100c602cc0308fbe87df3efc79480ad14220fbc1e88b19196624b4498912d0c9245247ff8fe317d2100c7cd4f2987a22c641ed83e10966327c50880511e5230cc8968e6d80a232cc3248e6d1ffe05f45f44f29963232cc78e912d0c913c1e0c084869deb3ff40b68f3b0dea0004777c645026138de2e68e369da312dc0be848708422e3473c8c9f1cc22a6c483c907192d255e0bd8f068657196c0c3895706564482767c1751f793aae0bb8c9689a332cc0c4818b030630cc2688b8c8bc700a42f14e91821a3c8a745d089193d3a0614d82be9cdf010c7814e659c1e147a728c73119150d9e31d8d711c320d9a5efc4ff0a822f7a6fac54120d1379e2a08e469baf100c7dd4dcb8122006c7314dc99cf228426c9c27320c6190c320871b1b363a441f191289acf0f845084b69804e0222190c1971eb10bce19080d105e522c6458826f04d63242458ccbf04ea320a3fbc7f90fee17dc3f8489d96d2227444785fd116122762fd860f11392da630586090bea224a4e3c9c720522a4a4e3c9c7157a05945e149c782d205b453a499382c2020a4c7c15f04de02224bdc4b1223d0f0e20183c292af061c0938ef48277199c09d48b5805a00dc45a47d18f6a26423dec26703870ba4173826283771ef40e181bb0fd11ef63e881bf0f7925567bc8e4692670f8c23d492f9ae63eaa493c91105ce0bac0a64205806a081246ac28b08211ee67b9863a8f6b0ba4173828104c5104612384108f3335ac28a46d382d633da276c16f09d91a9636986a48f2b3aac7d644678d4e119a3afc3811ca11d2e2d585d2817b031c05e435986b218fa3a1c02700d239647bf47058c5a1c1426f473f8b9a147a381c41d09690fde0cc8f4908c20fda2ecc16705de09dc2db85d88d670f4c7c2468b84ee2aba330c45b02ae393a265c1eb0995197e2da91588bb33a2c359851689db16fc23e44d79b2e1b042ac84db04ee364a264c6eb213d12f62c182fe870f0e1c3a54465805e1a2a231c0311ff510be01a816705de034a102c2ef0409106e0b882ef1ace022220cc55f09e5104601f862887ef199c37c84a6872b0f8c25343598d7e0eea0aacaaf02aa2a4a1a9c39d097a07921a1cdcb02be05dc5b442f982ca05b40b58ba2859b108425a42cb87ee0b2c4e440ef81de2c0c0b58b2c8543106c06180e4843f271c4f28159139d07f60288f0c824b091c01f81ef1d02255205ec415080102ae2108dc880c30b340558061006602f2030c2a1015601ac166806104ce087c32981fd14920494635816505f107f606e82a703f9087e1338bc3043e2dfc0b682f99d6e3c3a10fc21f024a276210fc905002a087a0fec65322a607f210fc69d043d02ae2a682cc80d701ac16680610a9a02ac77084d31e1e0be40b2834285f32dfc0b58ba481571534092406b80c20b34150806b01ba0a9c2a682f906a602ac1ac435380c20b3415082f900d615341a9835994020594732435381ba0a9c02881fd08ca0d0e0b88c4a85f301ac2a68b7f1bea2e92035c54d016212ec03582810066148426983b91e1e3b3c0b88a2a80d727645e58bd300d60e541cc839d0bd22f542ee87b50f66181430487b90af21eda16ac4b3015e0f841f942a180c22b84166854d05422cba166c06101ba2d5c06e82f914ae2f4406e82cd18f2381431d8d711a7a379c6ab42cd815e0b54097812507c201dc166878685f303745e882a7015607f40b88d0285ab0374681817104ea3c3c7778cb6815700cc1d580851fc618fc7f48575010a18fc319863b00f602aa165c3f702e227da0fec033075607f2150c1711cc9087e0198f2c815744ac0288fdf064e178c0fd80aa83fb3c3c38180830c7e18cc31d857500f601443858f110bc607f408880aa819f033c1db41a589660fca092c4c107c24062091c59f08a504667378e6280df0a04291406180de153403041138a9a3b82077c16d02ee2bf2071c03302ee42a405fc5b91c5901860198061017b021431f86bf1e9501be03080dd006601bc01e80bd025602bc1f084f700e2007c02780bf18f202143af87870c760b2c6b887950382025a05fc4c120320b34162825e817b03745ab406f80c2037401982a700de07dc4c7899316ae295c8858d608157087c2648f9c80df018406480dd00660eac03d898f13262d5c65b8a572256386c028863b0c7e3f8c6b88d6f0c661afc7ef83b9064e08c40fd857509ae18941fc80ef015601bc08940ab87f2197c330869f017a18b46eb81a508c60d0c768841080df3ccc818862680c3038c21780ab00c202fc17c824704ce05ac0bb854d015e0b6c16a836f052604646ba806f0c9231ac794863d0d7a12e485b411998c20124123862912f6048a05fc2670156012403082470c5210bc071803311e23a240f78955054643742698e6907721d0c3628b070c8a05ac0414061815610bc071806112ae09d40b581770a9a099c00a80331c863a240f78ee105ce148c15082a309a616ac1dc8e630d761b146b88639017e28044938fb2817f03040588119024a23547ab898480c302ac024842f04ce23b44788e431d1207bc150854d0a463b842d5903b0186)))) (q (q (ReplayFast.packedGroup 6 0x225625684a4910f1774257881a8e1b009c386808490ff0c3c18682a51bf11c3672c8bda8dbb131c38686dd09bd1ece01b83ba816b0a6c05a47b189b6258a1a6c89510fe0d3444345ef8f5e1ec42f787b28f4f153429147a5806637bc1dd4775806e0d94206899a88e300bc0b98faf1dfe036a237c14f08e211ba3b7c7a50f4e1dd424a876e8f4f125c24c87a68fdf05ac0af8bdc848b2e94557817319f904a612281288fdb05cc5d747a58f661e94250877082ab1fb40aa8a828fdb1fb4600816b17c11fb60af815318951e860a6818c88e705c45d5447188e611c43d047e18fc2236446e816f11b51f863f0894d02d6247a3f0c16d02ee24523ecc7d90fc21fb425087f48fc3126424b87ee8fb31f6c3ec84950fc11e8e2d58fa688df1dac3d1846f0f613716016870b0ca63714041408f808a023a6e2c63f0c6618ec6b88dc49ddf3bbc37a4f7182d23cea7b0c5b51c593d7e028904e9eaf19448504e41834239027a5cd731e393bc60198ef11e393d162a48d029e5b029c6d94f2b80c22aba779c02d1de6386a788c1a11ea53c360838450865b082c1964e8b89b63a2a781c40d1f9d3b461778004840f089415242018056019a002c207000a0802758c06b19b608dc5244eab89b634526c5c0431b15133e2ab84ce87cf0f9c38c4243848631e216cc03905b13a8e0d0819718410936189830504993a860138ea11f953a560a9872f0c76400a749c455196643826b6ceed1ada3ffa318c6bd214501a6034912d0c61142603d84550a113a2e13c83589cdb10348564dd380420532090c07700e6017c090499393260584807432d865a42022d4cd631ba6349a1bec37d0b51185630a8dd890730d2413245fd8bf217f441c4e51821a3c42724ca2b1c5708dc0354de589b601aa35cc0b10d71378e1d68fdc833b1084883405b833a016a05dc455017515de0608f4485e715dc1794dd583de45120fcc03503f1373e26c8de29b9301247b04d9f87b637326c0c6490c7a3bf26bbc4b320dd359e0bd808e9977373c7d54cb984fe098a65bc07d1ae219ec0058f1c99670eb48804caf87be39ca655c3b90de211e2654c1190a49327e27f867d1af9159e2b384ee8a370fcc28d8daa992f0a0c8264c8b89fe3f42619cdbf0082134c1df8515080624ca20bc417077d2fa60238d8a971b0f443294b19867a390a54dc1ef02312846724864c92af0f6c84449318146411a496c2731955241e00c8e948f5b10340b98fcd0ea10ae63c5878505721dda3d5c1731b3e1d423cec17708c51d166ba8de50e8913467f88d36803b006400e8072884f007c00d807287df0dd4131435980660d64044436f80663ac41dd424f807e093a075c0ad025e13041f0807707e60b1411282a506de0dec72240b5a0b63612035c06b15362c6465480b51866029c0c28b8d01d6327c01b83ef195e398425d8fa91422100c1e98f711cd90fbe0758c9f00d62a6c05a8c33030a2e346548b19196605745f4817b12ae023c508801907a6051c76081951ee903ae0358a9b016a30cc0c28b8d014e32a458c83ef196502d658c8ca900b232e40358a9b1966068478e86490c9a388c33a86fb016a32bc22a84ad209e129c21485dd197612fc0758b8d21ae35dc64f8a1107b6028c39684fb0f3903ae6598b191952016478e80b5195e115432483ad00fa32e40358a9b008603ac87f8be9196e05fc78140b5884e02d45c6442780d62a6c6598b191952016478e86490cce134472f8a110c9618cc78683d107a63a2a1a7c1691e8103ae05a8caf19660664075864d1baa2c62075c15719660664256866b0cea366c78d81d5213e0d3c64b40b580d62a6c0218cb31b5a062c05480a31916284458c81a10e72192432686670cea10840758be9192e0e2405a43ef9b7236dc657817b17d205760d3815d1ada3d62035c06b195e0fbc64f84271d563eaa213c3ef193e0eac0358caf1966115458c807b0c7635c4363867b0f56241c6198cb9195244041e980591aea3d6439884c1196e28442938c8b084e02b42a687ac920f35c46c08b188f5724b40358caf07de327c31f86bf1c2a101403d8cb308aa0eac31d867b081624c401983b9205e32e21f7c3db07de2e340258e9287df32cc58c83ef142201440358caf1f5e18ec6b88f1d1866130439a87390d8e115403d8ca92136109c7e78403077a32e427d8e190a5e322c05887aa884f32cc24b83cf0a5e32e21f7c06b195e32cc22a8b1907ba01041df84031dea30cc7518b8d1f5e3f3c31d84ab1ae232ec8918cb91ca232a2035c06b006600bc0138c9f171a38ac508406b963232cc03584bb084e327c6e48a1107de3ffc5f4817d090e100c483863f0d7e359c70a490796323724508805107de025c0ca8cb31ffe2fa48578b8d084e241c64f43ef884e327c6e48a11163201ac25d83ef1952192c36586330c921af41e9908b1c2a39747884dc980d612ec1f78b19196602b41f98ca900b232e4195812f171a01dc6e486490c7a199c7688fc69b93025c6c7819519160b4472244279b9201ac58c8cb3084e3ffc795442796320fbc2138b8d00d632cc32486671dda3cae73f8be880d70fbc619806b193e109c5c68e79142232cc58c81a10e723cac3244f29895e17743b88ff70f6501ae0358c331e5232cc58c81a119523c5c7ac8be90c920b7c31e8e0517193ca65088d6787a6) (q (ReplayFast.packedGroup 6 0x40c20042db8902172428e8f190296051c81d85d506ea0c740da42b39a0e09bc675420f87d2146428e81c30b92173410780191d120acc23f84b7086e100481d830b062e0c6c1d182db05490ace274803f09c63a2427e82930566006426985190afe147402280490422070c21c83d10b9217341fa820f003600940fb8329207637747698401029e10a4222857b1e1e34322bdc2930e8a15b65938061166d11164d98a7514d62adc56080511f5a1b3431c86511ca2027454981a71f362a0a194c30b062e0c6c152826305b60e8c754891513420ca415c87f706ae1e42194c329088a17ec295c60911020d5c3fd4445874217d43d743a190fa0d5c3fa4329872e21544118859108a088c2b68328872f17ec30488688573219443385f710ad0ace1f48e89072e111415380190a32147402281c3087217242e683f5041e0a9418d830720760e8405e84370566341c565826f05710e5e2748445054e006428c857f0a3a01140e184390b9217341fa820f09c60c5c81d8ddd017a10dc7cd83e9074a0acc683839706ea381a1cbc3971595111628e801b023110e62e48591087e40ec21c8400872f09bc3c58777055e1e02159c89d072e11141598897111a17dc44d444590ca21343068856872f22741cb882c88272cdc68e8baf1ada30221fac37d1d110e5e1c0883b0bfa17fc222852a86ef3ee46d5840309a6444c23d436d8a8209cc05a829b000236921b1cf4b1c090cde02083df02410cc619b83308673120c74f432f8b56175a124c249007e01dc213832f042503ce1fa80f30dc6104a199c57b06690c8e2748520861b00c413a808485234104557425da0d6129a096c36304420c8c096424f896237b2097c1810155048e2a485208203386414d8f3881d7191c7ef40b7871205ac836409f825e02b426083e10b2e01dc05b833307e609740918e6900e200fc04f81e305a21a340758291015a04bc1f08077098202dc19983f303c60b440918549074102de1f080ad025e01dc260830d06720fcc1bb91230202152412e868d0b2e03ac1b680b682030c641278100816f1a3403b80b71cd2027c148430d82060c342ad8430862701041df430d87c213040568313061a0fcc30d8103015a04bc26081e507c21a340758f2707c202b4097868d01d606dc1b6c36d04c90c361f084c1020604bc1864313820613041f080ad025e01dc2cf830da22e114a091c4c106260c3418b8315072e0ddc218855b07fa048a1bbc44b0e8e11421b6c36d06ee39122cbc5972209262e03089778a9a0f44455c4c120310cc611283308c0722a4455860311190c46201831092a735c427f867b0016363a4a6c1391a051c1e8138d731b1d05660ac81711801122e184830503690ce619b833908a10a8638382a11daa122a493c4550b6a3c22492c23700561b7a1a8c0b908b6103476086bb0d8235bc2ac8d9b06a1247e29185210b5e134c65542f7895e385a070c0e105ed24567958cf292230dc40da4903881a11dc37786bf1d6e0d92476ce231f3e11e246ec4550ad1235629f88d491b7060c84648d58b6a444c7b048d18806426245ac2731afa1c4c38e8d710c8a363c000902690ff060485785770369218e1368cc090bf09b411b869a90bb0464291484b82fe39ba00ec01d107f0d1c0a647499faa3ffa129c2250e92094a3e8cfff034e118405c813b827619223dec3db1ce51ec61378c4a8e930c141524709850e097a36fc0511fbe191c6c7469b8a824172314c10708e1179e17687748ba3063c6db457d84f2386a2b4c07d0cf50cd619a8dde8acb0dec74d433186f643ba17ec2f30d363e8a025c0e90096012427942fb8afa0bea082c57d06620bf207fc10501fd03ce07981148ac33764291450f8032051a1e6c4ef05ce258a188c4d30f490c3e1e9806085d30f4c1e642e785ce1f4449d42e781ee0c3c18683030622143c46e893b0ac203dc81684ef05d2362c45a899712ee0ee435d830d06220b9c17584ff1316378c488814d1e3205ec0da456181ee24ec46f80dd11ba23422aec4ff0dbd0b960288d9881ef157449d80f70f6a360c476897700d6264402c88df05ca04e44928ef113151576277896281ef13bc49d88d5048e00fc07b44ef92761584020825d0ad21574057872d07ba0fcc1df843d00ee091c3da84ee8ac324ec181830f06220c34287825d082224944768051061a0c440da898b1e3a1924333909512063d24493441181620d3626083db07e509763de825c85cb237c13c899084bb265c43f85690aca1574186830304ba15342a785610bce377c172841109de1cb44c8899d05d22174431885f0a6617e441f82c710950b9643f854d132221fc2ae854f0a9a15942e8895304ba21fc2a6855d0ad2236c277872d059e153c17382e5133a01ac2db87b106990ba63d8806a85931c2470d425d8e920b24026887f05d20b9c46d8629058a097246dc27d10fd0b2643f82c9061e0c34181831112c6143c46f88dd00c11d2643f854d0592265c29e88db061e0c3418183111322258c28788df0e9201aa46dc87f0a9a153c16489970a7a236c012804b1322237c481899d09fe44fc4a948db861e0c4470542c991b621fc13f887f05d20b9c6d482c904b9236e4b1887f0a9a236c4cb853d00720c3c18683030622264428784ff09b6050446ec3d312ed236e43f88d9a05a01aa235c46b1965) (ReplayFast.packedGroup 6 0x96601a826904b11fce008820489db16fc0238fb90782100c2698aad09d91f462df8e1e879316342c783c88f9f100c49347cd84ee09660b382588f7f043472047b38e620a6c4aa4075803201d2127c16f049d1ebe1c48e4a8f2b09a417785b906c11e4619e90e88f1716bc84f478189a622d2235c15b17c1086e10d89fc85a7384c235863a8327064c3b44125824a0b4a3bbcfd51d911d1e84d87128e8b0bfc83a80e1083e114a380c40d08ed1b8e47686488d9b3a5c6bd469d8b7e312a345c15b0fa1186e0bb8d7e828b05e40a242e185c20b8c31241c58cb2439a0b0c1a702c23c520ddc1bb038a07040de87be8aef116c380425985de06d68738204828f00b41dd41018182010c0a38577036a096407e40db83423ca206bc4ff0a820402001c0db0006035a30bc4d308f6183e20183bc8bfb097c2ea8eea8beb09dc431439782da0e5a2ebc3091c7d167e69b8d591aae33845a88ac104e6165e14d857b80663bea2bccf5b1b5e434a295c27118f114761ba8e42844b0894864424d844a0934152441b806a106a224c02f08910d0e0ac83428a3700cc1dc431387ba0c4a1b9c3730c2d13f600d8d868133009c04c4367804e0d9a273c4ff1b9d106e13a841a88ff0eac7c744638a3636a2092c27d0249112613d9142888b0eb487f443984da3e1a21bc16f219d10060d38be087ef434410b43f5814e38721bfc37f1b4d0e9e1d38cbf072231121d3c38b071a30da1d1c8b115522a741348a98874305845fd439783423c521acc2711a0d0d5e02c8ef086a3009c6fd433b802207fa19ccd731c310cd66b98e1a828313fc6f28140862f056c18b432984f616fc0448d9d08f50c5e01b835085d700cc1378e9901090a860048f1e827f0c241d3410380d609e434540bd82e2118a025c4e709a6012c53a84e9156602f455e8aaf09c63fac56083650d82366c0ba840d08aa02fc1088acb0b5e42ca05ec0bd11c2237c081817d09763b4a081c0bd155e012c53a84e909a62a0c0ad8b1902061724150813f0d750a865598a750f66100c150413f9ade04fc2308ac0854312dc242410389c6139c27481ef1fd6398a05eca6b0542147428c8aaf009629d454988e111be0bac55e85cd0b922b2c81d838d1582158456481a1095e17741fb84b31506206c44980bd02062442175c5af009629d40b384e91566134c20683168543012c5498ac105d60ca425782a115950ca65578aa5156e29d40b38a6b063b01640d0809706173c8471a42a18a920a82175c28b0f4d0a8627184e709d23fac291429185222aca061caa51c322b22025c4e91566012c06189b305230f4c55b40c389d22acc02589b3005a134c1dc86bb1ae22adc53580531db9012e0258abd158204ac535809f07c22a4c0618ab68097012c2b940c380b20a4403b80af01850a4612380c385222a92025c8df11c204ac273804909c6108415082cd0b92120481d80c30096371c8054291895a068478e864d0cea0a4215cc24700ed031e17580c7207501a615c8069009213a4269831d06522f0c67e817106150ca618e82b900d2012427484d306522ebc34e900886530c7415c803f004a13a45c68a3312ca25841e881f71f5e34941b38b36863b01a4024804509d216bc2698abd14ea2acc557840d02ea0c5e108845515810c2e1e88f0f1a290c0e181915317850c0e0b9869c85b7115410742b985b612a40348049007e011401284e90b5e134c18182b9061634545e18d2f0d661304635430b89520c0c1858d1d175e11540b98eae861712a47808bcb08aa1a747574303957a29d45598ac108aa1034811836485b701a4024803f008a009427481f70a3216bc26982da85fb103422a821085b70ae416d8abd14ea2acc560840d06ca115410886bb14d6271c6b88ab7159240643988aa485b70bf468a898313022d2c69783d305b50bf617e8d1d175e349459b8d0d1f5e01441b1863b18aa35c480c873119910bf600a8f01120a104c57082db8772429477942b9949226cc5198f0113b108467db8364841f12ac757406985fa0b6c10785c90b9a0fd427184e90a3a14642698211009200fc0228303009200fc022802503ee0c2c00a912d1e1e454415c832900d22d0c4bc914880d300943ca805308523c34034430b91be23844d98ab70f2a10a46ee844884230b6c2e485cd009200fc02284e309d20844181cab312ce33cc5d7896302e2377418e4211807e0bf416d85c90b9a0fd41088049008a006c28e85191bd2104c6f982b906160ce420a83030fee05c446f88e120750c0e181852b07410c0e2fa85fb10f60d5c3f942b985720e5c42d85f510b10bf616d820f0b9217341fa8211009200fc022801b004a138c27481f70a3a15fc28c84d30b2215e419a830306763b4c6ee844b029e10a418e83a30802104c17e8b43156e28fc69b8d6d00a23054778831685fb0f4c4d98a5b138a294452c835900b217741b18f150f9e211c0d482fc882727641e98bba88031f34424884310a6213c42880d10c1e2f521d1c30b06521e547878ab6865326cc515806104de287a18ecab3166e34745198d27175e343402c84131f36315408684af1e450c2e1858b43156e28fc5dd8d371ada014460a8363062f3e6c630430b87a626cc4e289d914a2016408c83631f36280216dc01b0a3a046400c84b70a3a12042ea814b06ea051c23f82db036a))) (q (q (ReplayFast.packedGroup 6 0xd9635d8364866304e452b42d79f16130c2c982d7066207826fbce4300d532fe03089b28beb17d426d8cbe8a97152c2e685228fff059c3ff4def845e39f26f6ce891969147e13d851e9bd300ac0148b889bc717342a5806e8aef16fc66045678ace330210bc04d1d1213a414281ef04a6085a191c1970aed064e4e38192858b0a0402684e91d120c8c1628e829b9f100c23e456784f6159a6dec043031d32de22a8cb690070a0413047dd9bca0ea440187dd01161dca401c3a91bca200a6dbc54117be0a6c38e86971c8d2cfe2df84db1eb62cfc36183e321b52cfe7db8f5a861705bc256830a8f6715043d9430b83420c2c788430186022cfa6d3ca8b0fdd071601781c49b4b09bc1398d029b47136c8aa4d3185de05c4069496b84e61e92180cd31204e18ec6b886430e4a1a544b583011a6136461398a8b010932a66b98f528c1b183477b4a8b8c862a2c31d4a8f84de2a3c043496d82fa3b4a3f6c26f005e05c46d147b994f6340a1c2d02106c908b628e822c860325b41808d32846b0e1411a82ba86ab0a6c2a0826f0c92193c38a869519160d5415f45e1875a32a22abc031210511ce3f6847319e10e861d08cf102be30121d0c177074114062ab8eda870f1ee40434369895a115481583690dd613fc65b436983421154815816f0dd61bd46b886d7196e19dc78e90570136129c28081d500ae17841b483869aff38946424d7b8dd63ff23efc4990fbd2a2e34a87251ae20c023f7c2731efd197604383f902a61fbc5fd43f995161fbc622434188c2069c533433fa01a18ec32a41eb8802025a084c0b902a2136c1778205085e0d6c0f481eb021e04241a0833f07f219722bcc4ff0af132fe8788f5a93070eac4c18e18842305d41084cbb82a23f5a655c3ab13063c42654c9830e61127e24f86068e53009c394449f8e3e127c7a94c1980d62f0c1778cfc982b0c1c1524bdd977e030460c461b9c5626ca1e1c1770785159e0bb903f0c35156e2ad85668ddb06843764bdb80b225e25c6c0591ee12ab622a816d095a404a42cc6490cae1a0412c41c582e20712252d06b094903fe01080fe8787443442c84d3078529f665382ef17710dae3f9842e860309cc2a084ff053622d41b68d8f0e3e1cc47a982bd0a6e088c81b805506d60c02533cf531307194412143058bda0c12444c0d11111254e0d090a11e421ffa46fc033203522ce1d2838d111922be0a68021107122a60b58cc0913b05ac67a4601953205ac65d4305915a43e46ec83050c011cf60af873c87f300e417780b913060362171c3f905c5225e2d5873a911f22b487c888c90eb3f4c70d4867896e21d2427c5e51bb239923dbc37920fa0982186c30d1b3a215a2b4cd71218615a2306d06b1c2d17fe03d8d710cf6149c39a42db82ee16e416d45f9915a206425088a48bef22742fc85f70c1a17fc45945f78bf2227444d85f7112d189e14285228aaf3a24103c51d040d0c162f485e5060a155c6ef460b8aaa299a304ca7d11bd138e142884e88ff219c83940ff803203fa161c07b08fd0896161822483e3138c0f8460780fa254a171c2e30c4d157601c8d90825b0ab409640b784de02da273c58d09cd0ffe0539070848701f42ae41b78486315207ec0fd036d092601f8073049239a207fc3ff01fe10c2302c605166a314c0cb8c068c0b100457f819915d9180e30485fb0f6d0916122830314ea05d455e46018c061804457860b1121180630386050c02223a2fcc89d1b7a22a42fc888c8c8f191c6c2483782d21bc21a7c10d00a20d3a2f9c5f3105520d6021817f012917ce41a85f3106d2aa6644826f1a012a660d0816b0ffd29ee0ba80be8e5301441cb46738ce619c43338d710e5129a620d8c4a8e03172c2fe46f186ca1bc438040e384de038a108c40d0421299e5c2826f170d268622a8f028b0b0a4c2c2499d8aaa2c441378b0e93371554643826f1929265e2aa8c8504de324a19dc2ef02e20cea2aac27504d6330220cc5550831071617780bd0836071431f4991881a0bbc19dc33b01b11e560ba838b0b7238b47da87948fff12bc86646a98ffe022c3b644018342100228fc02f22610c4628f8311090919e611a82ad0cf216961ad83610d5216941a249838812103c3744981872212c40ea4979805e059475d8f1c8d9b069c366496785da0d8218ec4ad063906460c880c10045258e7248cc092ab1fd470d48df939e05dc4ea47f584f609cc660412584fa0492212cec51c0908360a7812b041a33c416f8bfa87bf1fd45a5420d87be109470888df1bfa083403a493382e233ca488c16b173d24160b88cc091db34540bb8cf291c305b40b28bc691bf109409580e690cf05b4433488183de008a43ec52506ea173c1528207060e03b243dca691cf2299a43ac4211e0e2122261c4c31f1921a62bf85fc90cf05ac67f486597da2e4450b82df198904ee09d8f588b1f163c1e7486385de05c4001485b84de021a42cc5bf1266253a42bc177017d21560bb8cc090a717d41388a0a90a3056c6814585867a0982211c2ef00d50f1617f84230b0a0f12427c1ef10b9213613f8f8a8eef01643bb4849833a37dc8814847850e13f465448459c4a01aa421c28300d520ee53d90af14e120b67a489ec9047100c12c438d8f5e33ac1c68cc08ff706c440447f785de21d23fac9c51cf22cda2c0c2670b01) (ReplayFast.packedGroup 6 0x37ae6678c3914321ca46684d3599c230fc3948a1e981f35346ab839718f12a267e18a4893f70f24520482599ee34d46968a9918b9186e30d8aa48fc71dfc412808b0fc50ae61f0812b015e0ae24f4c3ab1bd520561438e071b29198626d86eb0cc233ac25f83a910291cbe257839110110976256825c8d8b2f0c3948b7e8ccb1a2c5444639947a1cbc4f4461180b20d8c6a4457b87a20f8451e89fb1e9e28ea273cf61181d128668990a118a10f261e98d3c85c331041a78ce2855b0f4c01680510d861aec36286db1ae21b1c31c87391b0a422c7ef849709420abc1568610855316fc680423b827231aa0f6c1a70cc903d601690270c7e18cc31d86c71ae209cc028807d0af63d648458297052a03d401683ab05c21b1c13983d31d9a1c347798fe30792178c11d81ec811f062404741d7821a06848508f2103ad065e1e9802d0756014403e90110fda100c2d783b70d861aec362871b1ae21b1c17086391b0a0ba48458fdf052a0aa4215851309ce145a09dc0b902a2065c09d4ecb97220d8c6634e5da09e3d0472e8f3a9d931fd47784ec5999e33442068ef49d7b027c63c4ebb89b60bbc1b0812d00093ade0d887dc8eef02e40a887769d5f11541084ea99bca3c02750c1a121c511ae0b3846a912f338461f8e9517e90a2e0bc828b05ae225a74fcf2d05e93a6e5f78b931dda334274cd00d1d793a5e4fc89ff0756366247cc2ed1dcd13ce60f8f171a6513362bf84cd09e51f5e1468f6c8f7706ec3dd88f90fad369e52187291a65354e69d8ef51a652afe201831292232afc48883871a6524466a98273157d23e608381cd0e4d1f0e6f28d1c8e4f1f0c40481c70fb51c7e51b8bb31e6a3032387c3a90ee51a4e1cd8f4c8b0b2f3c2c28cb48b43028c50d45899336165a27cc54109fe0a6c1c482710f66391c83486930d2206840cf87151ae21b6428985891afa363c732871f09aa015c2d0870f09f114ee22a8caa81a70594017829b0a8209cc3f787070e4e18fc003853b0cb2034c16e8da691ef23dc5d888f9151609cc48880869d07218c66044a58342129478847278e421c9c392863d0d2e3ec47be80868acb15941324e7d8db2127a737c53d06ed379e5fd8de7181538be68b8de719e127ae13c89788b0b218c6804501947a3c5c4f544e589ca39521f7cd6f2086161217ac0a7050e13f46d4809304be098c0bd83ef0cb63932113c0331d12140414984d31ed21cd206fc18700920a147218e8903de3c2c1ba8e2f054a0bd418c831b0456121c06f8226912f15347218113112e189a734c26f16d1257e01f850f850a390c74481ef1e160dd4287495d92be25746c88cc6917f34048a38d208dcb22fc01789d08d6f2fec607844916cd0f9e26d8f5b04ee1b921c9cbdf0b7e0f9a10ac29b09fe150438f8513057a0afc1c986b70429399627f90c69c8b25947224679855219e2084c2770211256e0ba895a916706e4459433b84ea0cea06dc5ed01b504060bf81008d571ed43554b3f84ee2cfa11ac26904692aa62aa8aa89bd30a147654ba983e63be24c8c02d1bd119e6110867892b700dc4c8433b805e0cea4acc95b12b2369c5d449d380b201444e94e599bb21212728c4c5073a153c72886b885af02c4262854f05ad24766278e4b186d08a608982810451246e48d891d18da364461d48c98a923f9a463ca1b149623244638d909ca318841be86228ea3386c3a889ca9be33a8431d8d710cf614bc39a45859ae235bc04e8585027936066c08e188d570a0412f8ef91be10d1635583449c97360439848c19432290446288c31b2122fe50b88bf1182364451a4e499232245c62b8d91186d34c60ca90af08011ba681386430c761c9424f86e890c709d405e86430c7e1a1c32c87f390c623443f98d30982b05c403080bd1dfe305236fce2b0dbd34c60188d309c8b25846c88d229c8314641f94e3f84f602222c3c38904d20aea2c1c02b00a208dc76f42ff85fe160c2c390de8c8f06840cb8bf283fb014432381fc9503068454043f783de0fda540c19715010e9e62d8543074d38d62958588874f0a6c4fc8c5b188a38641d3852b20cd15e62a085789c5b386432787251306126c38f437f8976455c1bf837303c1160629f85b70b12160430848a38912376445145758b9a42ca29bc5750a6d1fee1c687fa9b4705c460a42d7873a0b5a654c1971e29305617780330006034c1da80110835299e2008be108c2299a4f0c1a70cdd26ae13b840d02ea2cfa466cf611a0d232e13f87889103136c1c2484784da09c464c47ed83061222399cd1100b22cea388c2771b45049612381248def022c291422984523be438846e9919a270c4658da713ad0f5e37486d107ad127e6b8849e8dbb1b7481a465b9c1e211a10fc21f136103b60f782850a4a173c076450f982a3ba225bcd5917a61a2c61343718c7a369470d432b91a200120eec46113c103f60c1850f1ea1039625b81870cb61084093832b009203940ee873300420dc407e45a7809e22022c5d003032e32a229cc26b1415087e4d189ab134a087c7ed42ab87161fb2075c2ab056a03ac39a45378a7640bc35085390a6e169c26386f68a77162c2c6853a9c3f136c2ec4e119e6e399a705c9f713ca26ac4de8e951a01380626d86f09bfb01bc42e8dfb8afe3baa6fcc15f13d9164e13b8e00843f087c4d2815b1345)) (q (ReplayFast.packedGroup 6 0x7c46a680992246033c6a8844919f905260678cda81eb241485d407980f20152076c04d082e139203cc07920923862067c0ed019e11a467080791ab103b6067809903e2133c68e81391aad033e260809900aa03b40be8f9b1cfe031420a80f5019e02c4891837f08621dbc0ca893320f5033e07a80cf01da39fc66440f58132015407a81f102720f2403040f5819e13040768f9b080601546608171216a0f4c66940cf81da11a403c80ce81db01546b6815901da100c20e8c09216a41ec1e984d081db01546b6846901da01e461340ed82b201546b684c10132032407681491f5618ec6b887350526121c24285af01ea07c425a8cc119d6396474485dd17c61d145f782ef07a621da0a4c09900aa35b426081490a0e03d42d7848482932fd40f884cf1a4503d604c80551ada03b406480f50292367c26783bd17c62fdc26982790afa13fc3cc414998162fb489186b681eb01546b68c2500aa05647d5863b0d8e35bc322907b075602646b680ed019204e4121849d21163a6a076cbf903e2133c61481391819033e2608055005e432c0be8f9b1cfe16bc062840301da35842e685c90bca03d40b8832b0c7635c439c8195019e1f6207accf51a0e33ec1568e8c81db13047cd817d018a39fc02a87ef0c7635c439c819502920de406787d902e233d407a8cfa819f10542184079819e01540288d8f0c9218f4195829b005e1c1c15384c10132340c0fd822d00f23eac4a389491c863a246808375040e0a946b6830717f625b40764079898201540a781591e32432c7cd85c903860fec03c41c3854e25246ee81c31d110c0e02883351b1d08b602a809900a2363c324863d03f60a6c70d832b054e09ac458807907a6324a0fdc4c11cfe10740ac83bf16d2006c13381190909033e02a80511b1e192431e832b005e1c1c15380c91a06033c67887bd13360c0c5b440cf81920c0c7d5409987b602641e880551a4a08b404c8055019e30246b68d1c819f0264067802f1a4a391466480b10982348c1e8805502fa428c679863d0a3d0266067805503f612ec04c83d100c2358467480f51a7d02660fd83d100c201e414d8ce7127224f435a8cd3225a02620fdc3d100c2194c6a780790536336a067c0cf00aa0f4418d807905360a4c1d5805100fa01844828e89216a3eac787870b00d618ec31f81fb0c66178a18dc0cf07b613041e8805506360d44058854d1a3a33cc6b681711812432c0be8f9b0b9a0dfc3b38769087e180c693435180aa25944b08cc9124a0d9c679832b82e239a218dc0cf07b60f4402a822d80fa343468a8d1d075a05cc7d784551be106ae0f1814f1dbd033e1ed83d1019e018469240cf87b634941e8805500a233a476c806b1d4e01e6017873506a2192431e86bd019e3eaa02ac09f00f208b402a81178a9a104202ac055145a08b403c8171005e1ef41ed899511ae288c509826f05de02f452a8a430c8618ec31f8e990d0e1ac46b886591aea3d6414b81a90cf2015e195833a80ab01e4116802f019201545138cc10f7a1cc4505864904d6340431e86671dda02244f28e7f0c11015603c822d037200bc0b8831b04de0a6c04486430c761a546b887311ea636141ed88c51186015c02a8e73141a28f443182350356045a18dc17100f208b4017807d1fc2286426087bd07b60eb45048275143a02f44318e990c76041c4f18d710d8e39fc6ba8f5914361154842852f079e10a424b9091089501e603c8a32845b3ba429c8079005e027c51a83db0dd208b418d8a210c723eba29cc079005e032404f86fd0dca0f6c374853906351bf604f8079045a0f6c519422d845a1ba601780c90dfa1ba450f91230dfa01e40dc84cf1472112451244cf8976448c6e6841d099e0ef237ec4bb00f228d473f8dcd083a05644f783bd01721bf45109123099f133c72d84848dfb39fc4f7829b1fae294a31cc63b1ae21cc45204539819201e437287f51dce13fc0b9802f01121bf4321863f09a61c9432c83bd224a100c85c8a8b143d0c6e4638a4c845b448c1168a4b149e29342248a28845b448c5288a5914ae05cc03e84ff14b63d84375909b147d01e604f8079027208b40308dc7148108b603c806112ee01e20f8c54d115501e604f8079143d070e11681f080f3027c774802f01921ba477b85391dd2027c06481c30b2e3fb4321863b1c860a143588d71067a143c5138f53003205c40ca807914763c0482584d30246291203cc0790c71070e13782671dee14e404f8ee9019207bc74481c31e161474152831b060e289c26085e7029e182476980ec9def3ba404f8a41125f36942cb4539813e3ba429c8597147d14e613785388bcf24bc398421389a6179c1094ee9813e2962773c541143d39561ed8e54944b311404f8a248fa32f7c1cd87d09c4309bc45e496797be16fc1c487510e3208bc35789671c411d462a08bdf07124362293c2bb0a4e0b02366c3910712170212ec1a104ba428230bc1630d99145e3a886430c821c6c6cd86170a2d1d467d08750841f11540b985b5041d3b7e0ca907a9dbb063c72f4e5382a641ea2b8c07d1eae27a2192c33f198103ce84f83250ae203ca705ce531a0d371e1e98a569aef0f84095803d084212cc88a8d771b8e03fc0744df99f5637e4705460198d635246a8860119f93b6e02c8c3f19b60e5c6704ed599c6337451087291881) (ReplayFast.packedGroup 6 0x2874644810d1d05026604c8059003a033c2a485cd096a148c20e826712f2331a067c09900b2007402a80c901023b2c066c4b91cf210741ed8d9f01660ef424283f30c32156c07d4099803a330c73c841d1b3e3f8425a8c8519a227ac66a401d803a034c669822d003b034c1738e050c7635c40178099019a01643598f1706c601841e88f59032a2944610898d015e091c01f801d024103360928e050c7635c4259806107a2033c51f80af0a160332067d0a11a6d02660928e050c7e1afc32c863b0d8e35c432186b10d0e1c6c3228165005e01f4259809900c602bc1f082d50a16153482b80cd00b23c5c6ba8f5905860d8c11a819f00d635641278d56819b350469b80db1a7d0266702863b1ae2026451f810d2142329c60a8d008133026402c83631c0a18ec6b88f590d66190c3588165005e283c2808d0105de09d40888c148133381431f86bf0cb218ec3638d710c861ac4343871b0c8a0594017807d00c2033402c86b31e2e35d46e3905705860d8c11a8a59053e0a7404c806a819b27ec702863f0cb218cc31d8d7107560594017807d019e014408690a100ce329c0fc84db04f20332067c12508d2381432186870e3619141d58a3d141a290c1b18f8309b609e41218009081e08140674125828e083c3598241024a06a45248ea914ad06a603083d11c0a18ec6b88f59033e35d43638059046a0d8c0b282c320ae00bc78b86b30c7e1afc32c86430d621a1c38d864500fa02bc285806b0352353c6a6824f853a026604c8cb2835301ac70286411b360ecc2068f011f0616a41278d02824b083c1208e050c7635c46ba82930d6603240d48a49015e04920d4c24100c20f44107805906c61acc2068f0109a606a45284241841e08b602c836301a63382107c0d319a6051c6978f01041e379469e420f9a7e051c03083d11a5e103478084d30352381431f865921721afc3198645005e083c028810d00ce37bc238420f875629044628243045a135426c845708b21a920d4c0af2156091c120807705da18a20a3c14701a606a46a48f0109a600bc02a81131db506a60a380d31a5a3c04269811319a1051e0698e050c82366c33a863b1ae201540d090a121ae3d6451d8ec50af602bc285882481a70594702863b1ae2190433a80d303520a54201840d055e051c14986430d6200bc69d8f171eb206546ae8165041e0e24680420f9d1232d4611826b1a021e4410742af8342438c7ac8d471a8612d469942958352034c70286410cea18ec6b8816506de134c15782950342438c7ac8d471a860a5e2a4873e852b0594702802f0352051c14b829301a6265431d86c71ae234ec02c8f1720ae08d41588294855f3814069863b1ae20abc0d08f591aa50abe0d4814701a600bc6a98f171c0a059414b89950c761b1c6b8805920ae08d415782b19a0218fc32c86430d621a1c177867906750abe14982959bda357211ac58d0b1d06a60d4827306ae034c6ac422d87b20eda0d4c0d31a7d051e0698e050c7635c46ba8d3e81a70a9c702863b1ae238643988f1101a609ac0d48da481a7381431d8d711ea63c443988e19054e190c34a8147035234f414d85412236034a0d4cca70192143c01f8a3c828f3814321871b1e5e18ec6b88f53033e363c2c5873105361ac434a8165035225f44bf8d03046a0e2417781468353381431d8d711ea6067c2c58f110e62363c14d864302ca032400a814983ee1ac434a89711a0208d41c48a7d028f41dc2d24111850206540e08e3d1ba6098a067c4ff0a2214541ec86d10a7e168c370409989fe09e47c184db1b2e1034204840f0a22145478980990a7e168c26585c2819b004431f86bf0c861a1c0668146813309ec0b28e8b1356368c75d8409021e16cc2334079895a11540d08cb7218a3dda02ac055019e052403c8d4f1f5e18ec6b88735029201e46ac84c100aa033c0a480790132353c7d7863f0c66014401782a71d4e38ac033811100c6094414a82970526196431d8d710c861ac434389951ada1ce40ca81a9045a17b42a481730a0e2664613806b0d4e083c135872b1a0a0cf42a382ef06be0cec2368832845b359403587951a09083e6e9826483f70d244574099829201e46b081fb029201e404c820f0a123492107c14900f2033c6a7409980aa07ec0a4827305920a4c6b68079019e02641078989130e307c67f822d196203b40f78838845b1cdc31f86590c861a1c139823700af0bbc02b420f83f601540a480790132341422a81730e6e19046cd863f0c66190c35882730592014401780c90b7e083c84982af05623684033420f8e6e19046cd86430e3609cc03185bf0786145a0fdc14900f235620a4c1491ab202640fd81f122460524067802f1a9e35941078d6083f7052467441c387a63b020a4c22d0292070c7d786411b3607ec670422d8292070c1168ce0855b0eac121422d8292070c7d786411b36190c38d81730132330411684ff0b7e14243fa90930a2a100c26983bd199108b611681490386339a116c149038601547d7863b02e619046cd84c1013215244648cd303b711546b887350d8e41ec028807d075a426c2ff852f079e10a424b84770fe2100c0ed844a83f733ac53d8cc083873ebc3208d9b02e6130404c9123203214f40e184ff129e233468041c3813207c48918faf0c82366c6ab87b91ac5052606780990292))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec49a8dc502ee326207dcecd061e33a2066ca59004e01440b08d58817b4254032409984ea22f2032c01d17a5015609880790c75007602a801d18f6026400e805518c2019462a830f01f5019602a801d019a31ac2598c61013201441ed8d9f083a01ac1de84d31896218c05e82ef04ea041c321863b08961a1c3638064828f3a2461640cd8132007402a8faf0c7635c470c8c3f00aa007404c8faf0c7635c439a829300fa31840668c7909fe426c63840cd82263a2476b84d300d6079c5344065800a10a403283ca8133015400e8a01003a026402a8c7a81330264396801d00aa033407dcc3f18c2049462a40cd8e5a007402a80cd095212cc62a8c71134231aa066c055003a0f84057809707e6153463e8c790892312a04cc099003a01540668c7b01f601540a38125187d051e02a802f186e1cc43d886490c7a02240b88a24824b1ec42cb40fb80aa00bc1898e7901f6049448d8c6e824b0eb402a807d1f5e190c31d86410e3635c46cd81250e62310427f9085187904960b983e100aa310c63f87b1186616fc62640fb8806134c02a87bd18d63ebc31d8d7101f630d40e28c4c81f71ef420180550e6230ac0e28cc0819b0f8404c84d3003a015405780cd0626010473c840301f615341f984a9087a1a3403b80710496017463580551f9e115449086aa81f739e404b805501f605cc7d786411b3604946408c751ec231fa092cfaf0c861c6c02c8055005e303c088c65f18f903ee02a8c6a819b007402a8c7b015e026402c83ad003a01540648081019a153416a80fb18a2314c7d784550c7615a40c940fb8a9a0b54269801d00aa03ea066c2a7079a033207dcf0118d5033605783e1075200fc1238dd504fa17541ba83f70abe092204cc4d3003a01546328099189e3c0462e80cd012e0b54633854d18c6112462340cd80aa00747808c5d18ca30e414d88b50f62318c3d28403096a319c2a182ab188d026602a801d18be015400e8e7918ba3ebc31f86590c7635c40b983130806319401784551f9e12ac6338097187222d46c78c63000e1ef406c8c2f05de311a04bc3e10199007604c801d01f601641ed8009012e10746cf8e79077a2834269841b144d03ee04c8097003a367c73c80fb06c6340413a8a0e81f739e44bc8a5081db12cc7134099812e0074028810d07b6367c035886306c6340204bc099012e0a9c00e84ef02ca00bc07d81a902620c8c321863b0c7e190438d8d710cb2366c03c897318260f6c0d981950292361414981fb01da34046538275028e04940888d3882930f6c027800700a205220d9c01d07b6025c0b2802f1e2a41ec02780070293052451e40798dae35c403c41a981f634b40d0801d07b6025c0b2802f1c0a0d8c83d863f009e001c51d8659029302bc18980411d3a01c207dc02f00b2007404b861102620e5c31d8d711aea0a4c07d8d01028f1ef42a683db054e13bc089806f1dae200c26984e103ce006c2d5841b077e24ac75a40fb805e1844098863b1ae235d414980971d0e00bc30881310c82366c31f86590c861a1c38d8059072e03ec00e4125805e04c432186b102ca09d443182ef021a070452985bf06c103ee1ed81651aae01ac13c8d0102221fcc0868a50819b02bc28540998132033402c812506c6352a066c099028e007204cc099003a05940668d3b148603d60d0907a819b032402c83db1b3e0d8c52a810d0b09026673c801d8132016400e83631a39026600e8d0c812f0074017809701f602640668d09198604c431d8d711e22342a066c09901f6025c00e8059005e032406681310c7635c46c78eca819b033466240998132016407d80970292033466c8f1d1ae603d20a4c09900b203ec0178131072e18ec6b88d8f19c1026607d809700aa00bc0a48131013218ec6f58d711c323c4451e4149812e03ec0b2802f199e34b41808f110f7a1924652863d2105026618984030e5a134c04c80fb026e059401780c902623bd4321863b19a225bc6b8829b116a3d4c6c78d39033e1ef46538aa9029103ee04b801d01f634440a3cd3b1aa62afc6d340fb81f60496017805902430e5c6ac411187b60aa461940fb812e00740b280811a32337c699805901f624440d08d4a81f71ef44cd89791a95026604b802f013213cc04c8323184d0266017809902620c8c31d8d7101f62fbc02c839717e503ee3988f111825026604b801d02ca00bc04c890d17e230444858c051b221cc41ed8c1d0c9239cc31e908317c9026604b8165005e3c5c05c8ccf05363f5c6964097803a059401780c90132025c06680fb0222367c73c892d11820ce4044411192b2343a07dc01d0132025c066816500aa00bc04080d31a163c44324863d011209bc67740d3896610741ed8e79077a02cc7208484819b0a6c21240978132025c00e87331a3e25e41378cf4812f12cc04b809900aa020420e83db1b3e39e41de80b3090a0fcc28c80cd197a357c6a3826b17b5025e04c801d012e344473c8d3b03ae290a04bc5ed02ca0154017808100b23c5c06780d30c7635c46c280970526065468f8c23083a0f6c2598e7903f612141de80b303660fca069c02f011209ac68f8d9f1969033e7508f211e39026600e8165013233ac0678ccd19ae339473c8059095e3a4451140cf8966007402a8081019e330c6688e790166036a067c05906c6331c73c83db1b3e) (q (ReplayFast.packedGroup 6 0x66a0cfc0df010a34040b5819b9f5618ec6b88735052603aa0aac3ab026e037c0138051003a01f40aa854d13162f840fc8d01121e05ac7d5907b02260a04271885d0c76067c0cd84d317ce079c1b782751ad21894118823905c507e60408be1080241ec0a78dd1015629e20aac049026e2fd2042c049026e02145f6854d09c6044c1408dfc819b3bac42e40858092037c013801d019a0214164863b052635c439c819502aa03ac66381a11c0630da0afc179218105565c880eb850203aa066c0df004e0334041863b1ae21cd414981551d4e22c20aac26701d71534089886900dd033600e808101d60e8c2a6806f1dc215fc0668b9f04ea2e22066c081074601241e6826701be04bc066815f1a020554678415f82ee09d464d41558e523112075c049079a053c00e80eb172223ec239854d1dc212cc76940eb825e23b2024c13701be01941538e190c9218f4075815502be07e484a80c11c363bf41378049192107e603280df01d63864324863d004e00740fc8b9f04de02120fcc06501be05546c081b38f7a01aa0c9ce7f01a5057e00e815f16ce1ef46c08b6082bf425460441559c320dc432440eb81be019470c86490c7a014401387071c3609bc681806501be05540af81931c32192431e8e1b054e0054075899701820a9c024c04900473a240f7851d004608ac152419381be019470c86490c7a386c1378155026e24245fe80eb9c32192431e8efd1c360eac32586cb0c9e1c9435e8051004e1c1c14d807d01d5057e70c86490c7a386c1378efd0756192c365864f0e4a1af402880270e0e0a6c00e807d11ea2e84075c3d3211610ac28d8e1501d614da0aac0df00ca3864324863d026e0074680826f1c422da47f68177027a2dac5e08b7d1cfe2eb209ed095180e04bc689413781be009c03281371a0204f470c8d73131d04f609b815519c104de0aa80df004e00747ff86490c7a25540d981371a06263c5cd9095199504de03280df02aa06cc7ff86490cce18f4013899308c2069c09b801d03f204f44c7815f1b3e2e7c1818267153615ca0afc0df1ffe192431e8027003a05540d384610cce06cc4c981f9027a263c09b808102be0e8c5cf8b691092054c1fc415f803a42545d2413d9982057c0c9813d067a390c5c29095190507e601381df02be263c0c9813d1632321a0efccf1038342545d141b39ffe192431e89550d7a009c4c981372006386c7d58555029e057c6608d030f6206cc1a18c950092089c1e98d2e836713042aa8267003a06cc0e085250b9237a44338b868383134c28c9109077506ce29084d30e460eea0aac13701be019404081c11ffe118432486510c7a1af40d983ab1c363eac121826702be340c2a6852109a6146c1e881f102a906ce06f81c11ffe192431e80271326069c0d99095026e077c0fc80e503f6394c62241fba12a0cfc69141f9874233c471f8d1683bf037c0e08fff0c92199c31e8027132611840d381b3212a04dc03281df03f20e84678813d03260cf47218c9a83f3425462a8fff0c9a1bec32486670c7a054c5b482f704ce07e42a58d0683f3054c78d833d032637da0efd095038b039468a41c1836642540e08d1d0272262c6ab41c181be070431d8d711e6631c20e0c73d1a0106ce06f801d0352069c5d2815f20f506a600e8bca833b00745cc419384ea057c5b4411b88aa42fa06fca3f01be046c84a8a3281bf016400e80330326037c4eb89c903420b2c78a40df94a2019406f84ff03260ecc02c807d033a3a5c5f0812f13ee27f413d913513d1067601980591e2e068478a89ed025e18ba06fc1930066037c02c801d14a6276c5018e9513de0e5c0978a4a8327019406f80330662295c4678a1f11a6364206fc19d0c9218f406f81a901023fb40c9826f145506a60ce80df0c9218f408d81a9038206cc4ff8fc3148d0706040812f1bf106ce711863d151227f4503885713ed06a67d582cd0c5e086a06fc0df1465067606f8a3300ca1cc40ce8a1d0a9a037c02c8d8505263b5c089806f1d1237ea0cec0591e3a280403287310102064e50f8977197d046e00e89d881bf0164032801d212a1ef44eb89cb01be392c4e640df803a42543de89cb00620f6c0f889c9072e3c744ea864d0e0619d44ef8a99139d033606081791dc60b5c2e940bd858a085a032c0cd1a9e296405e80650326356406f811b034e3a5443a907b1b4a057c66080e51899046e06f84b3025e300c61481a904f6065469882c9033a049c0c3914b052607bc0ef87a304c9037e259812f0236300c0d481951a6203ec06f819c835304bc028907b05d605ac5fc80e517c1046e21081a71d2a21d483d8267029e057c246811b024e31320c9c12f004e347c6068fff0c9218f467a865502be263c6948b69199a099c13a854d0a462a6c65040e58162039207dc1951a62061c86040cd803a2f4c0668c2714b202f40668d5901f6064c0288027072e31ec0b0c1611c363eac6d28177129a33020b0c17902c1064e0288027072e115462c8d29181a049c0c98ca1009213ac67a840302ee0ca20c9c1790afa058631d8d7102931ce40ca8dba81f734fc52c80511ab2009c1cb80cd017a03ec0a483d302c20c3c0288027072e26544a2817190aa37120b0c3d300920a9c113414988d231644b48c0d051633347538cf504de0b2207dcd2507a601440138397132a) (ReplayFast.packedGroup 6 0x42545dc4075803a2ebc66483e1010a3704027809f00ca363c324863d025601d401e804918a6026469182731f92418c09e40999dfa008c64e4085845e027c0328049010a348c04c82df084212d46638d210c0a340414d854304de3dea04cc09f00ca01246898c53198e342c0b687310c9218f442d8d00810b08bc032836d1991020e27b83e10966108488a83f31bb61212032c0491a3e012400e9095179d0126031801d013e021404181a100ca4254666804902da3bd4256805500f2000433886eb209e3d0407981d48093012484a8ccb003a020c0d080eb198a11840a98673084212d46608a9919d5021604f8049010a037c84a8c57013e4254095803d07c203946168099028d039604f9095123a316206fc01d16fd021604f8049003a021406f826b04de039473c8bb112be2e22072c01d01ca0c4c2018ef5178a32bc5c540e5803a2e7a06fc0150092021400e80df17863bd483184030c760c4c03c8bb281bf021400e8e79175d02160d09095010a34a467a826f02d6037c68c82df0842303425a84610ce6449c69540df82da06841c38d10810b3c44324863d212a3bf4042826f1a0609bc31e8efd212a04ac01e83e11922037674480998046081c03a4085810e418c0a9816b041a3242024c01500c60124139808503423ec438d86950e4a026406e829b0a820db445a8c8b093e399415e856f0c76088c2638fa1047e3e6426f40dda12a0684688889d070d0266283801d013223dc5d940998342141c00a80810e5a0c4c73c84d3080622d477a88e11221021600e808516ee2e0c3c0872c810b09cc2838063212a316448b89191516392404380011b1e0d545124049803a0124041cb73212a30da024c06300ca0c940244065803a2e441898e7908063bd45ca4049803a42544328455095a159a00ac01d00ca037c01381370092005404c909501ca021404180dd12ba392439480ea81bb020c04280e5026e037c02880dd01ea3b245f040f58106021404c8049025e34d466d40dd810a020c04c8049026e2fcc0978d3519b1020e04c813701be020c0978c2101f641ec0a780aa8107021406f806501ca13fc04c909500a201f406e808304f6386c31d86451ae23c7407a89e918a903d606f80dd00a20394032809909fe021484a808304f6386c31d8d711e3a08ec2504083a12a009c028808100fa0474041814f14f2052432880f50e5233f208ec07d0c7619146b88f1d01eb31144f48c4881bb026407a80c101be039406e8d0104f6386c31d8d710e72065432186b10a9e12fc00a8dbb029a053c19e8379023a16741978d490c3e16fc1ae411d8c421d7c30e40f581be0394680827b1c3618ec6b88739010a04dc7518be081bb021406f806501ca13fc04c9095004e03d406e827b12ea386c29f86451ab601f439489e918b5037604280e50132425406f80651a02341c3948c45047a037207ac0850c02021404c9095026e037c00e8c51027a077c68d816b12a502160728099212a021407a8139038903d6024813717ea026407280df0fea21d40ca8e02810b03d404280f50132049c26080e5212a037c0138065027202c408e88be81eb11a404c81270982039400a8049026e037c03280f50162047427a8145029e05dc23781e51a0e0ccc87c84ab0bdd051626081270162047409c9095004e41ec04181950c8243046cd817909cd04761ce81ab098503d627f909500fa255432289e91991039604c9095002a012409b80df01ca332c5fb812f19ba058476a40e58132005406f802701ea01841e8811d01ca448c6818d4d1aae0b6c6b1411d802a04dc61280df002a01440138099025e303a07ac099212a00546914099802a00745e88099002a037c032801d023a04e407a8baf07b6133c5e140f58272009c5d784110a7a25d45d240998092037c00e8099172e2dcc0d088a920f5026600a801d17a206a406f809900a2007407a8e1b059218ec1498d711e3a3a1c5b840f5803a09ec5ba801d013209ec06f8027035203d4324863d01062e1c17c8d9f173e0c3c5d040f580a2007478e8b74813300745e5806501be04dc00a811d01ea014400e814500ca037c09b8015023a03d400e8b812142192431e80991a0505162be863b1ae23c745bf40f5803a2f442be81390c862ebc38d83db22462f545b682791cfe267c5e14015809204dc06f8065003a020400a909507b61ef407a8b63172e2e140c98b950e522dcc66084c102ee1e74186863b0c8233ac6cd85491192076c5c940f581ea00541ed81f1212a037c00e86c5179503d600a83db03e2425406f801d0966389c0a78bcb01ea2dfa075cbed172204bc662401581d60054042c04919c1005604280eb02aa0474097804919b601246608455023a055400a81790756012406f806500fa05dc7d5907b0c7619040ca8d71210a17fc6cd81450e6a14c405f837919d615243fc401582aa0474097804901be37ac67083d3002a066c48981711875066e3948cda823b01240ce40eb810a262c04280df003a066c08e90a10342192483d863d0d7a03ac0b582f9096642dc1e98ba0823b021406f801d01d60c3c5bc40eb810a0554060812f0a9a012417380df004e020408980eb050201bc5d484d305260a8c39a86490c7a1af404183bb0a36053c3f0840307a23b8c08e873b097e25420cdc08502aa037c00e819f16fa04bc6348d0102ee))) (q (ReplayFast.packedGroup 6 0xeac1d68c4e80d300441f0804d09a636ac04f807d00d201d462984db192e30c203ac4ff07c24134133809f014642143898075203e14f434e851280eb413413384ff210a1c4c4cf8c7c80d300441f0804d09a636ac04f8c5909b6325c61a404d8022027c1f080a3009a407c29e8c7b00224134133807d09fe1444630874718e101360088e5f029e41341338c7b009a0eb462f88d518cd013603e84ff18e2421438981108023047402680110626100c84a8069000229d45c68ab6802301240008ac107560134008800100fa115403481a100ea025c5648ac7159613fc772811a80eb0004564801100022b1c03480010a762a92034c04d013e037a026c00100fa01340348075010a014406184ff15662b041d5857113d23664549865115061ce40ca8aaf01ca057c53a4075800226cc034804d009200045608455159200044c18aa4809b0134034c01100022b1a026c0011592047422a8001009a01a454f86070e262f7c5554069809a00044d7811d08aa01f4222864900d200046c789a880d301f4222864900e9013608e804d00d101e637587130cbe2344493406989fe0f6c000807d0182426c03486eb1526134c89183bd0f9e2b2a034c4ff000201f484d87131526197c8918aca809b00045609095000229d403c86eb0ce2068425684ff07b64254000807d02d20d3c7b08eb303a226dc201810701a212fc1df84530896013408284290eb23d9a010cf3d1c3100460008ac10042000455280fb00d2030c0008011023e2b2c2a4800100963b1a08fc001013e26cc0358001013e26bc6c7864b0c66362455b40d980022b2a008c0690186000455980010042027c4d78469212a0f6c3de8d8f0c92195c340806b136600ac30d806b155e29d4122826905de07fc002801109a6183c06c40fb818603ec034809f00022abc26085430956177422a80010b7241943a7874d1c4635c436b847914f611d470c8e170946053c4d18403134a10a40938f25089901a60108001154a01a406140fb8042031e0008aa480d30004549830b155d008e2a48e891c860a14313851d024617147268069018e008a010c0210185017602e824b0d55008607d854d00420a040008097158226cc5578455095a42840b786e281f703ec06fc0011525008607d854d00de16bc1408001023a115408f880304c60a4c010812101be2a5c0a685dd09562a340ca84a720d63f9206fc02108aa12b40d0812501be046a092c0011572052c7f2814f0dc5048622a80010802048406f811b150e055c1f784c881bf037c37f412180022a5c5f084ab0c19047e2a6806f022615fc234874a823b000456040fb88d203de07b854d00de044c2bf828108221d2c70340f781620a045d4854d00de044c2bf87b50d720b5c1ce8e51098a0a8c2c8811f0822381c7e281e281eb0e6c4cf40e588aa0eac27f80e481bb0eac33e80dc81e740ac65b86ea81cb3cfc76740df8ca23dda06ec277225d030e0008ac88183000455b4085800226ca03ac00101850196708809c80ab014414d905280930004559401d808a143a00ac0871ad6322a000c0150092007404f80af012e0004259808317a62dfc5ea80db17950006000801d17a601540008075009202bc04f83e11bc2013c6928c7b00660482000c00100ab01d40248097013e180468a400180ea00740008bcb0002015468e83e1009202bc6f0805d009e04ac483816d0066019478a8195054e03dc610898d107e04a202ac09f18e1000606e8049012e027c0428c6100aa000406040dd8092025c057809f07c2007402c8085018231545bf892900c204ac6f084f7047a1a3402e824b0d5631e2060c1a11e3a41ac08d40859a4e31f4019805480eb027c00e909516fe42541898403003a2f2c77a8bc280cb00cc65440498092007404f808500ca03040ce80dd17062e3c135807481bb007430585968183019400e8bba80cb0304032809f009200cc06f80dd19ae30e4667805519a10376060809f18c203740b686d281bb027c0608c6100923eac31d8d710c861a5406083e1010a265c69f8d8f0536013c6e0822f05760e2467c40c180ca021404f80490066016406f80dd018203942f38f1501d706846ac40e582da162423f40dd80ca037406fc421096a35da06ec09f009200cc76d40c1824a31ea04ccce50342310a042c08512be0192042c03f00ca04ac1f080dc80cb01943fa8ce71b4a01961f0809f010a019402480990b2e3fb431d8d711b1e013c6e0822f06da318c7888d388133012404f803301323b6c66940998092027c03282df112d021604f80851b4a33a2042cc7b0092019401e80850132007474a83571de22f742d38cac813302042cf40858092021426d8d60810b0194095803d0092021404c8fed0f4a35a4321863b08060a84343800505da03a40608c26813302140248065025600f46218c7f1dfa25ac6b486430c76100c00486871ae2001417680e9018207ac63a4085845e31ec03280491fda18fc35f851b07a237040278ef11ab1019604f8049003a01945b98b9b172601643fa801d1de22e5a032c033003a02144978064810b00745eb8b83177e09cc03ac357179d01965de88fd11fe3642024c01d009201d484a8b9700ea1cb4269909500ca012400e88b5179a027c03a909500ca037c73c8049003a020465789c70c16021439886490c7a418c2ab8b8a810b) (q (ReplayFast.packedGroup 6 0x16c660405f821e008202dc02103420134008807d00b6026405d822f01ba38a449d84ad037211a482683e11cbe00ec8538073084e01dc27b826700be04cc0708edd01ae332c4a18b9b1cee0cdc177843d068e159440340d7895a039202dc0111c520134010807d00b628248538c851d26323202dc021037200441a7805b01ae2e1205dc0210022026405d80dd81d603746c38043008e043e50b834f172103ae026802109fe03ca05dc021095a0134008807d209a0f8485382670176039627f8e9309da330a05dc011209a099c010816f034212b422a804d199633544a0893f212a39dc3968b9b0806134c17780050cfe1a143448d710dae15646cd80bb1fca129c44a800308fa0a7414f85310a66177c216810f0b7a132c10e409988aa0134008807d013203948538ce681cb00840dc801108d203746c3828709fa010c0498263031e050c02d8a1e81bb00840dc801114420b8402d8b9b01af36d40d8409989fe16fc06e405b804205bc0d084ad12a61dc425f8cea809b00840dc801101ae013407580e51446026467280a3209a0f8472f803b095a053c0888ccd023e2e740958db5120e016c5fc81b1024a323c1438ced0cc22cfc36b8403112a240422741258022035c07580e5192e288a08fc0e501ae0044010804d01d6288c6728111199a335c82682670372026486b86f30dd61bbc3438d710cb233047f2895b052638c464741119cbe053c82682670146425473b872d173a100c2698eb30de61a1c7148cc11da2323a072c01101d602a408f8d830249016e5d38d8b19810136008805b009a04440548d8b1ce20392026c05b01ae00440268127199a42545ce41279b162ecc79889dc809b016c008804d01520484092ce71146d04866c18010809b00840b4805b045e035c0088ccd144633941ed8e770146413403b8455087a013413383f319da14f42bb837680b708bc06b8995004206e400880eb023e251451180a307c2397c03b84f719ae0264672814f020e2e7425690d70dd61bbc37a8d7100b619dc7f2812d03a5047e0088d8b17a60084008902d01d605a452c8d59014211542568d611bca1bc2075c02101d6047c090834f1ab104860088d8b17a5047e01080d719ca1154256825d2142176c324864d1c4619d4660816f205610dc84f81d519da33ac2d78381097e152430f411181ae33a2075c0eb0041035e6ac80d7004212b40d090a10c9a19d48208d0481cb00845d9834f1a3d035e06b801101ca28b407dd0a71a05039606b8021002205bc07290a71a860c746ae40e5804205bc521831d14a9035e52c80210022028c1f08e5f029e035c25f80e519f6340402c8e5c81cb00843768d5881af141c15381b908d213d41d2838d1cae382a068cc970fb901e611b8586809b0f6c231402180f201340108a5100223a7c52b845501a201f452c8a3f075a43f451540d1943e11a407b8a5101f6295a010c01100f2029c0c284690042034406b80e5205a01ac07d8bcb1a0226ac17785bf1a3a011c1ed83c1078a13c43c940fb802240b4035818500fa115407d85bf02222f4c27f80dd014a2eba088c011205a01ac07d82770b7e115405389ab02ea047c0888d2507b639bc1a6411f814a3432088c01101f640b403582ef02ea09dc2df845500fa32cc356835f067a363465c40fb88aa0044816806b030a01f46828cf9174a32cc35d90b1014a33ca072c011030a01f46698b9919d233841d684ff210a1bac66084550b7e05d4072847b1bae332206bc011030a355c5e88ce7014a09fc6918f6d079207b40bd8c2481a33a7c0084021802201e4026802101a23cb406b40d181a2386432586330022029c0c28e291a060a9c69e806b04a238ac5e88d8905de1de41e28d2281a303446b080d785ea0042068c011030a01147968d6717ae350c6ae815d185100860088079014e061401080d11b62024c0bd884701f616fc06b878d097a108c3c140fb802206140888d0081a300440c280d101f6340467d81111d1e359c0238cf4822333ec5d3815d180503ee0688011030a03ec25b40d7979e035c5b740fb8b7e08dc05381851ace05ec02380fb020b2efc7478bb281f705d4177876b0ec60cb43b240d78d162f4a068c843002102761418cb48043004403c807d01ae386427f854110be192432786510e2a1a543928bdf013a099c34d80210a26085411985bb08aa27a42f086dc813b029c6d8806a80f301e404e8c7b009a280461f8e190c921c545ef8c4a810b08640354079813a00446c5902d00f20f6c5bf8c5500d626ac6254079802202a404e8c7b009a142c00880a9205a141c6c5808509fe01e41d580d111ba0d945bf4079802202a481685071b16021427f807d18c2315463e909b00f102fe5f48010813b31e463080fb017e30fc63d80111b1640b484b87d713222dfc0a78c5500a201f41e9840d18e23b0475684550d763b0c6b886c72136125c174852f013902fe0268a01020a0a9c63d8e190c9231e463880111e0a053c4948e23189602fc0118c7c820b01ac02682a704a231ec14d801101f608dc63c8287189609a482e881f0a7a3654291859506fa209c294882881f7013450040d1875613fc26d88dd13e630bc5b886bb038502166188c7318ee2df427f85b50a7e22047388c5280d30e9c61b404d809a3af48538010809b027c1f08011009a134c6d5806900eb) (ReplayFast.packedGroup 6 0x264026803909660a9c01d81f7013602c40f88e7f079a3e6c0be8441035e03140f2839902260a045d48419063d026e01c854d05aa000404d841d01da12d40a78acb15262abc4d989531581026e0008ab7009a04bc01c854d05aa00044d9800115262b04559802d14e90136061803b03ee00e42a68001017601341e882d5017e219c48a809b136502fe000803901761534259803b152604746f181f7109e000454081b1110e2b2a026c0390a9a0b5425981f1036202fc210818d009a122471b8dd9018e034c0008a9114de19945f040bf8072153425981f105aa06c40008487090a12d40a78dd9017e2a4c069c4b300022a0406c88871581031e0d88001134e26c44db8a81110d02fe00089b515862a545588953159902ee259854d212a1074208818d090d02d6008809980022af201cc011000200e455e404d800202d201cc04d007607dc01c8867013e000404c80b5956226d453b8a850d162b0a04cc001155e031c14d8099007200ec0fb8001009a219c04dca7515061a2c56040998072027c01d81f700020134433821e809b00e4063809f0002064c06189b30076000414889248073000454980c3002200040268aa1154612cc0d08039074a0e3467584af0bba20247fb8892807300ec00080111542034c54e8039034233042e685490e7e12d454f84d3080610842918a7104ce059c1778f590c92195c34081b4809b00040268aae80973c4414d804a809b030c14d803b000209a41c4804d01322b142a18fd915690266000804d00222aec061803b0a921cfc25a8ab509a6100c210873110b229ca026c01100022af40618389007609a414d81a120d23c4432486810cae150c0008acb052e0b3425a84d3104629d201dc06b007640b4022804d051e02647cb850e813340b40088099126e008c008902d013236cc2d08f2d18763c140a78ceb19b2254c66040999b66028c0088a491e5a004463580511e0a053c8168011130a352406780231aa1016e0088d4e809b013401d8045205a0a0c02d8d9f20be01c60f7807107ee094c12f40718ac6398a02dc0111a99013664b803a8097150c025403b800200ec563404b8c9a1bec32787250bba12bc0d083951cf500ee0088001157a000402582850baa390c0f7811310f900b601b83d30f7d008602887bf021a0f447c88f2280230044016902d00d6004401680a91ce2008402d803b1aad0086010805b002200b48168d8b009a13fc3e18bcb1ab6347429f85b50709008602d8011005a02a4010850b012e0f440388a511e8e3472038c011005a362c5e5405b807600440168d8b015201340108455095a01c41a790a10ca202645e884ff0486016c25f875280e301c404cc0bf005901c601081a1007600440168d8b0152013403e80711b0611544ed89d109fe136c1d580390d4219ec37c86bb02360ee44ef83d10a1501c601084ad08aa004401680a902d201c4285809707a23b0c519407180e200840b484ad08aa00ec04c8a5f1c0228e204cc121005901c601081690342115401d802d009a004408d86f91c46435c7278d83146900ee008802d051a00ec3d3405b88aa00440168d8b009a00841a7825d0ae217745da403b802200b4054854d1e86006c3eb828d212e40b46c5802108d2044c1148ed704c6383c149837d1f8a1cec25f850b07a200ec02d81fd1795016e008802d0142294201dc04d004212b40d08819103614a440b402d8022026c038854900e600ec528803b131a026c02d804d013201c405a8bcb212a347401683d300461b7a05ac09900e2008402d803b009a043474285830366347204dc05b009a008404c87310c9a19d414d803b0022356c25883910a8641147ec8c2104ce20d48268bcb14a205a48024099807634da039c0a307c2407a021c04302fe040404a407180e200ec6ab40718042013402d8db70076340202fc10d01a9016e670803b809a00840dc8455095a0684038807319d612fc01d809b0ca2017c121875700b61d5202fc05f00e2339a02fc021034200ec04d864d0df6115425684a70bb619d43248e2300e201cc675805f02de330202fc549097e12b40ea83810f16187a01dc07100e633ac49d80110076028c01084ad052633040b7805f116e22ec45c836914420a1c2a4870904c23f8429181f5067a16ac78e904f0b5e172c30b856b0c9210a44f190171c46373a02fc02100e233040b7807319d606842568455009a06e4008846900fa0d3c12e8f5f2142176c29885330a5a10a432889e901e6026402f90951096332a02fc07100e633ac25f80110076028c01084ad1736017c2a483db1b5613ec4534099897e06c43ed85f9031e152484a8d2280e701c4008803b014600840d08455009a177408d825d0dfe19dc21b8a1480e300840d0804d1ea60c2c32686fb0236341c25f804d004206847a9865106160a6c25684550372004403888050eae29fc12188711a063d141438873056e20f2038c4bf08aa0084256804d03423d4c32686fb094e176c25284290ca20c2c0dc801100b61d541218d031e8a0a1c2fc8801056e0ad440482250ff9016e1bd8f55054900ee01081a1095a0134008805b05363d4c185864d0df6046c01d8d07097e1e3c1298e2912c61df201dc02100b601340d08f530c9a19d418584ad002241341f08e5f0076099c0a781d1020e01c403b804f045e02d42a080fa80b7)))) (q (q (ReplayFast.packedGroup 6 0x2a4c06d80d8809b000453a808b009a40b45cc404d81162e6404580e5013201ac02680e50342026c0dc80c712ae02a401c850709b612cc1d487a90ee607342458e330ec1026e0dc904d1cbe24c4133814f0362026c063c957175d026e01c850707661f72045c0e50116031c5c1808f01362e3a063c08b018e039406e808f16fd037601c80d390be01aa063c04d018e277404f8b8307122e9a063c0e5018e06e4730808f0136272a063c0e50072022c4e48957126201d4533408b809a0e245d2404d80222f0c026808a80f3011482f404d809a40b40478d9f018e01e45e940c7818e2e4203cc04d205a2e64026808f01b901364ab806b00722ebc1d580790a0e136c02680a901a613fc1d480eb13a6366413f80930f12060c13b8b6481d7413416782d481a702a401c84db0a0e2e9c13b83a9119501365d780390a0e034c5ce826d013606e40d0804d13ba397c498814f1d6d034e5cc803904da034a063c03917662e7c5bb8271018d03960088bc281bb011406e80d281c311844c140dd8072099c138905f174e2dd45b28461195501e65d280790115035e13880d3807215047408e7d0d2101e603c80d701a601ac1418039205a255c5c883ab173a13fc022904d20be27341728b6281af00e413880d301ae0374053808f097606245c781e1032a00ea06ec0391706150414d8fd916f1035e01c827101a606e40d0803b171e389406ac18303621aa2069c03900222f1c5c5902d172a09c480e8b7b018f068401d4079802201e45e180990137022c01c809b1706027c4ab810513b9026e045803910be255c259809b139227440c487230af1026e0458957007201f4730893116ee3d8c5f040999732022c7358b7e8117000453a4079800229d401c827700f2022c0088b95015200e413b827f0f09022e4ab8baf007209dc03c8bbb0072136c0d08f6b1732360c4ec40798342000401d8a77034200ec0088bc70372255c5d9804d13ba028c82381b10ed9013601c81a100763a3c5df403b80720a6c6fa4039807607dc01c8099009a026c0dc80d30152028c06383ed01ae173406a838d074a02ec25e80dd05360384788804b0c9e341c34a826900f2022c4ef40e181ba00ec0fb80d307da013404c8039018e035c05d84bd12ae026c0dc80a90b9a0e941c680d501463404134808b13ae2ee45d683d31249022e0b382ef0fce022c42040dd807607dc06983ed009a026401c80c701ae02ec25e8957013606e405485cd074a0e341f480a301ba347c69d8d0114aa2f3c1e987f681bb00e402680bb12ae026406980c707da035c2e680a3013603745ec8a611a5600b46a340dd8136068406983ed009a026401c80c701ae06e405485cd074a0e346ec85cf0bee03ac07040d5813606e401c80d301520fb4026809901aa0e940638ceb01ae37642fb85cf071a03940c180dd01d7122c6ef40e58072026402680d3018e0fb406b8dd9013606e405483a5071a33ac0d8864701c3203c40485fb10150376243844303761eec3e081c90e4d035e37b848881ab173471b808b2165031e259804c813700e4026895701a6029c62a803901a6029c63080d50072034c053803b018e026c398864b0c66362450040d58072034c05480a7187d034e026803b03ee00e44ab80d30131031e0268099007200ec0fb8957018e034e14384fd01261c2413181830cb63a92063c039014e31ea05fc0111491013602680111492026e04c90a70071013604d80c5007600ac00880d3009a0f443df8bc2809b034c063809b018a428432686750342016c05f80990072004402680d501ae33ac3ff8cc081af00ec0158099007202a43eb854d029e008206ac0110072026404d805b017e031406380d3009a152480f80a9198a00b466740d3818e00e40088d8b19b501365ca8bab01520a342a6850b0ac22f240268bb6818f026c06290a10c9e1a5402d803b00220a6c2c1892500f204340ef83d319ed03160088d48817f026c01d8011017e03142c1810d212a2f02062c0390132425c0088cd8817f00ec0fb80110072026484b80631d62026c02890a10c9618cc100810d017e42545ca40bf8136014401d81f7002200e404c909700c63ac4850864b0c660804086864f0d2a0a6c03c81c0813700ec0fb803901320bd40088c6a813300446a680990072026c05f8cd51442028c04f90471b5a338c6208bf70eee2e6a05fc09b096600e401d81f7017e031c04f8185014e0fd40c48ff914ba276c52980190536034c4f78f9b01fa03140a58ee31a060bfc20a85eb0862095c177886b10de125443640d3817221442cd40c78072031c52e8c7f0146411c6d68d5d18521ddc5eb40c780720a6c0638a030146397c8238dad029e31cc5f081ad1701031e01c80c70146295a063c7310c9e1a5414d84b30076295c1f083f31a0614f483040bf813600e46a18a410536028c72f90471b5a053c69c8c171fb62ef204dc09b0132339a05dc18b0155026e01c89571ac200ec49283c91a4502660088d4d007239ac6ab80391b1602a401d8011013631b45e281a1006a026452587bf21420f44326850b0cea35543ff8d028137026c1f08a570072362c04d83d118f200ec01587bf17a1026e01c80a90966142c04d8c631a86036c6a2409b8072255c6918d8b0132295c63c802d17a102666c18039800200e4563404d8bba0f4c3cf40398022) (q (ReplayFast.packedGroup 6 0x16c0d881a712ae00e42838a05146e054404582931c62211c3ee405b92ae029c7fc808f04ce287c5198a59007201f41d58de5193d015602680b908c2069c024802112ae00ec39c87490d1619440a88d0500aa029c62282ad007101560a78093011a099c01c8cc112c61a6a01dc021003212e402480a90a9e0fcc1e8902d009a00e42838957007601545f08075036e315401b83b90d7635bc7ee900109fe056c626405583120d4c2208fa8807701240108957003212e405480970a9e0fcc1e8804d0076302479a8a32807701240108039205a006425c80a9012e153c1f983d1009a00dc6f287bf07721aec6b7882c8033008402480390a0e006402d83b3007640b405488db036210046f2870e8077015401d8019187d015601d803900d213fc02d83ab00320084024850700fa150414d80bf0bba39ec02a87210e2a1a8471a846117c224c44fb40bf807600e403484ff00b60eac00c804d1a0e02fc20080c6817f01a401c8541004200ec259805b003201244988a07032e319a01dc069003200841d284b3007501a602d80190042012406781a100d233ac25984af017e24c41d287fa817f0134511802d19ad01a606781a1017e016c00c80210092013401c83a5071a211c03480d503ae151472f8a131c3e28b2067c0bf00b600640108049009a320461a84b30072310c2a2826d189a0e2c38882ef0b6e1c642fa86af08060d84808846a817f006401080490072141c1d280bf188612cc06781950802435480887ed083e37fa067c019007232040248c4d071609c471280210092006406a40bf8032008402483a5009a06841c680bf19d6330425984af02ce202483887e8817f0684010804900d212cc257872f0f2e0ffc7124069834200640108049009a00e4683827102ce035406c8e5f14c1016e06780190042012401c85070966255c02d83a5007601a461b8c451cbe24c4138814f017d00ee01c838d007633ac66085dd0b6e12bc025c8931bb2224201dc1a1007200ec0258358819f034c00c8021009202a4259895705aa236c1f983d1019e1c7c62c40d3809200e428385510152034c7388d2481a7012401080390a0e154405480190966255c067cd2701b6315205fc0190802013414d806500771ebc01d406597c206b4627405b8032012402d8e5f029e019462c8ccd0e66033c69540658042255c024405b80320084024804d12ae31646668a3703ae34aa00cc0210092016c00c80a71b72349200cc0490042023c0358021009200e428380191cd6154200cc019004201240538e1d004a062425d803907e60f443188d9680b7008402480a71ff2099c0c484bb007213fc02d8065014a14f41f9843b07a216bc16c40a58072136c052848680cb0124010808f00d5016e01c84ff00320124010808f014e36e402d854110be01542ee8ca280b701240108e6b0092029c0108db9199100660108049014e3fe41338e1d004a06240478e611b720064032805b1cd6285a02dc06b007213fc25d84db00b60f441f984870a7a029620185111b5e3d6a032ce611cd6288a00cc049004239840538ff904ce387400c8189011e36e425d80390a0e0a9c05283d107e6121c29e91570806107c2d78dff0296019451b85f51425019601c807d053601941d5857903ba1b22032c0650071029602480a7004236e4730808f1c3a00947fc826700b5019651c89e7145e17740d3805900c9016e01c8a5b14b228cc29f81408043029401080490022016c0538c6a80b7016c7148011017e00e400880d319b502fe635809f149102960108049014a02a428583db07a2153c8168039002201ac6358d151d56306467e82770aba08bc42640a5804200446358011009240b403580390a0e354467e84f50b6e09dc052827f07523aac430402181ba02fc0108011012e2922010c0dd017e153c02480a9009a00a406f8020817f012406e804d002202fc028810d01be3c8c2578d5081bf053c84640bf809203746c180be81bb004466d805b00721504788829b0c9e1a54723801119f903660d0810d1422428206bc0390712035a063cbe108d619ba061d0110fda100c2d783e6818300e487b8e7d0e2502661d58eb8809301240008aa50132030c04dc001152600e42a0829b00023c44879864e81330004564800100922a94000809f135e02d4060829b1b0a192c3658039000226cc42f806b1b3e2acc716908a811702e465d4049800201240088abc80930134045854f018602641ce912308220f44058803909fe01241d5809b034e19bc0ad8f2a813700e41d584ff0966000454180c722223e6a04cc08b009a025c000809907a226cc01487bf01bd0266045804d0002025c4d7809901be00e40008f1d021a192432b8681156e00b45598aaf1b3e10741de806b0206134c1b540998116000404b89b281170004564804d0132022c00089b301b2177401c853f09fe12cc00080510052026c07283d101be02c45598ab70756031c075840308820edc06e81e50d860c1455782d1058e1c6c36d858081d700e427f80c7090d03761d5807d01b9039606c809b096600a402885dd007213fc000807d01be2acc55b83ab07a6031c24388a30806037675683b7091e1a8a063c001029e05f44f08a82813700e4283800107b6133c549409980022b2c25785dd007214fc259830507da036a045c4b3015e027c0008ac90002) (ReplayFast.packedGroup 6 0x2e60008b32816b00045a140ad80022c02052c00116b9027600089b8813700045ac409980022712047c001166d02360008b1c8117000458d408780022be2041c001163d01d60008b1480bf000458b405b800223ba028c00111c9013600088ea8077000447140298052017a00cc3f3015e012400c803b00b5006600083f3015e012400c8469014600ec028887a80770fcc057804908d2018c02a8021007639e403a808300860132041c00100f601f459e83ab007237641d2838d1166341c159889b02d62a3c7f684911c7501f61c885dd095e223a03ac3f3015e0124234806300aa008401d8019074a01a41c884af111901a60008b5a80b70004234806300aa0084034805b14da0e442ee84af0966223a034c0010076298c02dc0a303490066234806300aa008425c83f3014600ec02d807500d201e4000848500760fcc051805b029e01ec02c84ff04e6021c321863b0e361c946be912509a615bc6df807d01061174230845f0032022c452849b1cce22b429a829906f2131c1e3888511d20d12045c3fd086210cc1848315073e188a00cc48f0031020e00084ff196619ec1d58b32803313fc892848507e6028c01d845d08c2117c24984911cce14d414c84c70106204c40e80ff06f200643d040838362050c0c08a7f0c460bec219887911060b741a2407d8eba228433d8493091e204488c889e80d300ec1f980a300b6053c0348078802b09cc00a4079800229aa03ac00107e6028c2d78a6b029e01a66d2801500b1016e24484870b8e016c032806900ea06fc0e4807914fe17ac44d87d3092a10d4445407990161f141b98435103a12544094075911a0dcc53f85d7222e17e2034c0010712072c0de81c714ca20643ea8923036203e443f405b8fe2016c3f5800100ca0e24597406580022c1a02dc37314fe1f7c3fc4055802200842598541009a015402cc00116ad0156000853d07e6028c2a18b5b00a300040218a6a809b00041ef404980022d42021c5cd007100ee25d80ad07e500e62918267062100860008b26803312e4210900b0c2a1b52008cb4b0003006400880011582004401c8043004229544ab84b3013e028c82683e11262347c63a8dad1a760fcc6118bcf1a0214f4190813b013a19241f187150b2500860088d0112ae010c0108011007200ec518809f18a61ecc685403b804200e4138804d009200ea026c4b3004200e42a084ff008600447308189011e02945074049804213e401c40438042010c14d8039002234042a08e190c9e1a54723803b03120152021c0111ab10086010801119c1008601080190092107481688db0085012600c84b30042006480880190042255c8168043815239ac01c8507075200443e181b100763a8c3b9403b802231c2016c53f0bb10086008811c80330314008c0110092353c02480190076061401080510072004427f802d075636640218c1a805b00b40108e190c9e1a5401c829b0092006484a803b030a141c0088e2f18a1012600c80bb0077008401680390076006400080b5025e2b240708a828077012400c402d803200b401d804980024254559403b805a000456480390756008402884ff1b3200b40088001157a00b400c8001025e2a0a016c019017600646c59095030a008402880390022337c66284ff075636640218bf0804300b400c80bb005a00646c580210022336a016c01100022af400c9095004200e4000812f005a26b44da89a5075613fc4d78d98805b00640978001212a032401c809f010606c4057883b153a2a9c1d584ff1b32016454f40218032425400c80390002008405a812f005a26b44da89a507560d02016c0011592027c04d40218022008468a80190316397c5194021804200440168d4f004200b400c818b1cbe2962016c019017600640c2801118d600e40088cab01ae11845ff40218032061402140198092008401d89310032255c51980490042255c00c803b11b63324016804d0032008401d80490306015462a805b19e5015601c885f014e01a2016c019004201244ab8d248033008401d804911b601546748049004200ec46d801900aa330425c8183007213fc0618d7f00ca00e402480210076006425c88db00aa330427f80c31262060c0268a09005a01a40538c2a80cb008402490e50075015601080490076006425c87ed0b5e236c498803900aa150403281970182099c03c885280d3023403540658042006425c80490076404420180390af215043f685af0182099c138905f008a324a02dc38902ce036202ac04d0092008401d8931007234fc52c802d1d1e01ac0478c7a8077008402480390a0e255c02a809f209a397c0d8840104ce053c068804900aa397c0a7804d007600844ab809f0362100402d8cc9200219ac326846100ca316409d8d1080cb3c4414d806480b7302472f814f209a325c13380390a0e1f7202ac0490042255c01d805500b6029c7fc808f04ce09444f68bf50072141c1d48e2b0d361dfc60684db17d5016e02a8be100b601a44f880d713c901a6024802112ae00e428390a10c9e1a540348c0d0536379a034c039184e13e4600405b80aa00ec5fa4055809200844ab803b009a00e4230805500b601a45118a1713ea13fc04c4069809a0124010803b08c2015402d81a712ae00e403484ff0536022c4fc83ab018e27da034c04d0092008401d846100aa))) (q (q (ReplayFast.packedGroup 6 0xfac1c884b11c5620aa014c021014e0a1c00781ef002e000c1d9802904d20e2401583a5010616e41f5804a80530a1c00183b30052341c015c1230e0242ca014c0210bda150c1f683eb003f01f4680401781ba09a4043400f87da2172006c2870019000e1438003001b413404c4003800642540474003803a008417a808f07b603ec03580651f72100c00180e08013007c1098016800f01cc04c8507001e07dc003800d017200ac01480088057134c6d58188805308dc015826d0a823dbc6be4009801a001c007826d002608dc3a8802b00520a9c03981f704a202e42a084ff0a0e00b47dc8dab0806134c6be87130e2e1c6438e86d90c661a0c6cd86971296001410182c1001207a41c7838300ce0734085847d05e21a64892869e805b06241d487e2805300341538073001e07dc128826d0a82001c00984ff0a0e05a40148189075239d406a82370fc500a60078013000e05a40fb800d017209b40398fb91b56100c2698d7d0e2e18cc32c868304b2048401a8237021a3d74014400d804202a46c5802d001a39c407f400d801a00b40548e7101bd003600380730026003c0168045021a00340548e710185003681586eb0dde003432c842e808b02a473880d4805b003c0038013005a05a420689ab21621b046cd8eb31a0100b66c580fa801f003c035902d0041003e003801300e6003c090811b04e205bc4b3400f81c2004c003816f04e2259c7158750800f00b400380471ace0192003c065005a029c0bd809304fe029c016817b0126099c6b38045030a004c039800702a6027404280ff02b608dc21c84db075611540074007811e359c0228013000e3304009840d1ace01142bc811c800f10340ba89ab024a001c02f402d802613fc067807100fe116c05d80f5030a03842df8163005a054c06983ab081a0f92016c013019e01c405d80e10b7e116c283902d005a021408f8189042100b60098073017603d407085bf030a13fc13b813701fe00b416c4137802602ec07089ab011d03d605d8013019e01c427f81050206362c81683ab02aa021c85886bb1fba031a05dc013019e01c423480f50176029c7388cc081eb04140548d8b0ba102ee00985bf09fe029c6d482670176144c29e834c8177004c22d807f0e2632cc73880ba80e3050c03880a9205a04f40a489ab1ce2051a067c13b0026116c03f80e100262f7c38980bf996602d2038cbe1030a055a016c1850825004e008802d0026255c05f818300d601cc2838045050601c205fc0131089012e041805f095e177402540b987a20652009c0130022255c0474013876607dc01680730132008400983d3016900b646c80e1005a00447358064805b362c05f80fb09b602a403980b9005a0f442858df2817f2fa404740b980e6135c04c40739b06008464b8073017239e400840b980e602fc1ee8fb90806397c0a7809f01ba0e4c22a80c680e701cc0ce819b013e41341338e5f09fe02e40bf815502b6054c0a885411c1902e605c83ab033a066c04f904d04ce033c22a80f5020a03745f0807f21f9033e0678d0121f604da07ac19d0336115425680e10fa202ec0a1807f1d2502e6039819d0336397c07f817f017101ce0ce819b013e012422a80730206034c25687d101bd01ce8268267033a13fc28380f500e614f40cf8e7481eb067404f8e5f029e41341338167032603d40874167833a103482682671cbe053c0248455033612b40b386f119d6136c141839302390676283819d033f325c0c4419d8022397c0c1818b033600848268267033a04a40ad8157075a118403f8c9e833b397c0088183013e04ec024806500c6066c1f08055209a099c27f8f491f1219b20cdc09f07c2413405185070512362c285818901f60194070806b005a01a20cbc53f00d102e605c80df028e034c1d6910e817f0f746d584d31f72100c72f814f209a099c05184ff1cf242540088167032e066c27684a9095a0fcc067854f017d066e660850b1a0d065e72f814f209a099c6be87170e3219643418d9b1d66017c0ad82591a0106561ed8012810b021c0c2811080270214047400d802600340e7400f801e327a0c9c0c71ec2043a0c7ceef1ff9059e349899e800f11541c9400385de059c01a8269046e0434003800303fe1564004863500cd001e08686850d0e156431b842f000e0802000c00113390636000856c81df0004077418980023fd20c0c00111e505f60008b4c82f300045a2417780022ce20b8c001165105ae0008b0882c30004473415f80022b8a0aec00115b9056e0008ade82af0004567415580022b420a9c00115a905460008ad6829b00045a3414b80022cc20a4c00115d5051e0008aec828b000457b414380022ba20a0c00115dd04f60008ae682770004579413780022bc2099c00111e104b60008b2c8253000456d412780022702092c001161d048600089bc823f0004589411d80022c4208dc001137504460008ad2821f0004586410580022bea081c00115fd04060008af481ff000456c40fb80022b8207cc00115c903ce0008b5281db00045af40eb80022c2a072c001169d03860008b2e81bf000459540dd80022bf206dc001160503660008b3c81af000459d40d5800226fa069c001164103460008b40819f000459240c780022c12062c0011385030e0008b34818300045a440bf80022d5205dc0011645) (ReplayFast.packedGroup 6 0x100c018801988aa063c0aa800d1f9d005600280410015003e0028313001700040084005800a01940058099001e255c03c83db1b3e03ec035810d10c60382005ce79001d001600783db0016003c07d895700f239fc0ac8e79083a0ef404c8d9f00d60084269826b046e155c3218687000a0bbc070400b802a003c0dc800a802b045c007c0190076023c00c801508d2003c03c809b002639ac0b5400f801e019200cc08f0042005400c8039003e016403284bb00660eac0128737013618ec27f85411c2601242d78fdd219604ea00fc019003e01e201cc2670072010c03c908f0a560372021cda50073099c0828171211e1fd403c40198042006404c80fb000601e4019807b0a0e0eac05a805307a63b3401c8e1b0e1a1d0c7f18ef30c7608cc065840f09ba189201cc00300f2008e13780e08033005404f8064802b03ec01c80150046025c00c80790136016402180688033006404d40238136023c01c80150132006403c830f01a2008c04c830f0dce0502011c8db004601e2021c44901c1005601c808f002a026404d801900ce01e200cc4690085005601c808f08d2008400a80791262028c00c80438026016200cc0a503022654079814502963d241c4866d0cd21a1c35886591c52042404640158092016401081651f5618ec6b783e1096600dc7a482731f56190c38d863b00f6018c1d58469013602d4026805b003201547978015196635f4282855100d6117426984d909aa17b401f85c3071202dc547822f1c720a641a288f88073023c01d802100de0f840dc800300f205942598fab0086190c32086b10cea01c400c803901e603b42d784af0722052c1d281d904de1fa41b08483111101c6024800300f2059403780430966026c29e800300f23eac32086750c861b6c1f08069037212bc1c885dd03b2184c083859908a2114c1fe8431062a04fc2f4889280df000c03c809900cf1acc05a405f80ca012473680fa808712e42a48042809703646c981768077000c03c854d05aa009e04c8023816a0c3c047400b87b6133c03240018092026c00084ff009601e404c802700f61154011873704e6150470986430c7619142dd85b10e361c94659908513d2144489283b100160ebc269805f0e0a014472a803a80bf1cdc321868704e6252c02f8ed88047026404d804b00f200040118067011e3ebc84a80fa80bf18b402f406780f201ec31d8455017d017e36783d4804713fc03d89e90c8a3e54010813900c9000602480590132012c03c813301c2000404780b5061e008476680e300d6008c0344001809601e407080590092115404c80b5017a01ac186827500d2152484a80fb001a1eac2d7806f0001015e234826701de4052025c09b008f000c022c00700b100b622a84ff00f60eac01989e9039e0f9432286bb011214341dd402b895a05b422a840d081610141d5807b11be3eac321863b0c821a54358909b0a0a19d428185530c5a18ac33187410d9a17040ec81d521d609bc07881a3068a149c1ad832705e608dc08a401ba0c6367484f401780f605b47d5864513d1003e09c8058801b11a40068017001e03dc03480b5013e0264000c02100a6000c03c813300460384715806b00023b647668efd07a2023c321863f212a1a1c32c805701f5003e254800d002e006c00f8079001e0162014c09f024d003e00b809b016a00840078025813e026200fc059003b001c04d401b8162006c07680a522460f6c06b813900f2061412a80f9011a26ac0a5401b80d20a9c891854f07a2007c00e801b00f100760588185000e057c6818101062e007200fc39d0a9e448c058801f00f205ec0f281af088e16b200fd123054e006a00ec34d02ed006e1e883db0319003e139854109fe01ec013800e802f01242568064801f0b4c39b400d89560122001c09b00060a348168d8b015202847a18ebf0fae1534012801b029e0bd4037825f04c60a8c2d5834b1eca03f4006809d01fe05540ae815b025212b422a801e801b000c3eb80a91e86006c14682630a9a01bc12f82a31eca16ac1a580fd0b5e044c269814f1d7e003406f812d05fa3402006c003205a02a475f811309a6153403785af0fae3d0c00d828d04c6097c1518f650b560d2c07e800d05ea053c05082ef002e003c06080c5018e04343ba4017800602a475f808e801f000c054811309a6153403785af0fae3d0c00d828d04c6097c1518f650b560d2c07e814f05fa0042006c11f023a01d4757805e8007003c425801d001a008400b800f10963a7c143904d00060ecc7158251005215243d783a507da1dea014c2510a42148c2bf84cd1c0e17f41a38379054a0c6418381350052043407d40298f961f1c29487c8802f3a7c032400f9d3e00340108287209a005c0148549001e0e941288e2b10420e3406e838b021d00a614385231b2a15fc00183b3001e033200fc3d3123d005e74f800d00420a1c8268029002e003c0158575074a00b43db838d003e094471584b30be620c42f8882e803f003c2ba802d0a8616bc2e481191b96006c04a848100960fb4134801e805704b41348074801f36cc0f7800e802f3a7c06d8021050e423c7cb801d002d00a61438469005236c4048809305ea36f2014c0a7000600341d98021050e413400781f303de005c014825b21920934015802d0a9242cc2e58814805b341c13480828057)) (q (ReplayFast.packedGroup 5 0x8c15f82c104420a641938dc28017001c00083e1000a04ac0058059026602bc03b868d00ba3782005c005212a023c019800900d2001c2da80010136027c27f819700ca05b46c98e09004209e415c806a8013001484a808f001201640018079006602d402d804d0bda001c000809b013e025c0328021009200ac0c74009800e002404b80008013002400e80788013001484a808f000e00cc004809f00ca04c4321871b004209cc0058d7d0135002e0048007013e0194010827300160ed455680488017001c0198009013e0194098863b0d8e0084139816d000a04ac25f83e101021ad478790b500d6134c201844b0852002c0068dc1016a013c1e5400d800a00f4234806d001a1a3c0c880e6801b082c1048dc90fc9002e01e8077120e1e1c10580e880130004003c011000a001c0c380aa800f0044004800700b2001484a803a800f01940028421000e12d402c4007800e020400580b3000a10842598e59025e06c41d2838d0f2e1e6c3b684990091002e6bb80048013026c0088007000a002c00485af0ae5002e13d80e08013001c0408005025e4254004871d0c8a3fb432e400989fe001484a8c8b0a26065c0108097004d001e2598005084201e40c58486800b001400880490016001400380fb011e000422a800f00f200242a68173006e103404f800d00ae240a004c00f00f205cc00080af08aa01841e8809f012e004c01f82471af201dc083800904ce1eb425584ad021d004e000809f02e610341d58455003e3a2c0b584ad031220da007c00108aa000c72f902d029e062400686f0800f0004024800b001e004c07f80f902be027c00384ff02aa005c03c40138002018c22a809f07c2004c0b0805101ae034c0818177095a05a4003807900f6012c139801b08ca12fc55685bb0b6218ec20381cf19660ec41eb875a8027000404f8455002601e472f800d029e1bc40228001014a136c64b808c802710340b98013005a39b407540139cda05aa007c00300f20004024800b001e03fc04f805e801f023c000809f000601e4017840d0031002e02480050022003c005814d002601e4001800702f1004e056812900020c4c20190ac801f002c007800100c600a2007c0050021002e0078403000a002c03c80130002413414180050026000472f814f013e42742698003008e03e4075808d014a00d475986f30dde1a1c32c87cd0295004e00180e5002605f2005c005002a027c00540158806001400a806500220eb422a84ad004a3f3c07c40259ffa1bac256845500f6073c7e7815e803f01ec03a808d0116021c0e78d7a802b0f6c00a83c1080600142748011003e04448568086803f) (ReplayFast.packedGroup 2 0x1c2348005001201a400080790006362c0c28059004201942da854509620e4427a83a5112222641f880491b6a04ec0d881991019000604d800900d2001484a808f00b6013400380c90002018c04f806502da002c010854307223eac32186410d2a19d44bd898101e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25670 : (runProg 6 (evenMask 217) (s25670,get4 s25670 0) p25670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h85 h94 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25670 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5215,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z905,(R (R Z6789 u52 52) u116 116),Z905,Z905⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R (R Z7349 u52 52) u94 94) u116 116),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3275⟩,⟨⟨Z247,Z5651,Z247,Z247⟩,⟨(R u85 Z1125 85),(R Z6927 u111 111),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2371,(R Z7488 u119 119),Z2371,Z2371⟩,Z3489⟩,⟨⟨(R u91 Z555 91),(R (R Z6217 u52 52) u116 116),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),(R (R Z7073 u71 71) u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2708 37),(R (R (R (R Z7723 u52 52) u94 94) u111 111) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3763⟩,⟨⟨Z704,(R (R Z6657 u52 52) u116 116),Z704,Z704⟩,⟨Z1606,Z7199,Z1606,Z1606⟩,(R u121 Z2978 121),(R Z4799 u8 8)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5316,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z6826,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z2156 108),(R (R (R Z7388 u52 52) u111 111) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3315⟩,⟨⟨Z391,Z5770,Z391,Z391⟩,⟨(R u85 Z1175 85),Z6976,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2401,(R Z7529 u119 119),Z2401,Z2401⟩,Z3574⟩,⟨⟨(R u108 Z600 108),(R Z6332 u111 111),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1397 27),(R Z7108 u71 71),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2802 u102 102) u117 117),(R Z7762 u111 111),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3820⟩,⟨⟨Z733,(R (R Z6700 u52 52) u116 116),Z733,Z733⟩,⟨(R Z1654 u94 94),(R (R Z7239 u94 94) u99 99),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u57 Z3106 57),(R Z4869 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5432,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1014 u52 52),(R Z6853 u99 99),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z2264 108),Z7431,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3376⟩,⟨⟨(R u65 Z437 65),Z5991,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1227 u8 8),(R (R (R Z7027 u52 52) u111 111) u116 116),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 (R u104 Z2479 104) 108),(R (R (R Z7639 u52 52) u94 94) u116 116),(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,Z3637⟩,⟨⟨Z644,Z6483,Z644,Z644⟩,⟨Z1457,(R (R (R Z7140 u71 71) u99 99) u111 111),Z1457,Z1457⟩,⟨Z2863,(R (R (R Z7793 u52 52) u99 99) u116 116),Z2863,Z2863⟩,Z3873⟩,⟨⟨Z783,(R (R Z6739 u71 71) u99 99),Z783,Z783⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z7278 u111 111),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z3180,Z4926⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z5497,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z6883 u119 119),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u37 Z2291 37),(R (R (R Z7457 u52 52) u99 99) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3433⟩,⟨⟨Z497,(R (R Z6088 u52 52) u116 116),Z497,Z497⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7049 u52 52) u71 71) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2573,(R (R (R Z7678 u52 52) u111 111) u116 116),Z2573,Z2573⟩,Z3706⟩,⟨⟨Z680,(R (R Z6553 u52 52) u116 116),Z680,Z680⟩,⟨Z1526,Z7174,Z1526,Z1526⟩,⟨(R u121 Z2938 121),(R (R (R Z7849 u52 52) u116 116) u119 119),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4745 u8 8)⟩,⟨⟨Z827,Z6765,Z827,Z827⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z7303 u52 52) u116 116),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,Z3233,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5261,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z911,Z6794,Z911,Z911⟩,⟨Z2126,(R (R Z7358 u52 52) u116 116),Z2126,Z2126⟩,Z3281⟩,⟨⟨(R Z272 u38 38),Z5718,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1133,(R Z6935 u94 94),Z1133,Z1133⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z7507 u111 111),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3496⟩,⟨⟨Z566,(R Z6249 u94 94),Z566,Z566⟩,⟨(R u91 Z1381 91),(R Z7079 u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2758,(R Z7735 u99 99),Z2758,Z2758⟩,Z3780⟩,⟨⟨Z712,(R Z6668 u119 119),Z712,Z712⟩,⟨Z1620,Z7205,Z1620,Z1620⟩,(R u57 (R u27 Z3003 27) 57),(R Z4807 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5326,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z977 91),(R Z6833 u94 94),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2170,(R Z7395 u119 119),Z2170,Z2170⟩,Z3322⟩,⟨⟨(R u104 Z395 104),Z5847,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1202,(R Z6982 u94 94),Z1202,Z1202⟩,⟨Z2435,(R (R (R Z7535 u52 52) u99 99) u116 116),Z2435,Z2435⟩,Z3593⟩,⟨⟨Z605,(R (R Z6336 u52 52) u116 116),Z605,Z605⟩,⟨(R u27 Z1403 27),(R Z7115 u71 71),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2811,(R Z7766 u119 119),Z2811,Z2811⟩,Z3830⟩,⟨⟨Z742,Z6719,Z742,Z742⟩,⟨(R Z1658 u94 94),(R Z7248 u99 99),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u121 Z3132 121),(R Z4883 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,(R (R Z6870 u52 52) u116 116),Z1029,Z1029⟩,⟨(R u108 Z2270 108),(R Z7438 u94 94),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3384⟩,⟨⟨Z459,Z6007,Z459,Z459⟩,⟨Z1237,(R (R (R Z7032 u52 52) u116 116) u119 119),Z1237,Z1237⟩,⟨(R u57 Z2497 57),(R (R Z7648 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3644⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6496 u94 94),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u85 Z1493 85),(R (R Z7158 u71 71) u111 111),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u104 Z2899 104),(R (R (R Z7833 u52 52) u111 111) u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3881⟩,⟨⟨Z790,Z6749,Z790,Z790⟩,⟨(R Z1786 u39 39),Z7282,(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z3192,Z4948⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5507,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1106,(R Z6895 u71 71),Z1106,Z1106⟩,⟨Z2329,(R Z7474 u111 111),Z2329,Z2329⟩,Z3445⟩,⟨⟨Z509,(R (R Z6133 u71 71) u99 99),Z509,Z509⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7056 u71 71),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2586,(R (R (R Z7683 u52 52) u116 116) u119 119),Z2586,Z2586⟩,Z3741⟩,⟨⟨Z684,(R Z6562 u119 119),Z684,Z684⟩,⟨(R u27 Z1571 27),Z7182,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2943 121),(R Z4764 u8 8)⟩,⟨⟨(R u1 Z833 1),(R Z6770 u99 99),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u104 (R u103 Z2044 103) 104),(R (R Z7316 u52 52) u116 116),(R u104 (R u103 Z2044 103) 104),(R u104 (R u103 Z2044 103) 104)⟩,(R (R Z3262 u111 111) u119 119),Z5141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5273,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,(R (R Z6802 u52 52) u116 116),Z929,Z929⟩,⟨(R Z2140 u44 44),(R Z7364 u99 99),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3288⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z5736,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1147 u94 94),(R Z6941 u111 111),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2385,(R Z7512 u94 94),Z2385,Z2385⟩,Z3545⟩,⟨⟨Z579,(R (R Z6278 u52 52) u116 116),Z579,Z579⟩,⟨(R u91 Z1385 91),(R (R Z7084 u71 71) u94 94),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2776 u38 38),(R (R Z7739 u99 99) u119 119),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3789⟩,⟨⟨(R Z721 u94 94),(R (R Z6690 u52 52) u116 116),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1626,Z7228,Z1626,Z1626⟩,(R u121 (R u91 Z3029 91) 121),(R Z4834 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5372,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,(R Z6843 u111 111),Z992,Z992⟩,⟨(R (R Z2222 u99 99) u111 111),(R Z7406 u111 111),(R (R Z2222 u99 99) u111 111),(R (R Z2222 u99 99) u111 111)⟩,Z3352⟩,⟨⟨(R u104 Z399 104),Z5851,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1210,(R (R Z6990 u94 94) u119 119),Z1210,Z1210⟩,⟨Z2451,(R Z7555 u119 119),Z2451,Z2451⟩,Z3603⟩,⟨⟨(R u108 Z610 108),(R (R Z6387 u52 52) u116 116),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1424 91),(R (R (R Z7126 u71 71) u94 94) u119 119),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2821,(R Z7784 u99 99),Z2821,Z2821⟩,Z3839⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R Z6726 u111 111),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7254,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z3166,(R Z4887 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5466,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1038 u116 116),(R (R (R Z6874 u52 52) u111 111) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z2274 108),Z7447,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3390⟩,⟨⟨Z475,(R (R Z6014 u52 52) u116 116),Z475,Z475⟩,⟨Z1245,(R Z7038 u71 71),Z1245,Z1245⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7655 u99 99) u111 111),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3653⟩,⟨⟨Z672,(R (R (R Z6517 u52 52) u94 94) u116 116),Z672,Z672⟩,⟨Z1507,(R (R (R (R Z7163 u52 52) u71 71) u111 111) u116 116),Z1507,Z1507⟩,⟨(R (R Z2907 u116 116) u119 119),(R (R Z7839 u52 52) u116 116),(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩,Z3891⟩,⟨⟨(R Z799 u8 8),Z6754,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1818,(R (R Z7287 u52 52) u116 116),Z1818,Z1818⟩,(R Z3206 u94 94),Z5005⟩⟩,⟨⟨⟨Z189,Z5535,Z189,Z189⟩,⟨Z1110,Z6905,Z1110,Z1110⟩,⟨Z2345,(R (R (R Z7479 u52 52) u111 111) u116 116),Z2345,Z2345⟩,Z3469⟩,⟨⟨(R u27 Z518 27),(R (R (R Z6156 u52 52) u71 71) u116 116),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1330,(R (R Z7063 u71 71) u111 111),Z1330,Z1330⟩,⟨(R Z2590 u116 116),(R Z7691 u94 94),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3746⟩,⟨⟨Z688,(R (R Z6583 u99 99) u111 111),Z688,Z688⟩,⟨(R u91 Z1585 91),Z7188,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2952 57),(R Z4777 u8 8)⟩,⟨⟨(R u65 Z866 65),(R Z6777 u119 119),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u104 Z2057 104),Z7337,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3267,Z5174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,(R Z6820 u99 99),Z933,Z933⟩,⟨(R u108 Z2147 108),(R (R Z7368 u99 99) u119 119),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3301⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5748,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1157,Z6949,Z1157,Z1157⟩,⟨Z2392,(R (R Z7520 u94 94) u119 119),Z2392,Z2392⟩,Z3563⟩,⟨⟨Z592,Z6311,Z592,Z592⟩,⟨(R u91 Z1390 91),(R (R (R Z7091 u52 52) u71 71) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2790,(R Z7757 u119 119),Z2790,Z2790⟩,Z3814⟩,⟨⟨Z728,(R (R (R Z6695 u52 52) u116 116) u119 119),Z728,Z728⟩,⟨Z1649,(R (R Z7234 u52 52) u116 116),Z1649,Z1649⟩,Z3052,(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5412,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,Z6847,Z1003,Z1003⟩,⟨(R u108 Z2257 108),(R Z7425 u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3359⟩,⟨⟨(R u1 Z411 1),Z5983,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1219,(R Z7008 u99 99),Z1219,Z1219⟩,⟨(R u104 Z2475 104),(R (R (R Z7562 u52 52) u116 116) u119 119),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3620⟩,⟨⟨Z622,(R (R Z6477 u52 52) u116 116),Z622,Z622⟩,⟨(R u91 Z1429 91),(R Z7134 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2830 u39 39),(R (R Z7788 u99 99) u111 111),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3861⟩,⟨⟨Z777,(R Z6731 u71 71),Z777,Z777⟩,⟨(R Z1735 u38 38),(R (R Z7260 u99 99) u111 111),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3174,(R Z4903 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5491,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1073 85),(R (R (R Z6879 u52 52) u116 116) u119 119),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z2284 37),(R Z7451 u119 119),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3415⟩,⟨⟨Z484,Z6044,Z484,Z484⟩,⟨Z1252,(R Z7043 u71 71),Z1252,Z1252⟩,⟨Z2558,(R Z7673 u111 111),Z2558,Z2558⟩,Z3665⟩,⟨⟨Z676,(R Z6533 u99 99),Z676,Z676⟩,⟨Z1520,(R (R (R (R Z7168 u52 52) u71 71) u116 116) u119 119),Z1520,Z1520⟩,⟨(R u121 Z2932 121),(R (R (R (R Z7844 u52 52) u111 111) u116 116) u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4443⟩,⟨⟨(R Z803 u8 8),(R (R Z6760 u52 52) u116 116),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z7292 u119 119),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,(R Z3210 u94 94),Z5065⟩⟩,⟨⟨⟨Z193,Z5628,Z193,Z193⟩,⟨Z1114,Z6917,Z1114,Z1114⟩,⟨(R Z2353 u38 38),(R (R Z7483 u52 52) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3477⟩,⟨⟨(R u91 Z544 91),Z6195,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1355 u94 94),(R Z7068 u71 71),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2618 u52 52),(R (R (R (R Z7701 u52 52) u94 94) u99 99) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3752⟩,⟨⟨Z698,(R (R (R Z6587 u52 52) u99 99) u116 116),Z698,Z698⟩,⟨(R u91 Z1592 91),(R Z7193 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2973 121),(R Z4786 u8 8)⟩,⟨⟨Z885,Z6783,Z885,Z885⟩,⟨(R u57 Z2074 57),(R Z7341 u119 119),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3271,Z5189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5216,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,Z6790,Z906,Z906⟩,⟨Z2117,(R (R Z7351 u94 94) u119 119),Z2117,Z2117⟩,Z3277⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5683,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1127 85),(R (R Z6928 u52 52) u116 116),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2374,Z7502,Z2374,Z2374⟩,Z3491⟩,⟨⟨(R u91 Z557 91),(R (R Z6218 u52 52) u116 116),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),(R Z7076 u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2712 37),(R (R (R Z7727 u52 52) u94 94) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3774⟩,⟨⟨Z706,(R (R Z6659 u52 52) u116 116),Z706,Z706⟩,⟨Z1614,(R Z7200 u119 119),Z1614,Z1614⟩,(R u121 Z2979 121),(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5320,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z945 27),(R Z6827 u119 119),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z2157 108),(R (R Z7390 u111 111) u119 119),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3316⟩,⟨⟨(R u104 Z392 104),Z5773,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u85 Z1176 85),(R Z6977 u111 111),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2403 u39 39),Z7530,(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3575⟩,⟨⟨Z602,(R (R Z6333 u52 52) u116 116),Z602,Z602⟩,⟨(R u27 Z1399 27),(R (R Z7109 u71 71) u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2803 u102 102) u117 117),(R (R Z7763 u52 52) u116 116),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3823⟩,⟨⟨Z734,Z6714,Z734,Z734⟩,⟨(R Z1655 u94 94),(R Z7242 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u57 Z3111 57),(R Z4874 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5433,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,(R (R Z6854 u99 99) u119 119),Z1018,Z1018⟩,⟨(R u108 Z2265 108),(R Z7432 u119 119),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3378⟩,⟨⟨(R u65 Z441 65),(R Z5993 u99 99),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1232,(R (R Z7029 u111 111) u119 119),Z1232,Z1232⟩,⟨(R u108 Z2480 108),(R Z7643 u99 99),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3639⟩,⟨⟨Z647,Z6484,Z647,Z647⟩,⟨Z1463,(R (R (R (R Z7141 u52 52) u71 71) u99 99) u116 116),Z1463,Z1463⟩,⟨Z2868,(R (R Z7794 u99 99) u119 119),Z2868,Z2868⟩,Z3874⟩,⟨⟨Z784,(R (R Z6743 u71 71) u111 111),Z784,Z784⟩,⟨(R Z1762 u97 97),(R (R Z7279 u52 52) u116 116),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z3181,Z4930⟩⟩,⟨⟨⟨Z141,Z5498,Z141,Z141⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z6886 u71 71),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u37 Z2294 37),(R Z7458 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3439⟩,⟨⟨Z506,(R Z6113 u71 71),Z506,Z506⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7050 u71 71),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2574,(R Z7679 u111 111),Z2574,Z2574⟩,Z3708⟩,⟨⟨Z681,(R (R Z6554 u52 52) u116 116),Z681,Z681⟩,⟨(R u27 Z1558 27),Z7176,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2939 121),(R (R Z7850 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4752 u8 8)⟩,⟨⟨Z828,Z6767,Z828,Z828⟩,⟨(R u37 Z1885 37),Z7308,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3234,Z5082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5264,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z920,(R Z6795 u94 94),Z920,Z920⟩,⟨Z2134,Z7359,Z2134,Z2134⟩,Z3282⟩,⟨⟨Z287,Z5728,Z287,Z287⟩,⟨Z1134,Z6936,Z1134,Z1134⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z7508 u52 52) u116 116),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3508⟩,⟨⟨Z570,Z6269,Z570,Z570⟩,⟨(R u91 Z1382 91),(R (R Z7080 u71 71) u119 119),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2766,(R (R Z7736 u99 99) u111 111),Z2766,Z2766⟩,Z3784⟩,⟨⟨Z715,(R (R (R Z6674 u52 52) u111 111) u116 116),Z715,Z715⟩,⟨Z1621,Z7209,Z1621,Z1621⟩,(R u57 (R u27 Z3012 27) 57),(R Z4809 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5366,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z979 91),(R (R (R Z6835 u52 52) u94 94) u116 116),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2181,Z7399,Z2181,Z2181⟩,Z3339⟩,⟨⟨Z396,Z5848,Z396,Z396⟩,⟨Z1205,(R (R Z6983 u94 94) u99 99),Z1205,Z1205⟩,⟨Z2438,(R Z7536 u99 99),Z2438,Z2438⟩,Z3596⟩,⟨⟨(R u108 Z606 108),(R Z6384 u111 111),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1421 91),(R (R Z7118 u71 71) u94 94),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2813,(R Z7768 u119 119),Z2813,Z2813⟩,Z3832⟩,⟨⟨Z744,(R Z6720 u94 94),Z744,Z744⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7251,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z3138 121),(R Z4884 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5458,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,Z6871,Z1032,Z1032⟩,⟨(R u108 Z2271 108),(R (R (R Z7440 u52 52) u94 94) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3385⟩,⟨⟨Z463,(R Z6009 u111 111),Z463,Z463⟩,⟨Z1238,(R (R Z7033 u52 52) u116 116),Z1238,Z1238⟩,⟨Z2511,Z7649,Z2511,Z2511⟩,Z3645⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6509 u94 94),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1496 u94 94),(R (R (R Z7159 u52 52) u71 71) u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2900,(R (R Z7835 u111 111) u119 119),Z2900,Z2900⟩,Z3883⟩,⟨⟨Z793,Z6750,Z793,Z793⟩,⟨(R Z1787 u39 39),(R (R (R Z7283 u52 52) u111 111) u116 116),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z3195,Z4951⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5513,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1107,(R (R (R Z6897 u52 52) u71 71) u116 116),Z1107,Z1107⟩,⟨Z2332,(R (R Z7475 u52 52) u116 116),Z2332,Z2332⟩,Z3446⟩,⟨⟨Z510,(R (R (R Z6153 u52 52) u71 71) u116 116),Z510,Z510⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7057 u71 71) u94 94),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2587,(R (R Z7684 u52 52) u116 116),Z2587,Z2587⟩,Z3742⟩,⟨⟨Z685,(R Z6577 u99 99),Z685,Z685⟩,⟨(R u27 Z1572 27),(R Z7183 u111 111),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2945 121),(R Z4766 u8 8)⟩,⟨⟨(R u1 Z840 1),(R Z6774 u111 111),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u104 (R u103 Z2046 103) 104),(R Z7318 u119 119),(R u104 (R u103 Z2046 103) 104),(R u104 (R u103 Z2046 103) 104)⟩,(R (R Z3263 u111 111) u119 119),Z5144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5288,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z930,(R Z6804 u119 119),Z930,Z930⟩,⟨(R Z2141 u44 44),(R (R Z7365 u99 99) u111 111),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3289⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z5737,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1148,(R (R Z6942 u52 52) u116 116),Z1148,Z1148⟩,⟨Z2386,(R (R Z7513 u94 94) u99 99),Z2386,Z2386⟩,Z3546⟩,⟨⟨(R Z588 u44 44),Z6303,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1387 91),(R Z7085 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2777 u38 38),(R Z7754 u111 111),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3810⟩,⟨⟨(R Z723 u94 94),(R (R Z6691 u52 52) u116 116),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1629,(R Z7229 u99 99),Z1629,Z1629⟩,(R u121 (R u91 Z3038 91) 121),(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5399,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,(R (R Z6844 u52 52) u116 116),Z995,Z995⟩,⟨(R u108 Z2252 108),(R (R Z7407 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3353⟩,⟨⟨(R Z400 u71 71),Z5870,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1212,(R (R Z6997 u52 52) u116 116),Z1212,Z1212⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R (R Z7557 u52 52) u111 111) u116 116),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3604⟩,⟨⟨(R u108 Z611 108),(R (R Z6388 u52 52) u116 116),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1425 91),(R (R Z7128 u71 71) u99 99),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2824,(R (R Z7785 u99 99) u119 119),Z2824,Z2824⟩,Z3840⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R (R Z6727 u52 52) u116 116),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨Z1712,(R Z7255 u119 119),Z1712,Z1712⟩,Z3167,(R Z4888 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5469,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1040 u116 116),(R Z6875 u111 111),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z2275 108),(R Z7448 u111 111),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3401⟩,⟨⟨Z480,(R (R Z6015 u52 52) u116 116),Z480,Z480⟩,⟨Z1248,(R Z7039 u71 71),Z1248,Z1248⟩,⟨Z2541,(R (R (R Z7656 u52 52) u99 99) u116 116),Z2541,Z2541⟩,Z3656⟩,⟨⟨Z673,(R (R (R Z6518 u52 52) u94 94) u116 116),Z673,Z673⟩,⟨Z1514,(R (R (R Z7165 u71 71) u111 111) u119 119),Z1514,Z1514⟩,⟨(R u57 Z2929 57),(R Z7840 u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4023 u8 8)⟩,⟨⟨Z800,(R Z6755 u99 99),Z800,Z800⟩,⟨Z1822,(R (R (R Z7288 u52 52) u116 116) u119 119),Z1822,Z1822⟩,(R Z3207 u94 94),Z5008⟩⟩,⟨⟨⟨Z190,Z5568,Z190,Z190⟩,⟨Z1111,(R Z6912 u111 111),Z1111,Z1111⟩,⟨Z2348,(R Z7480 u111 111),Z2348,Z2348⟩,Z3470⟩,⟨⟨(R u27 Z522 27),(R (R Z6163 u71 71) u119 119),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1331,(R (R (R Z7064 u52 52) u71 71) u116 116),Z1331,Z1331⟩,⟨(R Z2591 u116 116),(R (R (R Z7693 u52 52) u94 94) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3747⟩,⟨⟨Z689,(R (R Z6584 u99 99) u111 111),Z689,Z689⟩,⟨(R u91 Z1586 91),Z7190,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2953 57),(R Z4778 u8 8)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6779,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u104 (R Z2063 u102 102) 104),(R Z7338 u111 111),(R u104 (R Z2063 u102 102) 104),(R u104 (R Z2063 u102 102) 104)⟩,Z3268,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5297,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z6823,Z934,Z934⟩,⟨Z2150,(R (R Z7384 u52 52) u116 116),Z2150,Z2150⟩,Z3308⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z5749,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1158,(R (R Z6955 u52 52) u116 116),Z1158,Z1158⟩,⟨Z2394,Z7525,Z2394,Z2394⟩,Z3564⟩,⟨⟨Z593,Z6325,Z593,Z593⟩,⟨(R u91 Z1391 91),(R Z7092 u71 71),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2792,Z7758,Z2792,Z2792⟩,Z3816⟩,⟨⟨Z729,(R (R Z6697 u52 52) u116 116),Z729,Z729⟩,⟨Z1651,Z7235,Z1651,Z1651⟩,(R (R Z3076 u44 44) u52 52),(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5414,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1006,(R Z6850 u99 99),Z1006,Z1006⟩,⟨(R u108 Z2260 108),Z7428,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3372⟩,⟨⟨(R u1 Z415 1),Z5984,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1222 u8 8),(R Z7022 u111 111),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u104 Z2476 104),(R (R Z7563 u52 52) u116 116),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3632⟩,⟨⟨Z640,(R (R Z6478 u52 52) u116 116),Z640,Z640⟩,⟨(R u91 Z1430 91),(R (R Z7135 u71 71) u119 119),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2831 u39 39),(R (R (R Z7789 u99 99) u111 111) u119 119),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3862⟩,⟨⟨Z778,(R Z6734 u71 71),Z778,Z778⟩,⟨(R Z1737 u38 38),(R (R (R Z7261 u52 52) u99 99) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3175,Z4904⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5493,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1079 85),(R (R Z6880 u52 52) u116 116),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z2285 37),Z7452,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3417⟩,⟨⟨Z485,(R Z6060 u94 94),Z485,Z485⟩,⟨Z1253,(R (R Z7044 u71 71) u99 99),Z1253,Z1253⟩,⟨Z2560,(R (R Z7674 u52 52) u116 116),Z2560,Z2560⟩,Z3666⟩,⟨⟨Z677,(R Z6535 u99 99),Z677,Z677⟩,⟨Z1521,(R (R (R Z7169 u52 52) u71 71) u116 116),Z1521,Z1521⟩,⟨(R u121 Z2933 121),(R (R (R Z7845 u52 52) u111 111) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4563⟩,⟨⟨Z814,Z6761,Z814,Z814⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z7296 u94 94),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,Z3211,Z5066⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5635,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1115,Z6920,Z1115,Z1115⟩,⟨(R Z2354 u38 38),(R (R (R Z7484 u52 52) u116 116) u119 119),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3479⟩,⟨⟨(R u91 Z548 91),Z6196,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1356 u94 94),(R Z7070 u71 71),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R (R Z7703 u94 94) u99 99) u119 119),(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R (R Z2641 u99 99) u116 116) u119 119)⟩,Z3754⟩,⟨⟨Z699,(R (R (R Z6588 u52 52) u99 99) u116 116),Z699,Z699⟩,⟨(R u91 Z1596 91),Z7196,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2975 121),(R Z4788 u8 8)⟩,⟨⟨Z887,(R Z6784 u99 99),Z887,Z887⟩,⟨Z2086,(R Z7343 u94 94),Z2086,Z2086⟩,Z3272,Z5191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5228,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,(R Z6791 u119 119),Z908,Z908⟩,⟨Z2122,Z7356,Z2122,Z2122⟩,Z3278⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5689,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1128 85),(R Z6930 u119 119),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z7503 u99 99),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3493⟩,⟨⟨(R u91 Z558 91),(R (R Z6219 u52 52) u116 116),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1379 91),(R (R Z7077 u71 71) u111 111),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2714 37),(R (R (R (R Z7728 u52 52) u94 94) u116 116) u119 119),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3775⟩,⟨⟨Z708,(R (R Z6660 u52 52) u116 116),Z708,Z708⟩,⟨Z1617,Z7203,Z1617,Z1617⟩,(R u121 Z2981 121),(R Z4802 u8 8)⟩⟩,⟨⟨⟨Z35,Z5321,Z35,Z35⟩,⟨(R u91 Z967 91),(R Z6829 u94 94),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z2158 108),(R (R Z7392 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3317⟩,⟨⟨Z393,Z5819,Z393,Z393⟩,⟨(R (R Z1199 u71 71) u119 119),(R (R Z6978 u52 52) u116 116),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R Z2404 u39 39),(R Z7533 u99 99),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3577⟩,⟨⟨Z603,(R (R Z6334 u52 52) u116 116),Z603,Z603⟩,⟨(R u27 Z1400 27),(R (R Z7113 u71 71) u111 111),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R (R Z7764 u52 52) u116 116) u119 119),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3824⟩,⟨⟨Z738,Z6715,Z738,Z738⟩,⟨(R Z1656 u94 94),(R (R (R Z7244 u52 52) u94 94) u116 116),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u57 Z3112 57),(R Z4876 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5436,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,(R Z6855 u99 99),Z1021,Z1021⟩,⟨(R u108 Z2266 108),(R Z7434 u94 94),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3380⟩,⟨⟨(R u65 Z443 65),(R Z5995 u99 99),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1234,(R Z7030 u111 111),Z1234,Z1234⟩,⟨(R u104 Z2481 104),Z7646,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3641⟩,⟨⟨(R Z665 u69 69),(R Z6487 u119 119),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1473 u21 21),(R (R Z7142 u71 71) u99 99),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2874,(R Z7795 u99 99),Z2874,Z2874⟩,Z3875⟩,⟨⟨Z787,(R (R (R Z6744 u52 52) u71 71) u116 116),Z787,Z787⟩,⟨(R (R Z1763 u97 97) u102 102),Z7280,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z3186,Z4933⟩⟩,⟨⟨⟨Z161,Z5503,Z161,Z161⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z6890 u71 71) u94 94),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z2296 37),(R (R Z7459 u99 99) u119 119),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3441⟩,⟨⟨Z507,(R Z6129 u71 71),Z507,Z507⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7051 u71 71) u119 119),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2577,(R (R Z7680 u111 111) u119 119),Z2577,Z2577⟩,Z3713⟩,⟨⟨Z682,(R (R Z6555 u52 52) u116 116),Z682,Z682⟩,⟨(R u27 Z1560 27),(R Z7177 u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2941 121),(R (R (R Z7851 u52 52) u116 116) u119 119),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4755 u8 8)⟩,⟨⟨Z829,(R Z6768 u94 94),Z829,Z829⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z7314,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,(R (R Z3258 u111 111) u119 119),Z5092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5266,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z924,(R Z6797 u99 99),Z924,Z924⟩,⟨Z2135,(R Z7360 u119 119),Z2135,Z2135⟩,Z3283⟩,⟨⟨(R Z294 u69 69),Z5734,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1137,(R Z6937 u99 99),Z1137,Z1137⟩,⟨(R Z2381 u102 102),Z7509,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3509⟩,⟨⟨Z576,Z6271,Z576,Z576⟩,⟨(R u91 Z1383 91),(R Z7081 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2771,(R (R (R Z7737 u52 52) u99 99) u116 116),Z2771,Z2771⟩,Z3786⟩,⟨⟨(R Z718 u94 94),(R (R (R Z6676 u52 52) u111 111) u116 116),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1622,(R (R Z7211 u52 52) u116 116),Z1622,Z1622⟩,(R u57 (R u27 Z3014 27) 57),(R Z4811 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5370,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z980 91),(R (R Z6837 u94 94) u119 119),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2188,Z7401,Z2188,Z2188⟩,Z3341⟩,⟨⟨(R u104 Z397 104),Z5849,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1206,(R Z6986 u94 94),Z1206,Z1206⟩,⟨Z2439,(R (R Z7537 u99 99) u119 119),Z2439,Z2439⟩,Z3598⟩,⟨⟨(R u108 Z607 108),(R (R Z6385 u52 52) u116 116),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1422 91),(R (R Z7122 u71 71) u94 94),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2815,(R (R Z7782 u99 99) u111 111),Z2815,Z2815⟩,Z3833⟩,⟨⟨Z751,Z6721,Z751,Z751⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7252 u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z3144 121),(R Z4885 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5460,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1036,(R Z6872 u119 119),Z1036,Z1036⟩,⟨(R u108 Z2272 108),(R (R Z7442 u94 94) u119 119),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3386⟩,⟨⟨Z469,(R Z6011 u111 111),Z469,Z469⟩,⟨Z1240,(R Z7036 u119 119),Z1240,Z1240⟩,⟨(R u121 Z2516 121),(R Z7650 u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3651⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z6512 u94 94),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1501,(R Z7160 u71 71),Z1501,Z1501⟩,⟨(R u104 Z2901 104),(R (R Z7837 u52 52) u116 116),(R u104 Z2901 104),(R u104 Z2901 104)⟩,Z3887⟩,⟨⟨Z796,Z6752,Z796,Z796⟩,⟨(R Z1788 u39 39),(R Z7284 u111 111),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3198,Z4956⟩⟩,⟨⟨⟨Z173,Z5514,Z173,Z173⟩,⟨Z1108,(R Z6900 u71 71),Z1108,Z1108⟩,⟨Z2341,Z7476,Z2341,Z2341⟩,Z3447⟩,⟨⟨Z511,(R (R (R Z6154 u52 52) u71 71) u116 116),Z511,Z511⟩,⟨Z1307,(R Z7058 u71 71),Z1307,Z1307⟩,⟨(R Z2588 u116 116),(R Z7685 u119 119),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3743⟩,⟨⟨Z686,(R Z6579 u99 99),Z686,Z686⟩,⟨(R u91 Z1580 91),(R (R Z7184 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2950 57),(R Z4773 u8 8)⟩,⟨⟨(R Z852 u21 21),(R (R Z6775 u52 52) u116 116),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u104 (R u103 Z2047 103) 104),Z7333,(R u104 (R u103 Z2047 103) 104),(R u104 (R u103 Z2047 103) 104)⟩,Z3264,Z5165⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5292,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,(R Z6818 u94 94),Z931,Z931⟩,⟨(R u108 Z2144 108),(R (R (R Z7366 u52 52) u99 99) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3291⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5741,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1154,(R Z6944 u119 119),Z1154,Z1154⟩,⟨Z2388,(R Z7516 u94 94),Z2388,Z2388⟩,Z3550⟩,⟨⟨(R Z589 u44 44),(R Z6308 u94 94),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1388 91),(R Z7089 u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2778 u38 38),(R (R Z7755 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3811⟩,⟨⟨Z724,(R (R (R Z6693 u52 52) u116 116) u119 119),Z724,Z724⟩,⟨Z1640,Z7232,Z1640,Z1640⟩,(R u121 (R u91 Z3040 91) 121),(R Z4849 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5401,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1000,Z6845,Z1000,Z1000⟩,⟨(R u108 Z2253 108),(R Z7409 u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3355⟩,⟨⟨Z406,Z5962,Z406,Z406⟩,⟨Z1214,(R (R Z7004 u99 99) u111 111),Z1214,Z1214⟩,⟨(R u108 Z2473 108),(R (R Z7559 u111 111) u119 119),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3613⟩,⟨⟨Z612,(R Z6395 u119 119),Z612,Z612⟩,⟨(R u91 Z1427 91),(R (R Z7132 u71 71) u111 111),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2827 u39 39),(R Z7786 u99 99),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3841⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R Z6729 u119 119),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨Z1726,Z7256,Z1726,Z1726⟩,Z3172,(R Z4900 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5489,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1041 u116 116),(R (R Z6876 u111 111) u119 119),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z2278 37),(R (R Z7449 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3403⟩,⟨⟨Z481,(R (R Z6016 u52 52) u116 116),Z481,Z481⟩,⟨Z1250,(R Z7041 u71 71),Z1250,Z1250⟩,⟨Z2547,(R Z7657 u99 99),Z2547,Z2547⟩,Z3661⟩,⟨⟨Z674,(R (R (R Z6519 u52 52) u94 94) u116 116),Z674,Z674⟩,⟨Z1516,(R (R Z7166 u71 71) u111 111),Z1516,Z1516⟩,⟨(R u121 Z2930 121),Z7841,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4227⟩,⟨⟨(R Z801 u8 8),Z6758,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R Z7289 u52 52) u116 116),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,(R Z3208 u94 94),Z5038⟩⟩,⟨⟨⟨Z191,Z5598,Z191,Z191⟩,⟨Z1112,(R (R Z6913 u52 52) u116 116),Z1112,Z1112⟩,⟨(R Z2350 u38 38),(R (R Z7481 u111 111) u119 119),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3472⟩,⟨⟨(R u27 Z531 27),(R Z6189 u94 94),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1347,(R Z7065 u71 71),Z1347,Z1347⟩,⟨(R Z2593 u116 116),(R (R Z7695 u94 94) u119 119),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3749⟩,⟨⟨Z690,(R (R (R Z6585 u52 52) u99 99) u116 116),Z690,Z690⟩,⟨(R u91 Z1590 91),(R Z7191 u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2954 57),(R Z4783 u8 8)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6781,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u57 Z2067 57),(R (R Z7339 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3269,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5309,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z6824 u111 111),Z935,Z935⟩,⟨(R u108 Z2154 108),Z7385,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3311⟩,⟨⟨(R Z326 u39 39),Z5751,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1167,Z6972,Z1167,Z1167⟩,⟨Z2395,(R Z7526 u111 111),Z2395,Z2395⟩,Z3570⟩,⟨⟨(R u108 Z595 108),Z6327,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1392 91),(R (R Z7093 u71 71) u119 119),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2797,(R (R (R Z7759 u52 52) u111 111) u116 116),Z2797,Z2797⟩,Z3817⟩,⟨⟨Z731,(R (R Z6698 u52 52) u116 116),Z731,Z731⟩,⟨Z1652,(R Z7236 u119 119),Z1652,Z1652⟩,(R u108 Z3090 108),(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5424,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1011 u52 52),(R (R Z6851 u99 99) u111 111),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 Z2262 108),(R Z7429 u111 111),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3373⟩,⟨⟨Z429,(R Z5985 u94 94),Z429,Z429⟩,⟨(R Z1224 u8 8),(R (R Z7023 u52 52) u116 116),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2477,(R Z7566 u119 119),Z2477,Z2477⟩,Z3633⟩,⟨⟨Z642,(R (R Z6479 u52 52) u116 116),Z642,Z642⟩,⟨Z1447,(R Z7136 u71 71),Z1447,Z1447⟩,⟨Z2859,(R (R (R Z7791 u52 52) u99 99) u116 116),Z2859,Z2859⟩,Z3866⟩,⟨⟨Z780,(R (R Z6737 u71 71) u94 94),Z780,Z780⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z7262 u99 99),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z3177,Z4910⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5494,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z6881 u119 119),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z2287 37),(R Z7455 u99 99),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3425⟩,⟨⟨Z491,Z6080,Z491,Z491⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7047 u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2563 u52 52),Z7675,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3668⟩,⟨⟨Z678,(R Z6549 u111 111),Z678,Z678⟩,⟨Z1524,(R (R Z7170 u71 71) u119 119),Z1524,Z1524⟩,⟨(R u121 Z2934 121),(R (R Z7846 u111 111) u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4575⟩,⟨⟨Z825,(R Z6762 u119 119),Z825,Z825⟩,⟨(R u104 Z1857 104),Z7297,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3219,Z5067⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5637,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1122 85),(R Z6921 u94 94),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2355 u38 38),(R (R Z7485 u52 52) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3483⟩,⟨⟨(R u91 Z550 91),(R Z6197 u99 99),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1357,(R (R Z7071 u71 71) u94 94),Z1357,Z1357⟩,⟨(R (R Z2642 u116 116) u119 119),(R (R (R Z7719 u52 52) u94 94) u116 116),(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩,Z3756⟩,⟨⟨Z701,(R Z6589 u99 99),Z701,Z701⟩,⟨(R u91 Z1597 91),(R Z7197 u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2976 121),(R Z4792 u8 8)⟩,⟨⟨Z896,Z6787,Z896,Z896⟩,⟨(R u121 Z2093 121),(R (R Z7344 u94 94) u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3273,Z5201⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5240,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,Z6792,Z909,Z909⟩,⟨Z2124,(R Z7357 u111 111),Z2124,Z2124⟩,Z3279⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5696,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1131 85),Z6931,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2377 u102 102) u109 109),Z7506,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3495⟩,⟨⟨Z565,Z6237,Z565,Z565⟩,⟨(R u91 Z1380 91),(R (R (R Z7078 u52 52) u71 71) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2753,(R (R (R Z7729 u52 52) u94 94) u116 116),Z2753,Z2753⟩,Z3776⟩,⟨⟨Z710,(R Z6666 u119 119),Z710,Z710⟩,⟨Z1618,(R Z7204 u94 94),Z1618,Z1618⟩,(R u121 Z2982 121),(R Z4803 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z973 91),(R (R Z6830 u94 94) u99 99),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2161,(R (R (R Z7393 u52 52) u116 116) u119 119),Z2161,Z2161⟩,Z3321⟩,⟨⟨(R u104 Z394 104),Z5843,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1201,(R Z6980 u119 119),Z1201,Z1201⟩,⟨(R Z2406 u39 39),(R (R Z7534 u99 99) u111 111),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3579⟩,⟨⟨(R u108 Z604 108),(R (R Z6335 u52 52) u116 116),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1402 27),(R (R (R Z7114 u52 52) u71 71) u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2810,(R (R Z7765 u52 52) u116 116),Z2810,Z2810⟩,Z3825⟩,⟨⟨Z739,Z6716,Z739,Z739⟩,⟨Z1657,(R (R Z7246 u94 94) u119 119),Z1657,Z1657⟩,(R u57 Z3117 57),(R Z4882 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5442,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,(R Z6869 u111 111),Z1027,Z1027⟩,⟨(R u108 Z2269 108),(R (R Z7435 u94 94) u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3382⟩,⟨⟨(R u65 Z450 65),Z6005,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1236,(R (R Z7031 u52 52) u116 116),Z1236,Z1236⟩,⟨(R u57 Z2490 57),(R Z7647 u111 111),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3642⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6494 u94 94),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u85 Z1487 85),(R (R (R Z7143 u71 71) u99 99) u119 119),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z7796 u99 99) u119 119),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3880⟩,⟨⟨Z789,Z6748,Z789,Z789⟩,⟨Z1773,(R Z7281 u119 119),Z1773,Z1773⟩,Z3187,Z4947⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5505,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1095,(R Z6891 u71 71),Z1095,Z1095⟩,⟨Z2299,(R Z7460 u99 99),Z2299,Z2299⟩,Z3443⟩,⟨⟨Z508,(R Z6131 u71 71),Z508,Z508⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7054 u71 71),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2585,(R (R Z7682 u52 52) u116 116),Z2585,Z2585⟩,Z3718⟩,⟨⟨Z683,(R (R Z6556 u52 52) u116 116),Z683,Z683⟩,⟨(R u27 Z1570 27),Z7178,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2942 121),(R Z4761 u8 8)⟩,⟨⟨Z830,Z6769,Z830,Z830⟩,⟨(R u104 (R u103 Z2043 103) 104),(R Z7315 u111 111),(R u104 (R u103 Z2043 103) 104),(R u104 (R u103 Z2043 103) 104)⟩,(R Z3259 u119 119),Z5116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5267,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z925,(R Z6801 u111 111),Z925,Z925⟩,⟨Z2137,Z7361,Z2137,Z2137⟩,Z3284⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z5735,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1140,Z6940,Z1140,Z1140⟩,⟨Z2383,(R Z7510 u119 119),Z2383,Z2383⟩,Z3512⟩,⟨⟨Z577,(R Z6275 u111 111),Z577,Z577⟩,⟨(R u91 Z1384 91),(R Z7083 u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2774 u38 38),(R Z7738 u99 99),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3787⟩,⟨⟨(R Z720 u94 94),(R (R Z6689 u52 52) u116 116),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1623,(R Z7213 u119 119),Z1623,Z1623⟩,(R u57 (R u27 Z3015 27) 57),(R Z4819 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5371,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R Z6839 u99 99),Z989,Z989⟩,⟨(R Z2193 u44 44),(R Z7402 u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3351⟩,⟨⟨(R u104 Z398 104),Z5850,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1208,(R (R (R Z6988 u52 52) u94 94) u116 116),Z1208,Z1208⟩,⟨Z2445,(R (R Z7553 u52 52) u116 116),Z2445,Z2445⟩,Z3602⟩,⟨⟨(R u108 Z609 108),(R (R Z6386 u52 52) u116 116),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1423 91),(R (R (R (R Z7124 u52 52) u71 71) u94 94) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2819,(R (R (R Z7783 u52 52) u99 99) u116 116),Z2819,Z2819⟩,Z3835⟩,⟨⟨Z753,(R Z6722 u99 99),Z753,Z753⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7253 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z3158,(R Z4886 u8 8)⟩⟩,⟨⟨⟨Z88,Z5464,Z88,Z88⟩,⟨(R Z1037 u116 116),Z6873,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u108 Z2273 108),(R Z7444 u99 99),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3388⟩,⟨⟨Z472,(R (R Z6013 u52 52) u116 116),Z472,Z472⟩,⟨Z1242,(R Z7037 u71 71),Z1242,Z1242⟩,⟨(R u121 Z2529 121),(R Z7654 u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3652⟩,⟨⟨Z671,(R (R Z6513 u94 94) u111 111),Z671,Z671⟩,⟨Z1504,(R (R Z7161 u71 71) u119 119),Z1504,Z1504⟩,⟨(R u104 Z2905 104),(R (R (R Z7838 u52 52) u116 116) u119 119),(R u104 Z2905 104),(R u104 Z2905 104)⟩,Z3888⟩,⟨⟨(R Z798 u8 8),(R Z6753 u94 94),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1791 u39 39),(R (R Z7285 u111 111) u119 119),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z3201,Z4965⟩⟩,⟨⟨⟨Z188,Z5520,Z188,Z188⟩,⟨Z1109,Z6902,Z1109,Z1109⟩,⟨Z2342,(R Z7477 u119 119),Z2342,Z2342⟩,Z3449⟩,⟨⟨(R u27 Z515 27),(R (R (R Z6155 u52 52) u71 71) u116 116),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1324,(R (R Z7059 u71 71) u99 99),Z1324,Z1324⟩,⟨(R Z2589 u116 116),(R (R Z7688 u94 94) u99 99),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3745⟩,⟨⟨Z687,(R (R Z6581 u99 99) u111 111),Z687,Z687⟩,⟨(R u91 Z1584 91),(R Z7186 u119 119),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2951 57),(R Z4776 u8 8)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6776,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u104 Z2055 104),(R Z7334 u99 99),(R u104 Z2055 104),(R u104 Z2055 104)⟩,Z3265,Z5171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5293,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z6819,Z932,Z932⟩,⟨(R u108 Z2145 108),(R Z7367 u99 99),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3294⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5747,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1156,Z6945,Z1156,Z1156⟩,⟨Z2389,(R (R (R Z7518 u52 52) u94 94) u116 116),Z2389,Z2389⟩,Z3551⟩,⟨⟨(R Z590 u44 44),Z6309,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1389 91),(R (R Z7090 u71 71) u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2779 u38 38),Z7756,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3813⟩,⟨⟨Z726,(R (R (R Z6694 u52 52) u116 116) u119 119),Z726,Z726⟩,⟨Z1642,(R Z7233 u111 111),Z1642,Z1642⟩,(R u121 (R u91 Z3041 91) 121),(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5402,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1001,(R Z6846 u119 119),Z1001,Z1001⟩,⟨(R u108 Z2254 108),Z7424,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3357⟩,⟨⟨(R u1 Z408 1),Z5981,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1216,(R (R (R Z7005 u52 52) u99 99) u116 116),Z1216,Z1216⟩,⟨(R u108 Z2474 108),(R (R Z7561 u52 52) u116 116),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3614⟩,⟨⟨Z618,Z6472,Z618,Z618⟩,⟨(R u91 Z1428 91),(R (R (R Z7133 u52 52) u71 71) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2829 u39 39),(R (R (R (R Z7787 u52 52) u99 99) u111 111) u116 116),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3854⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z6730,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨(R Z1734 u38 38),(R Z7259 u99 99),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z3173,(R Z4902 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5490,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1070 85),(R (R Z6878 u52 52) u116 116),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z2281 37),Z7450,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3413⟩,⟨⟨Z482,(R Z6023 u119 119),Z482,Z482⟩,⟨Z1251,(R (R Z7042 u71 71) u94 94),Z1251,Z1251⟩,⟨Z2551,(R (R Z7658 u99 99) u119 119),Z2551,Z2551⟩,Z3663⟩,⟨⟨Z675,(R (R (R Z6520 u52 52) u94 94) u116 116),Z675,Z675⟩,⟨Z1517,(R (R (R Z7167 u52 52) u71 71) u116 116),Z1517,Z1517⟩,⟨(R u121 Z2931 121),(R (R (R Z7843 u52 52) u111 111) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4395⟩,⟨⟨(R Z802 u8 8),(R Z6759 u111 111),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z7290 u119 119),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R Z3209 u94 94),Z5062⟩⟩,⟨⟨⟨Z192,Z5616,Z192,Z192⟩,⟨Z1113,(R Z6915 u119 119),Z1113,Z1113⟩,⟨(R Z2351 u38 38),(R Z7482 u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3475⟩,⟨⟨Z534,Z6193,Z534,Z534⟩,⟨(R Z1354 u94 94),(R (R Z7066 u71 71) u119 119),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2616 u52 52),(R (R Z7699 u94 94) u99 99),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3750⟩,⟨⟨Z691,(R (R (R Z6586 u52 52) u99 99) u116 116),Z691,Z691⟩,⟨(R u91 Z1591 91),Z7192,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2956 57),(R Z4784 u8 8)⟩,⟨⟨Z883,(R Z6782 u94 94),Z883,Z883⟩,⟨(R u57 Z2070 57),Z7340,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3270,Z5187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5313,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z938 27),(R (R Z6825 u52 52) u116 116),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u108 Z2155 108),(R Z7386 u119 119),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3314⟩,⟨⟨Z390,Z5764,Z390,Z390⟩,⟨Z1168,(R Z6973 u99 99),Z1168,Z1168⟩,⟨Z2398,(R (R Z7527 u52 52) u116 116),Z2398,Z2398⟩,Z3572⟩,⟨⟨(R u108 Z598 108),Z6328,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1393 91),(R Z7094 u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R Z7761 u111 111) u119 119),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3818⟩,⟨⟨Z732,(R (R Z6699 u52 52) u116 116),Z732,Z732⟩,⟨(R Z1653 u94 94),(R Z7238 u94 94),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z3100 u116 116),(R Z4867 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5425,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1013 u52 52),(R (R (R Z6852 u52 52) u99 99) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z2263 108),(R (R Z7430 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3375⟩,⟨⟨(R u65 Z434 65),Z5989,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1225 u8 8),(R Z7025 u119 119),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z7633 u94 94),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3635⟩,⟨⟨Z643,Z6481,Z643,Z643⟩,⟨Z1450,(R (R Z7139 u71 71) u99 99),Z1450,Z1450⟩,⟨Z2861,(R (R (R (R Z7792 u52 52) u99 99) u116 116) u119 119),Z2861,Z2861⟩,Z3868⟩,⟨⟨Z781,(R Z6738 u71 71),Z781,Z781⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7263 u99 99) u119 119),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,Z3178,Z4914⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z6882,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 Z2290 37),(R (R Z7456 u99 99) u111 111),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3432⟩,⟨⟨Z495,(R (R Z6086 u52 52) u116 116),Z495,Z495⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7048 u71 71) u111 111),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2565 u52 52),(R Z7676 u119 119),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3670⟩,⟨⟨Z679,(R Z6551 u111 111),Z679,Z679⟩,⟨Z1525,(R (R Z7172 u71 71) u119 119),Z1525,Z1525⟩,⟨(R u121 Z2936 121),(R (R Z7848 u111 111) u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4741 u8 8)⟩,⟨⟨Z826,Z6763,Z826,Z826⟩,⟨(R u108 Z1859 108),Z7301,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3225,Z5069⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5641,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1124 85),Z6926,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2367,(R Z7486 u119 119),Z2367,Z2367⟩,Z3488⟩,⟨⟨(R u91 Z554 91),(R Z6199 u99 99),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1358 u94 94),(R Z7072 u71 71),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u37 Z2703 37),(R (R Z7721 u94 94) u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3757⟩,⟨⟨Z702,(R Z6591 u99 99),Z702,Z702⟩,⟨(R u91 Z1598 91),(R (R Z7198 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2977 121),(R Z4793 u8 8)⟩,⟨⟨Z904,(R Z6788 u111 111),Z904,Z904⟩,⟨(R u121 Z2106 121),(R Z7347 u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3274,Z5211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25670 ok25670)
