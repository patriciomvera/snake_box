import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s34047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9328656408) (lf 1071941381092147226) (lf 57349)) (node (lf 828759099802173576) (lf 138546786844700) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876635) (lf 1071933685114978316) (lf 876635) (lf 876635)) (node (lf 8389566549) (lf 81373255860236) (lf 8389566549) (lf 8389566549))) (node (node (lf 13355835527) (lf 878296496611885096) (lf 108864268189756) (lf 13355835527)) (node (lf 132503030833321) (lf 1135043453861691420) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295802005) (lf 90167940087844) (lf 14295802005) (lf 14295802005)) (node (lf 69826438225983) (lf 76971988615180) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46732801155093) (lf 1135006071473012788) (lf 891820483728162884) (lf 46732801155093)) (node (lf 3825541145) (lf 9298276000423524368428) (lf 3825541145) (lf 3825541145)) (node (lf 134706081079493) (lf 12013240400) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195173) (lf 7231970431693979353102) (lf 3195173) (lf 3195173))) (node (node (lf 55528894308389) (lf 1144030866671910996) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 1144046260170244168) (lf 12819325103) (lf 12819325103)) (node (lf 139104396091597) (lf 8707601867903835865096) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342675) (lf 8707655917696434176020) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1138823) (lf 138547794247704) (lf 130852890460196) (lf 1138823)) (node (lf 97318390243469) (lf 1026915279751708700) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226382986) (lf 693635709898276884) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 991351) (lf 693631313797922828) (lf 991351) (lf 991351))) (node (node (lf 106507) (lf 1116999921246863400) (lf 13288325190) (lf 106507)) (node (lf 64324987297813) (lf 900812289283194920) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040023) (lf 13289021510) (lf 2040023) (lf 2040023)) (node (lf 3162371) (lf 6051198666989325418510) (lf 3162371) (lf 3162371))) (node (node (lf 117657878806662) (lf 109964249595968) (lf 1071964472044535876) (lf 117657878806662)) (node (lf 855787295844221082) (lf 954862082686713908) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 127008828350631) (lf 6493884492663606050824) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260721) (lf 891790800135438350) (lf 3260721) (lf 3260721))) (node (node (lf 125905692598437) (lf 1144039662764933220) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 98416223772692) (lf 1728707) (lf 1728707)) (node (lf 69826438324271) (lf 792708307382304776) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309929) (lf 891794098670321684) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 117660831105052) (lf 8781532974780047196196) (lf 1409392645)) (node (lf 61027123601455) (lf 131953475354652) (lf 61027123601455) (lf 61027123601455)) (node (lf 16040714439) (lf 135799618912276) (lf 16040714439) (lf 16040714439)) (node (lf 8389615675) (lf 96766418878476) (lf 8389615675) (lf 8389615675))) (node (node (lf 9961593105863866925062) (lf 131952939196460) (lf 130857722298476) (lf 9961593105863866925062)) (node (lf 9002857884217955877012) (lf 1144046258022760488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846119067) (lf 98418102501424) (lf 16846119067) (lf 16846119067)) (node (lf 3293449) (lf 7305604285601620901902) (lf 3293449) (lf 3293449))) (node (node (lf 981886983751221386) (lf 139647305891904) (lf 129749620605008) (lf 981886983751221386)) (node (lf 35738221977645) (lf 1117024661466447930) (lf 35738221977645) (lf 35738221977645)) (node (lf 8120770601) (lf 639585920185647112) (lf 8120770601) (lf 8120770601)) (node (lf 3473723) (lf 6936669407425293664276) (lf 3473723) (lf 3473723))) (node (node (lf 6912548903) (lf 1144050654123114616) (lf 6912548903) (lf 6912548903)) (node (lf 98530627489893313900199942) (lf 846751500763291656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9372022478413690945710) (lf 891787499184635912) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3473779) (lf 738675006653104154) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1105927) (lf 9328656414) (lf 90168544165924) (lf 1105927)) (node (lf 1071961176731410574) (lf 1035937872303685660) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698602707) (lf 84670985691162) (lf 14698602707) (lf 14698602707)) (node (lf 70926889492573) (lf 7231970430594467725324) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 5570207763) (lf 1135002772938129454) (lf 96763332231216) (lf 5570207763)) (node (lf 1466535) (lf 131952938582060) (lf 1466535) (lf 1466535)) (node (lf 7181475939) (lf 1112497972765573188) (lf 7181475939) (lf 7181475939)) (node (lf 3277077) (lf 103363622961166) (lf 3277077) (lf 3277077))) (node (node (lf 10551816850382935736334) (lf 1135017070347386952) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139100905971885) (lf 136355548954688) (lf 139100905971885) (lf 139100905971885)) (node (lf 16846282987) (lf 6493947543058389352456) (lf 16846282987) (lf 16846282987)) (node (lf 3260741) (lf 8781388850795878055956) (lf 3260741) (lf 3260741))) (node (node (lf 3288670245) (lf 1116991671687872536) (lf 3288670245) (lf 3288670245)) (node (lf 44535120453641) (lf 16577036300) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 1071931486695702536) (lf 2007219) (lf 2007219)) (node (lf 3383707) (lf 7231970438291049119770) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548869) (lf 116557561364504) (lf 1071941381092245530) (lf 548869)) (node (lf 26941055082509) (lf 900812289282998300) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794253) (lf 806225706689396750) (lf 1794253) (lf 1794253)) (node (lf 7852433461) (lf 7305577262904345001996) (lf 7852433461) (lf 7852433461))) (node (node (lf 1122313) (lf 92368305389608) (lf 129754989428796) (lf 1122313)) (node (lf 1466419) (lf 1144008871808172062) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1062939679261089828) (lf 1761367) (lf 1761367)) (node (lf 140204578824383) (lf 76974404534284) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 117110136283283) (lf 107214866481210) (lf 107758314192964) (lf 117110136283283)) (node (lf 12416622761) (lf 9150485876150976970798) (lf 12416622761) (lf 12416622761)) (node (lf 1099008066820260036) (lf 8590590003) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457321) (lf 7305793436785970806798) (lf 3457321) (lf 3457321))) (node (node (lf 88255274414894044227608610) (lf 131955758227542) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738356260913) (lf 9150621006130030886998) (lf 35738356260913) (lf 35738356260913)) (node (lf 139104127590573) (lf 103363220307976) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408215) (lf 846758099980615700) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1204363) (lf 13086474268) (lf 792723700545093668) (lf 1204363)) (node (lf 103915460010125) (lf 1135001672419213340) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131000460) (lf 9932529684) (lf 129756131000460) (lf 129756131000460)) (node (lf 2040055) (lf 8781343810401557757964) (lf 2040055) (lf 2040055))) (node (node (lf 1171595) (lf 1144021519011135528) (lf 753744) (lf 1171595)) (node (lf 93091568007182266614972436) (lf 1080973873006575656) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711852233) (lf 2023504) (lf 16711852233) (lf 16711852233)) (node (lf 3252619) (lf 7231790287708884205582) (lf 3252619) (lf 3252619))) (node (node (lf 10330428896601853558792) (lf 117660831105088) (lf 1071965570347958342) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 1135006070465888308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108012517094375590) (lf 630578719991365640) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506485) (lf 78073916162062) (lf 3506485) (lf 3506485))) (node (node (lf 99517413499013) (lf 1135033559263707238) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910847266882) (lf 1112466082901360648) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 140203907735787) (lf 7231970428395444469768) (lf 140203907735787) (lf 140203907735787)) (node (lf 3195245) (lf 1071938082557263892) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4630683653) (lf 16107266076) (lf 891802892481642532) (lf 4630683653)) (node (lf 11142112670088899641358) (lf 900822184887795740) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 184723389923400) (lf 135799619190804) (lf 184723389923400) (lf 184723389923400)) (node (lf 16980599019) (lf 9395896332) (lf 16980599019) (lf 16980599019))) (node (node (lf 9597722761) (lf 1144008872681259052) (lf 882802290162434096) (lf 9597722761)) (node (lf 417815) (lf 1080962878158569516) (lf 417815) (lf 417815)) (node (lf 1567320846287716436) (lf 1062946276330856496) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3244301) (lf 90169483231246) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025421) (lf 963880280748900424) (lf 130850474541136) (lf 33537051025421)) (node (lf 68723839311917) (lf 131954817695808) (lf 68723839311917) (lf 68723839311917)) (node (lf 1621361843262521384) (lf 81372987424776) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3309885) (lf 693635712783958036) (lf 3309885) (lf 3309885))) (node (node (lf 11342766243) (lf 94560953008152) (lf 11342766243) (lf 11342766243)) (node (lf 127007083520135) (lf 74772159815688) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175186096) (lf 891787501600555016) (lf 16175186096) (lf 16175186096)) (node (lf 3375481) (lf 8781388854094412939290) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4764803079) (lf 116557561364510) (lf 1062939680603734052) (lf 4764803079)) (node (lf 26941189365801) (lf 131955623100444) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 792723697793630244) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672658419804) (lf 882782498147827724) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161191059) (lf 900818890849321012) (lf 1071953475720167472) (lf 14161191059)) (node (lf 2023615) (lf 1080973873275011116) (lf 2023615) (lf 2023615)) (node (lf 8634112179769926238370) (lf 107764152778820) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473689) (lf 9530212366) (lf 3473689) (lf 3473689))) (node (node (lf 2617548835) (lf 1144024269602144328) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198956) (lf 1080980472223924296) (lf 138551150198956) (lf 138551150198956)) (node (lf 68726792478765) (lf 693629115579973640) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211591) (lf 107762072190996) (lf 3211591) (lf 3211591))) (node (node (lf 3288670217) (lf 136347495432216) (lf 3288670217) (lf 3288670217)) (node (lf 4899512329) (lf 882803942651101196) (lf 4899512329) (lf 4899512329)) (node (lf 2056403) (lf 78074720927756) (lf 2056403) (lf 2056403)) (node (lf 3277185) (lf 8781496940485470027802) (lf 3277185) (lf 3277185))))) (node (node (node (node (lf 548871) (lf 125357412614168) (lf 96768029491236) (lf 548871)) (node (lf 59926672416781) (lf 1116985074618007580) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794255) (lf 806241099852414990) (lf 1794255) (lf 1794255)) (node (lf 16712114357) (lf 8781316788803793485836) (lf 16712114357) (lf 16712114357))) (node (node (lf 9740205152082650513412) (lf 963862688562855976) (lf 13153992772) (lf 9740205152082650513412)) (node (lf 417811) (lf 139654083887134) (lf 417811) (lf 417811)) (node (lf 14430134471) (lf 11812134960) (lf 14430134471) (lf 14430134471)) (node (lf 140204243271870) (lf 76974404632588) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 954862087049461892) (lf 1035930178205564986) (lf 107760730112068) (lf 954862087049461892)) (node (lf 1531963) (lf 9298276001523035996206) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 16576938076) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 8707745986390446866446) (lf 3457325) (lf 3457325))) (node (node (lf 95119098552483) (lf 1035953271707844708) (lf 95119098552483) (lf 95119098552483)) (node (lf 11806492703664705601592) (lf 1135039062794535012) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9298240007368016167084) (lf 9127559176) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195229) (lf 882786896999645204) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1597587) (lf 98965375057948) (lf 7231970443788607258660) (lf 1597587)) (node (lf 846773498580074636) (lf 963865983540641820) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 891794094777851924) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 7231862344203410636812) (lf 2039929) (lf 2039929))) (node (node (lf 1206980094170578948) (lf 878304193461829676) (lf 1048656) (lf 1206980094170578948)) (node (lf 103915996881045) (lf 1080980470076440616) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376104027) (lf 770099) (lf 6376104027) (lf 6376104027)) (node (lf 3449251) (lf 666610816484802574) (lf 3449251) (lf 3449251))) (node (node (lf 85231410240267290920763402) (lf 126456924258368) (lf 1062958370959114310) (lf 85231410240267290920763402)) (node (lf 35738222026781) (lf 9150611980239078457396) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913040457) (lf 8781280757807751200776) (lf 6913040457) (lf 6913040457)) (node (lf 3424567) (lf 1062927584633536526) (lf 3424567) (lf 3424567))) (node (node (lf 6641602578041397330052) (lf 136355549110392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 693629112828510216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140203907735727) (lf 7305793433487435923464) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342701) (lf 81372451143700) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11074084997) (lf 138547794247708) (lf 90166128148516) (lf 11074084997)) (node (lf 131403519221927) (lf 109955995140124) (lf 131403519221927) (lf 131403519221927)) (node (lf 22549241928) (lf 792718200235491354) (lf 22549241928) (lf 22549241928)) (node (lf 17114816731) (lf 130851279847436) (lf 17114816731) (lf 17114816731))) (node (node (lf 1450127) (lf 107214061174830) (lf 891809488611885104) (lf 1450127)) (node (lf 974871) (lf 837764092986343468) (lf 974871) (lf 974871)) (node (lf 1567320846287667228) (lf 882808885621522483) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3162383) (lf 7305649321597894688782) (lf 3162383) (lf 3162383))) (node (node (lf 51129237020685) (lf 1035937874786959432) (lf 130850474541150) (lf 51129237020685)) (node (lf 68723570810909) (lf 131955623100480) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255283307) (lf 7305577260705321746440) (lf 8255283307) (lf 8255283307)) (node (lf 3408193) (lf 90169885884436) (lf 3408193) (lf 3408193))) (node (node (lf 15503515811) (lf 138546786828312) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 806222408020246540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 958515) (lf 74775381278728) (lf 958515) (lf 958515)) (node (lf 3506553) (lf 107762474844186) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4764917767) (lf 16106676254) (lf 108863462883376) (lf 4764917767)) (node (lf 1369121227842879528) (lf 1035953265466703900) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 64327672045637) (lf 882795691481915428) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105000128748) (lf 8781532961585907662860) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 7748434236364146507923) (lf 1026919680415924276) (lf 8707746011679214305340) (lf 7748434236364146507923)) (node (lf 1515577) (lf 9371900847131911159852) (lf 1515577) (lf 1515577)) (node (lf 7315693605) (lf 108863664291910) (lf 7315693605) (lf 7315693605)) (node (lf 3195163) (lf 9530507278) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 1035944475614822484) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 8486529204579442917448) (lf 4362592303) (lf 4362592303)) (node (lf 1639378441399517228) (lf 693629117995892744) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3195211) (lf 9932881940) (lf 3195211) (lf 3195211))) (node (node (lf 92919941079177) (lf 1144024264971190296) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 98415686582284) (lf 110514274869385) (lf 110514274869385)) (node (lf 1728691) (lf 7305550241306580729868) (lf 1728691) (lf 1728691)) (node (lf 9328361496) (lf 882790195668746266) (lf 9328361496) (lf 9328361496))))) (node (node (node (node (lf 1138821) (lf 16106676248) (lf 11006509092) (lf 1138821)) (node (lf 11068532865974057410596) (lf 94562295316508) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1925315) (lf 1062927584633184270) (lf 1925315) (lf 1925315)) (node (lf 16443547861) (lf 6493947545257412608012) (lf 16443547861) (lf 16443547861))) (node (node (lf 13490004103) (lf 1035935127954047016) (lf 130855037943876) (lf 13490004103)) (node (lf 1466515) (lf 1080959579355201576) (lf 1466515) (lf 1466515)) (node (lf 1761493) (lf 13153894451) (lf 1761493) (lf 1761493)) (node (lf 70926889590849) (lf 8781713105571002810380) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 5838675991) (lf 1116999922454822970) (lf 1062957271447486532) (lf 5838675991)) (node (lf 105016045559963) (lf 7379535397975390371892) (lf 105016045559963) (lf 105016045559963)) (node (lf 7449927751) (lf 5460866824533992112136) (lf 7449927751) (lf 7449927751)) (node (lf 3457327) (lf 891790797719519246) (lf 3457327) (lf 3457327))) (node (node (lf 125905692565667) (lf 1117018065000661092) (lf 125905692565667) (lf 125905692565667)) (node (lf 565315) (lf 1135043461646352504) (lf 565315) (lf 565315)) (node (lf 9298240007367613317292) (lf 9127854088) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3211615) (lf 891794096254402580) (lf 3211615) (lf 3211615)))) (node (node (node (lf 872488965) (lf 13086752796) (lf 882795692287361060) (lf 872488965)) (node (lf 8707709976289488437388) (lf 1135002771930857500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302181903) (lf 135799618797588) (lf 5302181903) (lf 5302181903)) (node (lf 136905708437688) (lf 738667311011233804) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11610988677) (lf 900827139401121836) (lf 1048668) (lf 11610988677)) (node (lf 6936804533563976614036) (lf 1080990365681238056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376087579) (lf 15972810803) (lf 6376087579) (lf 6376087579)) (node (lf 3383707) (lf 6051225688587089690638) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 136348770959424) (lf 6308986960) (lf 120409073868947)) (node (lf 68723570860085) (lf 1135009369000771642) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912811049) (lf 78074452492296) (lf 6912811049) (lf 6912811049)) (node (lf 3309881) (lf 1071934785230585870) (lf 3309881) (lf 3309881))) (node (node (lf 8412526040113556504708) (lf 139654083993726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 12013600776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9372026984762366017710) (lf 8707745983091911983112) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3482023) (lf 6493992588950267789338) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 92368305192990) (lf 90168544067620) (lf 13221601413)) (node (lf 131404458745999) (lf 16106651676) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839151123) (lf 84667764465690) (lf 5839151123) (lf 5839151123)) (node (lf 2072701) (lf 792710505600253964) (lf 2072701) (lf 2072701))) (node (node (lf 1450121) (lf 131953073414190) (lf 96763197915184) (lf 1450121)) (node (lf 1515687) (lf 900814488306450476) (lf 1515687) (lf 1515687)) (node (lf 12913288357382577635406) (lf 891816088298897468) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3326223) (lf 8707601871202370748430) (lf 3326223) (lf 3326223))) (node (node (lf 10478164998020038606860) (lf 131954818703432) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 95509714830349899516968988) (lf 131956696973376) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040960235) (lf 8707529810309797806088) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 1384489) (lf 1116987273641295896) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 806234502648332300) (lf 44535120453701) (lf 44535120453701)) (node (lf 111830139851395718072385586) (lf 1062924286098653192) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3391869) (lf 10335813658) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208302727) (lf 138547794247710) (lf 129754184122416) (lf 11208302727)) (node (lf 97318524526761) (lf 1117019159478976540) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916741) (lf 891811143516471332) (lf 14295916741) (lf 14295916741)) (node (lf 1139548161054703804) (lf 891789698342109196) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 46731190509587) (lf 131953476067380) (lf 8707755018878469062716) (lf 46731190509587)) (node (lf 8120639541) (lf 9150611975841031946284) (lf 8120639541) (lf 8120639541)) (node (lf 107598678076771388835266596) (lf 135802974355526) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408159) (lf 792711605917188110) (lf 3408159) (lf 3408159))) (node (node (lf 55528088969251) (lf 1117009268907638868) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228341791) (lf 1080990367828721736) (lf 4228341791) (lf 4228341791)) (node (lf 139104127639725) (lf 7231862342004387381256) (lf 139104127639725) (lf 139104127639725)) (node (lf 3244369) (lf 7231916391796985692180) (lf 3244369) (lf 3244369))) (node (node (lf 6789194545579406164104) (lf 94560953024540) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745551) (lf 76973800652812) (lf 745551) (lf 745551)) (node (lf 8121131109) (lf 8781289767206029213708) (lf 8121131109) (lf 8121131109)) (node (lf 107213658325016) (lf 8707755000186771390490) (lf 107213658325016) (lf 107213658325016)))))) (node (node (node (node (node (lf 90117) (lf 13086752792) (lf 84670985928730) (lf 90117)) (node (lf 828759099802157192) (lf 774711497837576220) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12175328519692063621130) (lf 1112519959240359948) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8389566517) (lf 6493920523659648335884) (lf 8389566517) (lf 8389566517))) (node (node (lf 13355901063) (lf 783718703467708456) (lf 12617121852) (lf 13355901063)) (node (lf 16174686381) (lf 1144052852273938460) (lf 16174686381) (lf 16174686381)) (node (lf 16443416725) (lf 135800692539428) (lf 16443416725) (lf 16443416725)) (node (lf 115457138711704186634747966) (lf 76972122832908) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 46732801187861) (lf 1135014320561684532) (lf 891820484533469252) (lf 46732801187861)) (node (lf 8120639529) (lf 9372062976718496792620) (lf 8120639529) (lf 8120639529)) (node (lf 134706081079461) (lf 16576643152) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227941) (lf 7305757407988951777294) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 1026938372113596502) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 9372081006510169096264) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091565) (lf 8781388844198808289288) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391829) (lf 8781442893991406600212) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204359) (lf 138551552344088) (lf 7231916400593078714404) (lf 1204359)) (node (lf 130304007577765) (lf 1035922479140667420) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480325) (lf 806229005626982420) (lf 15906480325) (lf 15906480325)) (node (lf 1040503) (lf 693631314603229196) (lf 1040503) (lf 1040503))) (node (node (lf 122891) (lf 1134999474403246120) (lf 129755660517446) (lf 122891)) (node (lf 93089501971846011145191444) (lf 131952670146600) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16711868617) (lf 655411) (lf 16711868617) (lf 16711868617)) (node (lf 3187075) (lf 81373390077966) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 116557561364544) (lf 108857825820742) (lf 31337759285257)) (node (lf 1126004373065261234) (lf 1026919677798383668) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 131407143297191) (lf 6936606350433440595976) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309873) (lf 78071500242958) (lf 3309873) (lf 3309873))) (node (node (lf 99517145063557) (lf 131956831969382) (lf 99517145063557) (lf 99517145063557)) (node (lf 1859779) (lf 98417297514532) (lf 1859779) (lf 1859779)) (node (lf 13503584176538450182222) (lf 792708307516522504) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3441003) (lf 81370035126292) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483134469) (lf 125353654517788) (lf 882795695508586532) (lf 2483134469)) (node (lf 61026184060943) (lf 1116991671687872540) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 1062930883168067604) (lf 13893165199) (lf 13893165199)) (node (lf 8523833403) (lf 103363488743436) (lf 8523833403) (lf 8523833403))) (node (node (lf 9961593105864873598986) (lf 1116987274916986924) (lf 7231970450385677025328) (lf 9961593105864873598986)) (node (lf 516153) (lf 6862999537914772619308) (lf 516153) (lf 516153)) (node (lf 137453652033690) (lf 135801497845808) (lf 137453652033690) (lf 137453652033690)) (node (lf 3326217) (lf 693632413309550606) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 139651063988288) (lf 130849266450512) (lf 15944730714125)) (node (lf 35738221977629) (lf 1135039059975962682) (lf 35738221977629) (lf 35738221977629)) (node (lf 1621361843396968488) (lf 8707502788712033533960) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3506491) (lf 7231817312605183361044) (lf 3506491) (lf 3506491))) (node (node (lf 3154436131) (lf 1144050657881211000) (lf 3154436131) (lf 3154436131)) (node (lf 98531217785703672605851654) (lf 882803942382665736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192107185) (lf 891787499318853640) (lf 132507192107185) (lf 132507192107185)) (node (lf 3506547) (lf 738675007458410522) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1006706695) (lf 13086752798) (lf 1062939679261442084) (lf 1006706695)) (node (lf 8781505959783715618958) (lf 131954817695772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 11006271524) (lf 14430134419) (lf 14430134419)) (node (lf 70926889492541) (lf 7305757406889440149516) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 82814444134824463330082835) (lf 1135014320159031342) (lf 1062946276331192368) (lf 82814444134824463330082835)) (node (lf 1466519) (lf 1116987273641459756) (lf 1466519) (lf 1466519)) (node (lf 15504023779) (lf 107764152664132) (lf 15504023779) (lf 15504023779)) (node (lf 3375385) (lf 107761669537806) (lf 3375385) (lf 3375385))) (node (node (lf 10551960982613777399830) (lf 1144024264971190283) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103916332548268) (lf 138554572243008) (lf 103916332548268) (lf 103916332548268)) (node (lf 1941613) (lf 6936669400828223897608) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 738671711339446292) (lf 3293509) (lf 3293509))) (node (node (lf 31338833158153) (lf 109955995140120) (lf 31338833158153) (lf 31338833158153)) (node (lf 4899528713) (lf 806241099718197260) (lf 4899528713) (lf 4899528713)) (node (lf 2056439) (lf 5460875833932270125068) (lf 2056439) (lf 2056439)) (node (lf 3441023) (lf 7305757414586021543962) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 90119) (lf 116561319460888) (lf 84670986027034) (lf 90119)) (node (lf 59926672416805) (lf 1026913080728420380) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925325) (lf 806234502782550030) (lf 1925325) (lf 1925325)) (node (lf 16980582645) (lf 666609716033650700) (lf 16980582645) (lf 16980582645))) (node (node (lf 40134926082057) (lf 107213658521640) (lf 130854501072956) (lf 40134926082057)) (node (lf 434227) (lf 109955995140126) (lf 434227) (lf 434227)) (node (lf 52232641470535) (lf 1071946879254511652) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204511772910) (lf 76972122931212) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 98966046916740) (lf 900822189384204346) (lf 107758448410692) (lf 98966046916740)) (node (lf 16711622837) (lf 9371846805035894243374) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260004) (lf 12013535312) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506473) (lf 882783597659455502) (lf 3506473) (lf 3506473))) (node (node (lf 88255274378863047984037892) (lf 1117010364661170262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 1080990369707769956) (lf 35738222010417) (lf 35738222010417)) (node (lf 130307497500845) (lf 107761266884616) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424599) (lf 8781496937186935144468) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335435) (lf 92368305192988) (lf 792723700679311396) (lf 1335435)) (node (lf 130304812884133) (lf 1144008871808172060) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 12013699092) (lf 1695823) (lf 1695823)) (node (lf 2089207) (lf 693631317019148300) (lf 2089207) (lf 2089207))) (node (node (lf 1269899) (lf 783720902490964012) (lf 770128) (lf 1269899)) (node (lf 103916265447589) (lf 9150485872852442087464) (lf 103916265447589) (lf 103916265447589)) (node (lf 2040009) (lf 753715) (lf 2040009) (lf 2040009)) (node (lf 3318163) (lf 7305577264003856629774) (lf 3318163) (lf 3318163))) (node (node (lf 1261038683667218440) (lf 125353654517824) (lf 108860241739846) (lf 1261038683667218440)) (node (lf 1548349) (lf 1080973873811882036) (lf 1548349) (lf 1548349)) (node (lf 1108016365720617126) (lf 630578720796672008) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522869) (lf 1062927584633520142) (lf 3522869) (lf 3522869))) (node (node (lf 125906229502117) (lf 1135033563021803622) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868501719538221060) (lf 806222407751811080) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140203907735783) (lf 7305757404690416893960) (lf 140203907735783) (lf 140203907735783)) (node (lf 3244397) (lf 81372451045396) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630814725) (lf 16107724828) (lf 8707755005684329529380) (lf 4630814725)) (node (lf 11142328850567662002214) (lf 131953878056988) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184723389923400) (lf 738675004706947098) (lf 184723389923400) (lf 184723389923400)) (node (lf 16980599003) (lf 9395994636) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171597) (lf 1144021519279570988) (lf 882802290296651824) (lf 1171597)) (node (lf 516119) (lf 9150395803058917769260) (lf 516119) (lf 516119)) (node (lf 1567303803656110108) (lf 1062946277069520944) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3260685) (lf 6493992582353198022670) (lf 3260685) (lf 3260685))) (node (node (lf 51129237069837) (lf 963880284506996808) (lf 129749620605020) (lf 51129237069837)) (node (lf 68723839311901) (lf 1117002666804314176) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 6493920521460625080328) (lf 1925227) (lf 1925227)) (node (lf 3326269) (lf 8707556838504631844884) (lf 3326269) (lf 3326269))) (node (node (lf 11745435815) (lf 4295196696) (lf 11745435815) (lf 11745435815)) (node (lf 127008023109831) (lf 98415418146824) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175169712) (lf 74772965359624) (lf 16175169712) (lf 16175169712)) (node (lf 3408249) (lf 738675009874329626) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1543626759) (lf 117657073008670) (lf 1071946879858491428) (lf 1543626759)) (node (lf 35737416622125) (lf 1135023662652096540) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995625029) (lf 806241101328810020) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658419772) (lf 882782498953134092) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10403111059) (lf 900827139937992756) (lf 8781713125362212110384) (lf 10403111059)) (node (lf 1368215) (lf 9150485875051465343020) (lf 1368215) (lf 1368215)) (node (lf 1876069) (lf 1112519962998456388) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 9530228750) (lf 3490073) (lf 3490073))) (node (node (lf 6644080675) (lf 963886877818667092) (lf 6644080675) (lf 6644080675)) (node (lf 138551150149804) (lf 9371900862525073948744) (lf 138551150149804) (lf 138551150149804)) (node (lf 68726792429613) (lf 693629115714191368) (lf 68726792429613) (lf 68726792429613)) (node (lf 3227975) (lf 108861583835156) (lf 3227975) (lf 3227975))) (node (node (lf 3825541129) (lf 139646432968728) (lf 3825541129) (lf 3825541129)) (node (lf 5436416009) (lf 1112496869495832588) (lf 5436416009) (lf 5436416009)) (node (lf 2056371) (lf 6493893502061884063756) (lf 2056371) (lf 2056371)) (node (lf 3309953) (lf 7305793443383040573466) (lf 3309953) (lf 3309953))))) (node (node (node (node (lf 286739) (lf 126453166161944) (lf 103365099356196) (lf 286739)) (node (lf 33538124849165) (lf 1134999473395925020) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925327) (lf 846775145766289422) (lf 1925327) (lf 1925327)) (node (lf 16980549861) (lf 666609719254876172) (lf 16980549861) (lf 16980549861))) (node (node (lf 9740205152083657170950) (lf 1026913083346157608) (lf 13154091076) (lf 9740205152083657170950)) (node (lf 1482931) (lf 774711499179786280) (lf 1482931) (lf 1482931)) (node (lf 14430036119) (lf 12616958003) (lf 14430036119) (lf 14430036119)) (node (lf 70927023841401) (lf 1062926485121908748) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 954862087049461892) (lf 131953878720570) (lf 107758448508996) (lf 954862087049461892)) (node (lf 11584834534455804051482) (lf 9372062977818008420398) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1099008066820014244) (lf 130849870561374) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359023) (lf 8781532962685419290638) (lf 3359023) (lf 3359023))) (node (node (lf 99517145063587) (lf 131956697292900) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806492703664705601584) (lf 1117024664419237990) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8855504637150434525356) (lf 9127575560) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3277149) (lf 8781532965983954173972) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1597603) (lf 107214463729692) (lf 846766896073637924) (lf 1597603)) (node (lf 1062952877965025444) (lf 1035923578652311580) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465167) (lf 81369229582356) (lf 5436465167) (lf 5436465167)) (node (lf 8658034745) (lf 7305649320498383061004) (lf 8658034745) (lf 8658034745))) (node (node (lf 1206988890263601156) (lf 94567328645164) (lf 770140) (lf 1206988890263601156)) (node (lf 134702859460773) (lf 8486529186987256873000) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869907) (lf 1466462) (lf 6241869907) (lf 6241869907)) (node (lf 3482023) (lf 8707529813608332689422) (lf 3482023) (lf 3482023))) (node (node (lf 85232590831888008332066826) (lf 16107266112) (lf 1071965570348073030) (lf 85232590831888008332066826)) (node (lf 68723839311931) (lf 9371972909123995729972) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040425) (lf 630578723212591112) (lf 6913040425) (lf 6913040425)) (node (lf 3473719) (lf 1071934784022495246) (lf 3473719) (lf 3473719))) (node (node (lf 8412526040113757855906) (lf 136355549569144) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 738665109102297096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507191861423) (lf 882780299124572168) (lf 132507191861423) (lf 132507191861423)) (node (lf 3162479) (lf 1071938082557378580) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221568645) (lf 138551552344092) (lf 90166262366244) (lf 13221568645)) (node (lf 131404458762415) (lf 116553870213148) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 846761396367941658) (lf 1728595) (lf 1728595)) (node (lf 17114816699) (lf 9396289548) (lf 17114816699) (lf 17114816699))) (node (node (lf 1155209) (lf 900827139535339566) (lf 891809489417191472) (lf 1155209)) (node (lf 93696104730989123072213014) (lf 7379535393577343860780) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232909938719) (lf 882808889044140092) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211535) (lf 738668409583337486) (lf 3211535) (lf 3211535))) (node (node (lf 51131384569877) (lf 1035937878545055816) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 1117009263874179136) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449960547) (lf 666607517010395144) (lf 7449960547) (lf 7449960547)) (node (lf 3440961) (lf 6493992585651732906004) (lf 3440961) (lf 3440961))) (node (node (lf 15503581351) (lf 131952669949976) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 1112467182681440268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007699) (lf 74773099675656) (lf 1007699) (lf 1007699)) (node (lf 3539321) (lf 10335420442) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4765048839) (lf 16107724830) (lf 11811815472) (lf 4765048839)) (node (lf 1369129474381430828) (lf 131956696973340) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 51132995510293) (lf 882803944261713956) (lf 51132995510293) (lf 51132995510293)) (node (lf 1139548161054703804) (lf 882782501369053196) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1220629) (lf 1026927929504596020) (lf 8781532987974186729532) (lf 1220629)) (node (lf 4362543157) (lf 1080981569856520236) (lf 4362543157) (lf 4362543157)) (node (lf 7852564549) (lf 135802974240838) (lf 7852564549) (lf 7852564549)) (node (lf 3277083) (lf 7231916388498450808846) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 131955623551060) (lf 15235080355) (lf 15235080355)) (node (lf 4362592287) (lf 1080989268317077576) (lf 4362592287) (lf 4362592287)) (node (lf 1639378441399468076) (lf 90169080578056) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3342667) (lf 129752305074196) (lf 3342667) (lf 3342667))) (node (node (lf 101716705222821) (lf 136355548954648) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512009) (lf 135799081926668) (lf 13490512009) (lf 13490512009)) (node (lf 9224480056518695862450) (lf 639588118269378572) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 13086457880) (lf 8781532969282489057306) (lf 13086457880) (lf 13086457880))))) (node (node (node (node (lf 1204357) (lf 16107724824) (lf 11006607396) (lf 1204357)) (node (lf 11068532865973856010252) (lf 900814488306286620) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1925339) (lf 1062947927880466446) (lf 1925339) (lf 1925339)) (node (lf 16443547829) (lf 6936669403027247153164) (lf 16443547829) (lf 16443547829))) (node (node (lf 13490266249) (lf 131952670761000) (lf 13154385988) (lf 13490266249)) (node (lf 1482805) (lf 7379508369780556333096) (lf 1482805) (lf 1482805)) (node (lf 14430150857) (lf 13154803780) (lf 14430150857) (lf 14430150857)) (node (lf 1729453183866994808) (lf 1062926486464200716) (lf 1729453183866994808) (lf 1729453183866994808))) (node (node (lf 5838725143) (lf 1135009370007896122) (lf 1071964470836445252) (lf 5838725143)) (node (lf 138001528627387) (lf 1080966177230372916) (lf 138001528627387) (lf 138001528627387)) (node (lf 6912794663) (lf 5682227753418909384712) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 891790797853736974) (lf 3506479) (lf 3506479))) (node (node (lf 125906229436579) (lf 1135032459752079460) (lf 125906229436579) (lf 125906229436579)) (node (lf 581699) (lf 1144050660901109880) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 7231916385199915925512) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 891794096388620308) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 109960491499548) (lf 882795693092667428) (lf 1409359877)) (node (lf 1433647) (lf 837768490630152220) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 81370034888724) (lf 7449862223) (lf 7449862223)) (node (lf 2056315) (lf 8707601870102859120652) (lf 2056315) (lf 2056315))) (node (node (lf 918828891447050372) (lf 1026915282369413164) (lf 15838576734) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 9150620980841263448104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586587) (lf 846773490995847216) (lf 6107586587) (lf 6107586587)) (node (lf 3178761) (lf 84671925010446) (lf 3178761) (lf 3178761))) (node (node (lf 102264984453258) (lf 136352529055808) (lf 129749620588624) (lf 102264984453258)) (node (lf 33539064438813) (lf 1080973874214535226) (lf 33539064438813) (lf 33539064438813)) (node (lf 8121000009) (lf 6493893499862860808200) (lf 8121000009) (lf 8121000009)) (node (lf 3359035) (lf 6051225691885624573972) (lf 3359035) (lf 3359035))) (node (node (lf 8412526040113757855876) (lf 139654084452478) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 9127780360) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 8781532959386884407304) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359091) (lf 6936714446720102334490) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 95666840125470) (lf 90166262464548) (lf 11074183301)) (node (lf 855780697969049742) (lf 136347495432220) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 102157552558725185994768402) (lf 98416626106394) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926889607277) (lf 792710506405560332) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 96766553849992) (lf 131954482987054) (lf 96763332132912) (lf 96766553849992)) (node (lf 1515671) (lf 954857684640202796) (lf 1515671) (lf 1515671)) (node (lf 12913148743045081579550) (lf 103360267518003) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391763) (lf 8781388847497343172622) (lf 3391763) (lf 3391763))) (node (node (lf 52228882915343) (lf 1117002668079775816) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 1117018059967332416) (lf 103916399665325) (lf 103916399665325)) (node (lf 15906726115) (lf 8781316786604770230280) (lf 15906726115) (lf 15906726115)) (node (lf 3178821) (lf 738671708118220820) (lf 3178821) (lf 3178821))) (node (node (lf 22542605918217) (lf 1144008871808172056) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528773) (lf 9395658764) (lf 4899528773) (lf 4899528773)) (node (lf 2056437) (lf 1071931485487611912) (lf 2056437) (lf 2056437)) (node (lf 3416479) (lf 7231916395095520575514) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 139647305891870) (lf 130853695766576) (lf 13355786375)) (node (lf 11879702697) (lf 136355548954652) (lf 11879702697) (lf 11879702697)) (node (lf 14295916693) (lf 891802894159364132) (lf 14295916693) (lf 14295916693)) (node (lf 139104597409980) (lf 8707754992490189996044) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 29139004497941) (lf 131954483036212) (lf 1062952873400959036) (lf 29139004497941)) (node (lf 4362543145) (lf 1117024660526923820) (lf 4362543145) (lf 4362543145)) (node (lf 130307497681093) (lf 108863664685126) (lf 130307497681093) (lf 130307497681093)) (node (lf 3490079) (lf 792711606051405838) (lf 3490079) (lf 3490079))) (node (node (lf 55528357404707) (lf 1135023663659057236) (lf 55528357404707) (lf 55528357404707)) (node (lf 8523341883) (lf 9150620998433449492552) (lf 8523341883) (lf 8523341883)) (node (lf 139104396091621) (lf 738665111048454152) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260753) (lf 7305703368091958116372) (lf 3260753) (lf 3260753))) (node (node (lf 828759099802173604) (lf 4295213084) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876623) (lf 135799082041356) (lf 876623) (lf 876623)) (node (lf 8121131093) (lf 639588121490604044) (lf 8121131093) (lf 8121131093)) (node (lf 107213926793240) (lf 84668570009626) (lf 107213926793240) (lf 107213926793240)))))) (node (node (node (node (node (lf 155653) (lf 109960491499544) (lf 84668704325658) (lf 155653)) (node (lf 1417261) (lf 810740295393411100) (lf 1417261) (lf 1417261)) (node (lf 1695949) (lf 98415686975500) (lf 1695949) (lf 1695949)) (node (lf 7852564565) (lf 6936642381429482881036) (lf 7852564565) (lf 7852564565))) (node (node (lf 13356032135) (lf 878300894658461736) (lf 12617220156) (lf 13356032135)) (node (lf 16174686377) (lf 94562295316510) (lf 16174686377) (lf 16174686377)) (node (lf 134704470204565) (lf 90166127910948) (lf 134704470204565) (lf 134704470204565)) (node (lf 115457138711704186634616894) (lf 1062926485121794060) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 83418980732527781374738436) (lf 1144021519816441908) (lf 8781541999571487998020) (lf 83418980732527781374738436)) (node (lf 8120639513) (lf 9372080991117006307372) (lf 8120639513) (lf 8120639513)) (node (lf 130307497435301) (lf 129754385449040) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309861) (lf 846754801445732366) (lf 3309861) (lf 3309861))) (node (node (lf 55528894275589) (lf 1026938375871692886) (lf 55528894275589) (lf 55528894275589)) (node (lf 17114325167) (lf 1135039061720793172) (lf 17114325167) (lf 17114325167)) (node (lf 132507057627309) (lf 738665114269679624) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490133) (lf 7231970434992514236436) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335431) (lf 139647305891864) (lf 7305703376888051138596) (lf 1335431)) (node (lf 130304812916909) (lf 131952938418204) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758931085) (lf 1112473780288176148) (lf 13758931085) (lf 13758931085)) (node (lf 974951) (lf 693631314737446924) (lf 974951) (lf 974951))) (node (node (lf 221195) (lf 1135014319756378152) (lf 130855172161606) (lf 221195)) (node (lf 93091568025198314593337380) (lf 8412616109902717845544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1745097) (lf 1466448) (lf 1745097) (lf 1745097)) (node (lf 3195139) (lf 6493920524759159963662) (lf 3195139) (lf 3195139))) (node (node (lf 1261021641035644936) (lf 116561319460928) (lf 108857960038470) (lf 1261021641035644936)) (node (lf 9224227824150620029082) (lf 131953475452980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108016365720846534) (lf 7231754255613330292744) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375413) (lf 78071634460686) (lf 3375413) (lf 3375413))) (node (node (lf 125906229469349) (lf 1117019160754192486) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 2023475) (lf 1613893) (lf 1613893)) (node (lf 13503584176538449985582) (lf 8707655911099364409352) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3539307) (lf 81370169344020) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630618117) (lf 125357412614172) (lf 891802891542118436) (lf 4630618117)) (node (lf 61026049777679) (lf 1135006070465789980) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714383) (lf 1062930883906732052) (lf 16040714383) (lf 16040714383)) (node (lf 8255266875) (lf 107761535320076) (lf 8255266875) (lf 8255266875))) (node (node (lf 11745222791) (lf 1116999921515298860) (lf 7305793455477668479024) (lf 11745222791)) (node (lf 466967) (lf 810742495222071340) (lf 466967) (lf 466967)) (node (lf 51133398294557) (lf 96763197677616) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178765) (lf 693632414249074702) (lf 3178765) (lf 3178765))) (node (node (lf 33537051025429) (lf 954873081494143048) (lf 8590704720) (lf 33537051025429)) (node (lf 68723839311925) (lf 1144046259230720058) (lf 68723839311925) (lf 68723839311925)) (node (lf 1621351947657871400) (lf 5682263782215928414216) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3522875) (lf 693635711844433940) (lf 3522875) (lf 3522875))) (node (node (lf 3154436103) (lf 1144052853146370172) (lf 3154436103) (lf 3154436103)) (node (lf 127007486189767) (lf 891787497708085256) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175186156) (lf 8707754990291166740488) (lf 16175186156) (lf 16175186156)) (node (lf 3539315) (lf 738675007592628250) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1543577607) (lf 109960491499550) (lf 1071946878650400804) (lf 1543577607)) (node (lf 1071961176664227982) (lf 1117002666804314140) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 12013830180) (lf 14698569875) (lf 14698569875)) (node (lf 70926889361469) (lf 846753701934104588) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10134659219) (lf 878304193998700596) (lf 1071953475720151088) (lf 10134659219)) (node (lf 1564839) (lf 1135001672419377196) (lf 1564839) (lf 1564839)) (node (lf 15504007331) (lf 135802840023108) (lf 15504007331) (lf 15504007331)) (node (lf 3408153) (lf 108861181181966) (lf 3408153) (lf 3408153))) (node (node (lf 10551960982613777367054) (lf 1144024265844047944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1135011022429913260) (lf 139654083887168) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68726792478821) (lf 7231817306008113594376) (lf 68726792478821) (lf 68726792478821)) (node (lf 3342661) (lf 96766955749396) (lf 3342661) (lf 3342661))) (node (node (lf 2751766537) (lf 116553870213144) (lf 2751766537) (lf 2751766537)) (node (lf 5436416069) (lf 1112485874379390988) (lf 5436416069) (lf 5436416069)) (node (lf 2023603) (lf 5682236762817187397644) (lf 2023603) (lf 2023603)) (node (lf 3506559) (lf 846761398515499034) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 155655) (lf 117657073008664) (lf 84670986043418) (lf 155655)) (node (lf 33538393350157) (lf 1035920280117379100) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679499) (lf 9529876494) (lf 1679499) (lf 1679499)) (node (lf 16712114405) (lf 666609716838957068) (lf 16712114405) (lf 16712114405))) (node (node (lf 9740061028098481635332) (lf 900827139132686376) (lf 12617515068) (lf 9740061028098481635332)) (node (lf 483379) (lf 131954817695774) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 11811577904) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1148555360443678910) (lf 1062926485121892364) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 116558232961156) (lf 900827140340645946) (lf 1062957271447371844) (lf 116558232961156)) (node (lf 16711622825) (lf 1135039059170656302) (lf 16711622825) (lf 16711622825)) (node (lf 1062975421309026468) (lf 8590909520) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375405) (lf 882783598464761870) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414891845003001860) (lf 1117010368419266646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 70922862567473) (lf 9150621013826612281444) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104127393965) (lf 108860778528776) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490135) (lf 7305793440084505690132) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597579) (lf 107213926793244) (lf 8707655926492527198244) (lf 1597579)) (node (lf 130303739076749) (lf 95661806960668) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 846758097833058324) (lf 5436465223) (lf 5436465223)) (node (lf 2023655) (lf 90169349013516) (lf 2023655) (lf 2023655))) (node (node (lf 1155085) (lf 810742500255236140) (lf 15838576720) (lf 1155085)) (node (lf 103916265447573) (lf 9298059825442386935848) (lf 103916265447573) (lf 103916265447573)) (node (lf 136353804878024) (lf 1466460) (lf 136353804878024) (lf 136353804878024)) (node (lf 3326211) (lf 666610815545278478) (lf 3326211) (lf 3326211))) (node (node (lf 1261038683667202056) (lf 125357412614208) (lf 1062958370959097926) (lf 1261038683667202056)) (node (lf 35738222026805) (lf 9298059832039456702516) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076870067985174806694) (lf 630578720930889736) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359031) (lf 1071934784022478862) (lf 3359031) (lf 3359031))) (node (node (lf 125905692565637) (lf 1144040758518464614) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940559313576148996) (lf 666607515064238088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507192058031) (lf 846751502910849032) (lf 132507192058031) (lf 132507192058031)) (node (lf 3260781) (lf 81370169442324) (lf 3260781) (lf 3260781)))) (node (node (node (lf 9463472261) (lf 136348770959388) (lf 8781541981979301953572) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 1116994970222805020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184723389923400) (lf 10335182874) (lf 184723389923400) (lf 184723389923400)) (node (lf 16980598971) (lf 9396011020) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171593) (lf 837765197531136046) (lf 8707746005082144538672) (lf 1171593)) (node (lf 974911) (lf 9297969755648862617644) (lf 974911) (lf 974911)) (node (lf 1567320846287716380) (lf 1112518862144634928) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3293453) (lf 6936714440123032567822) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569883) (lf 1026930675532202056) (lf 130849266450524) (lf 51131384569883)) (node (lf 33538661785629) (lf 1135017065582231616) (lf 33538661785629) (lf 33538661785629)) (node (lf 7449976939) (lf 6936642379230459625480) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 8781343814799604269076) (lf 3350935) (lf 3350935))) (node (node (lf 11342766215) (lf 16106356760) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489772093634) (lf 74772965122056) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1007733) (lf 74773099577352) (lf 1007733) (lf 1007733)) (node (lf 3424633) (lf 96767358402586) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2617368583) (lf 125357412614174) (lf 103365904662576) (lf 2617368583)) (node (lf 35737416622121) (lf 131955757334556) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995624981) (lf 792723702357032996) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067180221) (lf 882782499087351820) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14161207443) (lf 954870335466537012) (lf 7305793462074738245692) (lf 14161207443)) (node (lf 2023591) (lf 9371846803936382615596) (lf 2023591) (lf 2023591)) (node (lf 6778806341) (lf 135802840416324) (lf 6778806341) (lf 6778806341)) (node (lf 3522841) (lf 129751902421006) (lf 3522841) (lf 3522841))) (node (node (lf 10699552943005363372067) (lf 1026937276360065108) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1564735) (lf 1080981571735568456) (lf 1564735) (lf 1564735)) (node (lf 1639378441399517284) (lf 8707556831907562078216) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3539273) (lf 9932767252) (lf 3539273) (lf 3539273))) (node (node (lf 89462576903014139050622984) (lf 131954817695768) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12101424440460528091144) (lf 891811141905858572) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1859795) (lf 6936615359831718608908) (lf 1859795) (lf 1859795)) (node (lf 16107266115) (lf 882790194729222170) (lf 16107266115) (lf 16107266115))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126456924258328) (lf 107763145932836) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 810742494416699420) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695883) (lf 882803942785318926) (lf 1695883) (lf 1695883)) (node (lf 16980549845) (lf 6051225687487578062860) (lf 16980549845) (lf 16980549845))) (node (node (lf 9740205152083657170948) (lf 1026927928699289640) (lf 13154107460) (lf 9740205152083657170948)) (node (lf 1532083) (lf 8412490009113151242280) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 12617932860) (lf 118211661586583) (lf 118211661586583)) (node (lf 70927023841345) (lf 1071933684510867468) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 116560313360516) (lf 131954483085370) (lf 1062957271447470148) (lf 116560313360516)) (node (lf 11585104751533025091634) (lf 9372080992216517935150) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1892455) (lf 16576938078) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 882783600880680974) (lf 3408175) (lf 3408175))) (node (node (lf 125905424130211) (lf 131956697751652) (lf 125905424130211) (lf 125905424130211)) (node (lf 11806492703664571351088) (lf 1135039062928752742) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 9298240007368015970476) (lf 129751499767816) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3342685) (lf 882786899415564308) (lf 3342685) (lf 3342685)))) (node (node (node (lf 7158066364012550996100) (lf 107214866432028) (lf 8781496945983028166692) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 131953072652316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 98416223453204) (lf 6375989319) (lf 6375989319)) (node (lf 13872528070710259515448) (lf 738667310071709708) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1206988891270258698) (lf 107213926957100) (lf 15838576732) (lf 1206988891270258698)) (node (lf 134702859460757) (lf 1080989266169593896) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869851) (lf 15838576691) (lf 6241869851) (lf 6241869851)) (node (lf 3514795) (lf 8781316789903305113614) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897477251082) (lf 16106676288) (lf 108860241854534) (lf 85232590957989897477251082)) (node (lf 33539064504365) (lf 1135039059573309492) (lf 33539064504365) (lf 33539064504365)) (node (lf 8121016393) (lf 5460875831733246869512) (lf 8121016393) (lf 8121016393)) (node (lf 3506487) (lf 78073916276750) (lf 3506487) (lf 3506487))) (node (node (lf 8412490009117514285188) (lf 138554572365948) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 806234502379896840) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203773452463) (lf 882780299929878536) (lf 140203773452463) (lf 140203773452463)) (node (lf 3285391) (lf 1062930884510711828) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 139647305891868) (lf 1062939679261327396) (lf 10000375941)) (node (lf 131403519221903) (lf 117653516058652) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 882803943590625306) (lf 5839167571) (lf 5839167571)) (node (lf 16846119099) (lf 7231916387398939181068) (lf 16846119099) (lf 16846119099))) (node (node (lf 11879424137) (lf 954858787842981934) (lf 891809489551409200) (lf 11879424137)) (node (lf 1515699) (lf 1080966176693501996) (lf 1515699) (lf 1515699)) (node (lf 69825364451359) (lf 891816085010481203) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244303) (lf 738668410388643854) (lf 3244303) (lf 3244303))) (node (node (lf 51131384569869) (lf 131954818244680) (lf 51131384569869) (lf 51131384569869)) (node (lf 95507501207548606221221916) (lf 1144030862041055296) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8255299691) (lf 666607517815701512) (lf 8255299691) (lf 8255299691)) (node (lf 3473729) (lf 6936714443421567451156) (lf 3473729) (lf 3473729))) (node (node (lf 15503515783) (lf 94562295316504) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489704943750) (lf 806225706555179020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007667) (lf 1062924286098636808) (lf 1007667) (lf 1007667)) (node (lf 3187075) (lf 10335518746) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 136348770959390) (lf 11811913776) (lf 9597689991)) (node (lf 1369129474381430824) (lf 1117018059967332380) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544308438262509879316) (lf 882795694904606756) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139105000128700) (lf 891789697402585100) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 15944596496403) (lf 1035926879670681652) (lf 882808889648119868) (lf 15944596496403)) (node (lf 3825639465) (lf 8486529189186280128556) (lf 3825639465) (lf 3825639465)) (node (lf 6778560549) (lf 108857959956531) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 7305703364793423233038) (lf 3490077) (lf 3490077))) (node (node (lf 1017911383462019235) (lf 131955624009812) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523358271) (lf 9150611991234194735176) (lf 8523358271) (lf 8523358271)) (node (lf 139104127639781) (lf 6493992579054663139336) (lf 139104127639781) (lf 139104127639781)) (node (lf 3178833) (lf 130851816718356) (lf 3178833) (lf 3178833))) (node (node (lf 97318121808009) (lf 138554572242968) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490495625) (lf 76971988377612) (lf 13490495625) (lf 13490495625)) (node (lf 2007157) (lf 639588119208902668) (lf 2007157) (lf 2007157)) (node (lf 9328377880) (lf 882790197950447642) (lf 9328377880) (lf 9328377880))))) (node (node (node (node (lf 1335429) (lf 136348770959384) (lf 11006623780) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 954857684640038940) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1794187) (lf 1062927585371848718) (lf 1794187) (lf 1794187)) (node (lf 16443416757) (lf 7231817308207136849932) (lf 16443416757) (lf 16443416757))) (node (node (lf 900812293645844612) (lf 131954482937896) (lf 13288210502) (lf 900812293645844612)) (node (lf 31339638464533) (lf 1080962877890134056) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711868629) (lf 13154312260) (lf 16711868629) (lf 16711868629)) (node (lf 1729453183866994752) (lf 1071933685718958092) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 14429642899) (lf 1144021520219095098) (lf 107760730226756) (lf 14429642899)) (node (lf 138001394393243) (lf 9297996781644673400884) (lf 138001394393243) (lf 138001394393243)) (node (lf 131407143526599) (lf 6051162634893771505672) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178801) (lf 8707754993589701623822) (lf 3178801) (lf 3178801))) (node (node (lf 99517413531813) (lf 1135032463510175844) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 1144052859924365436) (lf 1614019) (lf 1614019)) (node (lf 69826438324327) (lf 7305703361494888349704) (lf 69826438324327) (lf 69826438324327)) (node (lf 3514795) (lf 8707754996888236507156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 109964249595932) (lf 882795693226885156) (lf 2483101701)) (node (lf 26941189316623) (lf 98960341893148) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989263) (lf 81371847163924) (lf 6375989263) (lf 6375989263)) (node (lf 8523849851) (lf 8781388846397831544844) (lf 8523849851) (lf 8523849851))) (node (node (lf 1171471) (lf 1026927928967725100) (lf 15972810846) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1117024660258488360) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255135771) (lf 891811144321777712) (lf 8255135771) (lf 8255135771)) (node (lf 3211529) (lf 6936669404126758780942) (lf 3211529) (lf 3211529))) (node (node (lf 119857170497674) (lf 138547794247744) (lf 130849266434128) (lf 119857170497674)) (node (lf 68723570860077) (lf 9298059835337991585850) (lf 68723570860077) (lf 68723570860077)) (node (lf 8120999977) (lf 6936615357632695353352) (lf 8120999977) (lf 8120999977)) (node (lf 3391803) (lf 84672327663636) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 1135043454868357240) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 16577003528) (lf 56630687899719) (lf 56630687899719)) (node (lf 9372026984762365821102) (lf 882780302345797640) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3391859) (lf 7231862351899992031258) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 98965375057950) (lf 1062939679261425700) (lf 13221666949)) (node (lf 1071961176731410598) (lf 138546787123228) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698586323) (lf 84668569772058) (lf 14698586323) (lf 14698586323)) (node (lf 70926889607261) (lf 792710506539778060) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1204243) (lf 1116988374428614702) (lf 1062946276331094064) (lf 1204243)) (node (lf 2023609) (lf 1026915279751872556) (lf 2023609) (lf 2023609)) (node (lf 12913288357382577569822) (lf 103360401735731) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195157) (lf 738668412804562958) (lf 3195157) (lf 3195157))) (node (node (lf 52228882882575) (lf 1117002671837872200) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021045) (lf 1135032458745249856) (lf 139100906021045) (lf 139100906021045)) (node (lf 16846266603) (lf 6051225685288554807304) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 738671708923527188) (lf 3195205) (lf 3195205))) (node (node (lf 2751782921) (lf 98960341893144) (lf 2751782921) (lf 2751782921)) (node (lf 40136939708425) (lf 12013633548) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007267) (lf 74775381393416) (lf 2007267) (lf 2007267)) (node (lf 3539325) (lf 792718202181648410) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10134610055) (lf 139651063988254) (lf 11812208688) (lf 10134610055)) (node (lf 132503030849705) (lf 138554572242972) (lf 132503030849705) (lf 132503030849705)) (node (lf 117112149942421) (lf 90165322604580) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 8781541968785162420236) (lf 2089087) (lf 2089087))) (node (node (lf 46731190542357) (lf 1116991672963498036) (lf 1071960072789917756) (lf 46731190542357)) (node (lf 4362543129) (lf 1135039059036438572) (lf 4362543129) (lf 4362543129)) (node (lf 130307497681061) (lf 135802974634054) (lf 130307497681061) (lf 130307497681061)) (node (lf 3359011) (lf 8707655914397899292686) (lf 3359011) (lf 3359011))) (node (node (lf 29140078370853) (lf 1135023667417153620) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 1117024662405972040) (lf 4228243487) (lf 4228243487)) (node (lf 132507057823949) (lf 738665111853760520) (lf 132507057823949) (lf 132507057823949)) (node (lf 3293521) (lf 792714903646765076) (lf 3293521) (lf 3293521))) (node (node (lf 792726454291169416) (lf 16106373148) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 647179) (lf 1062926485121556492) (lf 647179) (lf 647179)) (node (lf 8121131061) (lf 5682263784414951669772) (lf 8121131061) (lf 8121131061)) (node (lf 107214463729688) (lf 84668704227354) (lf 107214463729688) (lf 107214463729688)))))) (node (node (node (node (node (lf 286725) (lf 109964249595928) (lf 1062934181703286810) (lf 286725)) (node (lf 33538393350181) (lf 92363272028188) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679555) (lf 135799082319884) (lf 1679555) (lf 1679555)) (node (lf 7852564533) (lf 7231790286609372577804) (lf 7852564533) (lf 7852564533))) (node (node (lf 7305658333200028598407) (lf 837761898996252712) (lf 12617236540) (lf 7305658333200028598407)) (node (lf 1080961229026328744) (lf 131952938418206) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1098995421161226388) (lf 98417297309732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 115457101795695841518534718) (lf 1071933684510752780) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 83418980840616371454885892) (lf 102263910039610) (lf 891820486949388356) (lf 83418980840616371454885892)) (node (lf 94300641436780481642561560) (lf 131953072799790) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 134705543946405) (lf 135805524607056) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375401) (lf 8781496933888400261134) (lf 3375401) (lf 3375401))) (node (node (lf 88253503491431971867082756) (lf 1035945575126450262) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 1144046260975550548) (lf 139650796044462) (lf 139650796044462)) (node (lf 139104127590605) (lf 96766150443016) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359063) (lf 7305757411287486660628) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 139651063988248) (lf 792723699739787300) (lf 1597575)) (node (lf 130304007577741) (lf 1116987273641295900) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 806234503185203220) (lf 15906480269) (lf 15906480269)) (node (lf 974935) (lf 8707556834106585333772) (lf 974935) (lf 974935))) (node (node (lf 1155211) (lf 1144006673658003496) (lf 13288603718) (lf 1155211)) (node (lf 93091568025198314593337364) (lf 8486403086197690269736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2040021) (lf 974928) (lf 2040021) (lf 2040021)) (node (lf 3227907) (lf 6936642382528994508814) (lf 3227907) (lf 3227907))) (node (node (lf 1261038683667218452) (lf 117657073008704) (lf 1062958370958999622) (lf 1261038683667218452)) (node (lf 1126003273486450842) (lf 1116991671687970868) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1108016365720846502) (lf 7305541231908302716936) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391797) (lf 1071934784022380558) (lf 3391797) (lf 3391797))) (node (node (lf 125905424130181) (lf 1117019164512288870) (lf 125905424130181) (lf 125905424130181)) (node (lf 55531042054213) (lf 806221308240166920) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503584176538181550126) (lf 8781442887394336833544) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3178861) (lf 1062930883168305172) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483200005) (lf 126453166161948) (lf 891802892347424804) (lf 2483200005)) (node (lf 61027123585039) (lf 102258876825628) (lf 61027123585039) (lf 61027123585039)) (node (lf 130855776862350) (lf 1071938083161489428) (lf 130855776862350) (lf 130855776862350)) (node (lf 17114833147) (lf 108861046964236) (lf 17114833147) (lf 17114833147))) (node (node (lf 927837190347636870) (lf 1135001673426501676) (lf 882802289357127728) (lf 927837190347636870)) (node (lf 516147) (lf 7379508371979579588652) (lf 516147) (lf 516147)) (node (lf 68725718556701) (lf 96763331895344) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195149) (lf 8707556835206096961550) (lf 3195149) (lf 3195149))) (node (node (lf 51129237069845) (lf 954873085252239432) (lf 129750962896976) (lf 51129237069845)) (node (lf 35738221912093) (lf 954873077803057216) (lf 35738221912093) (lf 35738221912093)) (node (lf 1621361843396739112) (lf 6051198663690790535176) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3277117) (lf 693635712649740308) (lf 3277117) (lf 3277117))) (node (node (lf 6912598055) (lf 1144052856904466556) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 891811141637423112) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507124990128) (lf 8781541966586139164680) (lf 132507124990128) (lf 132507124990128)) (node (lf 3252619) (lf 8707601877799440515098) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 109964249595934) (lf 90168544182308) (lf 2617319431)) (node (lf 1450033) (lf 1135017065582231580) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 11006828580) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68726792364093) (lf 7305793435686459179020) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10403094675) (lf 107214463828020) (lf 1062946276331208752) (lf 10403094675)) (node (lf 1564823) (lf 1144008871808335916) (lf 1564823) (lf 1564823)) (node (lf 15772442787) (lf 135802840121412) (lf 15772442787) (lf 15772442787)) (node (lf 3424537) (lf 9530114062) (lf 3424537) (lf 3424537))) (node (node (lf 1335331) (lf 1144024264971190339) (lf 1335331) (lf 1335331)) (node (lf 138551150198964) (lf 1135043453861691456) (lf 138551150198964) (lf 138551150198964)) (node (lf 59930565189677) (lf 693629114774667272) (lf 59930565189677) (lf 59930565189677)) (node (lf 3162439) (lf 103364025614356) (lf 3162439) (lf 3162439))) (node (node (lf 3825606697) (lf 16106651672) (lf 3825606697) (lf 3825606697)) (node (lf 44535120437257) (lf 846775145632071692) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056419) (lf 6051171644292049518604) (lf 2056419) (lf 2056419)) (node (lf 3211649) (lf 8707709964190497603610) (lf 3211649) (lf 3211649))))) (node (node (node (node (lf 286727) (lf 125353654517784) (lf 1062934183045595162) (lf 286727)) (node (lf 59927477755949) (lf 131952669949980) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695939) (lf 12013649934) (lf 1695939) (lf 1695939)) (node (lf 16712114389) (lf 8707529812508821061644) (lf 16712114389) (lf 16712114389))) (node (node (lf 9740205143286557491204) (lf 954855489308098600) (lf 108864805060676) (lf 9740205143286557491204)) (node (lf 417827) (lf 136355548954654) (lf 417827) (lf 417827)) (node (lf 12618104419007622332438) (lf 12013928496) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204511772862) (lf 1071933684510851084) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 116560313360530) (lf 1026922978950807610) (lf 1071964470836330564) (lf 116560313360530)) (node (lf 136351858458792) (lf 1144046258425413678) (lf 136351858458792) (lf 136351858458792)) (node (lf 1099004218327990436) (lf 16576938064) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440941) (lf 882783598598979598) (lf 3440941) (lf 3440941))) (node (node (lf 88255274414894044227608580) (lf 1035953267949748324) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11806208975238779568176) (lf 1117024664285020260) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9298240007368016167116) (lf 9127460872) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3178845) (lf 882786896194338836) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1335443) (lf 95666840125468) (lf 8781442902787499622436) (lf 1335443)) (node (lf 130304812884109) (lf 900815587817930780) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376005711) (lf 1112496870032703508) (lf 6376005711) (lf 6376005711)) (node (lf 2023639) (lf 6493992581253686394892) (lf 2023639) (lf 2023639))) (node (node (lf 24740957888517) (lf 878300894926897196) (lf 15972810832) (lf 24740957888517)) (node (lf 101716973625493) (lf 9371846801737359360040) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 974940) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 666610816350584846) (lf 3416479) (lf 3416479))) (node (node (lf 32437673631771) (lf 126453166161984) (lf 108860241838150) (lf 32437673631771)) (node (lf 35738222026797) (lf 9371846808334429126708) (lf 35738222026797) (lf 35738222026797)) (node (lf 8121016421) (lf 8707493781512778776584) (lf 8121016421) (lf 8121016421)) (node (lf 3408183) (lf 78073916260366) (lf 3408183) (lf 3408183))) (node (node (lf 125906229436549) (lf 1144040762276560998) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910645915652) (lf 806225706286743560) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203907735759) (lf 8781496930589865377800) (lf 140203907735759) (lf 140203907735759)) (node (lf 3309933) (lf 1071938082557362196) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10000343173) (lf 136352529055772) (lf 891802894763343908) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 1135009369000722460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 22549241934) (lf 12013748250) (lf 22549241934) (lf 22549241934)) (node (lf 17114816747) (lf 129751768203276) (lf 17114816747) (lf 17114816747))) (node (node (lf 11879440521) (lf 95666840272942) (lf 8781532981377116962864) (lf 11879440521)) (node (lf 974887) (lf 9371756731943835041836) (lf 974887) (lf 974887)) (node (lf 12839492372788973043740) (lf 1071953476324278320) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326221) (lf 7231862345302922264590) (lf 3326221) (lf 3326221))) (node (node (lf 33537050976269) (lf 1026930679290298440) (lf 1071986461069115486) (lf 33537050976269)) (node (lf 68723570810925) (lf 1144024264971190336) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315742819) (lf 7231790284410349322248) (lf 7315742819) (lf 7315742819)) (node (lf 3375425) (lf 693635715065659412) (lf 3375425) (lf 3375425))) (node (node (lf 15503532199) (lf 136347495137304) (lf 15503532199) (lf 15503532199)) (node (lf 7896134315035445444742) (lf 74773099339784) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 958547) (lf 1062924286098538504) (lf 958547) (lf 958547)) (node (lf 3449251) (lf 103364428267546) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 16107266078) (lf 107763951239216) (lf 4764852231)) (node (lf 35737416605737) (lf 1135024762163740700) (lf 35737416605737) (lf 35737416605737)) (node (lf 46734814781461) (lf 846766893926080548) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664527037) (lf 8707745985290935238668) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161240211) (lf 963869285632622644) (lf 882808887232200764) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 9150539918246993887276) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7315693637) (lf 108857020432435) (lf 7315693637) (lf 7315693637)) (node (lf 3162395) (lf 130851414065166) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 1035944471856726100) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 9371909869724328706120) (lf 4362592315) (lf 4362592315)) (node (lf 1639370194860933164) (lf 8781343808202534502408) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3162443) (lf 9932865556) (lf 3162443) (lf 3162443))) (node (node (lf 97318121824421) (lf 1135017065582231576) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512069) (lf 1112497969007476748) (lf 13490512069) (lf 13490512069)) (node (lf 1859763) (lf 7231763265011608305676) (lf 1859763) (lf 1859763)) (node (lf 136352529055755) (lf 882790195534528538) (lf 136352529055755) (lf 136352529055755))))) (node (node (node (node (lf 1106053) (lf 16107266072) (lf 108862657576996) (lf 1106053)) (node (lf 59927477723149) (lf 837764092583575580) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794243) (lf 98415820800014) (lf 1794243) (lf 1794243)) (node (lf 16980549813) (lf 84671790792716) (lf 16980549813) (lf 16980549813))) (node (node (lf 11342520455) (lf 1035920282600914984) (lf 129755526299716) (lf 11342520455)) (node (lf 1466531) (lf 1080958479843557416) (lf 1466531) (lf 1466531)) (node (lf 1108003719927611542) (lf 16577429564) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70927023808577) (lf 76974404648972) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2080579607) (lf 1116994971498381370) (lf 107760730210372) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 837768491032854580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6913024071) (lf 5239505895649074839560) (lf 6913024071) (lf 6913024071)) (node (lf 3440943) (lf 891790796914212878) (lf 3440943) (lf 3440943))) (node (node (lf 99517413499043) (lf 1117018061242564708) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 1144046262183510118) (lf 1597507) (lf 1597507)) (node (lf 9298226494919463764140) (lf 130851011411976) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3162463) (lf 891794095449096212) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1089541) (lf 9328656412) (lf 7305793448880598712356) (lf 1089541)) (node (lf 1062952877965025420) (lf 1116988373152940060) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449731143) (lf 81371847065620) (lf 7449731143) (lf 7449731143)) (node (lf 16712114361) (lf 738667310877016076) (lf 16712114361) (lf 16712114361))) (node (node (lf 9887652997285959254020) (lf 900814492802809900) (lf 15972810844) (lf 9887652997285959254020)) (node (lf 134702322458773) (lf 9150611973642008690728) (lf 134702322458773) (lf 134702322458773)) (node (lf 8255168603) (lf 15839158380) (lf 8255168603) (lf 8255168603)) (node (lf 3547567) (lf 666610818766503950) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957988797898440714) (lf 16107724864) (lf 1062958372301406278) (lf 85232590957988797898440714)) (node (lf 33539064504349) (lf 131953878106170) (lf 33539064504349) (lf 33539064504349)) (node (lf 8121016361) (lf 6051171642093026263048) (lf 8121016361) (lf 8121016361)) (node (lf 3522871) (lf 1062927585975828494) (lf 3522871) (lf 3522871))) (node (node (lf 8412526037914533249156) (lf 138554572824700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 9127223304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9372026984762366017742) (lf 882780300064096264) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3309935) (lf 90170288537626) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074117765) (lf 139651063988252) (lf 1071946878650286116) (lf 11074117765)) (node (lf 131403384938639) (lf 125351036977180) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 891797393312735258) (lf 5704933395) (lf 5704933395)) (node (lf 9372081034554964132026) (lf 7305703363693911605260) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1450125) (lf 1026927929101942830) (lf 8707755012281399296048) (lf 1450125)) (node (lf 1564857) (lf 9297996777246626889772) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 891816092325429308) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 738668410522861582) (lf 3260687) (lf 3260687))) (node (node (lf 10478164998020038606868) (lf 131954817695811) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 95509714816837451367415836) (lf 131955757334592) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13355992209000642732130) (lf 666607517949919240) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3522881) (lf 7231862348601457147924) (lf 3522881) (lf 3522881))) (node (node (lf 8486285992611741450374) (lf 131952938418200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 1112470481216372748) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 1071931485487595528) (lf 679987) (lf 679987)) (node (lf 3219847) (lf 129752707727386) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 136352529055774) (lf 11811930160) (lf 10134560903)) (node (lf 1369129474381414440) (lf 131956831207452) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12544308434414017740820) (lf 891802890870874148) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139105000063164) (lf 891789698207891468) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 46730922074131) (lf 1035935128759353396) (lf 891816086486958140) (lf 46730922074131)) (node (lf 3825639449) (lf 1080989266438029356) (lf 3825639449) (lf 3825639449)) (node (lf 59930162274341) (lf 108863664406598) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359007) (lf 792711605111881742) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 1117009265149542484) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 9371972920119112007752) (lf 4228341807) (lf 4228341807)) (node (lf 130307900350637) (lf 6936714436824497684488) (lf 130307900350637) (lf 130307900350637)) (node (lf 3211601) (lf 9933160468) (lf 3211601) (lf 3211601))) (node (node (lf 101716168319113) (lf 139654083887128) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514207752328) (lf 98415686680588) (lf 110514207752328) (lf 110514207752328)) (node (lf 8389599349) (lf 8707502790911056789516) (lf 8389599349) (lf 8389599349)) (node (lf 92368305192984) (lf 891797393983979546) (lf 92368305192984) (lf 92368305192984))))) (node (node (node (node (lf 1597573) (lf 136352529055768) (lf 129753378816036) (lf 1597573)) (node (lf 103915728511141) (lf 963864884028997660) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925259) (lf 135799216537614) (lf 1925259) (lf 1925259)) (node (lf 9298276040562678857908) (lf 7305604284502109274124) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1138699) (lf 1116985075893731368) (lf 13288308806) (lf 1138699)) (node (lf 33538661720085) (lf 1080966176425066536) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761481) (lf 13288128563) (lf 1761481) (lf 1761481)) (node (lf 1729453183732744256) (lf 5682263785514463297550) (lf 1729453183732744256) (lf 1729453183732744256))) (node (node (lf 14429642887) (lf 109960491499584) (lf 1062957272789778500) (lf 14429642887)) (node (lf 138001528610971) (lf 900818886352961588) (lf 138001528610971) (lf 138001528610971)) (node (lf 131407143526567) (lf 76974940848136) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211569) (lf 8781541969884674048014) (lf 3211569) (lf 3211569))) (node (node (lf 95119098552453) (lf 1144039659006836836) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 135798813253640) (lf 1630403) (lf 1630403)) (node (lf 61030076833839) (lf 792708306576998408) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539301) (lf 8781541973183208931348) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 116561319460892) (lf 8707745998485074772004) (lf 4630585349)) (node (lf 34637904994319) (lf 900818886352863260) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449731087) (lf 135799618895892) (lf 7449731087) (lf 7449731087)) (node (lf 8389615723) (lf 738667313292935180) (lf 8389615723) (lf 8389615723))) (node (node (lf 9961593097067773902854) (lf 1035935128222482476) (lf 1048670) (lf 9961593097067773902854)) (node (lf 9002839869819446395028) (lf 1135039058768003112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569883) (lf 96762392371248) (lf 14698569883) (lf 14698569883)) (node (lf 3227913) (lf 7231817309306648477710) (lf 3227913) (lf 3227913))) (node (node (lf 119859250946186) (lf 138551552344128) (lf 8590688336) (lf 119859250946186)) (node (lf 68723570860061) (lf 9371846811632964010042) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778593321) (lf 7231763262812585050120) (lf 6778593321) (lf 6778593321)) (node (lf 3440955) (lf 6493947549655459119124) (lf 3440955) (lf 3440955))) (node (node (lf 3154452519) (lf 1135043458626453624) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768226848834) (lf 806241099449761800) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9372026984762097385646) (lf 891787498379329544) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3424627) (lf 7305649328194964455450) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221798021) (lf 102263909990430) (lf 1071946878650384420) (lf 13221798021)) (node (lf 1071953480082833550) (lf 139646432968732) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14295916691) (lf 84668703989786) (lf 14295916691) (lf 14295916691)) (node (lf 70926889558109) (lf 8707655913298387664908) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1812111379) (lf 1116999921649516590) (lf 1071953475720052784) (lf 1812111379)) (node (lf 1564851) (lf 1035922479140831276) (lf 1564851) (lf 1564851)) (node (lf 6913040483) (lf 1071960073394044988) (lf 6913040483) (lf 6913040483)) (node (lf 3227925) (lf 96766553096206) (lf 3227925) (lf 3227925))) (node (node (lf 52231030431759) (lf 1135017066589290568) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100906021037) (lf 131956831207488) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040943843) (lf 84671522357256) (lf 16040943843) (lf 16040943843)) (node (lf 3227973) (lf 8707601874500905631764) (lf 3227973) (lf 3227973))) (node (node (lf 26940786647049) (lf 900818886352863256) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416071) (lf 9396215820) (lf 5436416071) (lf 5436416071)) (node (lf 2007251) (lf 1062924287440945160) (lf 2007251) (lf 2007251)) (node (lf 3359103) (lf 8707655920994969059354) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208351879) (lf 774711504212951080) (lf 107764756545596) (lf 11208351879)) (node (lf 16174686383) (lf 139654083887132) (lf 16174686383) (lf 16174686383)) (node (lf 16443416773) (lf 98417297195044) (lf 16443416773) (lf 16443416773)) (node (lf 70927023726687) (lf 891789700623810572) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 46730922074117) (lf 1116999922052169780) (lf 1062952873400975420) (lf 46730922074117)) (node (lf 8120705081) (lf 1144046258291195948) (lf 8120705081) (lf 8120705081)) (node (lf 125909316706469) (lf 6174670899) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457315) (lf 8781442890692871716878) (lf 3457315) (lf 3457315))) (node (node (lf 55528357437477) (lf 1144030862913814612) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 1135039060915486792) (lf 8523341855) (lf 8523341855)) (node (lf 132507057823917) (lf 738665111987978248) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342673) (lf 792714904452071444) (lf 3342673) (lf 3342673))) (node (node (lf 828755251310133384) (lf 136347495153692) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876611) (lf 1062926485860220940) (lf 876611) (lf 876611)) (node (lf 8389566565) (lf 6051198665889813790732) (lf 8389566565) (lf 8389566565)) (node (lf 102263909990424) (lf 1062934181703188506) (lf 102263909990424) (lf 102263909990424)))))))
set_option maxRecDepth 524288 in
private def p34047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4784045895f04fe1294470897b06e24724428472d8606477c315862102561b8c37385370a7a1ae435889a913361cb43a985ab22c64684470492f86ea1a6449751e98116247c252849f1246249c08c812723b703f441b492f911218ac8ed85370bce24bc2d5852705ca1a428b1c0ab06e206fc1c782d306560a2414691631235479e1ba82830b9617242bf85ab23ce228c29b89a8a3cf1a6447e8888a3cb22cc34c88c6a3c702ac14a8653065121ae08c811710d5478605480a70112036a8efc11710f147763a987cf0f99476e31585370a7a24bc49585ab09c6149c172868c91eb14dc47a51d98156029c7ae8f3b029637fa8ebc6130ce947568dd87d085830a4c16051d38b62097a47ec53d1255223e2bd86728f97227c3e547f18506172a1bac3750fe223f444751b98c2615ec284898b8bce19c247ec8fd05ea0a2c426881d01f646e4195898b0dca1abc39382a3054e05dc0be81810bea180c4618997137a16248d58670931704b4093808b0232256c24f898aa373213447e80ab23a60d4419b91b8a3a7213447e80ab014e00a400c881d021603ec70291d19e82052c7c443758fe20dd442651c58c2e19d24e0c617101b191c33a437586ea00a400c810d0fe220344ad837512ee223c8e2849f103a262c18080fd0232049c37186e70d721ac43c38753138147163f8837512ee207407e8f6e93830c0426389bd093e185c4c5893910ea189c08c837322d2135c4e0862b0c8e19d4347832b06c20e141c788c304d22372406c7f106ea223c406881c91d3138c284480d80320f5c010809d07ae0064206802d0766022c4bb853f132e186c29c89b1134a138c284857b137a1c1c42680fd098e3552404d1c502551c1e014801902190dd63f8888f0932262c252895b082a008401683cf103a022c29c89a50c5a189c08c861d127220244e0869506ea26c44de91cd11ba06fc13687070ce215ec29f89968e0f18b418085e70c9a14a448b82d9051a0b4c39686b90dc61c1c09481ed01e605dc15f48098fe2223c24c84a512b61054010802d079e14e44d2862d101220342d5868d0bce1492406c7f11361202631682e5101226c23f8c7f1101a223c4c18489082a00b401084ab079e23a429c88f5239e14fc47851cf8c52183443482d90c71260e3148611061618e24b7c101024d25ae3ed86e48fe312ac3f849458dc6049a3ddc6b90f76176246ac89f0dc91fc625387f090d3138c29448098b5614aa3fac7e10e9d1fc640680210032027444782f5053618a4014811110d2200440487f506e6182414580a9014e036c3f882670686040c1c782a70ea2227e3ed872690d30064206802d0766122420a8021079e0bd414586270232227c4a289230116235409586e30d721cb4169837310d123be329868e91ab07040df896f11aa47344b9489f8232122420a8021005a0f3c17a86270c12040444f891f11de21941b982f5051607940ee917f0551252635c872d05a523be08c8627015602a40948d351a8a1b8c35c878722d2056c432480d8c52223c20a840d005a00a40108019130618e418584a7094212ac08883b312d623bc40683cf12920274080889e9307223c3068611130623bc47884a30a7e23a24c1c4a1111e18344c181810c1e25ac0158611003206dc014802109560444406809d129204040458d46a3971c9c35786e5024d227e0458d4f07b63542447c88f113d45f6093889185a645f4371488f9136008400c84a7094212ac3fb809d111e224408c91caa39b074c2d6852aa39702a405380db04ce0a0c4448859105621fc17e8373239303f48e3c347024e0e3c8e2c6e70f9e1d4a8e1c60b0c7117ae2f582eea383186c15f51bf8e9e0e3a8dec12105dd46ee35a86eaa37326f48d68916a36f0a5431586530be522b6456817f02fa23c2456c8bb030222b215dc29305750afe14982bea36b404483c82151c8146ce4de89c10d2a24e28d8c21720d90c56146831484c31f843c3425f84be0b9413051af82de075a370c7b50dc10ae614982b88cf719ec2ed8676a35b0a5432683268cf3184c33c91ab8bce142a190c295064146a6169917d0e9d144e31681d109ca149a286c50d0bba144a8d3c2d705ca07fa8d2cb6117321a545cd51a38c3214223d0c7630a8a1aae35587a08f571eac3afc7c70ebd457602c915c849b093416987170f9e1cc21e8c39f07a11c663dc87188407073c29541fd83fa0b6410151a183a6138c293519f808608248cec0b3233709c438fc6c70fae1c7a8ccc3e32309465e1cc84ef007e0eb2354c0b30d921aa43af83aca32b13348c9c6cb23231ed43c9518f873213dc02583aca31b00f40f28090a317156421047058f361c128c4c243018145be021916f0167028405951878096077c1ee918580d20242060c0a30181460e24685d90f121f6c3de47678faa1d9a8c0c7d70d7945fe169872522fb1f84396517b80de03028bcc6c522ef1f5436851758faa1bba8b9c6f10fae1b4a8b8c7af0f361b328b7c18b0d921c0e3e38702a2db13c42b742cb858a0b2c1c8516b86de0a341978314a2d3115424651678c5a073c1775165851a0cbc18951638706194c1925161888a031a8afc195034e00d28aec4250769456e5c98533157945662988b7ca2af073c293515585e60a2c0c1834105492e2631286271711454e0c8819f0069278617982fd13c1) (ReplayFast.packedGroup 6 0x1b443ea86ba8ee71dcc20148138e4e1dda407c045100b02cc3ffc44b0fdb1b3c3a6877e8fbf02cc36487dd81221afe3e386be8fa31f5c3d44317851a04bc18b47cd851a0c5a3aec7e10fbd1d5e25c815b02651cee35a80b28e4f1f5c3ae4707a2ea1b12375c0b107561ad6367874d0ec90b2e3b587c70da9027e04f824d059641f231cc7970faa1dd2165c09f049a18e435a86b705961bac4668883051a0ccc32082fb07221d3c3f0873b062e20bc097885a8dd709b444388590dd604bc41546eb81563f6235ac8a304da238231cc0a923a50c4e3ab87590fb90a9e05380a90463026c06d409f813e18ac18686390c1a183c2fa89830d6e02a444982cb083e103405380db0b92172c044809b0b56165c118872706660c4a118c6b70e0e0bf4393828d0d6a08c409586410dd624044bd879d02021ca415347279216243c29889108e0f20144098531101d08c614686b705fa1ad409586e30dd61f843ce873b0e5208c418b46e7820219da118c28d014e0d9c1188177054a217409788308d6b1284435409f8d6e02a444982cb014e027c48b89bd051a0ccc32080db103a022417e8875109a045c09786b502551a8e3f0873a8627029c195832d065e2404463819d04610b2e1b783711199027e04f82ff0d6e029c05480db0112026c18987cd0fa21f3c3ce87530dd60b2c3ff882106de0ccc1c842cb8d6e04ac16591df022e0ccc42f43138c4218d42fb85c912be16ac29a89a8813f0bfc05486b7014e1a6448d828d06de036c410887910a202248ef812f066204ac37187e10e760c4a010c24d081a02a4053802d0032027c43d86a300420a1406d809b0766256c48f91b90d2e25344b283750b5614bc4a846b9834a0d8a010c6a30032103401683d70766093404f887b237200844bb8997074e0064206802d07ae0ecc4bb884d0e0e1ae407e881c8d7302ac0538f911c0e1ac60a58f4280431a8c00c840d005a0f5c1d9809f004246e437340218d46027c12686970d720f5c20a802106ea16ac1e886b08dcf14ec49546b18032103401683d707661ae435891b90fd91ae600c840d005a0f5c1d991b90a76267a358c62b0b56080a351c24d013e21ec20f8415005a008430a84a509320f3c35186b1100a203c29d881c8d631c9c05480a7049a027c43d8615094a126406d808910d61ac448f895b10ca20ec34b82ff06e6259409586470d6e1b8c338890b0d72160c097873b22ca22da358c24d013e21ec30a84a50932105420f8021005a0f3c351872710d602a405380db0112103400c83b5102e24e44cb8875109a0bf41b9812b0dce1ac43a988610a622692430c87b0c5a47342e588dd0b06230c1a3826b071d205e30a87ed0c5a073c29485e70bda19d4243889706120ac40fd47ed8a6a14ec4c74727849a0a1404f46af839e14a2351c57b0ce2172c2e285e30c8e09f443485c0813f093449986a3094e26c434b89b9102e24cc43786b712260dbc30a86470cea0cac338862b094e26c4182841f081a212409787270d1e027c16b80fb11f21c241b086ae8e4f185432386710cea18ac20f840d0052006423d810b05260d842f9859309c62182357c1a50b251a8e4248973126602ac46487070d46244c14a91ad06be19341ae832b11820ca447c836d07020bcc304867711b21c9c13586af0ea31d441c746a392e62324499836f0662205c17e809f025e21ba04fc28d0fda02ac054809f1e923d1474f8f47085e12c422787750d4621bc3b7815d0806049c32286b58dd60c5c35a8742919303f440b4869839e21a23fac6af0e4e19da3c3c7f50f0d2186323862b083e105443048ada39619da453c6292385226e309857b0ce1225e01480190215224e1c285b103960992447c5e90ce921ee314830d23852186347837510ab0e142dd48478c26223a412c2e505ae0802400c629061a18e2395c6290c711c2630b82be8dd3054c71146b78706478a359c6b70e5519de14582a686eb18ac323868a860719dc374424d86ea093418186b30dd3271434c89408d670dd418186778d2e1a4c49e4303849a0dd418186971372229c41286b30cee25fa359c2ff10021acc09680fd10a91ace37486b30e12150429b853d12ca26b44cf862d09c6184c2bd91b90a16172c1f7817704ce21a40de81ec900302a405380890116259406d849f10f62154133828310d60dcc07e91c711910c0e12683750c4225044008889060a24cc1818923108e022c8f4891f0dc6127c35c8861124e21ac3c384d722d1211e47e83050c2615ec33d8671065618ec326890706f6476c09686e30d721cec18a47f78c5a21a233bc4a50a822592181c4a50a82247a126c375060619dc323862b0d1e1a2c1b68383070a166c437889b102e045c182862101561fdc30986710b120a1c499891311b20a340df826d049a3f340ad90768fef14f44c946778c8e18ac347868b05be0e0c2d587f7125e00a400c89b50c2e184c0888677112e14bc44946778056185c00c8613036e23d44238677014e0d8c1418234908f184c30b8583115a211c07d91d8936b24bc20f841d0152029c016802b0052008400c86710af6170c27485f308ce127c04e80da925f02a40538021003218542528671013a170c06d48478a6e211a3fbc7f70a6e204a181c37506061cb64da869912650c0e1ba91e723ca24bc451882123be24f4181826f0e5a)) (q (ReplayFast.packedGroup 6 0x18c8c45181829602d28b4c16f006904d625a813488fb11f42f9516582a2010405b515980ba0ee2236c4ff0a0e17ca22dc473075d0386236848b01c2116a87ac60d09c6142a74fc05b238d389625a80df026d26e628c83c28e8b1d1418a494181ce04f248bc0390161244e03180be920f084446e47eb88820f3a3f4c06301811f8622187db8102031a3ecc0e702191f5e0598001018105b60b686fe8fab194c1c183228f9f090c8bd47c782b61d5c00680be8f8b00bc08545a58a9a090c2d247c382da1cca3d0c3990f411bae05086ea8d53011435447c1885a43d23dfc42d1d3d1ef62168e248f73083c4dc47b5873225023d9c39923011d5e052875687570e641d543af87320eba1d4c39907510eb61cc83ac891b189c24647a58c4e45a231ac6210c69123e313848e8d0b188c34246878c461a1a341c6230d0504c60528130826f029409b4135814a04d21dfc39b077d0f0e1cd83c28f3b14bc8ac4133814a04ca061c0a301850a8e14582a2854b0a2c15242a985160aa205fc0a3017d0f061cd83c086ef0ddc8b240b1814202c205ac0a1016902de05080b68eb30a54483474d922e10b448947458eb21d12376c7590dd91cd63e787348dfb1f3c37e46ad8e9a1ab23a5c74d0e951b663a686d888071f5c20140158fae0052380c7d70e011e363ce878c8f0b1e743c246f58f3a1bd20b6c7b902d91c463dc87108f471f6c3de40e38fb6038a3cdc7db0fb11cf63ed873c8d4b1f8435247138fc21c4a37bc7e10ded0c1e3cd83068f2f1e6c3f547498f361d223c0c7b50fd11a9e3e386a68ed71f1c3b5472f8faa1cba350c7d50d411dc63ea87b28edf1f543cb45d98f8a176239cc7c30bb11cd63df85d88e671f042ec45578f4a155a398c7a30aad116e3c0845a88071dc4201472f8ede100a183c739060d0b4e39a82d28dff1ccc16946fd8e620b4a36dc72f05a505b637f816c8d4b1bf40b640e38db6038a00ac6a500291ab635680148d4f1a9c00a46a18d42005287cc39907d213bc01f90f8a2f710e4051917aa397014c1da4821873a2082426c0a710990a9e14282a68d5f18b4357483b873a20ea8d0c62d2399465e31691a0840718b4101413f815604fa09dc0ab027505060558140a2c30fa48cb43d5873e0f521e6c39f0799455e0549160818f02a4063468b8c561a2a4f0c2ff13c10ca614a8328864f0a54193468d8c561a3209ec0ab0279119e1d084668177029c05d43b3873a0eca348c62b0d2103c614c80f0857b0a4c15e45298c5a14a2296c62d0a5914963168524a2ab181c8aa48c78c5a455a293c62d0a4d14ae316852a87a70e7c1e943cf873e0f3a274c3a309d10ec61ce83b087730e741dc43b7873a0eda1dac39d076905d614b8174892f18bc24b45e58bca231a5c4c621171145761ce915ca393148c0eb51c785de0abc08551c38e4e1af28dcc44108411ede3cd87b6a36719fc2d2519d80b606d28c0c045042a13dc354516380ee458a87ac0a121e9458e03c82eea26713ac2b9512985a61cc43e78717049543e61d687ab8f5615ba802c3d9008a401422650f5807243d2361c74d0d8543d671290058eee1b1c0584e9f87be1132712c3e10899271633384cc837701a445b41b3837600740d94917922e10d421b91428e6f0b4c3ac87368de31f5c37849bd805e04424dcc2111c8526d60f48092935b1af4363c7d70d8d26a60d081fc934b19845b1498f8d8e1f5c35e897692ff0e7402f83b492f743bc33090f492ef00e44af47938f261ed43b0497392e63a2c0a68e2492e705240aa900492d7194434749658cce15c24a6c03903d202cc36ec71f04ed08de11b8afc864b0a5419243fd8dba10b484186dd087210b477380cb0dba10b421a83fd07f625324afc1e923311ef63de85d892b70154073811292a300940da494da2723a0c43491408df71e7437d4941808a13bc35446dd8dba4202493c4cb11c31e443bb47a98f521f5c3bb46dd924e238204ac7d70db9024e04a8001012524f611d88589273041c36fc7c70dbd24ce02080491ccd1bbe37787d50eb51e2e3e7878a925f072c12e4323852a0c8a493d0a30cce427a491c4210abf15842af85f292030fac480491f873a014c1fa83b4923706dc15782ee922f244c894843b2249244e218842f22651e0e4b58782922346043d448e191c24272485c0310841241e326832291fb0e8c2f948f98536063a3a3c7b50e8d1b3e3a686ce8f231f5c3c848e1886610bc78d88f911fa43e40668dab11c2032c73148fd87fa0fec06688fd1b8a370443480cb1a4d23f647c80cb11fa428a480c1e9012123f64708e4691f3420410790a291eb10cc2178f1a91df07a413b48e18072232246ec0390165236613b88cd8e461df2464c3fb10e9231e17085ef0a4d1e863d083ac918716142c0836a916f00e404846f38f6a1bca451c0530139224e03d83f107a1221e12d85c090f307848cf487590be02ca437c481021921a6333886890d71204073805d021921a610b81550ae245c405a4865880e1034430c299052e00d242fd1710ae121760ef818690b707a45544859807207a48ce47238f361c8a375c0450dd51ebe3cd87ae909b109405d483b80be0eda2d4c5af0b521082417c62b070623ba347c62b0d1d20ae1af864d0ce5208602983f5076d2076186820086070c0c8d9472d8e5a26c240bc08f0da3) (ReplayFast.packedGroup 6 0x88c96d4ad180c64b240484ac3942e2b0c1a18ad0a6b308348d8907895af4d645728acd065a2b5a9acd35915a20ce4562535986660d145615349a6760eb29a0c3e7007e023a99fc045016543e621980c0902f10cc0318817018131ce1f283eb1785306e01f803d18e5305e99f93411b6530560f08ab49757306c60b8bab182a4d2487c53578eea11329aac775089d1f1e8ba9177087a1f1a9a9c77708994d460f0829f031d4d3e27783e507594d3604d81fca49f0114927534b823a00d29a4cc1707ca30529a3c51d07a94d1602880daa68713c4552534187d20f8c880533f87ca0f7c1f58db0967b0d4419b8b3ca67b10cc226533b90261132990d325264129de29b8a76a673011439d83aaa66f10b4226533588361044999c62d0c5616da998c03d265f018c048532d829202d2995c3eb00c64b72994c05b021547fe01f91fe8d530e64354532789de13c46394757a2e61d5a94cc05b021e04341499298a64b4c9455e853f171d4c962a0853b15694c8e8b1809ca6432aa45b9853d16f94c7e00d801702414c762a684310e5d1bce03186f30d8915be228856f07ae13ac1db531b829612d4099531982a24bec98bd19309954c562499166a62712c42178402893b12741e753118866244a987c06f07854bf6363917725fa02c2986c67f09b9217e42f80b6a61701bc1e053099c4a041c19c84cea3cf12d48f353078f26133a3a5c74b0f294c161d593038f26132a980c7ed089d4bfe156810aa5fb000405f52fb8082054405852f980d20f0297bc81307554bd60a592f3808a02c2978c3f301394bbe15488d5025116664c181b08b2316442058598a5db16b4975c1d30a4d4ba60e581fa8c9319243258420a5cf143c285925f80ba0fbc92f52e5802e00940dc52e387b2112a8b8c04309e245c28eac6470ce12dee30082fd068a1b9a5bac5fb024e475431a4b7186e60e42555c11712dd2a9e5b88aab154e14bc5524b7196ea14f429b8b7096eb2dec2998b74a5c310bc224863909b14b7e34c82ff0c6a47741c850f9a2c243e43af83fb0ef2113296ec433089a4afc06052db8ab2165296cc6470d1d4b5e25884cca5ab010c10a80b2a5a710c422652d1a57e45ea437c0e710dd4b3e03489b90baf4acc3de448d8bae1232966c41b0b25121611d917a88fb121423e52cba572112a964c6f30d754b1e8c884c8a47716642c9864924754b1610a9088a5871a9c36452c18de61dd295fc6d90efd4af63978774a57700f492987bf25731b0c3bf52b7802a4ad607186daa54f4a9c1e152b38ed61de2958c7ed016145c62b7917101654abe01c87bf255b1fb405952ab896a100a954c04101654a9e2999198a54b45dc38e4923873e248a951c02301394a860d5810ea53f15642de529d80b21f6294dc1f703e2454c94cc0e505dd4a5e1d687630eca1c1436192958316003c048529389d619642cb5291884a4782947c6c301214a3639383aca51701bc21c80bea5131c9c8b0528789260f3a942c03f075611a4086527b890249ea491c4411245030e12180c2a31310fc8c45283848645ec36a876b1371482e024920aa503130425f927f89f614042f9527d8d761d9c4dc527b87de0eca93cc1d109ca05d293bc54d0add49d6309850aa4e710ec397527188ce17ca937d23d016d49b612b825905dd49ae35e92698d8e245a933c19b0069499603e807f05dd49562119254897b017c20484c1097e11b41dc44bb897612f423a87398f0a1ce2931c42323c1498602e925f8846497624083b2a4b700940db47198e32092a925c39f24954966027809ca4af02141775179817e45e405852558a0a4802929c1e523314946031808ea49f48f4058524d884e08b402b80baa49715648dc52498d6a116a923c2090165491621e815b0185490e05580e70216064c01a5241821618740864437886e14641df523f808a082427a80b3247b1ad41d6455d8aba48ee2ad85f2a473037c0a18756a46f06c40da8503057948d61e1823b0a2a16ea47cc469074e23e408752338d9e1dca918c4eb07591e662018798a45f0e742118420a3df10dc8f7522d887a1fa2915c1d9012148a61f491c292ff108c4bf46d1a38e1b440465215887a48528cec02f036925fe282897e8597467415e411587860b2c8bd410f822a006c08752278412077c912c8dd135a22da911c2050165470e01c81e523e2470c45b5221897e17ca90fc05b036a00bc086521d87021d6290dd21b12ed48062ac82232401461e1049187243726b446e521982a211cc375521780ba21ba90ac15b017d484e39a8730a4230f6c906520f88460fc428291caa41b13d41d6520b88e60eaa346c05f0a0a0ee21c1c3830ca61a32904c4e30a4d26e621b89b8a40f10142098592a40b12041dc52038ab248062e18592a38f10fc8e351ff83d20fa404891c3075547f62ae855b23f711e423f85f2a3f312d409b51f78d9e02c28f7c4f507b647ba8fac7670eb547ce2498120a3e313d41f483aca3df0eb428c875b23db1d9c1e151e180a612048f047698ed21b1c05851eb8c2a19d28f4c3ef22b9479e06f814702651bce8bb80be8daf1bcc36b80bea3cb186424345698cc215ca2b2c565099d159e23980490ad2159c267879308b5478e30c850aa3c30fd41d951df808e063c08391db89d611a41dc51d980f600d28e9c6610ae147368e183aca38f))) (q (q (ReplayFast.packedGroup 6 0x4dda375cca30732028c375815525864bcc03186c7179e1ddca0246eb99461bac0228c5701ce018c5cf93ff17812e7e219828900c201bc0318bc5173e11041e783d109260f942918e9f08962ecc3bb84f52519315e219839901460a4414786a10eea4ddc5db4bc9809e039c06c809d02160c2492181fa8e0f052c97a870723f11bae3758bc9029605441eb80450732028c148828f194631f49c88469267a1ddc00a806f18ad31f61eb80a305220a3c3ad875f0d421de403793f507e633d25e4c155029605441eb80450732028c148828f281a1a8436286bb0eb61dd405983ad267a30cc62c8bc901ce4a14048805b02fe31f2a06c3d7008a018c5e48bad17822f3c9fa87770e4e4e441d6846909ea043c1588bb28dd70f5c1cc80a30dd64b0c97980630d8e2f243bb93f5179d1baea0683d707321bac979893908d21b148ba91f918af315ca0783f31861503e02787d898af0fcc62b51f985220a348fc540d8732028c03792c385220a3c02292c325e5215642a85b6a7cf01449f3540b89c6231aa04c3f324b124e6022829105164bec2398938a767016c9d95249808a492497d540785624ca2a02c3e527e924e60a889390d91497602e925ca80710cc1cc80a305220a3c03183e7007e1134356877e909b0164426540187e2472a42ec28f051621729c7c42d07c24e3a9ffc31902754ff62589318a50701bc94153fb8486467a9fcc6b522c94fde28c87a0a7eb10bc22453f384221ed247ec3a111f9264e1f481e9132645824efc10313bd4fc61168596a7df0fe4225418b801e062a4d6c03912ee26b49c653ed873612c421a872ea7d713ac1d8520580ba4812947c4b1099d46e6265842f232246e2346c4230d1949ce02983f1076545a60f283eb007a4efa4cfc0fb0125266e9058126932f015405d4993a51e1d92495c4b124e516fe1ef89b88b7316fc20985b8921f109c05d48bb81ce04ea421c39f010a45a235bc151029e36b2321c50f0846142a18ac82f06d10a063218314813f210c010899b27da1adc45d88430042266c126892b0d32264c4cb809f13060a041b248bb908600844cd824d083e10349f7890f27d6267c49586991326265c04f89830502165c45d53eb908600849f5899aa7df00844cd86b727db267c9f5c6951255202608b82fd10122dc285cc119024d3f663518724908702ac7ec80a71ca642e40a58842a58b3cfc0a58e028cd7180c33b431385fe17dc199864107220c4c33548f18c2e0aea45dc8f1014e00ac00c88bb03720cd480992c51c854fa610a9018a71317f49c453e783ea06d2342c3850d2118f631e8684a7cb0e0419453e3870216f2379c6f3122d4f8695f9244a5bf17dc96f53af896a4ebc38380b4a4d700e4031926b01214b262e192c8a7bf0c2430d81a5057d01ae035806d0df94f7618582bca7b70c2c30882baa46b10e491a53d98456165a3a3c0b706ae1d1c36553d78c1a20029eac38d0cca1a729e9c051055607dc0d852d1a5a21efa878d0f1041a39ba9e8c20d02aa02d2923c043248d4eee219806303d24eea9e7c08100694f368e3824325494d5e8bb9356a6cf10f49b352a5a54a09c29e5c4b909b54ef602b93bca7930fac22653bd845202ea3fac06907c24ef43de46078c0e1fd29d3c0810efa4e9c3db84010b45238647084cca6fb1fa40df8063017e00e4047811706fa4df295ed2bd0891254600b8950a78f009428983d0a4a700f492953c580f60f429e1c4e30a494f061f593bf8866018c22693bda57202429ddc3eb2773113495c88b6a76f0f843de92b9037549f603483e324fa46629dac0eb02790ae618482b8a7670ac40d853b183e205bc0d853af829604ca9d6d19301694eae28184fd0be54ea698092faa74f110c3be87750f6e1dbc26c8489018e0f5411d85150b4d4e96217844ea59b10c4217911a8e831024966437784d60ddc10c87110e814e8e02983b6a743199c2a6885ea73f10c499d920aa73b1114040939b8a3a0f429ccc03f0eee1dd43bc87270ece1afc95383aca72f10c4227490b8156130418e890aa72b0f9499d934ea46b01bc8bb8767246a03029c9c03f07ce0eaa9c8c0450755470e1f4806323854e3e03483c2a71b084405948c9842223229c5c3ab0f2613228fbd19707611e5626691f70f294c5e98b80b492df10c47ba42c585ee25ba096c11b0f49049609682c502494e2617c8634a70f00e49b552578106495a9c2c42507654e0e02080b127031fb499b42eb85d608029bfc7c70d894d061f3806308661b1436491770d7e030405f80912682045c1be81bf26fb0c048be537b82921f1a1dcc05907714dae03184332596023a00ec02f003a04424dec05b137a06e2911c42f26ed11d622a8474a3731dec22549dd8d8e488a4e5d36b139603f44ee4b218ffe02c24eec0fb1641272e4ee89ca93cb0e7c8dc49dd93ba040c4f253798102110c1e74a5794a2294c1d38a569217242c0a0537787ce112a9bac01724b51f2e3e582a8a6e710cc9b651f1809647c29b8c05b02224dbe01781b6a61710e4985536d87ca11329b5c9cb147a04045295369801e061a9b3c15b12254d9610980b6a6c718543384f119e223b3c2778ed89e2313d42788f10a6c3188418281170df94d7e0b78417083a014403c8034a6bb0d1c1a6833b162d2b0e561935b142a0cb450c535b95860cc419b8ac4a593) (ReplayFast.packedGroup 6 0x6d2a35c209203d51a6156810ea8ab032ca2a8e48a8cb482c3c99464a8cf045c5ba5465896a11cc0a384caa8c70abc087545581965152a30c1e11549517e10786670ae551763bb93f4a8b71de49fa545587ca51522a2c5190a895156a2a8e4f25134a24a2cc77708a1515e158810ea54f01a401f92a6a8ab033468f54538f5215caa28c31905dd460e238846b2305513e11d85b8a89b00fc9ca544b8a460f52a24c6bd0e4e47c225dcc3d187612ec7a3544782e213a2a1dc42d28751ce622a873908e951163bb8727244115c62a68570a887045c977544189d60ea2a1fc02f037103de07b86a0a87b10b49ca543b80d24e669cc87bca86b19f42e054338ec650b63d78572a82303ac01a53f985260a5c0db530383422dca961c42d085e4352933c049272949660248473179d48ae4668270a443012c906521d85260a5c2f085ef0a1206da8f6c04f01ca0432409c7bf102648428cec1f703e20bba8c9c775000247b2090c0e5024140265ed87ba8f5713bc025820b272a0fec3d5425d870209727f4c02f036135ae12c87e0975b110c5d64cff87ca0f6c6794965841e259266ec3e91b1d32c61f28cb099b71ebc2b44cc7a63a1dd239ec73d0db533160739328997f0f6c84e4cbb87b60fa46df4cb187b639d2642c0a900ea01444304c6f835e499a630c01b233931761498297037131660f982af0365314e030922b12a130b68c980b6981b12d40a584cc979b0ac41b54bc18812106c2ca4bad8c5a18bc04083d4974b2e940a4815520112e967f4814b21f924f62399303241524e625a84b11ad52176218842f22991e6e9fc920a8e9318b41ea4747880a4962383c2b113791bae1f48dcc8cd307cca1245d580b63212098c13128210b1e1ec933682631754334813119fe420c3a386651a1104c60988205008a02cc3638777019a0b1c5db4669826208142ea822b008a02cc3668705019a318c42e8bb68bab034464642c787ce0b1a098c6eb026230321abc0e700b60ac408941318262328a1aac94105931304910413187ca04c42758045075a1d7c3bc82c7a7ea32c20b2c3e508a104c65d2942d026232fc8418cff0e8e1c1c49c865918b230cca1b894082632e94a168cbb02621c1c0b28c530e8e1994630416592720e640508165185a08340aa8747258619640309423018e033411d885917590596022894101ce102420d80cd0b2e19643a38cdd17824e941f38777179e1b1c2349247021a016c63741318dd60b2414885d5058e1744146828b0ac6011466d820d01661b34362874922ea24f462e8149026204dc1ab835509720e340b286690f361be249ec04507320284147829119b6083405986c50d4201843668749051a0a2c6628c3b029e0d5c32c9423019a031c49e8bcc998b01141cc80a1051e0a4466d820d01661b14350806112821044204841b1176031c90e85969977011465d8cc502aa50cc0584c518d8e50c25e7c3ab1763204c2284ba599462e945e78caa974b50b45d28c511762016c1588c858372312e0179328976332143838c4b0412491c366870510ba03345d84c85990a082492386cd0e0a21740668bcc98a331443838cc4974b02a4a16894101ce22ec20b8409083612bc26084bf0b2e1964337835d198e50d41449247174a318c2f9805b02e24b9401a4cc7998a331c9d287770f221324a1cc469021d50de204841b0b2d50d63638777274a32c2a19c6c7198e50c63bb93a48e8f0a341458045041a05543a3542fa3224b5aa16c6eb01a23032a15d301016150a624885f2a84f007c01981b0a84b0aac0d95423880a104c2cb5421882204f215dc61b0575507e2ed85e70a1d50761948362a83713d462b51b3887646ca5cbc5190cfe2e5aa0cc6130a1d505e02287bf07b233d2a0ad3ed0ee9504e1d6881327e950463758c0ca81b0ac40d945a187f616829d0c21727414d460239350a5df0bdc97753af86ea0c523ebc4330fad4d760a593ae86271a641894377865e0dda9add35d26b5501603d92f096eb0c145ba4aab85ee2aaa967c3eb259d45c610a9170a3df012c8f745678802159a070c39b01c121a6050886890bb00f442e532d842e4cb29acc32b26b14ec610891b0a423012c908521987324862352c28f0d49038e14880e288b7012422d538580a24ec2987c439261d4d1e2209346a4f7017493d4e25828e38923d5c7ab07594a3602c9384877310941dc525988261652921c3e526910b2e16581b2a3f30f6c4dc4cf590260eb2677c20509d6165a375c6eb1955315e1f283ad173f204c96946eb979e1bac3ad917518ae31345cf86eb073201140518291051e1d6c350806f0392327a63ec3e525a5317e25884da8dd71bac5e7c9391851168625885a1274a18e426e46eb979e2e7c3758cb9008a0e640518291051e317c677806f0d4e1b548c480d9197d317e38381c918b12f3e3838b9f009e01141f283ab075a4cf423484f50eee1b1c9798155021a043c0738bce839301ec1f99259073e013c05580e7006a07245e44b9f976e2e7c6514c57829647e2610c61b0a111bae02289390e0e328c3758c2118be0f949fa87770d8e1c9c97983ab075a055423484f5021e2f3e62982b118951bae49c8c290dd6328c2198045281e11a45e2c3e517674cec1d546eb99462e7c3838939175a1bac5d84b9f886601141cc80a305220a3c03186a10eea)) (q (ReplayFast.packedGroup 6 0x83464a5529807631e60f487f4978f2f1c0ef8c78aa4f1ddc3df552587ca0632026c0a70099548e053839d00b22182a90c4812519547e01c83eb10094bf63bb92fd0ee954761ec818c809b01348ec551b8eea4e5aa8cc2232835545e14b82930a0a06e2a8ac6c90ebe0f94910541b83ea506aa89cc6504263252a88c2e105be0b541718be08fc71f8c3c5848e9643010459051d9852e0a641cf91d8a9e701d4a79550f94ba0ce45235475809e51d2a86c22f121d50f6024943caa17039c18e8140aa1303bc23655078d8e1ddc9e455058a0a4812a81c6bf037553ee1ef94faaa03080c9e18513036953fe1eb9260a9fb1414211920483770ac402d81bb03b253223bdc7810ef553ee1dd8cbb07c636caa7cc7790f7953de01e821529eb02cc36486bf24a553ce1ce805310c14d960a4804326c926e699b92b3137115161ef8544a9db53b480a54ef87be4e0aa76c2151c8953ae5398a0f03022902a70c8af030222f2a6fd07f04264052a63c04300823d5aa60c7a924ed528e1f283db2089463e1f283db224d2e7e5cf918e97c32f845ee82eea8330e8c20384190b2a50642c9541b80a252ea9fbc04b28354bde27a93f6a46311cc7004af9886210bc74a4af595ea2a5429b8af8a453050c7f2488f8bbe223a8e8d1d1029205547a345eb8bc617aa87fc345145143ee98080b2a00f52b461a4fff85620d8a7f3c2b1246131165be8b790a6e2aa240bc8170292055480348179fce052c87d418da98206342b390ad008a52520c6c0d91ffe063440b94c0988706cc63094a2902f011440b80b10d8e1ddc2b3933d2159205e2b394e11886205ca6f814f2105205e0bb85671ee6159c02280a104ce053ca6e8399075a0eac2768816988743fc19581770ace01141cc80a104ce10cca6e83ad075613b440b8c43188a531c99e93870ef245f435f932e902f018c07c80fd102e494435e801503860864352870c933f07cc0f782ee831b3ffc2b394ed008a0e947598d431db23c440f292212452493c3b18765001e1c14361899f03193ffea6094ef1ffe43fe2b390ac9fff08147ff805b0ace0114a7594f3029605547f380e7021a43fc23492f727e953ce2b390b4a9d710cc0228b209fff159c1d294eb23460764a798dcf227649ac0a58cc51ffd53ce158804529ba48c691885d4a9df0364a7754f188d2503c7e354efa98253b62b38d950ace470c80f54eb83ea468aa74cf6704263d42a73c02f0279539614394d785b2535aa71c23b03b20a1aa70cd5924323752a6fc5671ee553763af87792679536e0a587c6a9b30d1451f54d785ae09928bec30100c61fa405f81bf22f953560738140985b01140aa8c2d29a7199496b52a7885a4a9aa68c4311e65533e46e8045268145f608b837d22f95336073810aa9970ac4a64c7c52765531e8bb8775267953165d883aca987052c7ff54c18ace3bb2a5fc14b1f6d52f67e5814b20c14c3621f84b902b64c32a04c07b2811513e28a944ea9730944a5c5475853251d2a5dc293052e06c2a5cc25305dd526682892191eb5246e10b8d8880fb016c9fc802500fa246a8d1c05b056252649d9802f02e2468c089456781a2159a6e4cdc922560f746e84dc987b20f9c6e454b782aa05247fd54b589861082a59c98315c22bfc34b8afa8cd3087c33454b18f1e4b5aa57c42f101d52b68b286b508b548ce2a692328ea3227c3a8470986d21c241b1542fa85e1b2aa55c43d0e5d15c63308570a91f0fa46e8542d843e0a1a66ed42d0d99159e2b383e501b233723dad191099d0f4e03d83d28adb17a433845678f6a15b4a47804509de0eb43af8779267a1d8c3d790b11eda159c854548fa91e3b9a2b3c66102a2159aa52ca590d3229eaa47d46f085e3baa2b6c7b5008a085c2b6948f09de0eb43af8779267a420aa47c205291e0ac41b583630c9a158c9b1810e8adb085c7708045291e13bc1d687630f5e0814158836b0cb215b41fd946f1dcd523ea52948ea95318ac2dc54a5a94a1ed2a53c4b109915296a4993e89d873b0c0a18eac8acf159c2b64cc7998e4b4aa4dc2b12935528e1ae8140a9430a4c14a8362a93f053c0aa8fb0a93b10042644e9f81ce3a7aa4dcc4b276550ce27b9433231d2d2e3498b4aa3eb47d49875499843e5032a4bc4690fb152562198804979b087c5e65493808a52462199394a91f1ecc764548d80b61f62a45c2c90281522616c8264a74305549d05487829649aa2d1c6230c4a168aa42cd5b08e6375a662c2b11989520e0a180b0a90310c4402545583962072383c70728aa41caa3fc499021d5156a2a80450e0e0334856938d0d921d7c8b08d8e8f870a3c3e1485f82a2198442f40f781ee023aa3ec1e924f951ee1d18171006951d61498110997f084465f87b4896f155425b872ea51314f4539470787ca1c1a8cdd19b27191c1e3839079251203343838d86a8774ab499b4707a8aa4fcca2a80cd0e0e50eca3a946b28f151d691f8d80a87751d4a1d904b0412203c2179130a8eb37146c093370fda491a383c0cd28aa1c1ca3a514f8862453a383cd9528f20814106908903d211443bb9269008a1ddc3bc87270d7e4e441d6809308d213ac07e87071ee551e642c947784761f82a3ac0cd1b2a50ec8515473890e12b2a38c77726d9453e217914ea8df01149ca546d808a50f24eec045282e4cdc275877713ba) (q (ReplayFast.packedGroup 6 0x4dfe607814b26fd5126a24932e959b2b34ab48353069a2ca2ab4cacd15ca0d445624acd868e0d2c1a18acc91e30c244784395834a0daa1c9c29306120bba161c39505860e4a58ecb1d066a0d3c1a68a4e963b55a451d8353163955a619e833b14892c5e1a7833d162d559e34b8abca34b0cbc1a4834116392e76a6791a5173a2d928c2c03d03be4612aaec05307e201ec04e5359a6b25572a67c67d299d545e02f9516a98f0bf45b8525b8412496aa41c041290550661ce941899770f9465d431386de0c4a070c4b101c1169621f85a499eb13f467a42a98c120aa2140c37b0501048602294c680ef01dc0904d0583f2341247cc04b11f14e9e21d93a6aacb193c210556387d20632ab0c3e92431557e1f593f4a5fb056c97e93a4a62f01543ec52c18866018c9609376822b16f42db823b0a2a04522b7d3170d9a1b1c23487af0eee15baaaed3b12111556e1f29082aab301141ec943aaaaf10cca22c3e5288a4db2aaac03d03be0242a82c4272a09554e1d68793099933d60b8851d19e94cc60ef9330aaa30fac99e554f807231e2aa6c3ef12fd552e2f6850aaa9308b42c944d188e61342aa3c85504b555162db885512d5550e2509378aa8312649bc51f9848621e2209c4130b1d0f761ee9234818710fc061476b8daa1dac8fc49b587d226d25c3c433272a000496e4b85970a2d4434a8b86aa7f0844a35553da99e542c5a7519582a246548b2551982a24594330942eaa270824108905c84fb09f4497550b973a4692a67d1a5299e2e7634b8b9ca99f1a4c5b14b9d8d322e72384c2d707021c22a57c2150422408aa4ac4f11c614a9695280c0a5d309f497451e782b6479c8b9928aa4a3018c048917d24a151d6260950aa82313ac1dc40f7807603da9ccc70701b54d6e2a68964a683052c48b50c3807202da272c1d109ca14a2154c2f702020aa2561cac3041a08248184ac3a186084c8114a4795864d6c5238a3b065e28f2523c341066a291a92dc21320d9386e02d82b1037138167328e05028e386a67ac55b09d11276254849c99af01a42168c8787ce4e62635c05124b60272627c50500be06d2613c051036a0c248ce91632821303e0a580b0823b118c08e80f09817156484c4c09808652522ebc5d7271d2f9e5e380d917b30fac5dc4bc797b2303c99e8777052a0a645e3813b189d2f1e36381f9265a31945e38c9497b307e45dac043042a45c41fd8804975f020422183d082671bc4099428985c20b54100953e83f30a240fc8c9a97470a640854ba188661fa24eec04f02150a2665b828913ba54ec0228be717b20f94656921918d6321c05993390d9211a43af92211742302c5d18c27299e51d45da4ba185120a5c1499519044606e402d8baf17424d046044c87852e0a4c10295130372016c6154c6b81a227725f6c2230a1d2f9e65b89dd17b207e4275953b008a17bc2f0850f2a3231cc1d6924f0ebe1de45f3815519592f9e99e80d118252f6614a8293044a0d8a5d3ccf526ed27765f68cb703f231ac17082d505260a6410089dd17ce321c66b8ba700aa042a5d3cba717b245a45e84cd787ca011454d9495182248fc6054c87852e0a4c02d81b697cf277417082d5040217bc2f0850f2a7e036a4eec2e105aa08041f28297052a0a4c0658c8700b606c40db93cf045615fc2c483f716562cec5bf833917ce277466b4c8787ca51845ec8a9b295e321aa30c3e517624882635cbed196e0b8416a82012a7a54fca308c6b177e45a40658c10a8c30b8416a82012a7a54fc1f29461019655045dc9169181d55065da8c0b03d24efaa9fc2970526015c11681b0aa7b54441f28c2b243232b2a9cc3e725a64afc8e35461807e01245d753cf81520a5c14c839f279d2fb60fc80d32a7200dc02880cd2a7a54fc0698be317b217bc2f082e105aa0f945f683f30a1e07ec27a946097db2f8c5f68bd8aa7b302c6088bd12a2b54549235539aa720334607553985260a640858cb701a60b8416f82d505c654e45f080452a7a54fe54d937381661b1c3bb9372aa7b10cc0698297052608ac0dc84eb2a220f940229348aa73034c1f2951118560124a9c814f192954e605886c70eee4cf25f6c813247e2fb265ec0cf0e0d2f1e14a8293043e0d8a0fcccb703f22f1c65e9538aa77035ca885539aa7245a45dc553998ca545e17082d52a2e54ec1118200997b07e465e953918c954de29485ba997b0fd45e381f901b232f417082df05aa0b8c0698be0997b32f4021949505c20b540bb81fb07be328403d88a2978f54dc5e38c0eaa7325fc04d953a978f07e45e38cb6a9e707845da4cbd840a545c54d4bc7a9e60b8416a8201178e54e41ce8297053202a401a806129e654ec54d8bb90fbf00e41f587de978f54e41ce8297053202a401a808129e60764a9d8a9b178e4abc5da81e1177d2f1e5e38cbcaa770a5c1498505036d54e617082df05aa0b8c0658be0aa6f034460741f983f2303c02f8053177245a4632553580c654ce1f5918c99ef14fca4a41f983f2014c5dc41f980ba30ac02c951100be07e40688a9b991e082463241f9806e02cc363877707d607e4957844d085e33da0fcc3ef07d6034416a805305c2017c0fc803701661b2435f8293191e07a40498a9b01f62822a98cc9b29e702a4a7947d78eee1dd436391770fad54be1158364aa5b14a42e0552baa22) (ReplayFast.packedGroup 6 0x12c48dc4ce988d24faa660c54d22e126e61ef89b8996f082c659c1df2799328621983e7267532561f38767254d323e94592bf0f7d31ce320831698cb29a460dca4102022732608c31b06c51d5e3ab9366897307a49e04133a6ce056c25c80df02661b4a377ce250dde116a5f6c79125ad2f9e0f493cc97c710f4121867f0b4d2f8601f91cd265d2f76042852307a12f66493844897a30f949f947ad896215a433092c70f592f1e3d7877d272d2efe02194f4975719b42f94aab814652aa46ac28b06e645fc15247e585fe17ec55588d50dcd1e362fd84550f450a963018345054918f615488d5058904b626b837f025a18f43c687e4954b18449ee411f823e4d2a094c11902512a5632783750b2928161f592d293bb11a4a084993886610c46fc486197da163a2f7c5ef19d11dce2a6843f0ee517be647856717ba035c647404d97e2013467840b9991e036405c42e389621e5205ccc8f2a622f64a9d4087a7f202e464782e3010e084465b42e385c20b7c16a82e310c24fe45f080870172081417082d518ca17bc069820090c34fe465b80b9010e082c64745ef8bde178414b8293036206cc02f850881734fe406b80b918ca021c682821517b902e69fc8d0510c232941f580b9006e015c02f80d119362f9ca488bd08173021c10282e105be0b5417180b890c3021c102941b177102e6a5d80b903b22f845e393b7279e32823efc3ef175d1b0601c947c8c73090c21f92a48a170f9c9df422185260a644ee4087a7f2021c65b40b984420a14a5d4087810e035c3ef40878fbe2f8c64782d505c2080414b8293010e015c31c81b1243a13ac1148bb92a4601840f480b907d6329205cc2930a1602e464a450b85260a64048803b177d02e635e86c10fa21c8c2b98277068a0d2c502408785aa0b8410085ef0bc253cc2858aa50172548c17082e301960fbc04340b985aa0b8410094f30bc217bc2858aa507ae029c1fb9327073e2a5405c8861279e01845d58bb91836264c9df8ce2954b45749938aa518e62f2c1f48ce297c7034c3efcca50fbe54445f193a519652f8e0fc829305321ddc363938d255200dc5dfc10b18551f7e3ef95a52b4e33046088be3177e56a6219951eab4f56943ef8bdd17b332945ec8bc6ab4b036464747df8fbe54c60688c8e8fbf1f7c9fcc56319d307e465247df84ce32dc3839531015217bc2f082e105be0b541718ce90a12142c1ce805f279e21840308be1177207a44d687df19e133a616a82e104ce080438395a527f200dc02f8ce318e62fa4402842f19d1569616a82e104ce0804a798235152a13c463255a38a6a2662a79c1e929e518e602b93f889b710bc227863909b5568601c88048f531ea4227559f86fa045c4a4559d87ce4daa690cda11a4205446a5559b94f6283c2a08a62ab3341bc1088e448e77011439d83aeaaf355e428755979c96565683a82092035564e1089074ab233874ac7ce6b028e381aa25c0512895305e65d8c16ab1b0f9ca62558b828e38628dad1b5041638b2ac4d4af207d544ea899028aaeb1c1c8665513aa263a341058e36a9db53b484b553faa7e46d2a25c1f102dd48a621794449f633ec40a581471c253ec674881431f614746206841f0b2d29d620384190b2d29c622f848694c30f9c407431786f20c5a422c845013e00d2505ca0b2b1229d2505ca61141614bc5064a618a6e14f45384a1194c22842702c6af0f392e2e2948aa68f3b1e745c54dfd884e163a6b4c1531bd931160a98e02972735a469581491b592e3e8368155029a38625c6c973210d2d0e0428441289505be0b781b48dd31ba45a191d102a248a25a1c6e91c092b568778e61157b05447c24abb95760d4c19f8ad495772bf419d8b42825b135c096497b957625ec8444abb8cca198c88a4ab9842e425a53cca79188a14d42a08ab894ef29ec53b8a0e94c3298429a854114192986504853714c12ade1ce857b0a1129e66228b930a722af2508ca65142214e453c479d8f3a562c5bc4ab3aaea26ca374cab30dd237f40a68e0c8dd305143744ab3829e4742553caa7156614c429f853b15752ace55985350a722ada559cab30a822e325c5cb73171614d45c7558b8a762e4a511ca270a5e288aac4ca790a662842abac53d1139456eaba915b171d561eac39589157214c455455898a6614fc5bc5587956a2dcc29c8b8aab0b12f44a055838a9a21a2878d0f1041e0844730537d807e10f4935921901621b2435f86c522ee4df2ac0c1510f8155fe1ef87bf25664c2aabec14b2add55ee258918aaaf3190c1d945798af219eaab9c66125ad15861e683cf09c607542f99209098215844f25239807a0794ab945bf80de0f7c91c85bea47b00fc91e88dc822b01bc21c8114aaef45dc35f917d116d23c60ce88f08c9f193c345518b88e64c6232bc31d0cad098e022815524dd063e0e58262831302a4222918a800f063c0038188a96b52d481481e91af952d60f081e51b4146ae2ed91aa89cf17b42f384c282eb00cc0ba85ed0bce139ca5a5575aaea2ad42978ab8aaeb14f429b8b8aaae7056c568557180c6264e01f8992aadf10b4802c0a1200955b694592bf058d1da601c8769261d546e2119272a63b4c74a8d42818d460a0291cd2b3267945ce91c917326cd55ae0a88b20a98353049cb49df81fa277aab4c25922ad265e213822f132d))))) (q (q (q (ReplayFast.packedGroup 6 0x173c2f845ef80ae0144275857b0c2616242c385750a0a133414484d107ee007c00c83c50c92108431693ab097e12bc1dd83d700b600dc32c86eb115a1e547c887950bde2c84217911292c718b414392eb061e4c7ca5c48ad8a0a015c02d84cd00a20fdc1dd80190aea007c2c384eb0af6184c2c4828909a20f14210862d0c924eac25f86eb094a06bc6328e068dd71ac4ac794908d633f543588f9089a3133402d805100ae00dc00b801b0a0a13ac1fb84a5093e0f5421584110882119c26886eb0dd219b49d589b11faa30fc0a58c248dd7133428284a5093e006c23383d700b6015c01b84eb028219349d589b10dd60eb43af8779089632a2375cce702a230ba268c4cd0956069c2bd8a76899b22b426884cd00b6014402b80370a0a196427586eb12c617bc1f48b3f1b95258e69483e91cd113462668057006e141432c84d112c639a47408e8316d711cc5b4c4b12715258e02d80571c1522b62668b6e89a3133402d80370a0a196426885efa2123e3c5bb910a89a3134426690a889a313ac927814b02aa492401b83ad0eca1b0c3ad91770af6184c2c485750a0a17bc266896300b6014426888ad1aa62dac4efd4f50fee16da268cb69099a258c02d857b13be13425b4c57b034e2a6402d801b1f162fa47a649df970219fc7d244d180b63eaa266c963035e016c0288057006e14140bb857b0cb213ac5ea84cd09a20facac689df16562e045468b4913da2da434b8b7c96d3129c2508b6916da046c31e49dfa23a2ddc7ca44d18cb22e0c1f283ad0ec21d7c8c8877927ea355c0a884d0899b2f5402d805100ae00dc2828659099a34b468c8d25096211cc1f2938a899b2f540d7805b00ae141432c83eb178639b470384b127ea1ddc3c884c913be13325e1c3eb17aa015c01b84eb075a1d7c3bc92d32abe2f0c74a4bd580a2015c01b850509d62f547458e6b1a562fee2178ba787ca2e9a5eac051006e14142758bd51ba636d45fbc42f24852f562b181f90af6069c54c805b003614141f58bd51f22444c2178b211faa053c8778be98cda4eac25f813c97ab00dc275958c967f054423984b1167d2a663168a98915b00642ba85870af6279499a88ac97870fac2b181f900b600dc27583ad0ebe1de49fa87bd178649247cd8c4111592f0e02b8bfb115a39e25c1cd251a9e36dc5bbc15105c522b600c85750b0e22b44f2864b27552dbe02d8f6c96d730dc619842b088a49447564b3fa60e116a375c6eb22152cbe00b801b0922119c20883ce955f12449d54a998c5229e24f8d08d041a41f24d8cbf317d6315c6014967871a2b82144c0510bde2f0c14480b88bdf01442f782891771258e4b180510032005c28285750b0e0dd44b3896b070a55a40d385890af60a1c4d845f180a2015c7488d2b0be2396a4d8c05100ae036a4b3c9e507ed258e323862b034e13f42c3857b0d1e0b7c9d58375115a4b6417282d70a52229c53c495585ca14a442a48ad8032005c22083cf08c2492a2f8c5890af6069c0f481af15522a8c54b826b06c62a641c092d9158212acab342898112099c2f882d505c20a2410094bb00b622b45ea8be903d2121c5fb8473156122b664d8c2b249232b2415c50f0446142204fc09f12aa14ec4d847a580f607542944639842218e4121800123351e6601d847307d24c123c2c7d10f221984a4e91d2838b34742b38d80838707140e186a68f073f54ac58e5a8c2308a442644e18c1a142226ec8e30d32237a1b9c11706e6252223bc45502521e0c23b447585ee03ec301835111590b1608c82c4886b2d3c3088b2f13e2183c5b58101051618345bb860b170620ac5bd87250e521acc1308785094227c4300896312ce2dbc313845502321e94247847509c210d4258879909b920ae7a3882b094e2daa415c983165e0bdc304863d058a1b9444f86e716f60d041968b8315da2cfc305887b10562abc2c4818116ed3d1e08b89f09c47046431e48f186c223c215cc19d0571228e1fa88a28fff1ffc05a4a33a4ae0f52518ca33077a28c20accf471faa388a0abc1571faa0562932d265018d554e8dd8126aa7f040c07e87fcaa7745fc335553180962ecaa91c6e91415544631681d305dd53d62db81d30b7953ce21185050b2552ae5a48b7f06662ceaa48ce1d07de387aa0dc3f51bdd5046021821301654fe621183b2a7df139429483a3006946be177899f235e07440d848c98cc223229f5d06f048642629f0cb052a7e393a8dac3391429288e5118a20960b54fc8da4ae595ca2c129eec7a90ad14f3e9f093a4a6974eac074810aa67711a400ec2b1003a45d287dc43321f5232646492f6a64f0fcc28e93c4a6034c049235309885e4bde980938ca58f45dc2a6872f00224622953c1e125ed4a961119206879b18bc31683cca52f08244024fd5828605447ea521d8b864b6a580c5750b0e1082572cb0115ca1a4c5714b018d2e1a545804b05960a2b9c34c8b02a39b1f8c2ca51758456386a3f1c66d0cde23f23e4c4b10cc21322370c3e7007e4a5a341c6170579174e06f84b508e6482c3ad876122ea1b848c893088b9f16542c9865909d6554a2e6c5d30f9218d42e685cf0fc61a0a2e9c75d04c21a0c2e9848e8bff0dc496f4273871a081c13945d98cfe46cc2d384010a2a136424483d289c317fc31f84e10bb146e63b0875f23221de49f784c89c4b) (ReplayFast.packedGroup 6 0x33ae44a85310a5e223425588a09937137404381ed073a00cc00f8a75036a326c67588950a5e228431489830fc622140c1888b19fb0d048184ceb873a14cc29b8999130623cc0be892d04de408a64dc8bd0a66220226ec1ed09ba17222e7c10108ed13762bf851509ba1664632857b03da0d6c1ce85cf105609e4385c26920dd173e26e857f0b3215ec1ad85b1105614dc67d44dd8af615fc1ad93d70b9e140c0d28ceb09ba14545618c9b07460e848db83650e16310226ec35b1586137429a8cfb937e33f44e14ceb873a0e7c8474c9b993622e2561c39d073e026c1fb45cf873a0e7c2e7908e8e1714d41ef870b210523465618e611caa081c71845cf83da07f49eb857b06b633ac1ef809b188113764ae89610d2625a213cc4dd11a107b60f682790b9d20ae67d88a48e1726fc1a4893a8b9f0e741cf908f0a3242620f6c5cf03da15ec2bf839f074609e4292870b06b64f5c656470b86b632b42ccc3a3073a00cc00f85990c1a143a0f6c1ed073e0e8c13c85250b9e1c2c4c8839d0066007c1cf8285050622640da88bf0a7e05fca6f89531c6203541fb470b8b9e1064203870b0506165a385c5cf105609e40f685830e160e74019801f073e4f9c0da83f7182e21ec4a78b838a5e2572415c39d073e03541fb8c17050a253c299888c8e170e7438588bd29be3912385c39d073e14c429785330e16033c1fb895d10f622322e7c419080e173c2c7882b132a14bc29989b310f62272415c27907460e7c29289a28b9f1064203835b105616540f68b8306b620aca0c8d450066007c2e74d45986e0d6a415c3a3073a20ac2c4860d186521864d989a30a6e227213cc279081e10642e19333080e0e8c1ce839f1306178464382d9061a18dc29488fd1a8a16dc32388609a8b101c1d1839d0742509c287923a990f106420388a70e5618342c745e185aa17843954279881e170c643851503da10642db85bb080e26cc2978537132a227413c8b832439321e0f68c8699d70e748484c87881e10642e1835b07460e7c4d186af0a522acca7a899518662e0e32391d683db0d6c20c839d081e07b45c18ceb0b864cca5c1c39d073e338431586290c5a14644d389af0d2e24c20f6cb8303da0a146434cad995a26aa64dc8c50a6a22fa643cb83073a0e7c2e18c871936305a643c2250832101c5c180870fc6165c1ce83a30a1e18341cf85c30a4a321c1fb8c9b819e1c2a632c8c5117e14dc440470b873a0e7c7719099212216fc84741ed844a10642038b83010e1f8c2cb85c30066007c6328599073e0e8c292835b19361c2c0f64cfd8d2a24ea385c39f074614943858cad0a7233ee4458699114132b64d3869912611c2e4d58539114907b61cf83a30a4a07b44d589bf0a6e22920f6c08902ee0e7c1d1852504ce32b44ae89a71142070449d82fb03da127c3858877131a207c8dd811b025532b61ad8699126214dc4454c9b873a0e7c1fb8c17190f22344ae853712a531961ad839d073e07d49eb83f7182e3106490895d0d3225825c1c26701722e0a61bc9bb13661a5c49b4c33936e26cc34c8936985726ec34a89b698071abc4454bd587ca441a5e1c617036d2dbe2998952915f22bc45a833511cd22be197832d115d0f7631682e905da18ac443435b873e2dbc1ad83dd1b92034c74483d91cfd0f761ee907d16de0e741cf8bc301a60fdc601924d03fa2f540f0888c98070f742e5895897ab41645ea904e97870d6c7294b77807e32841d685330bad0f761ad8b6f080e0e7c06b80d901a23a2473f8dc91a6637eca6e803f075a13ac01f806f09de26e459f8e9b1d3a480471f435b873e429c1ee839d073e0d6c06c8bc3017a2dbc6e483f7031a01bc4dc8b771bc2170c4ac4b7780de10cc64343dd873a0e7c1ad80d9178602f45b78dc907ee06340228419081e44ac6e891c320b2088c5bb932f24fa223435d9149050a0f725bbc0450066007c0ec9427036a260c275895d075a14dc8fa47fda4d61da4299924e8ff7004c0c3435ba16200c45b78bc316ee2fa400f8bfb08d2043405680bd01b60f641ad87f91f623d3a3fcc417006204f21add07d082e00c47ea814f020603f40a0908d0ffa201c1ad809b10061fec13787f897f70f6421c804517652fa621c900496ef2f0c1cf912b086633f467d907d16de01141f2880526922ddc10289f109d61f8c53a4bd599ae36125e1d0b11de20e7c8538b6f019a335c6cc4b838832101c11291cc96ef4fcc89b45d3828a174a5b7c39d2135174e02485d296db184c2844b6b9072242419f893e967f07941f49448949f065c0d480349363388470581471d01258ea87832d068a293a456ca1521fe2862375c75f0ef20b1a2f8c4cd027917be02d82b1045653222e7d3d70b3115d601f8bfa89a31a2494f44cd853203bc9d543c59d063a045b58e0a851313341eb81af00b601440d3801f006e006427e85050aea161c2c486130af613ac14484d10c5a0fdc1e283c70956108432484af0cea4eac25f89630bde0eb43b2875f0d9e1de42e785f11faa1bac0a58fa31f5a488c6aa46eb9e8a35149118f488be317bc26683d709d600dc02b83ad0ebe1de40d38051035e15ec30985890b0e15d4282828909a20fdc25584fd078e007c00c83c50c9219d44b18421095e016c32c85f1271611cc2288e0a8b9f13341eb80370aea161c2c4857b25e6)) (q (ReplayFast.packedGroup 6 0x240c07d89ae8cb7260c0abc28101920d6c1ce867302ae196c61989bf212e1d0c37a88f7133215ac3f888c48deb00c420b8141117d196e140867302ae246437a8031082e05041ce8877025e315415286171051055e0ab86f50cb6214c55982930c2e0a9232dc15706b61a6437a80310502105c3398141019230cc3858743195a14bc4ce88f7117d055e0188281082e19cc0a080c906b60e7444d893f16d6425c32d866102ae218a44dc93b0dea2ae41528613125a14f4297853090a72e0c44c46f580620a0420b867302820e7437a89370e8622941ad86f5126e1d0c49d89430d2624fc5c18bc28e870324203801f0fe202ea37ac35b0ce610d437a8697123a1d0c44c8ab28e870d6c34b80310502105c3398141073a300c5c185ce8deb0d6c21a80310502105c33981410192101c1ce801f0e8620a41b088530de920a61ce83a11262185444c84868e87032433d467381920d6c00f8031105e1d0c21a864d0ce64d8c0898ab3130a26ca3a1c35b105e0a04064839d003e00c449d893712861a4c49f864d0ce64d8c4738113124a040c33d889b06be20a4496897b11691bd605d85ce82af242409783170e861bd40ab4435886a1a6434b89c698070a4c30b82a5080e0e7400f80bb06c2137c43e4bc380620a0420b80c90ce605041ce85ce970703241ad8407073a007c33d836105622e0c05d94ed0d2e22d25c1c2930c2e0a94203839d003e0d8415880bb29da232a55cc087126d2ace1ad839d07421a5c2928281135e261c4e1c281082e00c44dd882f028126ee1ce9093028e3f424d7c39d1ed1137e19884de935721cc0978914930f260408189048ce7185c326835d0ce5214e203839d003e0d8415880bb10a524c64bc801f006223fc0898103126126164bc80c90cf60a041ce8033003e00c4338889b0c2e266447f8113020624c41af81b9118a25ee0c18f5692630e7420b8031028224647a1812f10ed23de1d1839d184113861d1839d09c1214ea7688c4905324b41d18033003e0e7c0db86af0a5e24c2140c829109e0a044c18832850320a4427883901920e7400f83a100620a6c17987f3021623dc429867b0c160cac243867123aa20fc32688570c121b9c41a82810e4923de14d8829109e20e4064835b07460e741d086590d2a25ec42b8367212e46dc330860f1f22040441f4829907203241ad86990d2e214c42b867b23aa0cac30a8617105220fc41987e50fe5238e019801f0c262f0a46fc1170c7922f646288810a7a22f245fc39d114b173c44cc01f0062042a385c3a3073e1c2a40ace45157241fa3cfcab313291ac6acc90968b9f1ac4ac845258c2a121a26fc12f1fc111dea70817d02fe23ca21ac9c30d2a26fa0f6d3eb1dc5060640f8699100503260f683a3073e032423b8181086a160c2bd852509be173c29e853b0d67254c357888c8a4b0e8c1ce8033003e0e7c4d38999118a149435785ad114206d446f817f04d2408a2e7c477086a15ec2c18087019207b41d18033003e0e7c26f853d0b9e18ac32387e3238a06e4359870b8b561492359d34d1131173e1ad85cf0d2e14c22e7c3a3073e26bc35788a88a630e8c1cf8c031261137e2bd835b07460e7c4c885250b56268434b892c886b060423b80c906b60e8c1cf843509be14942d585310b9e14f44ce86931341173e67d835a8a7314fc2a089988a630e7c1d181ed019211dc0c0843509be14942d6857f0b560d6c1ce82790e162b9226fccad06b510d60c0847701920d6c65683a3073e10d429244dd87460e7c4c886af112910d61d1839f0d5e16ac45088a50d2622a20c0c47703da0e8c1cf84dd0a4a1abc29492ed0b56473c16c88a70e560604445892d0a7e12ac49041819306007c01981b706b60e7426f8435133a238c13690230302240a21ac35b0d2a2684255853f0869137e4528695115113764c1862908ee021c064839d0066007c47b84dd0b0615ec43d87e3036a22fc44c817d19fa24c226ec0c9135624c44c188f70c060bcc1a284a7102a25c4373872923760b14250898688ef03241d1839f13461abc29482d9190e2acc23b89368193032449b80c909be137444e853909f312ac4ac44df819211dc29789b288ef11dc4d944dd861a321a23bc56306b60e741d086310d2e30cc4ca89bb0b1218ac323941927560bd60fc8ce2854b18ac32388fc8193137417a80c914ea21ec15242a9927614bc49640c989ba0d6c2c180c90a5e267434c892c81930bd426e80c9054b2b0c0c240c985520bd4064819d0456160c26e839d073e0a944ce88f3068a43b484184ab07be253a152c2f5100217d415480c9033a160c0bb84dd0ac614c426f84f90f3e1acc561847711d60bcc15242a985ea03240ce817709ba24ec49684df0ac620042fa860f09f21e7c35988e7124a0aa44014477933a14c44b040c983da0bd40fe84dd0192026c0c2c1852b46253a0c2c531170503260f682f509ba1064203887b0b2e0c3497488010c1e17d44c181fd0112007c013840f00624d342e780c911e6043440880c708ed032629888eb100e0814044839d003e00c41cf8101021a3d5c7c68f8f08ee061421688050192381a2e7c9470a6225b223bc39d073e0bdc0808f8d1f1e3aa423b957e85eb13741ce839f1936160c67585330a6e14e44ce8999129e260c25488f312da0bd430183f7094602244c285cf1021) (q (ReplayFast.packedGroup 6 0x30dc1d187f90302101c00f8281017614c41c083250b961f8c33786211132055c6128bd7029630fa298c29509ba009c20780c706520c9c06d82e9013623f43f194270c2618f226ec6290c1623f2251c8af121219ac47243a1854a20cc19888e4854b0d0c1968834837b11cc8dc920a8223526471a40d583f231fa016c62b0c8e0e840c083d7073a007c018839f07ee2b0c2f0802d11fa166415288e3022206f438582810306319432080d50fc60364069959708e653a46ff40d5873e32f42e580d5031a38ec7198dff287a38d2140c5830fe106f60c08ac30bc200b4152879e805b007c016802700620e7c170808727de21820c0c1bd073e32ec0c0801f004e027418688a7030106161f283db1f2e448c3778ff683030a041ad8c37030a0a040c086130dcd0e8e42b884f0d2e20e20c2c1bd07460e7c29c818509461374357853b11410e861d183a10d650a0614081bd0a620a044d9453187460e7c2a08535113a1abc4d14281810e06f40be8599054a0a0429846fb84d61d448aa46f583960972140c54105010a9630982a485031c2c25141bd92b20a0444686fb12ba06f44b086f50a7a253a37dc88d010e0e8c1d08629094206f4403894b12c20c0408c86270c160a942f989690c761934486828d06f6248437d827f0506234c45c81bf0e7a45aa37dc1bd12c218a404383a30742182c2f9864d121a172c2c187e3117209bc197906c85030a044ae887b037a2582140c1d9050218c40de8961030a1bd6043861306b60a944b48697124114c64bc895d074e2662154c93b055224b429e85308dcf0e8c55b46b3852619ce30b85f28cd70d04458465b8c8e182c33a464192f225c4297896c8c7b4f8445e451187460e742bd85108c6b04343744621873a007c1d080310216121a2ccc615054914fe868851921bd14de022926e8a5b17f425b44f9a0e6090c77344e1912211d225dc3450cd50bae16d82ea896f0be43e59388860b0c1431a44a3830a13744a9853b134d05f60be81bd127d06060de8181138d123617b86e688ef109c9f84475860a42e221ac349162d106602283ac872f1104993436f88822f720dec65903790bee1498c26858b0fac9ab42798082217a03ec07f00f9098621d84b68383081c9a8418388ee22544428183110106f60de898302fa06f44738937072e24b40648803038224941d38921094624a427a8e2283830e5c496860f09522004490853f111506f60c0817d128620bc0de412b8c420c1409586e304c212344a441bd838205f443189090c8220e45b583170e7e200c1bc828d030205f44a1835b186606f49b041c182fa24ea0c0c17d06b606040e08693127507060be893e830305f406484a7126e24941cb84ab125a0e9c490417d81920d6c0be867d0d2a10d461584ab094e0e5c4b0897d074e26720bec17d030226fc1ad81c1188209e42a0882a84f326fc1ad8c4107460e7c3578535195907060be8181137e0d6c61989c70e1632b429b8ac3105506060be8181072e26da0c0c17d019226742558961074e129c4be417d82fa060413c80c9094e070416284ab08320e142d88690858b070406482c509f107061ad83a307420e7c9eb860d239e0e5c6158975113a206c4d184a1236e180417d86250382262448a8119051a0dbc19989490e4a1b9c4c188fa883325a44d083a713010e5e1cb84ba82fb060413c80c907460e7c23a84ab0832081425d8a75094e05f44c186af09c215ac8c788d310ce254c47588070c4a071c1798183022e2352270c96d11ae21b44c888f310220dc431281c705160bcc5bd811722fd05f60c084750832081413c84bb0956032400f8027073e260c253809d02fa32ec4b4888d0e162dba0bec96d10da204444a88f3022e05f431e44bba7ae166223ac27906b60e8c1d08c2b11b621cc25384a106e225d44c4862708ea26549eb860d113a46dc17d81bf04da206c48a828d06660dcc8df447581920e9c27c4419830209e40648033003e009c01884ab105a20f41cb8845074e129c41f43978afe1382140c3a3073e1aca13ec6fb0e3509e61ad8699109d06f60de85ab0b6232b40e38278837b06f41ad8c3307460e7c2968cad038e070413c882b070a09f20c0c181003e00c4140898302150a0614080f306960d6c34c83a3074210d42418499236e207c4c6891905fa046409386e30d4631cc43b4281803e00c4086418186b61a640648397073e06041408c33086a1fbc3fc841912f2131c300870b18763e6461e8cad07b6145c6208fa3093e10b425d898d257a18fc39c441986b61a6420c849911fe263440f811908e90b164ca83a712e90a060c08983094e03241cf84ab05020f6c1f28f9685030d2c475894705e619ac25088070e52252c8dd82c483030a044c1835b0d3210644bc80fd030110661ce83a10c3a121a140c35b0502129c0ab42818d3223fc07d818082af54fc47680fb101503261ad839d01920a040ab86f50cb61d0c20c90970ce6271c3308f91094e261a339c35b0832208c14087430cb61a543394823850210643a1865b01920d6c1ce893f11ce425c3308f9101f6200a20cc1570c161d0c14080c90832101c1ce840f0cf619c448589bb1ed11d0e32d88988deb1bd40ab85e18c16178415246f58dea196c00f8031021603241ce909706b619841ce89c31f211bd6140865b003e00c408586739046) (ReplayFast.packedGroup 6 0x42646c581e9012602ec202840b0b9648d205dcc9900aa03cc05d820510f9032606b8877058e032423a8d75204631a42128599240911d603783bb0f7e55fc96881010eee1df43ba8779047a145439186ab22ee1afc945811b0c4e015407985fd084a481442684eb040a35cc0f480930a9209dc23a86ed05021f4c2e88c8910960c122fec1fd07ee14342e59586819307f421680c9089a1de435f92531b0d032643b82c701e60eec3df81e12afe4b448b487770efa1dd4313823f047a1c0439186ab22ee4a2c08d888d084a481442684eb040a001c2a48277051617f417c86db113e19dc064832b068619e4509488d87ee36e4445c50d268521de16380d3249a035c43b806f1116408c81593f50eea12048bb929d242a3ee2445c87722d2361a43bc05501e6099c3df81fd2afe4b443bb877d0eea1de4313823d0e021c8c8bb86bf2516046c487820510ee35cc631888583d22206049887d850209da43bc1e122d2265c2138055121e362c6c48205240a09dc275857f000e0d0c50742c781a60b1a433d44d1b210b1e06b82c710ce335c439c7071a7121b6a31929890cf0b1c66b83a507760fdc216936d0eee55fc39384891b2a13bc1d4846910c7043c430c98309590b1e92682c70eee1c9c9088cd71ae5217e77e8d4304fe3b6242bcd3b0e0e366a429c3d907c236d2427d41527e9212e3e8856923b61e12423c667293a2592422cecf1d7e331478048418456503241fc62b01ce522c3ea91b706ae11744a04027a126009c6c8483d8faa170241cc707222920d641a8d78903f207caaa48359d9e033c811483384b616e2416d097197a3bb2415ced9197a40fa414c82702790efe3128627077d009e01f8026904f006c9514823a3da51a4177462da0be40a43168ed4903f4ae42284359840e0a7c3328358828b152c0a240a5814a4aaa40dc3e52419204602283e5100915be2b780b49017170c112866d25b5007e00f8a4e900f007c580411f803e047a0c4c01f03110bee00f82fa9007007c63747f9803e32123f9c01f1791192600f86488fdf007c94d45a9803e16a23f1c01f22bd108600f84208f97007c8a94035803e00d22b8cbc70ae11ea61fa897e873b007c2cb864907391e7e02794ca8ea31cfc05a4745997a54723a1c74102791cfe36395268e7b15641ec842d058e4d243ba84eb240e48d239cc345142918b6219862c8e531efc27894528e4b090c96e471b8cc61ea42b9427384e61c2e466844e8ddf1d142ab46e788e601245e244cf88e60e643c887270806133c22d854b25251b860a984cb88e6132a36bd2bf27e91ace3e387748cd713bca29936c8c83056cab6463da72e199447041358dae04d2316c7cf257e4b8a203c4f103c2101a310c655064d182602592a6828b19646fe40f78c5a52a2048c03d0eee1dd43bc87270d7e0eb41d5809102f203da099c145026517ee01e8b3e8bc31b8c4cd459989d606069958c8f06fa175c28d806913721ef43bc86bf0efa1aac31283e10302092c0f5871701264d842a4453983d60602298c06922ee1d9c87c944f271d14463af94f889bb079437044bb871a09da251c20f0cce15cc2759204891b00f463c4417a5724fd2207c1551389101e2b98007068a09da1e1c5df09850e8e228838d11b10e868ba832527650e7e363877714090e760da81b302e218742f9428f851e0a44350435b96462cc434b8b32864b073c3fb431782b610f40a59178858302ac2608922857711a49d142a9a1960a963838efa852b10cc9b6909a83ab0c240d282ba83a3007c0e881d500690a1653c919726410a0e00f896b2aca1a3a140c2fd06e6251213fc3e1230909761f58450820310b408087be83af183423f93a283a74c843fb8a78830701e40eb4181991e55fc968811b06fa44a20bfc1e903ca40aa0bec1d304b9032617984ba803f007c0644157819a3bca097c42d0ffd04a699b91932875007e00f817c822709eca2a4101a5660f0a019c03f2b3900c60e585ba805b0404296402796ee1fd200fc35b030212ac00f802d050230da00fc027030200b40ab8d450062007c252810d0c2e105c01984ab0dce0d6c1d18183158604a40da82c106ba0504089817f0d2e207c48c88c5025e26620bfc91d104e232c4d0812f825e03f40bf8f3a82af009c0c0801f0c2e00b4019835b095630dc0ab86e7158606d20abc6170a220aa2094c8a911421a5c44540278302009c0ab864d094a20fc41988390fe6182415282f3091a040439491bb04fe0224094849f108109fe1ce839f07ed06f679f906d029a3dfa0abc181094a055c013864d0c7600b4255835b0306044c0de893b11ce242440185fb066e0c5c7ec848c837b0e844f081bd0d2e24143f28826837b23fc48c86090cee3f6418b411390ee218c34b887c804f1fe40c0801f0062009c0898087021612940de81571356308a0dec0871095044e0c0839d073e0fdc01684dd06b630dc1d180270ff2101c00f80310216044c2c180bb06c61ba2089c031003e0604085809b005a13741ad8c370746009c9b1815705020d8c4238112830726044bc86971249044e019801f036e128c0c18f54804f0d6c14a84dd0ff200b40c083d70cb2101c00f8027081e00c41d18c37064a0a0c13f82850176509c194832705d223f43f180c70c2a184c0c68113030626c471b81bd1bfd0c96016829509ba)))) (q (q (ReplayFast.packedGroup 6 0x11c1ef905f24323d8421680452ade2ecc0a58469281e3f2222ac45503ca4eda22ac8350e66010c45480d91b2211542e185591b2601bc1ef93f5062e1ddc3ba8d5f0d8e48d497d841112823522454c0471152365a22ac3df08a922a606c8732906b1ccc06c80d11a711cce21683df0b321ccc6c3842d07be16641fa8053106a49849fc8469115241dc9fe8f64915310b41ef859920e920d621683df0b322ed483c4733885a0f7c02182c707be22fc36394588b33010c94b4455976a3652163c4f52691011e1ef92d30eee1b1c4dc800101621dd43b38437085a201496785bf004e0b1c02388b5181e4bec22a80d91aba21ac6a3445582aa099c31387270b7e02841ef842d073620d42b383ab075a231422a8471098a13b409892bd0aaa08643888732808f10b41ef85bf259e26e400092d3058e20143bb86c71196011c2cc8423115203346b948a99a6e3b548f092fb1d4116666c080cd1db103264549028808f4b3c1639015008e0334246404787be4b4c3bb8727137200041d584690d8e16fc2cd842d0192011c13f92f5281e1662465c2111d9603346ba48c584ce20d441581c4858f0f7c96989b900021ddc36387790d7e4b3c2df802727ee2ed446280d901a20b1a462d247016222fc4628423119603346908da10902017460787d91ac1232e69d8ef923c24bec75248c59dfa03346d248bfa48e41ba45ec6e317be252245cc155203522d676a80cf1af912160ec9177090a0a1a458d17722f922be1098ee091530f6490c8f53008a10b4ab78cd71766052c6ba8469281e3ee2452c7071db11a9698994308aaf052c8644459800e45bc14e816902d6155a071c1ed0181005608c80a1024e1b8c37286a5002a037422c80e3242e052c7ae4885819a34c2440c42d07c200e4288483982aa534a3c2c2090c5b010c87d45fda7523d7a2e8c481281d0aee227877727ba1e1427582ba8a7305446ab4511842220120c0c20f20fd02ee41c8f2a804f035c06985d101a6035c0c094fb0bfa060401380bb249a425c316920b0a7214446d2462d99ae35622fec181017610b42fe92670c5a41ba39bc0f5002918b6a948d8a8bfb10b47b4944d1a91060606980d70302009c05d924d1ee641e429cd5291b29060606980d7004e184405d80cb109a081429c81811b12054c333828b1b250606a9485d700761fd42998edf191a060229cc7bf0ef21afc3ba876722ee1df439187770fa20f7c2168ea300de02fc060957f261e071c313811b1ece352433385731eca30a42998880804f0f7c013428b896223849d2427f9d9e482c75040c99d9e335c69b4027804e1efc3bc86bf0176032c06980d70bfa09fca948d38808f18b481d402781ae14e444d8047110a03240698026819301bc080851b2afe189c3df877d0e461ddc38087d125ba323c1be811b085a032410581e109e2101c13b800727ba0bcc1c8828b2351032621680c924ce4052064c0bb1ea1011e442853901a62134102804701a611d2023c059084a01bc080851b2afe189c3df877d0e461ddc38087d125ba323c1be811b0eea028c1cd884b1ae6078406484f1080e09dc023800705e60e4414791a88a7301bc080851b2afe189c3df87790d7e26e405d92bb0e6e3d4c634803b0a724662450c0d31b2d22164428737113b45a4808473781760224a948736910b22140698d9501a6016421280bb2a1a361c3df8777012a1c046b98d911a9236240f087d29137034c6c34899a59e3ad244ad5751df922462bf8a0e8b33166475f488d9d42204c754488581a612362468d8a90ef335c7b445d18ba241d4a948d9090bf3e446da803b18f243223e9c04702a6081c14f87fb040e0a7c8ef427f9d4209fc69a46b38d664fd239bcd490cef45a47a8466b8cce083c33545d181763dba2abc7370aad1666a228eb889c30b149b340c9885a11343be86ab0e461ddc38087d1080e0322246c8131ae50d463ad920a81770f7c06b80ba858f3b249298d388177032c16380bb1dd10b1e05d82c701963b7a163c351058e02ec24680cb084a4784a828425277a481427587bf0ef21afc3ba87670efa1aac39180f3085a21342cc82052112306460e8d4303d2175c97c827704e2024c2a4851b06e20e2c08c84e0891b032c7714351858e02ec1a8848d2522109490284eb0ba2032c2fececb257634ea2e8c0cb0f7e1de435f885f0b331efc3bb87d10efa1aac391884d040a15cc3338d3903d2152413b85ff04e10d4605d82c7084e12348f0842703fa4814275899700aa032c48782050afe162476f87bf0eee1df43bc87010e461afc1a88ecd1a6e07a4507827706962afa1a8d25303c234f4507800706a22afa246c0d301963b3c779848d1a7d02ee06b80bb20ea0b1c05d9093109a081403780f30f7e323c96e957f0efa1de408d8caf195608f439186bf01a622146c84475a0364aec6c840bb81a602ea064c4f10e52078413b80070a920bfc145953a8177035c0648877058e02ec21292050c222134275820508ea1efc64792d10eee1df41be87d10e461aac2b9866720da36240f4854925be09da23ac2c710ee02ec426820501e610b423a844d0eea45dc873806f242a21ac7eb44758f7e55fc968877d0eea1de4313823d0e4645dc35f8d95196a4a2c0f4811b110102ee83787bf0ef21afc3ba877d0e4601bc080851b2afe189c647811b1372) (ReplayFast.packedGroup 6 0x101c66b8137004e151409b802701b234b413e840707b2537424581370b8615640138d2b0c824fd49058d1b0eea346422ad23508222502203c13709160054013840707c21152203c27d0c8a101c09b848b002a009c92a85c3044639b40138beb0ab201bc00a93f50eea45dc2989235242a10443a392071c3a17c632385f08c8b04dc2458015004e115622a854581b234ba22ad25501b2349213ec13709160054013840704fa034406c8cd71a2d09f692a80d11bdd093e90a8e18826f04dc322824e826f009c09b824f1c820f840378015004e10b422a92dd0f7a175c11e877d0eea1de4312872322ee1d9c35f928b25f2046c5ed827d2a5207a432f80930f7221f222ac0271c9e005401384230a0a481413ed5291c01093e0138e4b004e3904013827d07be093c00a842d089a1ddc3e8872708aa391470084ef28be0ea4721846928ad09f60138e41004e392c127827d026d146e275945e84fb0f7c2b1806f0916009c21692dd089a08ec3be87750f2e1d9c98785151a3e0fd42e58e530b72198415d867d04d61a72127c27d004e093c09b8e4b004e0f7c727842d089a1dd43b3930b22ee4a2c3be87970eee1c9c00a80270a36391470085491c86394c9ea84d71c99146e013842d089a1ddc3938455a4163912127c027002a15147274137804e11542b18137049e19743838e44849f04dc22a80271c820f8421687bd0eea1d9c97c87790d7e1df439185d7002a009ca9481e90a36024c08c824f1c02197e2409456849f122c2cd80270f7209c413b837105fa049c3718713049d11560138e4f03f204dc22a86448cbb335c6f74645804e335c72245f78982250222ac137002a009c2118505240a11546f595291bc5115600a84230a0a48140138e0109160054346847f12fe11e42118505240a12a402f8027007617dc00a80270bae1fd428a81d908a917dea948be488ab11540c48445015215641ce85f304561304a914137826e009c0668de88a930ac4994810f005e11a4a2091748a8b25fc1fa8d1e8917009c2458e50891b0c7409f448b8b7e122c0138de889170334967813688eb006c9b744558ab6511a0e8c1d127dd04ae4e9809b13d900560958015004e38b2120c2410d02169a095d2bb025504de0138d1e825700540138d1f01b2115423a848d026e01bc00a83df004e55fc3df92d102021df43ba851b0d5645dc945811b06fa0f0427583f5025615240f08e5c825704ac4f6857b1d2e27bc34c89e288ab0364246847507be11549fa877522ee01bc90a8053026e108c2b181f9002a009c1fa91e107824fe427d84691c4a122c5f28e191c0647ec2608153027e0c74836448b88aa028c1ef884f01921e44258813700a60fd49fc8469099218fc1e084eb27ea1dd43b3930f0a2e4c2c245862700de1df435589b90ac6005401381e10a921cc42fb8bdb0e69123622a8137002a0f7c013848d0a8a19140668df48c8b014c21183a50ac607e432280cf17a6506c8f083c127f2378c27d846923f638944058d688c8b4fd43bb870100a60fd49fc84691c4a03341e084fb09d6014c1fa93f9084647842b181f917a637ac6f191fb0382051c6f68de50bff0c74260813e8a8b005401388130bfd12362a28475002a009c74a8137078213ac1ef92d30efa1aac24645ff819a37ba2a2c13708ea0f7c9fa877d0d56005401383c109d612344428df8891b26e42a2806103b2228a23ac813002a009c7224455802a009c72543c18846247a09bc1370781101e0138e4e8783009c00a8e4e826f00540138d1f01b204dc00a827d804e390209bc7bf0efa1aac39187770e021f4427883df03c2082c203854904e21ca42ff8276819310b49a940a587be10b40a580a5041a1ffa023c24b04fa058a00ac047026e1f04ac080c9007201a422a83df085a0e6c9e493b70bae1ddc3ba877903ba07ac28b87670d7e4be400a808e86f33d4c4358fb8826f011c0448474819311540238cd72029011e22a8d7301b2032422a848d078235cc1fa8455004e1efc3bb86c725f6011c7a9926127c1011e3df87770d8e4bec1fa8455008e084410680a5026e49847a841379ebe21ac7e340a58f7e1ddc37886c707be10b41cd814b096a02946078001000a040498d81370a2e19141bc86ee87831234064845507be10b41e088050ffe00dc020814b1a8e21bc6af43c187ea11541ef842d0f7e20143ba800100821d9c1e084891ea21204431448d891a009cacb448d88aa03246be845507be10b41fa87bf100a1dd400080410ece3d741e084810912218a064c455085a1ccc064848d040a22a4022946f0e8a170c39e80d11d911236aac80c908aa20d2064c455116a197445480c9085a0f7c0228bb308d2505cab787bf0eee1b1c446865f091922363df87750ece1df43cb83df004e4b44987826b0a5e565c263869e8cbf0f7c013959724324bd4066888d281e3ae232ec8b50f7e1dd43b387770f2222942b18455008e02841ef842d2ab220143ff903b18e231d400080370242052c08083c11f7a145c3ec903d08d212c49f6848b0992197432f9212916b1154454804507be10b4ab78bb308d2418490c814b1ec63f2ca078d849153115480a48a588aa0f7c013842d1152544cac4946f114a48646c0957d17f653c47af48a988aa10b44089014906b03646bc4745a07e1d146c0473388aa011c8208d8308aa)) (q (ReplayFast.packedGroup 6 0x4046ca40bb841a3622013c0bb004e335c8494027802a0f64013821f019202ec1f0842d0ba2032405d84d302a221da013c0270176134c66b80c9002a14449dd812e8a2302ec2698cd70a5d0f6606480270176134c0a8815519ae0f84216806f038e334c66893f5270e1dd4abb87788177155c01381010176362a0b0c767261e14548bb917b047615642e192350b72104490387470c5617c205dc0c907b22fa40aa9219020235242d08d88804f009c84980c902c2009c00a84d302aa052c0a880bb1e023afc6628ea882c3009c0808d8a804f009c0b0843781a23ba20b0ccd702c202ec064815507b248640808d350b4234f205dc0d1004f0404064842d004e02ec21b90c921de36d4429820d2b4110de05d80c9004e10dc08081551b52553c836443781921f0405d8027020203246cd854f1b5102ee66b8161004e032408080bb1b4236b41069558817705546c440278202032400a80270176144421b8151029615142a88881025d15166a788811ef110de064802701761f0421b4511a19222046da44378202032421683bb1b36305c12040bb804e158c08080c9085a0f6402287070a22215c77c9219086e168475240278a8a02ec29790930202032400a8027085a052c2a883e10072175c35888048baf0f840648015085a08ac2e8d2cb037515466628d648a5f040442f80c902a214bcaa78f7881771514064801507b201142a885a1017608ac3758fe68b43032402283d902020054216814b101e08147f387650d8606ec6628d5e8aa3154466b8557820236422a8c0c902020f6490c8cd71a91151608080c902c215142a887c11b69154600a82b10202032421683bb198a043c23487c11aca12d460b8bd88a8b0584080885f01921f04297c1010192353c39f92fa89a71f04064443787b2032497986c50d921afc64a924e8203036408042ff843e468a097c1550296134a080c01505fe14bc21680c9025e040421b906d02aa135ca3790c88a5f03240978101086e41b410b8750886f0bfc080812f002a032421684370cbe3314a3785571fb510de17f80150cbe04bc21680c928de0f7c01395990ffd040617f8015086e040426bc3f50902485c2a28821034a209a080c0c9025e0844aac810100290bfe297812f01920bfc0208151019210b41ef959310090bfe17f8f6482530324216812885ff0324097842d09ae3dbc17f83f5019204bc108842d05763dda297c437019214bca778f7e8a5f10dc39f80c925f63d9221bc12f085a03241ef824085ff04bc06482ff086e3de402080c9004e10b41ef9599100910de09780c9085a10dc26bc04107be144221bcf6905ff04bca3680c8848308443ff412f81b201c2052c479076501c61ef812f00e202942cd85c7002a0144064842d077614644dc8001100a0814a808b790136526c9ac412f80e20294064812f0b7e03340f3ceb302a23caa038c0d909ae01c2039c15520d901c61ef852f00e201cc00a80c90203424c0a581551fa2331483f4071820202940389074820303240228073014a00542168bb3282e11a4275801d019210b4022880500e204020b0d56f019101ce00a87a90a5e029403980c902a203342df8ee880e714bc05285bf00e6033475740739ed201c60648155029610b41ef92d30eea1d9c1df84370efa1aac3db87230eee1c9c4dc8001100a01c403985bf0a32028400a8177073604c45d9841904fa131423584ed080615548c187a30f761be438682190482058436d85a103ce09d417f85468a5f0294097c0c907be26e496980012561029606c812f014a135c064852f0aa2174440b4551a16a032400a814b198a3f5a297c12f014a135c0648f7302a242d2097c0a509ae15441ef80c90a5e3e042eb9359025e03222ebc65f0029154605284d70aa203242a790888aa300542a882b10a8a02922a8c0a509ae0324a778f728a9f08343a845458902043a1abd47508fa0d5a297d3830191135e3d48014891717249034307a2ea0ac462541c782aa421a0b6c20d21150406106908481f3033478040a581f2425c07c84d720de0f7c03780c9002a1efc60592d102021ddc11d85150d8e426484980a525f63f447b4894111761044662883c81f3135c07c816d01922fa41ec801521c655f490c81551fbe122c7c0416d819201141ec8015085a1efc408820d0eee081484487271fce42d41ec80c924323dca07cc0f920ea03245f4815520da0f6490c8045002a10b4a0b8bb309d611a400e8f6481f303240988be9008a0f6403780a1002a05dc216839b17f61efc408957f25a2505c08087770efa1dd4102820d04d209ac313823f038e13b429787270f2e45dc945811b0a8a42147f38f6f01fa03e408186a1060e05b22a2d219098e1a7c7bb854913e114c63838eec89af135c0668ee289af0f7c06680c9008a10b499b8bb30eee11a43638ee925ea4864751940f1d75134e7ed848b998a41b2238caa30a7a2d82203c6230c4e4b8213ec4f308e20ea209bc97f094a1a32064c0c9004e3932064c027019215146f440c9880e01a41f0827d091604dc133859b004e10b41cd80a301921e4426984031c962f7c5ed854f0aa24fd4298877d0eea1f24330879722ee1d9c96e85d725164c2c0e3815f09ae092c34d878d0e291516068813689a74cf43ba91770ece4a2c269930a8a63009c7294407826e009c06c8d1e84fb) (q (ReplayFast.packedGroup 6 0x5ac0b081bb24aa044497d86c90d7e005408a823f25f61b3c07086c501464fb4020843900de05448bc815d096245dc8bd837d0d921afc1cd828f002a35ec64083e323321da40f581dd0a2e1e5498c86db0c0218fc3d14115802a37349299052822300547b6410582d60eec0b4811102c2098c1fb8c17002a42442e18559002a0414841815525e61ff492786c509d613d491a92a51af5041602285c3002a089453181150296359c59f81051f8104562e18a63044a156407393ff08aa1d6c9c88419098e13ac5bf920725b204520b0c16901ae059a09ac15b026904461dd8263182e0fdc08881690b8605ac00a81612106055453141618776305c1fb85c3002a08940b08f8f1b66054497d926b090a1b120b0c5c300de005404a8d53053a1ff40a58f4502c21aec3ad88b70832076427581b313064c82131c0d902d104460b4816b0776036460b801504c6420c08880d71cd1044600a82a101ae0a740248d29167e0442150c5c30ab2005411180d71c16482c239835102a61d843a391911d061964947426381ae098a14ecf5b0bf6354a131c2250b86156400a8e691c16012423983510e8e3a0c32c8b68847f494c6c741bb802a41ca0b5c169002a03447734169802a004c839412989ca0e82082c1bb0d861d947f3409587b64862009c0152152004c1f0826308460e740378015012a4784a90848107ae4a7480c81050daa1afc8c68d8e820b00546c78fd326ce42aa04ac263002601641f0842304ce005406981bf0252543484180151eda363c04a86bd24a5004e1ce816707c2098c2cd842300de10e40518563002a0e6c34d921b1b1e328c6548ca7194a406402983f5078247840f08043248e4fe427584fb1eda1b3436286c908d245bc8fd81510e0a45dc36f80130c7645e48bd8105047e045c003829d054245bc0b5816908b21b6c39784b30f450f86926816704c653f43d486a084c70054854865d02ce098c26983db07c1134e00a909087c300541f04263873a19740b3801509a6420c1068155016a1b3436287230ece42441ed8263261e14cc25d90b089a719740b3801509a6005484892191eda33147e992f50d921d7c2a4465da49a0e7406980150252363c01e8b3f2121191600a90a889a70f6c84843e1a47e40621cec39d002a3b9c1f180cd07c10e76269865d0c8a1a0426994fd0d4104062118445015214142ac85970c921a3423c805f23f604041ce46a1802a3db46c790a9131e4bea32ec4d30c8a1974340c0150d02005434dc2092031197632284d3002a1974841820d0d03486c6c7465d802a363c854909112ee486435e8f6d0e4e1522322c0150c8303347734627a83e189a0bac4c302ea119401a4241848247ac346462789ce130c2ef850e8bef01e40e945f181d2039c2614351a46a0d4204ac0950e021f4a2dfd5470b751546064896a89a7134c2a843c38c920f0c33a4551802a3b9a2a2c0ab250210821a5caa1155a0d2c504407d82e2016c054807d28f606dc084886c8a5f11140548649238a19d42ee860b0a3e209435792d90b6d147e0db84e522b5134e065816687c300546c743df82ea00d41dfc46501e106fe0df8d8e86af081c80c41bf83d207948134167802a3922094c01520310406175882502e213a428f83930371032617287f710a9023e23991fe804f085c842401582020efc06481010252005421b9593255d0056080842d07c206fc297801502523cac06890e2802b17c42978015025204049678f2d01a2439200ac52f02520324080803900d20f8400a8027014210b49db87c1089a20140ec87770ef2081435f808f02ce438c09480d11e55059e1cd9255189e3dfc0b387368483156411594f2825304041f0842d037e04a406481010482220426981550296009c05c801506ae154409442418a8a04a609480c907be0544120810101a22262297c0c92a9e0402120c10104820efe29783be8483032408082411102134c0aa814b02a2009c05c80150a9e0d5c00a82410202032444084d302a2153c32f802686af325c1ab8fce8aa30324080803907c20054216844d100a1de410295028a9f3d940688ea2848304041f0842d048206fe29781be848309042a2c0c9004e0054a7e83df02aa197c84443df89a60402120c12902020324013801524aa134c06881e68253032408080390f82054463c8f6482030f7c0808241025216fc6cb43d98a9e3522094c7bf02520054064802702021ddc363854f0aa2197c2a24129802a04a4013925507b117c601394fd0029087e055821e8a8b246c2d080b486af25042fb8409097a117423692048483040469c80d10251087e07382670172017c10f82b106ae51ec27f92e482534e0408080c9085a151409485a1048117466af814b172516866c481551b21155e6a681551aa9090612091b1016904a62a280c90b4217449548551002a040401380c9025214545de8d911772155c2ebc14b1abd174608080c90422361a2d0c5450202032421682411b0d02ee05d8d868a8b04042a28d948aaf25041ab841b09fe511a2a2c027020203242a280148aa304046a445458a8a153e97d8d908a8b141421192051a9114be1f09380877f0f8421681bf889a032446e803900d20f84050842d07361dd43bc91770ece0a3c35f917b25160efc45b808f04d206fc08b837d06021bfc96787188a231114aa2818887b3) (ReplayFast.packedGroup 6 0x202c901927f09f6140423c8b2f2af11c5605b8d1e89670fac2cc44858966121405b871501a21ca43988733a48e09763f6825c8e63004c86a44b3890a02dc38a80d10e52004c259472f82a23dea259c42f00860fac25988048e53004c6ce92470d8e1ddc9d28dc28e3f05547c3471d84aa1bc40309156882f105c9984715816e1c540098dc322d23c6a38cc0630de11c56009871507d6363238ac01327ea1de435f8d8d2a6a3b9237fc15b25811be61f38399007a018c05193f525821ddc3bc809102ba057c39386bf27260eb4997846b03c6076c0bc92b68de354cc1f584168ddf52b47b646eb885e2042350c045085e52fca15469b87ca48843af945b1c9902de06680b68c7f314492343af8cfa0eba2a1c48909970fcc3f544c987e64f1222cc6270b2e192406a400d801a45e21d7c23b253d0e6e2598e46837748647b540b781a602da0bac4331d4104467548f0f03763c0206ac175098611845a140b78c7e01ec1f987eb091211049e28515079a0dbc05b80130222116406c80d5073613241d7905120a655ec7ad43af8996011492386c90ebe0eba265d0d921b63df427a84b102a2116c3c984ca899337cc71a8e591d023a247418e0b09ea078421e84b108e6116c3b1875b0ec21aac3b791910a86136434984c888b302dc22c9090822318fc1f9836f016e116484180d90d361a84088905120b2409c829820d1859044610984f50d760444a0481fb0e760c24a1c411189ea04420e0cf23295a3ab2088c21328221b3439187050382044235dd07d21b230b486d46a19be638d472c8e811d123a0c10381e10376382c0e48e21097605343e3871c81ab158c16a8d01009a035454d81fb09ea5024803469ba10640e473490c711a2078445f810522210ebe27a83af215211cc7b646819cd2442488886a11f1d134e6f38def245237d21a8c4f517ed0ab6022843307ca1b0c6779348816f158c0fc863f088201ec22c8681016e0ab406c83f30fd60dbc1e684d307361be41f2921906a1134e7678f0f18a222fa22ac15108a90d46752923f1d410ab605b86810c7e01ec1a880d907e61fac1b7848909a60ab4022843307ca4d2499e84f50eea3f0c82d876f02b64f2a156c04508660f9490c8bb326924cf423484f50eee1b1c97a8f3b2812043c15681fa89a7072426995970d85134e022843307ca48649a484f51ea10d4634080b70ac607e431f844100f6116406c83f30fd60dbc1e68351073750240fd82d70932208a1a8c12106a240ec26990c886a3048421990fb06a24ea47ab4351917e08243639431219502de340863f08b20d4434d86bb01b21be4378839b008a02dc363877702c91aee22c863f0d020d4434d8ebf1d9e3c049b282130d9a1c8c06c8ef303c212ec78a469b8d3603641f9836f0d761baca0481fb0612011421983e528722eca34dc0d911a21a6c8778fef2226052432e469ba1f6010c8188fbd207a055432e43518d0218fc34d86ef039203641a886f99df2545476a43518de20f941a846f1a4b63b341068eca86a31e6c75083511d4d1bbe0e480d90dd61aee35d86c28dd710cc02283e50d86486492d8f550db70554a1546c3808a4dca163c045058d1aee92d9029041a40ca34dc6810c7e11640e4869b1e1a3b3c7808f0f1d523c5410984b10d4319948ca469b8242036446890fa8d0318fc220807b08b203641f993c50fd61454244869b0d621a846f38deb07ca012c34046a1aaae38dc70a86a11c711ac66f78e6b1c3a39b4350c4b502b6136a34dc1c91c8a1a6c71b8dff07ca496234dc04b2aae37ac1f2868189ea07843d0465d88661f1c9aa46458d921d7c40d4107853e053c083463f8026036422c863f21a2411473a9123220248fc10481e109ea4cfc924873b0d9a3e5c38288f88c7f004c06c84590c0218fc02286451da2411ca51843324322ecc99e8f5908d21ddc02787d90d8e4bd47df4645802601141f2881b247e1d7c3bc93f521a918fe78490370f0a4312300cdf11cce555c719445988b2108c93983f10a9301ec29bc4990fd5145e258892727491166009909d0026427c00980d900a6108c47a848507ea47849fc84690a2e4c0422c4517a1aa4ff47bd44d3841243ea259c20920e112160098e4688b33d649fe904888ab12c449e43e18eee1e44a5343a18962054c5ec435182aa0d421ceccb11cd10e6e0aa814b1d790d668b180ed00690d4627a8536854319944708448853b08aca12428f8b1a098e32491c4847f1a5c53f41078ff6041a0ddc153071a199496b874b06b105ae02180411eb505a60a68e2082c302f406d4115814e036a088cf5b1f56078425d41058e3e12ea070c15529a6400a009c645002600540b5806f020a03840b0811129fa04540b4804300de0054a7f81bb062e3f4a0ddcdcd1ffa0794a4341699af63f04829816780720c5a08ad4fd0846481405c81150b86156400a94ff08aa1b1435d823f01ce01742118d7b190600e446e9281016208140a08155243a042c1ae9082822b108c90280b9002a330c08a416181c204140b5811129fa05840b38439002a53fc06b8e211a5238d491c8e8282cf53f42e18559002a035c6948e3507c6494c22a86ba82c30384082811129fa108c9028013017205ac21c80151986367c0df9027007a0f8c56890db02b63f7408ad2811281044607092630209038613181050026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51846db40d581c2044428780d5007a038405b8013182e035c19880cb0c261c7420b8f0881ab038408880d50a1f0164a8640d581c204442b181f901aa00f4065871d0a1e12e4771450fa1961c6477940d5814e109c9258441045e15642e1880b2406487499995450cde147428782c90be6016422e80d507924a32088c1110c5a004c05b8d8c8c5b1664088801307bd0f861f093f48c273c6c25c90d487bf3b9438c90a087471bfc37c4331a18a0d4486a4255953e283c1988aa282e7368483681531a9504462cc81110a8a038405b82550746029c213924b0ac607e4273844107de0f3494691fb0caa1924234915d24be07f42ac83df0c2607840b984270b2a2afc54f833f1121184e6d690871ac635340a3851687bf36848368d4b1ac234ec6d181530cb909562b181f901c20e8c3098254874702dc2a2811107be02dc2a281110b320e8c31646a187ca53121d1c3a3040e1a841c682770e461df422793a508663502350cdbd2452377234dc7d527c60c8a316cd3d2aae36a226ec08109b9189e0f0907c89bb2ebc24f83d487bf07841d1cd9b2452368a088c0e10746184c08841738afe2132088c0b701c2109c2a281110b320e8c02c925f0ab2029c925844103fa0f7c04281730b7d0f7e22080d50ca20fbc2db94f50fd649e408f83de87471664088854501c2029c213924b08820f0c313943703ca081426e83a282e70f240f283eb1551035622080d4822305cc07081110c2721342bf91e8822303842a285990e3a0794309811107d63c348648063103d04468b48f1502223bca309c5d7074708141f591691e2a3bcc1d18f008baf0154487417f975a02040bf82c9273a4d1c24d931682ff13042f88055248105ce070856303f2151412a8559084e02dc0bf81730c5a184c30d86190b2a256c10285d68c5b03840538427249611042ac93330ac607e40b982c909c6215414185b682e703842b181f90a8a09540bf84410ab24ccc0538427249602dc6fe8741040a16640b982c90c2a185c98b85d783fa13740f283eb15622a740818f851ef20e8c7ca4599819603820bfc55901c2029c213924b098205fc2c991d71781137627a84dc82e7110428e84e902e616fa0bfc0e1014e109c9258545016e05fc2c485990c2e07f4a754599898219d20bfc0e1040a15642a280b71bfa26a41f584eb007a05fc9fa87770e0207940c586f082ff05fc507454581ae03820e3c3ef2519038607081c7203103860e3801301c2427221bc2c92495038621b80e1016e036c07080810882071c063823b10f241ca070c1c701c2392221bc1c71c9103860e380b701c2363a12ac3ef0b3103860e3843700861104070820504aa15642e1933304ce02e48488423240615147e990a91dce42ac031831681c310dc0e380d1008602cc36286cb22ee464484885d707ae0384316913926ce3c8a316c2670172010c05986c50e52420c7738731215503862e18267017216640e38ffb1ffa1ca407090828baf010c05986c90d7e07949978ee68b33108c2208559266602ac2a2922f0b1e0ed41d880170c2a0f4428e82c8886f071c7248437016e071c6c74437886e071c8f887650d9e491c8394437838e03448e18ee6838f02dc0e38d73038e406c0e384371c5912ce219803907ce48649bb93870eea22c49df4437886e071c0099016890b1fb49a04437816e121406d8485086e071c05b83eb203a10bc9fa956b0eee07f43639341096607a43a283ef202912ce1bc9022890b10dc2208039038e158c0fc85c301a2121421783eb27ea20143bb87750ef2081436391770d7e4d042598ba129c64cba259c5590b864ccc7678eb9084615149014485838e407221bc1c707ce00e480e93f50eee1c9c1d684eb272611a4363891702aa10bc4029219040a1a847a89013117625043a8810e858f018c1f38039247a33dc91241c7816e071c6c891690d361664163842f096607941f581c7090a02dc21b8ef903fa1d2c8644437838e10da163c3eb085e0b1a2ccd1690d36071c21b873321c1071e05b859901b6071c34d8043090a11042b181f9016e15642e193330e7e364c1a88d8b084618b4102859325b6151432c85d705c51cfe0e38599016e34e20e3c599016e036c1f5869b0b32010c24284410ac607e42ac85c32666071c21786f106a24fd440280630eee08143638c0f1dc6108c90185451d75071e8b4869b0b32121438e8f0f084611042ac85c32666010c2b181f9038e303c05982052406151476241c7884611042ac85c3266607941f5856303f21b2436586c70d7e46443bb95330896003c1fc81c7040a487490186590a8a303476241c78b86010c2ac916f09d6480c2c782250cb2071c3ca471d87d62ec48f845998d3602dc39f871d01a210bc02183510b320f5c31f8d9b24c24ea46a545998b32361a38ec73f085e12145d6869b008611042b181f90ab20d4425983eb0e3a55ac402844b040a496c3bb86c7181e3d948378fcd00ba250445d80e708461514085875186ba50da39fc69b090a03443f0823b10f241da12ac2550fc11c5624484d88d371cfc24280b70e2a03440fe869b1c8a07941f5874b87de1d160408441175e2aa42d680c68e7f1c5439f91691be91cfe38a83eb0e2a4fd43bc86bf007a07949978de88e7b054ca694737896a05341504731829a1f1a394c423088215642e19333044a) (ReplayFast.packedGroup 6 0x16c0db4537973a04b68468263025906de3e281b68a1f0154994810f0046129429b42f184c64232018d1670061098e131871d1d21098e0aa8149201504b64b18a43147a29141898a3a821703948f940b7888201542e18223021604b405b84170e3218b2096c12d21060be40858aa500aa088c92a85c308820bc427581a5050e29dc42485b509a22e742c3826289a33a2489f8fab2492444217cc2f91d02054c70542f982aa053c7d142f1954a088c2c8850f0d061ba439940b784ce02e422085590b864ccc02a810b055e495c11185d300b604b48418cf5016e043424e816905e2212440142f184ce02e422085590b864ccc02a82af24ae088c2e9805b24021034178803482d352dc0b48e80821704b484184410b860154111810b04a64a7c3ea8a46821704b408580552106099c05c822308820be411185c31782184c26886e88c27088c2e18bc10df60c84268c4d102790be63ac8a468217015411184410ab2170c999810a85e3064c356412d8b8611040968253253e1f54178412d825a0c84178c12d0cb61ba402a925505f2036406882230b86184c0d28aa5050e08ec17883d72b350bc627582f1149628941978a588cb7170c02a82f90cb6088c13380b90882156499981a5082e174c157828704a210d2309c2f909d6015406c812d01a2088c92a85c30882196c374861304a64a7c3ea8a47210e151437c87290e7f0fac1f28da88e531acc7128fe108e63d02309c12d05f2196c02a80d901a211042ac85c32666088c92a83210c251bee58e8a29236a285a309c6e909d6099c05c8a47210e184c0f98195034e267c92b8849023e0f3c1eb85450df21acc7128c1b1e81184e37482870476151430993a48df336b47c48e6522e63f9232dc055088215642e1933304ce02e4111805b0216094c94f86892695042e02d82670172174c08542f9825a01542e182230b2246b422086f90dd21cfc394836d04a64a7c523865b144a28d453d8a4114e6296417c86fa8e7f1ba455286830e6707cc356472980aa170c1118591036611042e1827b25b24a7a37cc0550446170c2c884410baa1c6437c471d829a38aa38cc5c304a6270494f46f980aa11041118c590b86480420685592666099c05c85d30b311ab6507928914f5174e02d8023005e03944cf81b1055e0bbca5c91c88b33016c421843585de495c8f94335a93e384c0a98e9086630cc456b843516520cd459c40e181ce016c070437f86fe493c88e91171f2a0f1e217956a85e31514309933c82ff0f1c53b412d80aa088c13380b901b205fc2e984410d5a166400d802f0ab2170c99980eb133e06d40558cf50a060b24403923705e203bc92a91e509d62a94009859b027e1f542db8b9d211a04b42e6c3eb07ca36f2096c12d078f527c1bfce971ce634cc01f9412825b1b9c1e3812d14022a0c5378a8113a20dfc08c85cc825b1be41a48a5314aa297c09689fa8df3287c5158a1d025a27e2373ca6714360d2452846ad8446170c16b84170d0618b60d285908b3311042ac85c3266616622e9c05504ce02e422084d10ba5184e3bb87750d8e45dc87c800100c602c469144d18ab2170c9998223003600bc07580ef036206e49d581f3133e52e426845d380aa11042ac85c32666099c05c8599844633d43a18503011d0d3e51f834f14cd15167828f011d4e49246f6417f888215642e1933300aa33d40bf450f844616443a1868303e6318220bc5c304a60a1a198d1a515ad05fe073805b04ce02e4070c10b016f039c15b808f859204f202ac0550026427405b80551b1e0154070854502fe265c1989051204e3d6c2cc8ed32a1a018c02c808e866303840bf80550b32543402c833084ab0fa42e9408f811e40e20bfc055203203840538427249605fc31084170a8a47a44268055210602dc0df81fd0afe095222cc2d70e5505fe2a28599082e01546528559088203841ee80a7084e05fc925441780aa1664198d091044f17ec77340d589360f5202ac0e100aa265c06a80b70b32089c6be8d371a8e10cca8680590dce35e2113c59901aa038402a8997016e035ca86803700b2089ca5a8ed50a1640ea113c22706621d7c3bc8164844f0cc41f5827f241612e47a941c78cde165a02ac01301aa015480b41c38caa0c8a088c03f0971015602a80d5016e35ca02ac05501c221342ac844101c2089c2cc83dd040a015406a83eb038604449d2844d08663b5a0e1c0a7084e492c2b181f902fd04463be87750e4645dc80e811126ce3eda0bfd28123d103760a98e2508d2071a02ac0d52036037407080d501ae0fac0538427249612bc02a85d70385015606e80d50ac607e402a901507d600fc5e784731ea1015604080e1014e109c92584410ab201540bf845881bb038406a80d701ba40ec814803f0972032c76a40dd8b32038406a80d707d6029c213924b095e03740e1c331007e105c9fa81c30eee12e4393827e882f40ac25c8ed686633d5c8118ecf04fb00ec25c41c3a0da0cc47a940dd8b32038410280d501ae029c213924b00aa0fac228877d082e1c8c06e85f1022218ec80a83eb08a21dd48bb806321f2028c3bb87270efe1de41cc803f298a2f3c13e86ad038612e4276846b18da1f0a20bc3eb0eee1c9c942901482233b2c76681111db90cc60a98798822307a425d40d5816e038408880d50a1e0cc49148d8a8663)) (q (ReplayFast.packedGroup 6 0x158c06d882505d602043ac814f0dd200b4a79825500620c24523908d14b229ec34b92d914fd053e02a80b7104a1d6417584410ab24ccc0ec810b0fb604fc11d8257095e1d043258393040a09048f5814f07ae0a6415c833505f211443bb877d0d8e1c8c25d817311ba380c0a98e5a86a712dc72c42b994b2292c1968a40829f0ae41a980eb05f20f941f58d25029e353a1a9c299069f2cac1a18b48853341b491582988573298c075812d05721a041f48a57071a367a15cca5907ca0fac1c68d9a81d71cfc841402d815216341df87ca8033007c2208055005a160c2c081b3238a192400c802b036900b602a876708821564999801f021602dc02a8cf501b635ac3ac802d0dd203ac2c681b3154a1ab214cc451210503ae05b80db003e02a4220855913ca015467a93331ad61d641e1802d827e04ec25f864b053219cc23a401f803e0154085802d01d61d9403d80510572064c04d91d10fd6047401a42fb869e28b41348a0681d702ac085802d154a1aec220801f00f6196c02a920f016e1dfc15c83090326026c15e82fb278a1fac30e836d0b5a16ac0758ae506920e9c1a9834716ba1a4c5b343a7a10641b42449087085e113c3be87750f2e1dbc39c874b074e2d7434f86938a762d321d3c7490d260e9a3a5c4d913d62d5425880fd1f110e9e4f48b5b16a603f41d38f848e932d2c3a4473984d61ce4588869716291ce696f869516251b9e13587490d2e2c221a4c65d069e41b41a48a810d2e2a0a32eca5f14ba1a4c52d434f84d628dc34c8a3881d7423438c83351442289c29d86e6805b03ac00f80cd00aa1aec043844100f6196c907876501364f143f585150b5a16ac249919d070e0c9c2ed880100590d168468719068a1f2c4564345868a2142016c10b0fd6126408e81d90dd202dc02a802d06061f2c572874b0cba0d3a016c177211a1c6401683450f961ce450c434590620d1441b40eb803e015435d84410eca026c9e285ad0b5603aa15bc2b7167a2c6419f8b2c8f33420c83690870f2709dc217870a81d70144075943729ce06e2075c0ab010e110403d865b0b0a1f2c925813901d61e361c3919c8ecb01ec02a805125e10b2e1658b1e8d7701542c8801f00f6014435d801f00aa1644028807b0ab2163c4328409081a042c28787650eff015400f876780a25012287c44100f6196c2ac93b5027a11d48ce850f027d1d963e5809b023a1faa3b0ca59141e09b451a47338faa4f8c19046bb833a4bc200fc0b701b6044c00f43bf877e0622189ca29142e289c1898a188227020422080c70b5a137200fc055016e036c04080a9021615642c785910812044c552801f033a020422080c70d762e743ea85b5027e04741ea46bba11a0cd435644b78d76431a165c9e31516237c5a3412d8b9a523c88841138ab2163c21184090b22015405b80db010202a408584410ac6031cab482cb0f96044c25b8321023a04b41ea85d38b6a2e7225bc5590b1e108c204805502ee04fc07787d50d362e742ed908d090e0cd41aac02d14820d5430189cb096e296a016ca4514d62a0401689d086ab0d14520433394ce536452842cb88ea04f412a80810e3a47cca88830f0956550a15bca6714920ce451f425583f20bd45e58c5b186a420c12a8d00855f258c51d8a45066628f2153d0830e7e298a085c10b0ba6015415782b708820d542c18581238a192401582cb0b0211048e28649005202a4326864700aa178c04382af016e0a9c06d93c506de16b421ac38708691c761ea849f07a10d5602a810b010e1c74220807b0cb6033490785d313060adc05b8cf506aa1ccc220807b01e60fcca0493c50fd6076428a85ad0b5612643a5875b0ec22b9432e8353068e2d7429d8b668cbb1d8c32e90728ec70e341068a571c8919761f28ef3219619747ed476184c61c644e48a1d13f2519c513475b8dce0bc45728353068e2d323a5d08320da42348438ae5085e113c3be86ab0e960f9483f4751a10e420c1f28f010cba3f823a5c5470e921a5c3498b4c8e932c2c1358b4e8e8728bc1358a508e6701540ce94088e3b02dc06d805502162eb40408441018e35ac2d6825701aa21b238cc9f11ca50a5639986c70eee0a5479a85171e5d174e02a805b0e3253342ac889702164ca401781b90b0a2794310871d0ba6110404d93c50b5a16ac1c34733816a3a5c28b8e908e3b502438c45d380aa1c642ac80b707ba174a38cc0b70216036c22080810fc216b4a3f83d48907120c08746b180b602ac07388431d3d196e317874887bb11045d683dc8c5b14ec5ac450f863e1a6a06ac08101aa2eba19dd4f504b616f2197c341065e2c6a085c4410ab24ccc02a8cf50a1e0a4c15b810b10aa14546b58599241e01ec31680e701d217cc34485bd0702260ca0481d9033a026c3f584890cb6184c5c6842f089e1df4355833b07ca1ac437dd07f029205547f7433b81122ba45a48b3b151a2e04095854706761a5c404465b94c629ec29d8a728c5b015428785590b3201ec02d94090326067401a840d0b2516660858d6b016e036a085c0550a1e11042ac93330b32042ca04461382d2420a085c2af0526495c085919c8b33015428782af052602dc06d85238882156499980550b320394177926d0a4616ea2ccc0a90b3100c617580310401174e02d81b703e207dc2e98ba305dd174e03d810a836f) (ReplayFast.packedGroup 6 0x39b208ac02d022615644f281890229071e02a8019045633d42ac80ab277a492c1ee84bf0982007c16493ab038d007e115829705aa0b8400f82012765095e4c1872b06ca0b5c32a83288227015400c802d19ea11042ac82670b8649544059201259202e499993ab09d6140c14482992a1a12440898029083a008416d811b825a0cd2089ccf5088215642e193332402140c14c880b27564b24115924b2a8a119408983c90fc6200c20b941c822711042ac85c326664eac248828904561fac01281130b7a094c197832905560d8a089c22b25b220bc35c8416805b015400c822b04ae19bc2c383370b02044c211842708120cac0bb8563005a4b644178d6b070a036c133813f023604b4149831506fe0b7c2fc8a59139a0b0c8ee830485bf28dc5268a2713fe296c4e783771012394c85f8ef122e63dda08dc01904ae19bc22085590b024ccc336805519ea00b496c82df0be608ac20484270846161c19b882f1ad60e1406d8491027e50b40ec826708a6215428a836d0cfa1964089832b02ee004c1a085cf065a046c1a1c9b1043b03b47ea8ec300c6354a08dc56308a21ddc3be86ab0f2e151c34e8633071e1d4c3aa878b0e220d0c10e8af3150e046c24743438d8e158c10c933e8683099c53d89fd14b227345368633071e045c3c3848e867339cc88b956b1f290cb61eb87eb00c20f94076c9b11faa3b0c0228fa51e8a0c5c7d1402d8882156412b8581266600642c3866d0cde044c213840900aa08ac67a94f501da007c2f98491065a0bac412839325ca0f3c252802d08cd0cb62048c6112a20cb219bc983100206ca076c55904ae160422085bd29ea4ccc00c85870cda19bc204805519ea099c33482530172495c17785f3092a03b4196c3cf094a119a12bc2570b86109c01843159f6238ac7ea8f4e83972094175820122ce072c2e042939d12400c7d58dd1228a45cc79442578ab2006402a822b0812109c21181130b2213ac19682ab062a110499994f50b7a0a4c4c18b9d04ae3ec41b484d107020bbc9da85cf1ae215d480643358596173c7d881591c5649247a7431f863e015212bcb9d04ad0cbe22082532972495c08f83ce865b015400c831f84560daa17ad257250e0bba16dc47b08cd044e02a8019056208ac1b5801900aa0ac411585870ba9006600c924d00a902de21784e0813f0cbc5a4404d95b22b1c1968ad28033027c03d805500a2006402681a525e1013616d809f00aa014400c8503016e33d4026857d02261ba4220805105ea33d4281857d022615ec03d83f3278a1fac04e85ab023a065401a830306890bd69eb9404809b0b6c220809f00f6196c02a80510032141427580130ab20fcc3f5809d092612440d0804d233a4eac9eb86890b7a0e04523908d173a161c0108648809b158c0fc95a5009a0bd4680952b200d0b6e16d809f00aa00640d2940885b7027c08784a50a91044e220807b0cb602ac8ec8298813f027c08942cb86fe134212bc4d10b9a0dfa0d6c01b1fd1044e0d680550032140c05b84410ab2158c06d80a9010235ac2cc801f02261ccc3748257154a0af440182db01e217a4232880706261c643478b9c84af166402a80b7003206b406d801f02261ba42ac84410e6602a42828a4701d6298c12b85870786201a12bc0db0102110484684ab09ba174c0634113815211042ac93330a0633d4164813f100e4ed409e87d50226006c0178257154a2e740a787191449095e0d8830d173a053c38c88ad211906b62ac844100aa33d400c85032666162c2b184eb0a0a081412b82990e6616240d681ab033202dc06d80a90102062401a84650986194416580f105b61cac29b42cb816e036c2ac84410032162c0c48055033202a40d68081006a119467a85032666158c2758505040a095c14c84c30ca253d46b581ab0342148c436849d061d0a66055843684af07e417a8bf117960fa491e425585f2420a0a7c3352119044e34d8653063e53d42f5410b966e2c9419c8b62805b006ca1f401f8ac6545c0fc82f517e22f2c61a95611a010066016801f0b0211042c180550032027c028810b03ee1a0c0dc802b0c9219d42fa91eb0ab22794257807b01361fac24493c50b5616b4907808910f6076432c80b702ee044c0a7833505f209541a6834706b62c7c29d8b2684ab09541f28173071a272c4ea8ac528862a1212acac706862b620a7d08320da4234843842f09b6113c3ba876f09b2053c12a83e515a9095637382ca829f1e6434b8acb15de237c4ec41138226053c38c876304aa095c85490911cb2462c7be425787ca432c14590c884ab28fc1a08a50829f2884513853b1435044e84190870516421204fc0b70063044c06d402d8032007c016809b006201ec3f5848900aa014408581f70d06483c220855903b202dc04f86e90156476428784af0e82192c102869b029e0cd417c834f07ca05cc1c68b37066e2c920b9d0c902aa39520a7d08320da421c217844f0efa1dd4391876f04e20ebc26c409f80aa014408581f70d0601ec907809f0e82317428791ad148e1d44531409f80aa1fac43d810b029e047404f87ca829f21ec02a858d0fd61224220855901561f2c4f28649027212bc8f582b92106421c52c84db139a29ec52087e514d100c603d809b0fd611049e2805503ee1fe46b59314805b007c00c887b021602dc22080550ab2))) (q (q (ReplayFast.packedGroup 6 0x1d203bd0d11cae43141568ef480eb006402a807d05aa004c03a8259019a01da12cc505019308142bf8b9d00fd01de03b8055003214142758013019206941b58269159a0cca064c013003213ac02a850505aa01dc161807d00ea140c27e80c904d21d6c1648828835339fc4f882588193015403e801905aa01d4064819b002613ac28280770586140c27e80510ab2071c9d9818515ca0da4413809d26460e0404780610f4a170421580af14a2299c34c8a64815f173c0769349126602bc7044185a25e39fc88392491f4101de02a801905aa01f403a805100ee15fc0d085f7013901de009801900aa141416a807d00ea140c27e8185012e06940ca81a9032e014457283030fc60dac15384ad08be479403b919d06220cc4566838106910c46aad90ec854f118c159418589d603240cd81a900a2209c04e808f0f4a06140a4ca110c260f947338feb029243b20c2d3b306d20c4450881850b9d06a667f8ce0832f2f5489540c980a206c4012809c818b1564202857d13bd01d62818051239e260c9eb872b05b20b5c04e802500ea06c42bf883280ff44ac73f91070dd644d203ec01900fa015409b83f680fb015403e80c905aa065c0d4807f033a2a9c2d5932080ff01542ac847701b611140548019054e01fc0629375104a0a0c34785850bce54da153c0550456081441780db088a006417a8013054d06a60cb862b05aa01542ac80c908ee036c222807d0b2216ac2d881a9154e209418492648353111497280c6832f0b5402a8559019211dc06d8445015225fc03e801905ea004c18d8341068a0c8410281a9032e0964a9e858503120d1c23484ad08c20aca1a3c34706960d3499c8d2703d2395a1a6cdb103d243121a3ce63267243b21a2c30903950c862c88055088a006419043418636015416a8559019211dc06d844500fa006411582ab0b22072c190c951063f031c8d08aa686370b5402a8559019211dc06d897f00320bd4009831f0642081418d82b70647420c73190870dd643b2153c0db018e0adc11d82a686430c7c02a82d5019225fc03e8019002650dc0d9882505d60c84198908086430c8419189410bd2176c197c49728e501f600c805500fa0fdc196c4a90d1901f616a80550ab2032423b80db130601f4196832f12d50cb602a832d0ab211dc06d8445003206242c283410bb617744aa868e86830154196855908ee036c0c48585040a260c417952f088a006417a80130e560b6416b868f0bce14a42dd823b29560a9a196c983066e06cc2ed88250d1d0966895912f1cfe44d48468155085e1ffa03ec55905aa0154064847701b611141a2832d130608ac00c831b00fa16140c482590bbe176c1a084c2868b0c340e5434188ea04ea153ce6320da21646d5425985aa01542ac80c908ee036c222832d130608ac00c831b00fa20049ba8259288e4684063425990020b5402a8559019211dc06d8445065a260c1158019063601f42c2818912fe18a417a80130592129c9b882b71fc643dc87694651f0d01f602a855908ee036c222897f0c52006417a858f0b6e53d42de84090a52207412c807d08ea050437482b7054d0c6e115831b0b0a062432a8323065f20949ba9568865b260c19b81b30c6e072a18dc4450ab216442db94f5045614a42f3869a85eb0f5c4bf8c168193015492680c884af0aac1b240c98032015427e82d501b603242be81890a06004c2758505182e0b0c164857f04ae0fdc17a82690eb619449d5830588c2117425642f58ab2006402a84fd05aa036c064857d0312140c00984eb0a0a305c16182c905ea15fc1b442f5888a20bc32a832905ca0964a9642c397de3384679811319f1032600c82d50ab2036c05484450192277c141858b003215643a389df105e004c02a850507ee305c16142df86ca0cc4134425780aa493416a82df0afe15f402a85030c5200642828c1709fa13ac00980db03120b2412b8621052e09a216fc0550ab20b7c213822d0b290b7e00c91cf0ab20b7c2c5851101b50b7e02a89830032141460b84eb002615643a389df105e0a5c16f42d581b20b52170d0831cc6421c87680452ab6504a16ac05524aa006411185c30e8e15642c889df2592109c00982d485bf0d9413442d5982e0fdc41782c389d60da4a5582688567047c24b429793060cc2134d0831cc6421c8768113808a504a00fc01f022621fc1358882822709bc13688aa803f22cc4448269119d006600f8055058607dc028801904560a5c62e944b088201ec32d8cf505aa1c741f982990fd6126424881130b5a16ac1c3831b0be60acc337861e85b70c6409f42d5803e015416181f7003208ac4c188a706d50b0e02a8767003d0a6603d865b07e60bd214bc055003208ac220801f00f6196c02883f30fd602742498491294206948ce8c112755071e0fb82ab061d044e2ac93330b2219bc5d54049863a1332018c03f0092011468c402d88820dbc1e682f4803f015400c822b005a1564089924d003e00c42c9411ba2163e3c7348fed22e63c2a08ac2931e1a3e446da8fef22e639aa00fc055003208ac0168137249a044c0e384eb003e045408d8fff280e19542f8401f80aa140c00c8113045600b4926801f038e33d42208559052e19b42bd80212666492c2f9846501b602046b5880328390a5e02a8019045600b4926811300624b6a149cdb7122e) (ReplayFast.packedGroup 6 0x2a422286490481042e04f80e98782036a04fc4272a9101f6026801900fa027c06683f72641027e03e8077009a006402a801301b6027c102822b00fe0c8c0cd838d08e22d6204fc0510ab2481c2c98c6112a21034a2581d10b7d01f603b804d0ac6004c00c82b7003e01544c188a70c1606cc23a937505b20b5c14e82050b1a4b6403f802100fa1114324867480fb006402a825b0b724d140e84077809a01542e19255044606cc4c18019050e036412883f703a5013600c804d00aa06942b18013056e007c0d580d300ee1624281850509d619d4170864d148d01de00980190ac60adc00f857b0b0e0bec02a81ab01a6013428284eb0cda027c03e810b01d24ffca03807681d3158c15b84eb0a0a027c9d584cd01d201da085c013003201542828035806a423a03ec57b0ab24b6403e841513bd027e6708cff058501f603e93aa809b156402a80190ac6004c15b801f0af6013404f81ab0b0e0bec08583d705aa034c2bd85890a0a13ac13481a900f2259c0cd42d58b12140c28284fd09d6158c15b866d01a6071c2f782c300ee0b2426693b527fe0504177835d270901de03b80490b9e3f5402294c51f2d042e2ac80190ac6004c15b801f0af6013404f82d50ab2015400c856300260adc00f82890af6013404f81ab1532042a0d5c0550032158c00982b7003e15ec026858703560bee2ac8445031215444ef42d585ca074a0d5d24d01b5027e45391cf05b20b5c96c831a809b03640d58019009a0c9402a856300260adc00f857b0a06203404f41ab80aa01340d285630026006415b801f0b1206ac129c82f06c506ae2b1801300320adc00f804d064a15ec04fc27b0b710136009801900aa141406b82f507ee158c15b801f0af616242758559050e094c12892d903a6277c4c18411082a06ac3ac82e1013e01320d5c0550ac6004c00c82b7003e0a242c48983036200940d6850507ee15ec54c85030cda129c25081aa856f07e467842af83ee458c3f742ad80a207449af888684af088c06d41aba8f649c20b4c6e9055d042e0e982d9264501f602881f7032a0d648ce407780ee493c88091031f1a23d49d440779cf239d46f886b31c3d00d61f2909c803f01f4069807d019a0b5401a801f00fa0f0403b40739cae01cc8694077802600641028055045601fc12b819b071a01dc417810b056e16ac17d82ad05ce22ec0d5897302d232c473b8e1f085e1cda17dc2af033a282a15bcb6314b20cfc59b419ba1a2395c86292c31021042e4c184a70956043c15b82af03360f9412a4077802600641028055045601fc2ac810b0b0a01dc12b838d052e19741738e47035705540d5912285cf399c0aa9102855b095c0cd825511ea204473b81531c110a5e1c6863104b2076425d87210e461e043be869f0cca448c0b2910284b3260c2558c6a84af43b48418e63035723d4408419ba2063e340a990ec821715642c78b9d080a16dc19d94f50a520b5c2ee872a806b01f40668034815f02bc04c41098212012673b8e09028e387a01ac01f0ab2165c211859100aa01f416a80190026012441785ab288e00d2084cfd51ed502be3c18f7a806b50dc8e880510ac602bc04d809701e2260c0c98035054e0da403c84ad027e0c4c08486e881e30cc4a9790ed2106398c78180790d8502bea25943700a2158c0d98c6113060da403c8b8b094a050431a83128133434472b90c525860114a1540498026015400c82d5003e15642cb8423009201d68978e7f220e44d40cb81a90962462c1838fa0809301f416a805500a2007ca258075284600640098559013202bc2ee85290b8203c41c0804881e3512c12d40af95ca01542ac85970032004c057807980f24202057c0970136108c8e88051060e02bc0c980c5806a0a9c53884ac815f230c2c84099802600642ac85970846508c02a8983066e06e430784e5137a170412d8381066254bc8768e6321ee421cabd8f8680eb1564a1191d10032015400981b318c225444c181d10b82096c1c090a700932b9403c83692101007e02a850509fa0b5400c80130ab2012400f8205045606ac2c5857f00ea02a42228955050501d627582e100fe20bc03b838d0215007e03e80cd05aa004c02a801909d614142818049105e01d431584fd00fa156412b82df034a007c04c80af25b60ab42d7824d050616a440182e70d120b2423285f101e102be02a801300321414275882f0a0601d42b1857d06d209a403c8abb062501e60579070803f015400980190a0a13ac024882f05aa01f4281807504ae0b7c0d284fd0ab201e496d80770b62007c0cd85a880f3015427e8051013a01e43d280c484af0154281850509fa014400c801307ae065c0cd8257034a54bc198831084af027412680790f4a03142d492da833718ac32880c9860a17ca062c559080a15f42df407593061cac14b825706220b7a024c0550a0a00640098259019201f406685590026006416a80550a0a0314156807704b213ac03a83d700fa026c04c850309fa0c0c572849f094a0c3c0cd8803009209a4057c20d1c8d012696d8013003213ac02a85050586140c27e855927660da41908421085616cc17d80490b9e02bc00094c51cea3f547cb43218caa11942f9430f85864e140d6830f05be0dac087808f237a1ba41c082fa855b44ac73f9107055a3c8218dc9df0b72111412d42598956)) (q (ReplayFast.packedGroup 6 0xe0c0e5405581c2021408080db0362004c2c893c30a0613f4282856303a21a441c182d701e20af441f805500e2184c53b405580aa0f5c0a441d383a60b82078c563066203c40e9c0712105074607080850202036c0d881cb973a06d62b190a700e242c2080c5910a0a03641fb8c170362004c9e184eb14f207640ea810107060b7c1988015210504065ce810083631644281801327ae1cac16c82d7035616449eb898301b601440d881af804a12ac04e41ab84ca0a1a070d24d010a0384314862b173a307c6038d111a1e3454846843302aa50ac28b804508d21a3467640e1810a004c070822304be06ac0d7876703e207dc0ce819f002606d4907817701364f1446385ed0bba179c3458b9d211a0a640e5810f029e0d520e5c48703920c9c1c341af81c206bc0d541b5835e067c3b3880107e6177446393c4835f01440d094048357095c07041a98d221a2c16b85db0e55069e196897e8347128425583ce833f10142094185829e0b2a070c0130e8e164427e80e10ece231c26440e181b6164428184fd0a0a13ac5e08747010a004c06c80e103b2231c40081d502022e741c183312106421c075871d027e008c99485450dd21ca437c41018b2213ac5e0908d025a2b341658941216205fc9278d33020237ea0bfcf15223a1acc7fa40e18b22140c27e8bc1010a004c143868525d6038416b83810e562e748468331057a53540c240e18026164427e828725d61a1406c85030a0a13ac042819f173a42340bf84fd01c206161788a7682ff04b40bf84d0810b08ac2c883950456493404281a301b6004c2c885030a0a13ac2b181a705ae1cac3cf8185275e2e720d3c22b249a02140d180db0b22141427580130ac61a440d38b9d0bde06160c2807109a1069e11585910a061cac185836a834708ac2c880132786140c2828bcd01b20fdc0d1839514f250b40cfd4890e5502169268085045616442828747079a196c03d83d7249a036c3158629179a2e746038c4919da48646884085834e021411585910a06157420f84fd0e8e004c5e681a3033e0daca1681af05564bac132925707aa118c4214085810a069e1158591072a1d9c06d408584562f3406c8085034716440d1828727be0daa0d1c38106d102161158595081a164428184fd0a0a13ac5e087470026067c042942c833f06540f988c7133e069c08f8a32810b1a4413292eb05b202141e8872b14660f5c5ce8491066a195c2f94193882255120c4c0ad0ba105be35b85568253084c45c410b80360a9a080c3e717c103de22184dc81d310b447a40c987ea075a062c0ab0ac102be21d85d88153028c963409f85224ad203fc563160901f61f28b8680ef0bf41b9407581461dca026c2ed0099015603a8055211d01d647a9125087a3c5a02ac0791c8e4cfc40786c5224a3c5c7fb86130f8d0136174825b01ed01268438e25210500ae0aa8794803f179c8e24019a2b6147c27281b504560a3a009c055249a0154015897f0d1a495421185630026006415b801f00ee012411591eb0c960624118404980aa00ac92a8077009a03a43d4844500aa49542b1801300320adc00f8559104a040496c82dd039500ae2b1801300320adc00f8077009a01542ac807d0056081411585830b1a067c02480cd0a5d012603f832310f6036c0cd838d16b22d8429d809b169100ae03e85630026006415b801f00ee015401590a7009201e4066887b05ea0fdc4128aeb15b24b6434b8aec809300ac06685630026006415b801f0cda19bc03e80550056111403b887b009a15641fb82eb104a4b640e5834505ba4b9402485810312031c8d094470191012600c83f700aa158c00982b7003e19bc43d85590b6e1abc09485ed065d00ae03e85630026006415b801f00ee21ec02680db005601e403f832303360e345718add0a76026c56c402b8ac6004c00c82b7003e00ac02a807703260ac4337807d01b6014443d804d00ea008401ac09701360312015c5630026006415b801f00aa01dc03e809f01b6014443d804d037200bc2728307005610ac20885b3013604f40578049021200d43a140499446173c024933f1faa1b1ca388f968057156400980550032158c15b801f00fa027c2c080db009a01440dc84e5005600bc972842104a6006402a8559055a17041c08362813f01f403b804d0ac6004c00c82b7003e01542ac92070b26103406d805103e2027c05486170cea179c32385290b6d02a602a80770326004c00c8563056e007c03e80db03e2014443d85590cde0ac42df86af0bda0acc243809b0959027e9038559037213942df407d803201dc02a81f507ee0134900840d0b86088c903856300260adc00f887b0ab21e7427286af0bda17742f386750252121c03e84ad03460aca03ec27b04a616f203bc055026e004c02a80190ac60adc00f804d00fa160c0d9898300ee015c0b78c6112a2029ca3d80d307ee2e2a03bc077009a01f402a84450ac6004c00c82b7003e160c0d9898312a203341fb831e80ef015402685630026006415b801f00fa160c0d9898300ee036c02881b509ca027c03c807f06462bd4054838d033502a656f85331525027e02a80190ac6004c15b801f00fa160c026807701b601440da84e50366260c630884106ba04ec0848a0a80fb013402a8559013e01f403b804d0ac6004c00c82b7003e01542ac84230216) (q (ReplayFast.packedGroup 6 0x7c12f8051012a223c0a4809903ee026c04b868302d215e42c681910f961494256862f023a047c159879d233a0f2c1c38139084105a600981b90a261e7204cc0130292008402880988293004c1ba91d70c9a192c09f86e90201025608a801300aa046c010801f00a208ac337866d038e02540f8809b012e00d424587410292050e101879c806b026c0f887a900a213f49048195006a0f4c3179428812b08ac08a8013012a046c02894052a02456c08a80510456004ca02950100aa050c1eb8a788287014411580132a020dd416a8015215e4a0c5cb8f2482835014223411b80aa182c08a8051002621eca028021088e046c33a864b01e31924403858d066d025608a801f00aa0504009837501e21ea4010906d00a202540a181f701361a0c0b4820506a6040401283e502e505a63a081b9148e00bc09e91ac828701440098099a80a111c00c40958f5241b4028858923ae02543268099148e0694a0240f18c1619d43258051002621ec0d394050042111c0788807040a0cda0a0c0550236008408a81c700aa19b4337822b00a2007c009814128961d0490381430136025c0a4852b0f3905260cb8149079e0474a3d41438456481c0289405003105063d48051002613f404a8099280a0fcc46383d30c5e2aba04cd0d301321cbc72b4095802a431c7be90d9012a396208dc0550456045402888a710f606bc9e94115803e036a089c64d06ba19d2076c039008a36ca042c0850f2a0fe4a154085807201146d489390c7a36ea012cb4916fa1a5c5c0401f826e02140128055211a088c00980d9038604b485880ed0e82050400f81d902264b4c3bb86c71b32046ca6a82630229046e0a78114803f06cc00f811a828319348d691c5036625040ec814f02264b4c3bb86c71b32045648b8e5281db42c4096908d09d6475c0c2864d0c965354131817f298a00fc6cc4085804a088c06c812d00aa004c0e190b1010a03b40ec811308624b4c3bc8d990d7e0c1c19c8031265e3cd46fd8eb7078e3cba089ce9d1e7244846f08045277d03b63a08841036631841ae8141062a1ab2042c66d051213ac11180d9010a072c21883390062315a042ce9d22a2044c89040258446004c02a80d9038600941fb8085050e080c3ce811501d900960098055044600940768741240e0dd40e181010286471433a81b325ca1774463871c8287178c2f3864d027e1ba462c811b03de09ec463843500461c7208dc28725d6456a041c13f01062e32076c01306ea088c0e1802101b213ac2c391d70c9a192c324842b01da420c1118013148e04fc0ea8613050e465c53b40ed889e1ddc3938101027e2e3404183e508320eb401f8d1e8107020c33f8b65168a137c5484083974a39c2012c01300aa0dd411181c30cde19b40a181150cd2164c3a09207060e156c08d81ef0292009403090910202065c076402580260154337866d0446045490383750386050c2c9855b023607bc0a4827b060e19a406c80830049046e14389510305009611192070e8219b43378169004a07bc0a4411580aa19b4337801306ea088c0e180d90cb213ac14484fd0396045408d81010686074c6818c3924922fca08dc4fd19ca36cc0e9811a822b13ac08a80310d410456966844f0eee1b1c3c8811483970ac47ff9329021e5334194845f05d24eaa08ac4fd022a072c0e9c4cd011d072e6738beb275230ba0d6c13d027e0d740d641c390f65394453414380aa19bc11180d900260dd420284090b0e19a419b814321220c1c0e181ef032e0d0c08041c38062196462193250d5a08741e24197a76a065c1ae813e832f4b941b1865b28a1050e02a822301b2004c0cb866f0b0e0cdc3348409080a0dd40e181d903de09ec18381b1089e1ddc39380830cb6072c080803103a605640eb81431c95075e6aa850b1d5d074e01881d11a3e0f9c9df920b1bc507467ea814b1e79072e09f813d276a0d7418c801b235d020e0d8844f0ef21afc018808325ca0d741c382ef079a0f5c6298bbc8387088c337858708161024202866d00261964143884112a208ec0188c430306511c28a81b1089e066c3be87b70b4e19fc8598e4d27523dc20d8c3f912de21748c58af88337113c3bb879103363a3c7088e951c52051c96b419ba8563f540cccfaf02963d320c1d2eb0305065e3378587066e1024202801306ea4b3401281970a261c720cbc44f0eee1e443638587081219648ba8197027e04520cbc65906ba06e400d844f0eee04f43638791022b173c14992d7022905262938182804b008c01292e522ea0d740a081488307196ca1483d482d3210462181498b9e040653d823f14b103c68368353002a434c8628e57185a4352070d0a7002a42c2042c27b050901c600a8e7f220e44d40cb811280ab493402a822301c2004c03886910c9e1a2c17282d70bb61944295872b01b6004c22381b50e5a10842c5915b01361e72038c0550446036c07081cb00aa088c06d801304be08140708447010a158c4c181a7036a03c408082031002026c307814902d201c4250810f05f2298c1ed81ed146105a60a482970335052684180150645040612c80da81e3069c4c186290446004c2b184eb0332162c2bb84fd0a0606849e181d303061cac12682d70842070c16484a710da05a202ac0e1010a040406d81b10b22141427580130ac6074c02a81d50662) (ReplayFast.packedGroup 6 0x41da036d11b21d241947998433089e1de406986bf1bb60f9c998405580aa19fc01a856303f2006400f801300da0244041867f085e113c3be87971dc24f547744083884e08bc0418a9515fe09ac5b240918cfe10bc12180830122113c3be87750f2e45dc8e39445012a4f540698d7c812b034c6bb4091848619fc217809104e64e943ba80d322ee471c6d44091a07640c49d2877b27a9020e213822f132e2a5457f8b0f0e122d940c7826f158101b600f8edf003e158c0fc8019006a0154808842f002601b422787750ede4c3444d842f089e1ddc393877900960e6405183e700c64b049c99349277e02440af815d03c6076c0bc86a71922115c04f406d885e4e943ba917701a6366c03180e280ab00d42b181f90032007c00980551e2648a476d405580aa32e4217806d2132113c3be8723010602541c6820704ee077c4504095a1fa337c1d180d31b5d020e217844f0eee1c9c3c883990146265c06980831ab6375ca42845b0d4a529c275814480db028c820905f07324e9435287770eea152c3c8872700da40d4332873129a6529c7e4815308d24c5c7b0406d884e08bc4cb85931ec213ac22d40559972433c77f902f01a6025201ac56303f2006400f8013006a0154218901d00da3bec9808df480db41dc3c28e4c80ab43a48328e950f0a3cca01ac055245200d202ac56303f20064764801f0ac607e400c803500aa10bc00980db0166090c227877d0eea1edc8bb876f01864624922800100da38b40ae80b317c61894121867f085e04c487d8205041a565c9d480e101ca0e0c9d788bb1f7503964fb828116c9038600a842f27523d641f980ae816710bc8148e2f09620114a15918b002a052c7a9902503923ee202ac0132452015204acccf21ca0e8c6d34083814610bc1cc83e700c64ddc40f80911f05015665c842f1c7a417c76d8c8b096601149d48d83002a50ac7b0904d029607247e440358026158c0fc8019259a113c3bb86c7202a007c45f8e44803f035c00f402b81de023a00fc0d904ce02e400f801900aa420c01a91091cd2442c33284b101da00aa02ac05504ce02e400c801301061a4434582e5234e179ca0f852722b5020e02a826701720064009801f0202020ca3083e508a21ddc3638e2d267e04a48094083a59a113c3bb87790d8e1e4435f80830166010ca08809501d636a49978f008167134c8b48d24812b50440f28da8810740c481e903b107238c202ac0130352099c05c801f0106015430588a710f619d416c82d70bce149c0d5887b0b1212acac3405589560f9402a40838026099c05c801903524b3422787770d8e007c9ed9015012a182c43d81c30cea1624326864b010653aa04ac1a90956015407594111c89007e00c80d9003e424401acd8f044e406200fc019003e00d4009837501b219b433780950166036400983e5004a11441fb849f0eee1de439386bf244235cc112866d0cde00fc1d684eb240e1d0409f8941027a0c6401180ef07aa196c2f9852104ca0a1c0ec932f04fe3b52059d0151b1602668b48ee2812b004c0808095044a0f94012845107ee1ddc39392210132469c1948363061207fc0e781cd0e3a10ac90384eb2692106401f8d1c81330a1c038823b29ae4f941b182bf01e6026469b8d7f279e357204cc3e5007e0774a62853d173627cc5a08a8f16c2188c146811705010256966844f0eee1b1c80a809522d23c346f7814b1d7d02566928db51aca010c60740719546559c5604035844a007c00981c2803f004c00f8427045e00d200fc013003e01c400c809500262e7439680db0d22193c345805305ca0b5c32881fb028248ba04ac0db00a6129c25593f880e3108c1128035952a00d202acb7f16921a545c0401f8032007c0098055173a1a4434582e505ae179ca0f852703f6456a00fc0130032015400f825f040a260c0d48071094e12ac2508b85021e0d9c04c81ed012a13e489e84731f5102564c1810f0032004c00a809503624f5c04b844f033e068c3bb86010d8e04840594099961a2c3c34a8b06812b209c4c1810f0c5200640098015012a04f42088409083612fc2c7860d018a1d34300844f02424ab204ac983021e02640cf8095021201ec0d14095a9d6025204cd41f0c1a1164194407181b6015600982250b22507c3458035973a007e4c1836a8033493400f8019022a015401a807101ca026438c94fd036a42c40e483f3281203840ce810f05e211a414a40e195d22bdc29d8afa81331c6407981770b1206d4a048afb034a14b4564407180a2026201ac055003e045400c8035029e223c02881770f5206d4292940503ee1a0c04a403580aa045400f801901ca00d411592070456512c07281c70cde004c12f805106ea03841f98299278e06e40898386806b014400984eb0a0a13440389405006a0694326866d211a053c15c40358a060144a0283f3006a502c20a93c481cb014443d9405036902564e689fd14d2237c520401980aa004c1ba8115012a014404c80f10042007c12f801903ee07c404d80970fe646b407283870236481c14c8142823723c4157810f0bc647aa072c09700260dd401080510132475c3f185e301ca1e3200cc01301e200840289409088e00642c3864923ad03c630586750042192c305801310f6502422380f0813308ac33681cb060d025608a801300aa0dd408d87a90042))))) (q (q (q (ReplayFast.packedGroup 6 0x35220d5c22900ae0ac462581b909d615d46cc4183a74a10bc3bb87270cd645846c44115822a067c85f80cf03fa14342778ab50aea060a08ac19f217e033c08a80152452405a0cfc0cf21221c1c0cf8ee680eb0e6403a91c6833f0644ab88d8e8323034c02ac19100aa033c85f819f0356005473341ab885e084400a910309624e949d4930125ee05243bb8f8d206e00dc87686c70562533405a814b1fd5067e0c8805517a205fa0c8ce490322015465f4191819e424208ac3f30187143427783e516e5015672980c317a20152061c0cf1c8a030c02a90bf019e04540a7c42f2602410a08ad09300070844050842f09624e949d492f70eee002400186c7263a152c9e880b50296033408a8f9321e633147f941158eea1dbc03d842f08823b8c3eb823b0b7a19f42a184d881874e640678e45217e0154067842f25ee00e46c540559d1242fc0678191029e4244383913f09de044c99f86cd0f5e49dc39d84690d520f5c362839900f612c4061804f281e02740cf80550229067e1b781fb0612043a061c11309de1bba054c0c30151053e06790bf21221c1c724913f0336084499f86cd0f5e13bc39d945f08d2053a0cdc4b104224cfc36591910d8a0e640cd8aab1eda06760a8924908e615920cdc4ef0381064606780db0e0e39a46d9821128f1033e0c880cf2162065e00a90a28323064406981968333213495083b8832f064406790b107de54846ef8fb503d20fac01d93bf01963cda0cac42f2602407a0c8d0b1019e42fc74d90b5085e113c98093a90eee1b1c9e8908920d2197c7da415f8bfa4172084ce4f216a4ea47b9404da4e650041f8804d0211033e06780d302bd033e85880cf0309000e00180090d49061600a90a68187169426a80c28307189c6c240cf82be060c0fe83ef22ba4a348f184e3019e29e20c1c15f030642c40c290be831f517c4ee8846830b1844212842f24f60fbc8ae84eb089e1ddc3e8818528be36247b3827d1dc106167748d9104fa3dba0c1c0cb02bd05e600a8e7682bf42fc858817902bd05fe00a8e4682f305e4729417d880a0f3a0bcc015085e03340bc9301089e4bdc3ba8001008245dc0be8ed11eb24854240940f1f7d05f600a84d71ed505e6108842f2602113c97b877700821b1c05a817920c23d8c0a581c91f9505e626b8f76828312040a0415f82be394a0b9c4f12529057e85890bf1b3210bc0af416982a6145a0b2c66702a60a2a0afc2112a3d05260aa8148829f515c8414149a75a103a0a2c5df2a95050e11a88c0828320841fa80530766101444984e325ce186c087413989e2305208fc205109904760299273076e101487a8892822b02847698f27022a491a08dc2111c91046611a8ae8822b10ec919410b805e042a089c20b042238d2084c46d00f618643f582c100f604743f1955c81ef097448340f19cda1c1c6fa407780ee1d3a03ac6d900e903be022821119ba4e32076c11925dd038e2538b9c819f129c255928c816702cc0cc8e1081673f5474781471c5102be01f8ba681234bcc363877718f902163be87750f6e1dbc05740838026394201ad4770121007e01a90ab003e032c01a8e4d006a425404290872166011404184310db5021601a90b3010a004c01a80b3217a10c498093a9203a33147b84085806a42ac009801f006a038c04280cb1c99021684380ad171a021410680b50d8e1ddc0b292cd089d02168438085217a42cc21880450db502160568b8d210e432c88980cf0cca0212071c035003e032c726801f019600d400980b301c60114041843101da4c04a158fc50296416a076c22b086201149cb942b0eee3f54363872701da3f9c1f380cd1b2503b67d692f51e91038e88d91131fe24e5c0a587770d8e033414940b3803e00d406890768107004c85e4035806a020c071801e806b00d40598083003e03b484e80cd0d82363a076c2670cfe004c040844301da031c3428a7f215205447b680f702fa22ea076c67f2152004c22180811fa6052c53f8685018d03960a58fec81c7032c72440b38106007c06890728123110c040843b0cfe1df43ba93a70f6e1dbc28a91b307aa100438a4083812200d400f80130106193c1ba8685019a1f8407087e1087600fc1f38015269213ac6fe8591040a29847234083812200d433f801f0166033433f808301c300546c6408381064e5a059c43b01120f9c9bb8b8101060fda04ac015211d024601a801f0cfe00549cb908f01074e9c28a80f6806b01b401a801f0026020c2178091012a032c7284095889e1ddc363816d267d024687980cb1ce2083422787770d8e23740668dba810700d4217801f0026032c0419301245239c2041c013003e00d421790990196020c71e8e8f110a10bc01f83e70aea2ecc2758473060e3842041c267010603346cb4083889e1ddc363933f040a1c9c02283e7075a13ac90385910e82408432c844f0eee1c9c1f383ad09d61de435f80cb1fce314c0cd81ad027e1bd40634035806a004c83d403581a2007e01a90ab006a007c0598091012a19fc27c80130106420c1c68b070d0a2d92041c013249a020a059c0351dce00d40488095013e47e4724409fa032329400c4095803e00d48394091806a01b600990ae80ab536c800403580aa3bac0488013003e158c0fc8019006a015403680d30862113c3ba9177238e364a048c01f00aa) (ReplayFast.packedGroup 6 0x13bca624061808a0f949a7875f0ef24fd415240558006015472a9023008652bc01090fb02ad01560018e41197a008400194931d960f943d940038006425c0018021197a005402a8df71cf610cc1f98e9307ca4db43bb87271d1a2a34905815b1c1e07247134055800601540108197105a0fcc02284330d8608141069089089e50ac3bb872707ca2ecc4f68fe701fa3dca02ac00300420154737903f0c7e446202ac003004232f402a8e3b2aae37da02ac0450042000c65e805510560d4479840558d8608240ca90628007000c02a8e44809f090c04240038042084402a804f0656000c0308177019a3c3c2179309089e01043bb8ea90d8e21148c081d280c303347678f0f00864c22001c0550042018404a909300064252030c43302710156030804f0656008407283f301860144a02805501e20f9427793f513da2dcc3bb93d7034a1c9c5be8b2b151a2d243f283a880ab01f402a40e580c205fc010404f809e43c4010801901ca398400a8e671cda10bc38d844f292a1df40288723280a076425d40e5809e03b407c80ed0042013c8788019071a039402880e7280a03340ec87931e1d03b60108015009e43c421980ed21da43ec22780410eee3e1436381c90df602d2076c0210866013c8788019071a039402880e7280a0764385827681cf198c00a867b05ce29f2072c019071a013c87880e4809f32f4010804f041e4ec46f680151cc601f61f983e500fa09ac5a440e584722b82030cbd10041013e00c867b197a00840278e4b0d86074a027c66107ca13bc5bf856907e61ebc1fe877d089100a60a8866122ca09e436584010f69008683980d30042424465e8ee6804342b400c80211c9201841088029008221d4200804f232a4422027c40103061b2c8c8804e813b0064841838d0cc619ec5b1402981de3e3a010c02103925024014814f044239240ec80bd042218e404e80b5267e0394884409d83b20fcc03d86cd0d8a1c8c0e5827108821fac1cb836f0476196c24884930be6157c2de882f0d12191c1c983668053072400c90830cc600a2030c6612151013e0ce90a8805319ec3098a7c804342a400c8021017a00a4330804f00c205447244061939a29f40308a6908e603fc88582e31cd1018629286150ad9013e7d28e0b03363e3a014ce85221a45048c784551f4d00860308019009e053c079832b085202f404480290cb2008433885e70c761924323864d16da111c2cd809d038e039c15881b70136200470240e78cb2044c073810f08d203b40a58e69073a50cc71a40ed9ffa3fb47e084f70f59039e1b094b2813b273453f8a4b024a0dec37186a30eba1f3434387c7296100a6079832b011202740bb9407056200a408580e7038e19844fa8b35024a0bdc372889f0545039e4e68a7d148229b430180ec813b143404e81c70cc2039c5c841c7a9863a12073c4ef038e052c734409d8a1a29f45398661221a13d482a404f829e013ca3a80e70ce24ffc97f868f0e562e72030c0192106199400c867b21060e345b1400d8486491c8cf86c503b245dc04e8061231100160a5935d000a00320e9cbd11e19071e7e084f1172106168fc904481df13bc077414f856a120a00cc0d30031048621994d08033004400c805308460fd406687a923c24fe4234907d1ca6004c0c28121013e419c7b193fd20c1048679c878520d5027e21893008033004400c8e731d2e3a2460283e527ea1ddc3939221038e38fa00cd07d0022027c0ea80cd0026158c0fc8019029e04840e98431260250ac7b1815120c107560668185802645246858f290032090c43c9058813f41f40c280110026158c06681c9013e07e400c814f008a074c2189301297a50aa0a7c14f2239074e79c955720d5027e0c2940903b2033483e80110026452479493fb013d073e0aa8abc83973c9c800913d29b6450a0c2c18503950736a1593a90e3d072e008907d1a164444895801322920f6c3049059038f033400c41718982106c0738059014e333494e847d046613fca3d817122ba0f2427441c39b4a43742178cc91996225486683a30dfe0f9c9bb902d1fbe1ddc02b872724164e4ca4b8f808383437400a90d6823f047ca6041b980f6132a0dad3f50eee1f441f08469109a0ee410291328367139c49141b1802a41c20d7c015204906b624081988357005472b419fab2643ea008c01120f906462588148830708449544139a602405208ad37b0d8a4cb2067c03f0a15015602883f3280a13bc1f2930315d100460678011223e004485a90bf00aa1c1c008811527323cdc6ef803f07ce1bfc65083ab201e482c23493171f69045606990bf00aa004408a813900a2022421783f3280a07641f2936d02561ddc3638e9b16922a349e888088273005489b4115802242fc02a922920d101568568011819e04548498139033e045402a80d3217e033c06593a50ef21afc3ba91770eee1f44258842f032200241ff801112ca24d440c887105fa2dc43a781830182326464e823d2b3d064604a91771b163b8c0319367265624045558fd1047607b401d854b08823da42de8cc50faa22ea0c1c9011a7d04e608a80cf00aa060c06981fd0a1a04e40f48ab501963c420c1c19f022a033c02a80d3202a45a46c54139827235e208ac115033e42fc217805501a6219a08ac19f0322015408a90bf085e060c0d5944d24ce)) (q (ReplayFast.packedGroup 6 0x23c0098e4e811f023c04bd1691c59023e05c80151c8e0fac219844d0eea45dc0478e4d26ce385a047c44107de0f3421983eb089a1ddc3c8802d1c9a394c72187c90e7a11a4ac28e00805b11041f783cd005a13fc28382c9011e1234a84402d87de017c33483b5005a102416d408580e6035c6f48039010a3bac217942b0296153c02e84810fb23aea042c3eb078e3baa03fc03900c610cc1f5955127724dac3bb87750d8e45dc97d917c80f7110421280a707de457494683cd028a18640d991e280e7035c6c5807301a2026480a407380e602147228d8b00f6034403f804f82aa013a03fc431007203cc6698f0119a203ac0318a0527724dac458877480f7034403f8013102a01ec46e407fa1e6055403f40859c8a01cc0688d8b039e01fe48b807b8d8e1ddcaa88ee280e701cc72280d1198a362c03d8a050eee1b1c9a08fd080f7426400982ff03b200e41f593bf1dc501ce72280d11b163da4771843300db541c97d4061a57e2812027c39f122d01364348401029100a69d48f9c804310bc090400d8b96004c2e44003801a004c2e4800280330f6c304400d8b96000e00c8003001a108ca00801307e2546c0299405281612641e9400d800600a406687a901a60084006804d1dea409472b8043073643ea026c015004100a600681b1001a431c8688003019a004c86f84f91dee01bc21c876b01810086839800d819a000c00c87a9001a000c0278013002a034c026400d800600643d480030026006402780d3002a108c02991e10042391c00a800d0052411a010c015004239f2027c641000600643d480030032034c724806d24c606143e786d30d8e05ac92380b120a205447ad40198006007c00c404d9be23b4404f8f1e805310cc00a93a90f0a3d62006c20918120f5c00640218f0a4132001c04f0032008401490dd21c6000c02680cd1dfa10cc0698e5f275201fc7c086650cbe41b2027c0290042000c02690dd21c6033477e843301a6397c0a093a91f01013601081c100530064014800300c2008468280d300e60fc406680851d1a37dc0618e93089e1ddc3ba87910ede013c0698e93019a37dc029940503ee0fc403d87eb005a12242488c5f02b6389c05581c91c1e1cf484482db08120132042c0cd010a3cac798842f2752135c759408580a650140ec8433089e1df439180852112083425d408581a6197c0844073819a050403980c30211013e0278e9880e701cc76c863f1e6101ce219878502bd018606980610052008400180cd002a39ec78e912d0866113c9d487771f3a1b1c32f93d12111018606980290042033400a8e7b1e3a1e148254029a15a0086069801900c2000c0668029004201cc03f86610cc63be472d906d0cbe3dfc020819e80ff014ca02807f012e014ca02807b013a06841ca407f80a6501403d867b20da29f404e81a1034a2b32039c0151cae434c77a84332752113c7bd87770cbe1b1c03993b1016901868398029800600a4010805300320054030866100fe032484f8801280901fe3308015213e01fc04282111c95021657d869915c101fe029940500f6068404e40618052000c0108019010a197c030805300fe501404bc097013a141c0d081a50ce219341b1409d87ea014c1db91cb093205f203fc01500fe0844723407f802a0fd406680e90576427a030c0cd00c20fd45bf89f5002a014c5cc853b172201fc57e82111c02391ca028a7d034a03ec59a407f8342557403f40858cf61ee411b40298032000c010809d0cbe0fd4854811b1c9200a47b6407f8a6a14ec2a08b9517220c9455f406196c60324400872b157e0b6416b826d04b62c32010c0d3000601fc1f880cd0032018401080851cb6030c72e8661089e12c43bb87750f221dbca538469104249cc08e84ad080a12249e284d909c649d4a674085810a40a4765902b0cc210cc14593a902960de2042c21500864b5487d86c728623bea03fc061004206bc0308021035603340308021042a010c00a90fb1de9018683980218042006400180cd07ea01840428de71c6e10cc03f82ba810b018400183f5019a008400c820b010a55740ec80c305763a2c22787770efa1dd43e887230ede09dc27894c11d1e06e48b685730912100434a84d8818710cc2178df4810b0064030800307ea03340108179002a0aec2198df080c3000c1fa80cd004200641088061010a0504061905b1eba010498440c3842200a40ba82ba810b00548238ed108660aea030c04311924c248594055802a427a028c4f10ad100a6014916508d21b349d187af09d615a2010c11300060fd408c90a90006044c00c83a50112198402883bb07da0154079802104f210048ca40219c6a044c01040518032044c001814300a101563b686ed0112049411a89d680a31984089805100423d6c71a827902d6054420087948043008427885690f621b3c0c18e4880a30fd40298481021a043c08588608043382c92384f119b61b32001c0d30042000c02a90cd112a0184028801521ae10cc72f8045280a07641f286c3025650ac2278bb3040a1ddc07e87271f02438c0e48fe7171d01868168e5f008a0d4487340558006018402a802102ae3954219844f0eee1b1cacc92a9016a3de409790c880c3008465e800300c237ac1f28433002a4e54933844d1cae00047018775039245dc1278e5c80c30084a49806080fb) (q (ReplayFast.packedGroup 6 0x6c00080b9002a427c7748013216a10ccad482152166406c01383eb0cbe3dbc8b98b21005a0562014c0011c95006e000909301a2000402a80010172006c7748e4b2b5208142b185c507d6018c01c93bf29c64b7200dc029216a0084725803907d611343ba877922ee1afc7748ba1265e08ec0ec83ef1c960894211807300560a1c2bd83b1076a126400d801728420f3a015c3ef12fe497c112836b06d20c7401583ef08460ec42cb9423079a47f2015c50109f6470416e802b24fd00a685a8e4b00420fbc4bf803900520fac22688050eee04a4934407380720084a15844f1faa1dd43b7925f0166056418a8fad261a3aba014cf0522d240ca000c0011b0e00040d88029000241ba014c001005201cc04783ef26f212445d78013088602045d680b90fc2032c2d685b50022025c05280a7013e068c08040a780be12641db84bd091a11b2052c1fd046a4f844eb8ae901162a5a04bd06d0cf6025c3328a7c811f1f84435848107de54849bc8493175e004c5d680b924da16b4008946920da1994047409f8f064b1204bc1551889023e5c7867b14f901ce03984430102031c2b185c700221a1404787df25d617744c5408f888602040d18b9c810b20944974073809e171c8758a0521ce00d4008404f8886020406383ef175e4de424c804e805300040398edf01b600a40478013017201ec0d6861120da02140a981bc811f004c7ef83eb21ce1b5c9b340858cce0a2c83b402981b6213400980850052184483b906d0cce0fac0da40298026018c2208059084a029c05c83ef00da457494683cd0c32478c2af8923018a14742578489005245a4815402988664e940148774810b439c1f580630de240b4308906d010a03747c04085817205c44a0407380023b7c000807301b6213410285c7010a439c8748571002102162e3801107d60214875866103690216102857120f101ce06d884d045a2272014d1770ede030426c823b28690006014800101c1011e00a8dc680870054693400180e600a406880d70001002623685070581000600480010086347c69c8d951b264e943bb877529b6357c36392d507b235cc5de821e8003010c0008d171a7a350c10b81911a810006219804710d600046918d63210e062497e40018866011c4358085012e05542198dd9000235b2042c0851a5d011e0238d2327523532023c047011e025e10b81911b25023e9d48d58808f34bc69681651a31010e0098d968013035c68f8009008610c49d48d4880870fbc930865f272e1ddc3638d7325aa3652004c0091a3e10c402193a91ab2560c6a6404382de10c46c98517275250ac23480430d1a351a004c04710d6023cac181891ac612d40508431263a0024a15408f9a46021668d8667029a0a2c696404790d610c492f8d431a5e42246b688171bb200069bd815b0d8a1e3c00280b125ae000419e8134805301cc02380d10051013e21191f68053035c0478029009e021404b803927423b8204bc039274210c40319087062e50ac04f886b1f9d02166f480a30a9a158c2cd83ef010a3932027c08f005210c402780971bee37b421183eb24f637d46f184b102a60a846fd40979c9e0fbc04b406d87de0292027c08f005201b41f78eed12fe013c2188ecd115e547a036c02907de02d44bf926100d902d60279088813f05440aa8f66811f027c01483ef011e37a42a685630b36393405180858d4a0fac042408f80520fbc2a68431007203240479171279202d43bb865f0d8e4bec758408f814215342cd86a507d6023a064c0390ac610c42cd90fb272e1714102877522ee1fa411d828703b24f0205ad3a928563a840a5886b1d71027e01483ef013e393c6f4809792fe025a04fc431013e497c05a93c90eee1b1c97d8ea2816b0fbc4bf925f00db10c40368676813f10c404f93c90eee1b1c9a089171d8e21ac0f3409f8862026432f806d1ee502668b4901e80530344014408f8ac602162e2895680530214014801500724e840478f031982281476887770cbe1b1c97d8eaa811f005401c93a10a9a10c48b4808f0132197c1f58a05277e4dac3bb877d0eea1b1c3db917725f6168c618917c8133005466c8cd500fd023e00a8c7718f601fa014c029010b005406b8e46805300540148085073e4bec7cd4085802a017424087d9011e53f40428098811f00547fc8085890a2812014c015007210c40428029039a00542cd8225011e017c346897f05ea540424d84a9078e2e247558c3100fd023e00a8a050eee1b1c97d8eab22d23d62014c015086200a2042c0150072017424087d9010a53f40478f1c810b0054042926107ae4fd43bb86c7268202667df91691d81021600a8f1d00c60212047c063062e3fe2023c0d1008d021600a8098808f01cc06b8085011e32e472883eb008e01fc2588406813b00548524099a0961bc4898408f8132023c01c806308660facaa891692656011c3ba93bf096245dc0ee81eb080e02fc0ae837d04961c5c63186fc8133023c05c80990072004c00a806307d602748988317078e3fe44358f9c813b0fac00990bb0072004c031831727ea0f1c3bb86c7122e0554844865f005a3d2a04cc015086602e41f595512a3e011c3ba82170962101ca6d807f189a327c0168c92808f00e4031843307d6554499587770eea4dac9df86c722ee07749a080bf06fa045c023408f81ae) (ReplayFast.packedGroup 6 0x54e47724027802a002c0168e46801700b400d800b0056011c02d950d00ae009c4cb80130066077c0678eee808f002c00d95391dd2006c21883e7007e2ecca9c802b001611cc02389971d45011e00d9539001600b46f4402b8016011c00d8013005601b4009801b0096081401680830bae4934019404b83be081c0678f0680670f9c76d8f611942482a015c02d003600fc1f384312a722ecc01584731dd100ae1028de90bae3a8a005c0cb0026002c0168e508017032c01583e700364b4c3bb8727007e00cc0238205005a012c0bb8fe71c1a0f9c01f8431176611bc5fa8bf925a61de435f80af0c0a1dd4195856307323a2c2768901001609843dd870d0435012e015801b008e099cacb402b81960f9c01f92d30eee1c9c0198047040a00b40158fe707ce00fc2189231176500ae016802a8067012c0658033005a392a019c0cb07ce006c01f8431176611cc96987790d7e1df435587230eea00b41cc81e9136a2404726800b00ca00d44958e4316ea00cc2a3859f04e9011e023805500cd01b60888f2c80cf004c03384331ddd019e03383e7089a1de435f801b002649340369331204101b60098eee80cf00b400d805b807e004c25c8df880ab006ca9c8047005a01549fb924d1d910156a9c8de8808f011c025c02d0196020a023c02d00360f9c21892d30eee1df43bc87010e461afc023832b015e13ac1f3803f1766032c72584731c02012c1838e2c8097077caaa809304ee003c03282fd024e061c30386e4808f011c01680cb1c85011e00d802d01960f9c969877d0e46392c477803387ce10c401f8bb308d64b4c3bc86bf0eee1c9c05786050eea0e641c584ed120226d4726800b00ca266c25882610dc6101c804402d803600b4019804380260272019c01504ce00fc1f38431290202bc5d9820909d611a40199017213e00740dd4033815a01e2016c0ad0036099c06d80430ac600b4021803300360f9c0099219008e0814104804b1eea110c00982b129360c1c087940b01a9012e0099020808f0f9c90c803f002648f446e933909d61b3436384690e0a1ddc9fa8fb3003a043c832829b03be4da4913404387ce006c96987770d8e245c3bc86bf007e10c45d980af09d652040198267008626d407e9595060e3dba021c3e700364b4c3bb86c7122e1de435f877d0d5610c4057803f17661814275948104121dd404084430262028400a826700260e6490c846b098a100c2a9855503d224044da8065008e00d42038b750f46151c3c4848f0085011e0638085203a21047b840338036004c023803302da1baa019c13107ce004c2b190870066344c9e8820d243207a44a686c9244a0e2c1c486bf00ce019416995531369011e01f83e725a652041069087006a4232021c399125612c42ce92e08043015406b802100da015400d80010096010c0228013008e005402d8c5727ee37040a884eb00fa3542025c015011d00c621980308043015406b8020806310bc6a0402180da015400d8001017200c402583e5004203441cc818d012e2ea468b8d311a5e071405192d3198e1ddc2578727276a0b6c3588d19241601ca010c3e51a3e0344010844b0eee1c9c20c922109d601f46c892191a9101f61838d728063015400d80010062012e068807e8063015400d8001006201f468f403180da015400d800100960f946af80311a3e089402280911bae360c60786b51fcd012e00d800127ee012a04bc18d1a6206345cf8d2e806300c46988dd72432356a018cd5f006231f43bb86c7012e34ac9cf8d18812f303ca418d54812310c4022809118ae052c5d984eb267635f2025c04b1a62375c6b78645181d023e69385671b8901fe68f80132a4901b602a80d70036347c036801b0002015403ec5671b2901ce69585671ba901b603680d700a901b600d800107ca347c00985a125e60244363945d1bb5016e00a8d270122371a02acd870037006c83a806d0036000401f83a500aa016c9ca8001074a070c873406d803600049cc8055803641f400083a500a9016e219842f0551015600985c9003d00ce8a68013229500b685a8027802642da00dc0d700020f9c00d8013004e03440c6402781a2009a014c03f07ce01f2013c01b0026000401f83e7005200b46fb8e93004e02dc9fa8e270eee1c9c1d5920b08d25234707402d81865132014c0c30036004c000803f272a3a3200dc0d10002006c01490b71dde0f9c65c921908660b141638205005a10cc01f83e726922ecc067803309d611a40ec917d18c2311c02d810c805b17ec645807e8053006c0008e8f132637e465c806318020f9c22680cf00661ddc162830103ba1c9c48990f92b3e045c2f0401b8862006c000803f07ce0e6401480a1031a04c463e93f718ae13b427987770efa29845d986c70f6e4bcc01692f502aa11ac26284030aaa0864387870d0e6a1bdc38986230c4a0b3416782d1080e058c2d392c1049100b61f38c7d0eee1b1c9798431007e2ecc62b84eb27ee3ba4234843114c20814067803303b203f480d921f1edd00a600080291c9500ae9fb8e2c805337a421883e700c61134067803328061ddc18081dd058a1c9c48990f906fa045c45e899a804f2ff45ff8e3b07463a4a00dc0d10002159c4c9944c8003000483a801b00023642004c059084a11041f7806d22ba0f34004401b81ae034400090930052)))) (q (q (ReplayFast.packedGroup 6 0x1fe000913c80fb00048a4407980023f4a03bc0011fed01ce0008fdc80db00046c7406b8002328a033c00120e5019600090a880c3000484e405b8002424202cc0012155015e00090b080ab0004773404f800242ba026c001194d012e0009124809300046df404780024112022c0011ce9010e0009122806b000486840338002372a018c001207100be0009052805b0004813402b80024062013c00120a100960008e34803b000482b401b800239a200ac0011cb1002e72480018002002606c80028003000400580091b15000600e842f07f60054004801b1ba621a484391711afe017c32f8539003a0fec1fc800b0002005400d82110add00760058001002a002400d92f7089e0104012886b1aaa006c0058001002a4bdc0208211089e4c04012804d001200746b98cc51a91009600580010036005410887770d8e00246af9181004900560048015004e347a014d1770151009e00d800b00020024018844f0eea45dc3be87230eee1c043e88027004a364c5db8bbb005236243088d7309e207841058569000e09dc13882f306e208f41c887530dfa01ac0ae80be804f002469c40258012364200ec0091b1100560658d1f0013006c005800101ee0054004800b1c8900560058001003603dc00e80150012391a00ec0090016000413380db07d6002c00081e90036099c2b183ef26f22ebc249801d273a0dbc3f092ed0b6a0044554881d004900762e385e500222aa441291670d220c3401240098016002404a84250012002c00080150036007421983eb097245a4226803b0eee427c3e890170c2242042518f6a803b002400a802a8013002400e800b0002006c2b18027086600bc0f483eb265612e4226823d00761df43ba87791ed21c8c8bb86bf193a32649888093022e0a0413b8205005a0602017c027001245a4019402d8882515ca03814f004600bc70d850911d24d1c24d83d0804f032c004800b1dc50026212800b0002006c1f58027001210cc25c844d00761ddc3e883ef24f645747b3851b1edd00260658ee9003a032c013802d07d6006c0048667036a3baa004c3ef251a11a4212927b18263a9c0048ebd028e0122016c3eb0016000413383ef001a010a013c3eb001600040f4842500b2032c00d832b0c222134102802708664cac8b4844d047a406c6338c630eee1df43ba877910961c8c8bb86bf04ee4c440498077298d009e1f5800b0002006c7648027274a3baa013c7790d7e1ddc38081e9041600f40b9401d8016000400a801d019600b47848027220900b600e80cb006a002c0008015003601143088a050eee1dd43e891770059011600e80cb006a002c00080151e3e12e401d81ad1f3d00d60058001002a006c04e854d140a1ddc3ba87d122ee471c768820b22d900760658035003a002c84c40358196006c2b1800b0002099c2e38059084a0fbc1d9927b08fe00440228611006a006c2b1867b001600040238f2d04fa3eba023c01b0ac6002c00082670b8e19841f58b7e808b006c2b1800b0002099c2e38011084a01641da83b323561a2c33880e28087099c0fe885a806b4574275811f003500ce0059014805b471c78c935b1e0500a600d800b0002113c3bb80218f221f440c7401b802a008400d8d8c8043006c0cb80150036004c85280210052006c17a800b00020054969877522ee471c015c0cb1dc900a6010800b0002005400d80cb0052009c7684029802a0f7a010c01300361d34010802912fe0f5c34684690a0a108c00a81f929fa00ac73b8bef1cf238248fe83e1074219649ec8e62805725fc1eb8015089a1ddc3638f6b25f6427a014c01300361d340058001002a391c9809016804f01848e340218036002c04a401b8042006c6ca40218042006c0148d9100b254341f7925f251a11a46c98d8902d23522010c01b004e553401040278036009c00580011a72347c3c28d728053006c010402780363654009804f0043002c6c5401b8036009c014802103f200ac776802d00123f5c05b90ba805b00840148eed07d6018c00580010e4a4302015c0290042026477640298036553400d83ef07d6004c005800104ce07f40f485c91551009e005800104ce036c010c01b0102009c010800b0002110c13383ef175e0dbc014881d001a00441f580250b6a031a014c01b004e002c00083ef07d607a43a240278042002c00082670b8e00448a7844f218200d485d40218036004c027401b8016006c84b800b0026426400ec00b000228143ba9177238e3b8a00dc00b212e002c00990990862002c84a93c9006a426a005c01b1b220f94010800b003a10cc00d87ab089a1ddc3e88727241635cc6a484ef0752517c23494571b11007600d801c8017002c010826710e6006e01f801b097200a4005801b04ce14c200ecd950017004c0058d970016364400e802b004e543402b8997045e109c0058399005a12c49d287770eea1e443938d391a922aac239845b0a964a4ca53402d80164fdc6bf402b804e008400e800b0056364c25893a50eee1e446a486e11b1100ae005924d07ca10c46b995311a72364c2348243279e4c5c6af402781960076009800b1b2e00740058d1e803b0f940228027004210c4005948126922ecc10484eb08d236446b99219003a3522013c3e50042002c68f8267008a02eca40400b804e002c02140278036002c01380cb002a) (ReplayFast.packedGroup 6 0x1e40098027003a461c00c80e8805f019c03c8013005d010603c805a807701e4050400f801e00b6013800a801f00241dd8051010200ec031800f00d6004c211807f240a21ac9e1805f02962832007c00900da0f8c0168081001d00ee004806d004e0eec02089ad00750106034801324c200741eb9226807751ac01d4033808200ca00ec0410039001e0208006800b0104002402f808200ba008c0410021000eab480028103010407b407f808203ca03dc04120f901e600180410e0d01d6063800280e7455c001406f888a000a035c04101810036020800c80cf010405f4063808202da02fc04100e501760208066806b010401a405580820802028c04103f900b6020802c809f110c001404d8102000a025ca031436022c4e44049846a01060688002807b000c25295408077039c0678bbf01a5003e278821500724b548b7800f0d9100965ce872d0505007601680250d82007201bc60b0ce100ce00694a514f900ae0788fd503a2024a002c0070009008692e920507ae13ac0104029803e015a013c0cb000500564e68a630116283a002c015021a039a001c05500ca001406b8003005200cc0754003806e019c0018027019a175c102924d00da32cc0154037807603340338003006e03ac92680f9004e2f9c036403b806e03ac014c067004e4d6c3d391770ee200a48e38112806f00cc03380cd0132109c117924d2a1a213401b803b0006009c01e86d301a900f6013843f01461c9c01e802b00da016c0ef8063238e03fc1cc845b0daa03d4353817b279900f6267805a8067019c0198027196e046a019c02b00ce000c308803b0066016a01dc4b100b100ce013807500d900160058009000900be05d91ef0059001e0808066800b0164002806d007201e49bf8064800b0164032800701d600140368155007202c436591911072023c07180e110d60274096937c800f001404c806d198a21ac01591c300b50016013803d04860914123843f0092001408e80630082019c035804d005e037401580cd03ca108c02c806502a24bec37986c9000e1afc075808d044a048cacf93af0e9e015c1c7867f14bd00be024811d006625fc1eb83ef00c200bc0324033819a00cc365919100b201940a8803a800f1b2436f86bf0d9a1c140f28213053e4634083800707ae33a2024c05b023a0fa490c8064807b047401e8005023a012c91686d30d8e0122025c0050105012697d807e807b10fc3f486d30d8e00ce97d8064805f14640a88768804f0014027400f801e1f72010c1df007a1afc381818b2aa9001600980cd00b2012400280eb022a01ba002c0210092029432f800901de0014053802f00a22efc025400580de056c21e80a50042002432f804900a20014013803280430124010800900f2017404b80910222024a02ec009009201b48b980588093047c0018013014a01742128049090245640cc884d135203dc02f80eb0cf21fc40578abe80bf02942128049000612040cc80f7109a45644d4810f002601941b087f10022198455f40498006017c05280210026019403780ab010e01ec04c8059028e037c8f38757009102ae0fe80f7141e051c04c406f804201e202fc0a50006008430880eb00f201b408c805880bb047c001816080a312041f7805d076e49ec220865f242e053c011939b0c85008602880bd004202b406d405180260334052805107ea0084435806d0072019404c805700be0162028c01300a20332013c04329ee009a028c0a510d60084028806501de016404c951900ad017e25881510cc21e52028c0a504ce02e4010886b0026014406480ed018602cc0628151008202c436591910962017c41c931901d611a42ff84bd076e542409e405180420294435806500b20264020815101621b2c8c8803baae6015a010c021023e002c052803b07de018201dc0a5084a4a3423c847f00c211041e680e50156248c164800d0211008600980cd023e0194052886b0026002c4268205022e0f5c0068011084a000c037806d00ce026401d895f00a21af401580210215045e946915d08d213ac02c87ad00ad03662788024814b016c08b80ad002602940449399022e02940098120814b004c08b80ad014a000c9cc40a581b20292090c0bd2ac5036e00180da822f047c0018013019a045c036411f81ae002a08ec00900d9042628e81088237099c001806c823304cc04c40af8cc6199c057411780b655c403341138006029a028c05112225552028c20b00a104460318166821b0844005410ba77a03aa06eccc10055029605280dc805310fc01441078426041a084c41b0325041e02081068203084406640d5a38e01b2052c0d50ace029207fc03d00c6077c36840018002095207cc00106ad03de00081be81e7000429f40f1800226c2077c00127d103b60008d0681d7000484140e980023a1a073c0011d0903960008ca481c7000468440e18002343206ec0011a5103560008dce81a7000482a40cf8002449a066c001215903260009140818b00048a340c380023e9a060c00121b902fe00090c68177000486f40b78002436205ac0011d0102ce000913a815f000489f40a980023a0a053c0011b9902960008db281430004886409f8002442204ec001222102660008f6c812f00047d2409580023ea2049c0011f4502460008d52811f00047d540858002443a041c0012285)) (q (ReplayFast.packedGroup 5 0x6434b8aef002e2b2a00cc005158a2b6c00bc103004100565158a270d2e2862008c00f0026009c02480070022191c41786710c2e0d8a008c00f023a009c0158013000a01240038a1914561a5c513887b0956012a007c11d0022003c02e800d03d22b0400c807113a6283c4c180fb153900461ba8007800e011c00a800d023a007c0228031084614140d3822b28460092003c011000e02b40238015023a000c011802b006500460068041002a2e749eb84ab094e20ec007c0450239001e00784ab000d003e03c8015001a001c9eb8801001e183c02880e7003620ec06c8b90800f0034003950b004e011c0288a7d000600aa003c00d000d003e8ae8040800f001c253803d09320044027803f002a2d8c5b08b57001e033c1de8b5f064a18b2007c05d03b219840078043077a2d7c192915d16b201442b586dd0305004603c803b134a027a003c041009e00fc023928d000e0edc1d880110071001e0038047002a4f5c9ef8b9d002e0e0c1b34017a7ae2d8400b85b50a6a2d7a00bc06f002e0ecc205802f064a013403a4017802e01d2027cb49007f005401f8b63009e198401684a516a2279c07e8a58809f0174059804f004e02d2023c01503b20174075811d071a009c0008a5d0cca02d410686dd218500c617282d7008d008e1868801008e176c172868e800717fc0014015801a00c40138015000200ac2ff8b9d000720bc345868f0276008c00140318066005600a8031002606a2018c0270016001408e8031001a014c0398023004e0054417805d027600ac3b040538352005600684ab094e005200ec01f008100565c2811d00ca00742638014803b27d45bf808b157d006600c867f003900d6054867f01d100a60a88020802300a42118409000a2b84008835f14b204fc01540118052108c002801116c600d4028c0b50cc2039a014c0290851013e108894c8013430c0048104806308ec0184005804e0012023c08900a901160448050807f026c036403980a601b201ac94d00b900c642c805c8003001c000402b800e00aa017c06f0b7500b600380c28043001c04c401d800e025a00cc0070129003e0038092801307a402e4007800e0184013800f005a01340278005001201b402e8859047601d2007c027000e0024036800f0846497ca7e886b006a0114021804700ee00e4104802102961b24058400f801a00a2003c019001e001ca7e805a800f00b4003800900da486c02e4019801201b41d28079007e004c004806d001a007c03d947d00f9003e004806d00d20eec00783f7182e0144040802f003200c400e8013004e0214360801a803b222c01d4019801201b4034800f005e) (q (ReplayFast.packedGroup 2 0x4054803527aa2fb43f34003804e002c0328003000e196408e805d0422016446e86cb232200a496b40038006001c32c80b3005a03240a8942f25f5000e001800d026e0072001c00f0656001c00980270092001400885ff000619c401b86150c2e0054002801715122b9c5818af1159e1f944ed4017800a) (ReplayFast.packedGroup 1 0x15c00280ad000601740758001041a002408e4005800e000c33d865900ba004c0758027016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34047 : (runProg 6 (evenMask 217) (s34047,get4 s34047 0) p34047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h80 h85 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u80 (R u72 Z812 72) 80) 112)
  have u78 := (R u112 (R u80 (R u72 Z818 72) 80) 112)
  have u76 := (R u112 (R u80 (R u72 Z821 72) 80) 112)
  have u96 := (R u112 (R u80 (R u72 Z823 72) 80) 112)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4078 u76 76) u96 96),(R Z7375 u104 104),(R u1 Z3 1)⟩,⟨(R Z1040 u116 116),(R (R Z5071 u78 78) u79 79),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1885 37),Z6095,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2952 57),(R (R Z6904 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z127 65),Z4256,(R (R Z7579 u21 21) u85 85),(R u65 Z127 65)⟩,⟨Z1240,(R Z5190 u78 78),Z1240,Z1240⟩,⟨(R u108 Z2158 108),(R Z6371 u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3231,(R (R Z7010 u104 104) u110 110),Z3231,Z3231⟩⟩,⟨⟨Z475,Z4462,(R Z7733 u104 104),Z475⟩,⟨(R u27 Z1402 27),Z5506,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2584,(R (R Z6606 u104 104) u110 110),Z2584,Z2584⟩,⟨Z3489,Z7118,Z3489,Z3489⟩⟩,⟨⟨Z898,Z4620,Z898,Z898⟩,⟨(R u91 Z1590 91),(R Z5785 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2793,Z6803,Z2793,Z2793⟩,⟨Z3706,Z7235,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4114 u76 76),(R (R Z7499 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z1133,(R Z5096 u78 78),Z1133,Z1133⟩,⟨(R u101 Z1904 101),Z6169,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6924 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4304,(R (R (R Z7600 u21 21) u85 85) u111 111),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1327,(R Z5363 u96 96),Z1327,Z1327⟩,⟨(R u112 (R u108 Z2255 108) 112),(R (R Z6414 u21 21) u85 85),(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,⟨Z3317,Z7039,Z3317,Z3317⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4516 u96 96),(R Z7768 u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z1494 u85 85),(R Z5599 u96 96),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2636,Z6719,Z2636,Z2636⟩,⟨Z3548,(R Z7144 u128 128),Z3548,Z3548⟩⟩,⟨⟨Z922,Z4692,Z922,Z922⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5887,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2821,(R Z6823 u110 110),Z2821,Z2821⟩,⟨Z3799,(R Z7264 u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4160 u78 78),Z7529,(R u1 Z40 1)⟩,⟨Z1157,(R (R Z5123 u56 56) u78 78),Z1157,Z1157⟩,⟨(R u101 Z1996 101),(R Z6216 u111 111),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z3112 57),(R (R Z6959 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4354 u56 56),(R (R Z7630 u21 21) u85 85),(R Z323 u8 8)⟩,⟨Z1358,(R Z5414 u56 56),Z1358,Z1358⟩,⟨(R u101 Z2322 101),(R Z6462 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3357,Z7059,Z3357,Z3357⟩⟩,⟨⟨(R Z670 u79 79),(R Z4550 u96 96),(R (R Z7809 u104 104) u111 111),(R Z670 u79 79)⟩,⟨Z1511,(R Z5702 u56 56),Z1511,Z1511⟩,⟨(R u52 Z2667 52),(R Z6743 u111 111),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3594,Z7177,Z3594,Z3594⟩⟩,⟨⟨(R u27 Z945 27),Z4726,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1787,Z5985,Z1787,Z1787⟩,⟨Z2858,(R Z6850 u110 110),Z2858,Z2858⟩,⟨Z3839,(R Z7312 u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4210 u79 79) u96 96),(R (R Z7556 u110 110) u128 128),Z88⟩,⟨(R Z1198 u85 85),(R Z5152 u78 78),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2102 121),(R Z6289 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3172,Z6982,Z3172,Z3172⟩⟩,⟨⟨(R u1 Z415 1),Z4414,(R (R Z7673 u110 110) u111 111),(R u1 Z415 1)⟩,⟨(R u91 Z1384 91),(R (R Z5460 u56 56) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2493 57),Z6536,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3417,(R (R Z7096 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨(R Z745 u16 16),Z4584,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1544,(R (R Z5747 u56 56) u96 96),Z1544,Z1544⟩,⟨(R u101 Z2740 101),Z6767,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3637,Z7213,Z3637,Z3637⟩⟩,⟨⟨(R u52 Z1002 52),(R Z4988 u76 76),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1825,(R (R Z6052 u21 21) u85 85),Z1825,Z1825⟩,⟨(R u121 Z2934 121),(R Z6883 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3881,Z7343,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4086 u76 76),(R Z7386 u110 110),(R u1 Z7 1)⟩,⟨Z1107,(R Z5078 u78 78),Z1107,Z1107⟩,⟨(R u101 Z1891 101),Z6102,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2956 57),Z6908,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z141,(R Z4270 u96 96),(R (R Z7585 u21 21) u85 85),Z141⟩,⟨Z1254,(R Z5221 u79 79),Z1254,Z1254⟩,⟨Z2170,Z6389,Z2170,Z2170⟩,⟨Z3252,(R (R Z7015 u104 104) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z495,(R Z4472 u96 96),(R (R Z7742 u104 104) u110 110),Z495⟩,⟨(R u91 Z1422 91),Z5548,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2588 u116 116),(R (R Z6625 u104 104) u128 128),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3512,Z7128,Z3512,Z3512⟩⟩,⟨⟨Z905,(R Z4636 u56 56),Z905,Z905⟩,⟨Z1608,Z5829,Z1608,Z1608⟩,⟨Z2797,(R (R Z6807 u21 21) u85 85),Z2797,Z2797⟩,⟨Z3718,(R Z7242 u110 110),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4124 u78 78) u79 79),(R Z7506 u110 110),(R u65 Z28 65)⟩,⟨Z1138,(R Z5100 u78 78),Z1138,Z1138⟩,⟨(R (R Z1957 u104 104) u110 110),(R (R Z6181 u21 21) u85 85),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6930,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4312,(R (R (R (R Z7606 u21 21) u85 85) u104 104) u110 110),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1331,(R Z5378 u56 56),Z1331,Z1331⟩,⟨(R u108 Z2263 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3322,Z7043,Z3322,Z3322⟩⟩,⟨⟨(R Z589 u44 44),(R Z4524 u96 96),(R Z7774 u104 104),(R Z589 u44 44)⟩,⟨(R Z1499 u85 85),(R Z5606 u96 96),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2644 u116 116),(R Z6723 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3569,(R (R Z7151 u104 104) u128 128),Z3569,Z3569⟩⟩,⟨⟨Z926,Z4702,Z926,Z926⟩,⟨(R Z1733 u38 38),Z5956,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2834,Z6829,Z2834,Z2834⟩,⟨Z3811,(R Z7270 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4174 u56 56) u78 78),(R Z7534 u111 111),(R u1 Z44 1)⟩,⟨(R Z1169 u21 21),(R Z5128 u78 78),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R Z2032 u38 38) u48 48) u56 56),(R Z6232 u128 128),(R (R (R Z2032 u38 38) u48 48) u56 56),(R (R (R Z2032 u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3136 121),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u72 Z380 72),Z4366,(R Z7646 u110 110),(R u72 Z380 72)⟩,⟨(R u27 Z1369 27),(R Z5439 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6481,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3375,(R (R Z7082 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z679,Z4558,(R (R Z7817 u104 104) u128 128),Z679⟩,⟨Z1515,(R (R Z5713 u56 56) u96 96),Z1515,Z1515⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z6751 u21 21) u85 85),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3603,(R Z7183 u111 111),Z3603,Z3603⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4906 u76 76) u78 78),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1801,(R Z5997 u104 104),Z1801,Z1801⟩,⟨(R (R (R Z2910 u104 104) u116 116) u128 128),(R Z6855 u128 128),(R (R (R Z2910 u104 104) u116 116) u128 128),(R (R (R Z2910 u104 104) u116 116) u128 128)⟩,⟨Z3858,Z7318,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4218 u79 79),(R Z7565 u128 128),(R u1 Z92 1)⟩,⟨Z1202,(R (R Z5161 u56 56) u78 78),Z1202,Z1202⟩,⟨Z2117,Z6353,Z2117,Z2117⟩,⟨Z3179,(R Z6993 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u65 Z441 65),Z4430,(R Z7680 u111 111),(R u65 Z441 65)⟩,⟨(R u91 Z1389 91),(R Z5469 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2537,(R Z6550 u111 111),Z2537,Z2537⟩,⟨Z3436,(R (R (R Z7101 u21 21) u85 85) u110 110),Z3436,Z3436⟩⟩,⟨⟨(R u1 Z833 1),Z4588,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5757 u56 56),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2762,(R Z6773 u110 110),Z2762,Z2762⟩,⟨Z3644,(R (R Z7217 u21 21) u85 85),Z3644,Z3644⟩⟩,⟨⟨(R u52 Z1008 52),(R (R Z5009 u76 76) u96 96),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1834 52),Z6062,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2940 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3890,Z7351,Z3890,Z3890⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4100 u76 76),(R (R Z7489 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z1111,(R Z5085 u78 78),Z1111,Z1111⟩,⟨(R u101 Z1895 101),Z6122,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2976 121),Z6915,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z164 u8 8),Z4282,(R (R (R Z7589 u21 21) u85 85) u104 104),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5309 u56 56) u79 79),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2198 108),(R (R Z6403 u21 21) u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R Z7026 u110 110) u128 128),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R Z509 u76 76),Z4494,(R (R Z7747 u104 104) u128 128),(R Z509 u76 76)⟩,⟨Z1447,Z5584,Z1447,Z1447⟩,⟨Z2592,(R (R Z6672 u110 110) u128 128),Z2592,Z2592⟩,⟨Z3531,Z7134,Z3531,Z3531⟩⟩,⟨⟨Z910,Z4676,Z910,Z910⟩,⟨(R Z1629 u16 16),(R Z5858 u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2801,(R (R (R Z6812 u21 21) u85 85) u110 110),Z2801,Z2801⟩,⟨Z3743,(R Z7251 u110 110),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4138 u78 78),Z7512,(R u65 Z32 65)⟩,⟨(R Z1142 u85 85),(R Z5107 u78 78),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1961 37),Z6197,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z3052,Z6949,Z3052,Z3052⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4324,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),(R (R Z269 u8 8) u38 38)⟩,⟨Z1350,(R Z5386 u56 56),Z1350,Z1350⟩,⟨(R u37 Z2278 37),(R (R (R Z6429 u21 21) u85 85) u111 111),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3333,(R Z7048 u111 111),Z3333,Z3333⟩⟩,⟨⟨Z639,(R Z4536 u96 96),(R Z7788 u111 111),Z639⟩,⟨Z1503,Z5640,Z1503,Z1503⟩,⟨(R u52 Z2650 52),Z6729,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3575,(R Z7164 u111 111),Z3575,Z3575⟩⟩,⟨⟨Z930,(R Z4710 u56 56),Z930,Z930⟩,⟨Z1759,Z5965,Z1759,Z1759⟩,⟨Z2841,Z6839,Z2841,Z2841⟩,⟨Z3817,(R (R Z7282 u110 110) u128 128),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4182 u78 78),(R (R Z7540 u104 104) u110 110),(R u65 Z64 65)⟩,⟨Z1181,(R (R Z5138 u78 78) u96 96),Z1181,Z1181⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),Z6245,(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3143 121),(R (R Z6969 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4380 u96 96),(R Z7652 u104 104),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u27 Z1376 27),(R Z5443 u96 96),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6493,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨Z3382,Z7086,Z3382,Z3382⟩⟩,⟨⟨Z689,Z4570,(R (R Z7848 u111 111) u128 128),Z689⟩,⟨Z1519,(R (R Z5721 u56 56) u96 96),Z1519,Z1519⟩,⟨(R u37 Z2708 37),Z6755,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3615,(R (R Z7202 u21 21) u85 85),Z3615,Z3615⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z4919 u76 76) u78 78),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1814,Z6030,Z1814,Z1814⟩,⟨(R u57 Z2918 57),(R (R Z6862 u104 104) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3863,(R (R Z7322 u21 21) u85 85),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4239 u56 56) u79 79),(R (R Z7569 u21 21) u85 85),(R u1 Z103 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5178 u78 78),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2134,Z6361,Z2134,Z2134⟩,⟨(R (R Z3205 u110 110) u128 128),Z6999,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z455,Z4446,Z7694,Z455⟩,⟨Z1394,Z5480,Z1394,Z1394⟩,⟨(R u52 Z2554 52),(R Z6570 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3443,(R (R (R Z7106 u21 21) u85 85) u128 128),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z866 65),Z4604,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),Z5774,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6778 u128 128),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3663,(R (R (R Z7222 u21 21) u85 85) u111 111),Z3663,Z3663⟩⟩,⟨⟨Z1018,(R Z5020 u76 76),Z1018,Z1018⟩,⟨Z1848,(R Z6070 u104 104),Z1848,Z1848⟩,⟨(R u121 Z2944 121),Z6892,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R (R Z4050 u76 76) u78 78),(R Z7357 u111 111),(R (R Z4050 u76 76) u78 78),(R (R Z4050 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4107 u56 56) u76 76),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u65 Z20 65)⟩,⟨(R Z1117 u21 21),(R (R Z5091 u78 78) u96 96),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1899 101),Z6157,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2980 121),Z6920,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u72 Z174 72),Z4296,(R (R Z7595 u21 21) u85 85),(R u72 Z174 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5336 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 (R u108 Z2250 108) 112),(R (R Z6409 u21 21) u85 85),(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,⟨Z3277,Z7034,Z3277,Z3277⟩⟩,⟨⟨(R u27 Z522 27),Z4504,(R Z7760 u111 111),(R u27 Z522 27)⟩,⟨Z1476,Z5588,Z1476,Z1476⟩,⟨(R u52 Z2600 52),Z6714,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3540,(R Z7139 u110 110),Z3540,Z3540⟩⟩,⟨⟨Z916,Z4684,Z916,Z916⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5869 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2805,(R (R (R Z6817 u21 21) u85 85) u128 128),Z2805,Z2805⟩,⟨Z3752,(R Z7259 u110 110),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4148 u78 78) u96 96),(R Z7523 u104 104),(R u1 Z36 1)⟩,⟨Z1147,(R Z5113 u78 78),Z1147,Z1147⟩,⟨(R u37 Z1971 37),(R Z6204 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z6954 u111 111),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u72 Z285 72),Z4332,(R (R (R (R Z7622 u21 21) u85 85) u110 110) u128 128),(R u72 Z285 72)⟩,⟨Z1354,(R Z5408 u56 56),Z1354,Z1354⟩,⟨(R u37 Z2291 37),(R (R Z6441 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3341,Z7054,Z3341,Z3341⟩⟩,⟨⟨Z663,(R Z4542 u96 96),(R (R (R Z7803 u104 104) u110 110) u111 111),Z663⟩,⟨Z1507,(R Z5661 u96 96),Z1507,Z1507⟩,⟨(R u52 Z2657 52),(R (R Z6735 u21 21) u85 85),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3586,(R Z7172 u128 128),Z3586,Z3586⟩⟩,⟨⟨Z934,(R Z4718 u56 56),Z934,Z934⟩,⟨Z1763,(R (R Z5978 u21 21) u85 85),Z1763,Z1763⟩,⟨Z2854,Z6845,Z2854,Z2854⟩,⟨Z3830,Z7308,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4190 u79 79),(R (R Z7545 u104 104) u128 128),(R u65 Z68 65)⟩,⟨Z1194,(R (R (R Z5144 u56 56) u78 78) u96 96),Z1194,Z1194⟩,⟨(R u57 Z2080 57),(R Z6261 u104 104),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z3158,(R Z6974 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4406 u56 56),(R (R Z7661 u104 104) u110 110),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u91 Z1380 91),(R Z5454 u96 96),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2403 u48 48),Z6499,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3390,Z7092,Z3390,Z3390⟩⟩,⟨⟨(R Z695 u16 16),(R Z4576 u56 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1526,(R (R Z5739 u56 56) u96 96),Z1526,Z1526⟩,⟨(R u101 Z2729 101),Z6761,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3620,Z7206,Z3620,Z3620⟩⟩,⟨⟨Z989,(R Z4963 u76 76),Z989,Z989⟩,⟨Z1819,Z6046,Z1819,Z1819⟩,⟨(R u57 Z2929 57),(R Z6875 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3874,(R (R (R Z7331 u21 21) u85 85) u128 128),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4246 u79 79),(R (R Z7575 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z1228,(R Z5184 u78 78),Z1228,Z1228⟩,⟨(R u108 Z2145 108),Z6366,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z3209 u110 110),(R Z7004 u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z466,(R Z4454 u56 56),Z7702,Z466⟩,⟨(R u27 Z1398 27),Z5496,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2566,(R Z6584 u111 111),Z2566,Z2566⟩,⟨Z3462,(R Z7112 u110 110),Z3462,Z3462⟩⟩,⟨⟨Z887,Z4612,Z887,Z887⟩,⟨(R u27 Z1565 27),(R Z5779 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2788,Z6796,Z2788,Z2788⟩,⟨Z3691,Z7228,Z3691,Z3691⟩⟩,⟨⟨Z1036,(R (R Z5058 u78 78) u79 79),Z1036,Z1036⟩,⟨(R u37 Z1879 37),(R Z6079 u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2948 57),Z6899,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4060 u76 76),Z7367,(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4080 u76 76) u96 96),(R (R Z7376 u104 104) u128 128),(R u1 Z4 1)⟩,⟨(R Z1041 u116 116),(R Z5073 u78 78),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6096,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2953 57),Z6905,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z129 65),Z4258,(R (R (R Z7580 u21 21) u85 85) u104 104),(R u65 Z129 65)⟩,⟨(R u72 Z1243 72),(R Z5192 u78 78),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2159 108),(R Z6372 u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3233,(R (R Z7011 u104 104) u111 111),Z3233,Z3233⟩⟩,⟨⟨Z478,Z4464,(R Z7735 u110 110),Z478⟩,⟨(R u27 Z1403 27),Z5507,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2585,(R (R Z6608 u104 104) u110 110),Z2585,Z2585⟩,⟨Z3491,Z7119,Z3491,Z3491⟩⟩,⟨⟨Z901,Z4626,Z901,Z901⟩,⟨(R u91 Z1592 91),Z5788,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2794,Z6804,Z2794,Z2794⟩,⟨Z3708,Z7236,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4116 u76 76),Z7502,(R u65 Z25 65)⟩,⟨Z1134,(R Z5097 u78 78),Z1134,Z1134⟩,⟨(R u101 Z1937 101),Z6170,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6926 u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4306,(R (R Z7602 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1328,(R (R Z5369 u56 56) u96 96),Z1328,Z1328⟩,⟨(R u108 Z2257 108),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3318,(R (R Z7040 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z579,(R Z4518 u96 96),(R (R Z7770 u104 104) u110 110),Z579⟩,⟨(R Z1495 u85 85),(R Z5602 u96 96),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2639,Z6720,Z2639,Z2639⟩,⟨Z3550,(R (R Z7146 u104 104) u110 110),Z3550,Z3550⟩⟩,⟨⟨Z923,(R Z4696 u56 56),Z923,Z923⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5899,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2827 u56 56),(R Z6824 u111 111),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3805,(R (R Z7266 u104 104) u110 110),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4166 u78 78),(R Z7530 u128 128),(R u1 Z41 1)⟩,⟨Z1158,(R Z5124 u78 78),Z1158,Z1158⟩,⟨(R u101 Z1997 101),Z6221,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z3118 57),(R (R Z6960 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z324 u8 8),Z4358,Z7633,(R Z324 u8 8)⟩,⟨(R u27 Z1363 27),Z5431,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2325 u110 110) u111 111),(R Z6464 u104 104),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,⟨Z3359,(R Z7060 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z676,(R Z4552 u96 96),(R (R Z7810 u104 104) u111 111),Z676⟩,⟨Z1512,(R Z5703 u56 56),Z1512,Z1512⟩,⟨(R (R u52 Z2669 52) u56 56),Z6745,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,⟨Z3595,Z7178,Z3595,Z3595⟩⟩,⟨⟨(R u27 Z947 27),Z4728,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1788,Z5990,Z1788,Z1788⟩,⟨Z2889,(R Z6851 u111 111),Z2889,Z2889⟩,⟨Z3840,(R Z7314 u110 110),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4212 u79 79) u96 96),(R Z7558 u111 111),(R u1 Z89 1)⟩,⟨Z1199,(R (R Z5153 u56 56) u78 78),Z1199,Z1199⟩,⟨(R u121 Z2106 121),(R (R Z6349 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3173,Z6983,Z3173,Z3173⟩⟩,⟨⟨Z429,Z4416,(R Z7675 u110 110),Z429⟩,⟨(R u91 Z1385 91),(R Z5461 u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2516 121),(R Z6538 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3432,(R (R Z7097 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R Z747 u16 16),Z4585,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5748 u56 56) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2753,Z6768,Z2753,Z2753⟩,⟨Z3639,(R Z7214 u128 128),Z3639,Z3639⟩⟩,⟨⟨Z1003,(R (R Z5002 u76 76) u96 96),Z1003,Z1003⟩,⟨(R u52 Z1828 52),Z6054,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2935 121),Z6884,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3883,Z7344,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4088 u76 76),(R (R Z7387 u110 110) u128 128),(R u1 Z8 1)⟩,⟨Z1108,(R Z5082 u78 78),Z1108,Z1108⟩,⟨(R u101 Z1892 101),Z6114,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2973 121),(R Z6909 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z161,(R Z4272 u96 96),(R (R Z7586 u21 21) u85 85),Z161⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5258 u79 79) u96 96),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2181,Z6395,Z2181,Z2181⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7022 u110 110) u111 111),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4474,(R (R Z7743 u104 104) u111 111),(R (R Z506 u76 76) u78 78)⟩,⟨(R u91 Z1424 91),Z5550,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2589 u116 116),(R (R Z6626 u104 104) u128 128),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3514,(R Z7129 u104 104),Z3514,Z3514⟩⟩,⟨⟨Z906,Z4638,Z906,Z906⟩,⟨Z1617,(R Z5853 u56 56),Z1617,Z1617⟩,⟨Z2798,(R (R Z6808 u21 21) u85 85),Z2798,Z2798⟩,⟨Z3719,Z7246,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4126 u78 78),(R Z7507 u111 111),(R u65 Z29 65)⟩,⟨Z1139,(R Z5101 u78 78),Z1139,Z1139⟩,⟨Z1958,(R (R Z6182 u21 21) u85 85),Z1958,Z1958⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6931 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4314,(R (R (R (R Z7607 u21 21) u85 85) u104 104) u111 111),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1344,Z5379,Z1344,Z1344⟩,⟨(R u112 (R u108 Z2266 108) 112),(R (R (R Z6425 u21 21) u85 85) u110 110),(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,⟨Z3326,Z7044,Z3326,Z3326⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4530 u96 96),(R (R Z7775 u104 104) u128 128),(R (R Z590 u16 16) u44 44)⟩,⟨Z1500,(R Z5613 u56 56),Z1500,Z1500⟩,⟨(R Z2645 u116 116),(R Z6725 u110 110),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3570,(R Z7160 u110 110),Z3570,Z3570⟩⟩,⟨⟨Z927,Z4704,Z927,Z927⟩,⟨(R Z1734 u38 38),Z5958,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2837,Z6830,Z2837,Z2837⟩,⟨Z3813,(R (R Z7271 u104 104) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4176 u56 56) u78 78),Z7536,(R u1 Z45 1)⟩,⟨(R Z1170 u21 21),(R (R Z5134 u56 56) u78 78),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),Z6237,(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨(R u121 Z3137 121),(R (R (R Z6965 u21 21) u85 85) u110 110),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4368,(R Z7647 u111 111),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1372 27),Z5440,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6483,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3376,Z7083,Z3376,Z3376⟩⟩,⟨⟨Z680,Z4560,(R (R Z7834 u110 110) u111 111),Z680⟩,⟨Z1516,(R Z5714 u96 96),Z1516,Z1516⟩,⟨Z2700,Z6752,Z2700,Z2700⟩,⟨Z3604,Z7185,Z3604,Z3604⟩⟩,⟨⟨(R u91 Z967 91),(R (R (R Z4910 u76 76) u78 78) u96 96),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1808,(R Z5998 u104 104),Z1808,Z1808⟩,⟨(R (R (R Z2911 u104 104) u116 116) u128 128),(R (R Z6857 u104 104) u110 110),(R (R (R Z2911 u104 104) u116 116) u128 128),(R (R (R Z2911 u104 104) u116 116) u128 128)⟩,⟨Z3859,(R Z7319 u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4222 u79 79),(R Z7566 u128 128),(R u1 Z99 1)⟩,⟨Z1203,(R Z5163 u78 78),Z1203,Z1203⟩,⟨Z2122,Z6354,Z2122,Z2122⟩,⟨Z3180,(R Z6995 u110 110),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z443 65),Z4432,Z7685,(R u65 Z443 65)⟩,⟨(R u91 Z1390 91),Z5470,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2541,Z6564,Z2541,Z2541⟩,⟨Z3437,(R (R (R Z7102 u21 21) u85 85) u111 111),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z840 1),Z4590,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5760,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2771,(R Z6774 u111 111),Z2771,Z2771⟩,⟨Z3645,(R (R Z7218 u21 21) u85 85),Z3645,Z3645⟩⟩,⟨⟨(R u52 Z1009 52),(R (R Z5011 u76 76) u96 96),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u52 Z1837 52),Z6064,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2941 121),Z6889,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3891,Z7353,Z3891,Z3891⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4102 u76 76),(R (R Z7490 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z1112,(R Z5086 u78 78),Z1112,Z1112⟩,⟨(R u101 Z1896 101),Z6126,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2977 121),(R Z6916 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z166 u8 8),Z4290,(R (R (R Z7591 u21 21) u85 85) u110 110),(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5316 u96 96),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2205 108),(R (R Z6405 u21 21) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3265,(R Z7028 u111 111),Z3265,Z3265⟩⟩,⟨⟨(R Z510 u78 78),(R Z4498 u56 56),(R (R Z7754 u110 110) u111 111),(R Z510 u78 78)⟩,⟨(R Z1468 u21 21),Z5585,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R Z2593 u116 116),(R Z6683 u111 111),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3536,Z7135,Z3536,Z3536⟩⟩,⟨⟨Z911,(R Z4678 u56 56),Z911,Z911⟩,⟨(R Z1630 u16 16),(R Z5863 u56 56),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2802,(R (R (R Z6813 u21 21) u85 85) u111 111),Z2802,Z2802⟩,⟨Z3746,Z7255,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4140 u78 78),(R Z7516 u110 110),(R u65 Z33 65)⟩,⟨(R Z1143 u85 85),(R Z5110 u78 78),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1962 37),(R Z6201 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u52 Z3070 52),Z6950,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4326 u96 96),(R (R (R (R Z7618 u21 21) u85 85) u110 110) u111 111),(R (R Z270 u8 8) u38 38)⟩,⟨Z1351,Z5403,Z1351,Z1351⟩,⟨(R u37 Z2281 37),(R (R (R Z6430 u21 21) u85 85) u111 111),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3335,Z7050,Z3335,Z3335⟩⟩,⟨⟨Z640,(R (R Z4538 u56 56) u96 96),(R Z7789 u111 111),Z640⟩,⟨Z1504,Z5642,Z1504,Z1504⟩,⟨(R u52 Z2651 52),(R Z6730 u128 128),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3577,(R Z7165 u111 111),Z3577,Z3577⟩⟩,⟨⟨Z931,(R Z4712 u56 56),Z931,Z931⟩,⟨Z1760,Z5973,Z1760,Z1760⟩,⟨Z2842,(R Z6840 u104 104),Z2842,Z2842⟩,⟨Z3818,(R Z7285 u111 111),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4184 u78 78),(R (R Z7541 u104 104) u111 111),(R u65 Z65 65)⟩,⟨Z1183,(R (R Z5139 u78 78) u96 96),Z1183,Z1183⟩,⟨Z2064,Z6249,Z2064,Z2064⟩,⟨(R u121 Z3144 121),(R (R (R Z6970 u21 21) u85 85) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4384,(R Z7654 u110 110),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1377 27),Z5444,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2395,Z6495,Z2395,Z2395⟩,⟨Z3384,(R Z7087 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z690,Z4572,Z690,Z690⟩,⟨Z1520,(R Z5722 u96 96),Z1520,Z1520⟩,⟨(R u37 Z2712 37),(R Z6756 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3616,Z7203,Z3616,Z3616⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4948 u56 56) u76 76),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1815,Z6032,Z1815,Z1815⟩,⟨(R u57 Z2924 57),(R (R Z6869 u110 110) u111 111),(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3864,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4240 u56 56) u79 79),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u1 Z104 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5179 u56 56) u78 78),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2135,Z6362,Z2135,Z2135⟩,⟨(R Z3206 u128 128),(R Z7000 u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z459,Z4448,Z7695,Z459⟩,⟨(R u27 Z1395 27),(R Z5484 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u52 Z2555 52),(R Z6572 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3446,Z7108,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z872 65),(R Z4606 u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1559 27),(R Z5775 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6793 u21 21) u85 85),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3670,(R (R Z7224 u21 21) u85 85),Z3670,Z3670⟩⟩,⟨⟨Z1026,(R (R Z5051 u56 56) u76 76),Z1026,Z1026⟩,⟨(R u108 Z1853 108),(R Z6072 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2945 121),(R Z6893 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R (R Z4052 u76 76) u78 78),Z7360,(R (R Z4052 u76 76) u78 78),(R (R Z4052 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4108 u56 56) u76 76),(R (R (R Z7495 u21 21) u85 85) u110 110),(R u65 Z21 65)⟩,⟨(R Z1120 u21 21),(R Z5092 u78 78),(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u101 Z1901 101),Z6158,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2981 121),Z6921,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4298 u56 56),(R (R (R Z7596 u21 21) u85 85) u128 128),(R u72 Z186 72)⟩,⟨Z1307,Z5342,Z1307,Z1307⟩,⟨(R u108 Z2251 108),(R (R Z6410 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R Z3285 u48 48) u56 56),(R Z7035 u128 128),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z4506,(R Z7761 u111 111),(R u27 Z531 27)⟩,⟨Z1477,(R Z5594 u56 56),Z1477,Z1477⟩,⟨(R u52 Z2604 52),Z6715,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3542,(R Z7140 u111 111),Z3542,Z3542⟩⟩,⟨⟨Z918,Z4686,Z918,Z918⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5870 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2806,Z6819,Z2806,Z2806⟩,⟨Z3756,(R Z7260 u111 111),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4150 u78 78),(R Z7525 u110 110),(R u1 Z37 1)⟩,⟨Z1148,(R Z5115 u78 78),Z1148,Z1148⟩,⟨(R u37 Z1972 37),(R Z6209 u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3105,Z6956,Z3105,Z3105⟩⟩,⟨⟨(R Z298 u78 78),Z4346,(R (R (R Z7624 u21 21) u85 85) u111 111),(R Z298 u78 78)⟩,⟨Z1355,Z5409,Z1355,Z1355⟩,⟨(R u37 Z2294 37),Z6449,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3351,(R (R Z7055 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R (R Z665 u78 78) u79 79),(R Z4544 u96 96),(R (R Z7805 u104 104) u110 110),(R (R Z665 u78 78) u79 79)⟩,⟨Z1508,(R Z5668 u56 56),Z1508,Z1508⟩,⟨(R u52 Z2661 52),Z6736,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3589,Z7174,Z3589,Z3589⟩⟩,⟨⟨Z935,(R Z4720 u56 56),Z935,Z935⟩,⟨Z1765,(R (R Z5979 u21 21) u85 85),Z1765,Z1765⟩,⟨Z2855,Z6846,Z2855,Z2855⟩,⟨Z3833,Z7309,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4198 u79 79),(R (R Z7552 u110 110) u111 111),(R u65 Z69 65)⟩,⟨(R Z1195 u85 85),(R (R Z5145 u78 78) u96 96),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2086,(R Z6262 u104 104),Z2086,Z2086⟩,⟨Z3160,(R Z6976 u110 110),Z3160,Z3160⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z4408 u56 56),(R (R Z7662 u104 104) u111 111),(R (R u72 Z402 72) u104 104)⟩,⟨(R u91 Z1381 91),(R Z5455 u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2404 u48 48),(R Z6509 u110 110),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3403,Z7093,Z3403,Z3403⟩⟩,⟨⟨Z739,Z4578,Z739,Z739⟩,⟨Z1531,(R Z5740 u96 96),Z1531,Z1531⟩,⟨(R u101 Z2732 101),Z6762,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3632,(R Z7207 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z992,(R Z4965 u76 76),Z992,Z992⟩,⟨(R u52 Z1821 52),(R (R Z6049 u21 21) u85 85),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2931 121),(R Z6876 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3875,Z7333,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4250 u79 79),(R (R Z7576 u21 21) u85 85),(R u65 Z118 65)⟩,⟨(R u72 Z1233 72),(R (R Z5187 u56 56) u78 78),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2147 108),Z6367,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z3210 u110 110) u128 128),Z7006,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z471,(R Z4456 u56 56),(R Z7720 u110 110),Z471⟩,⟨(R u27 Z1399 27),(R Z5503 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2573,(R Z6598 u128 128),Z2573,Z2573⟩,⟨Z3465,(R Z7113 u111 111),Z3465,Z3465⟩⟩,⟨⟨Z890,Z4614,Z890,Z890⟩,⟨(R u27 Z1566 27),Z5780,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2790,(R Z6798 u104 104),Z2790,Z2790⟩,⟨Z3692,Z7229,Z3692,Z3692⟩⟩,⟨⟨(R Z1037 u116 116),(R (R (R Z5062 u78 78) u79 79) u96 96),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1880 37),(R Z6084 u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2949 57),(R Z6900 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨(R Z4064 u76 76),(R (R Z7371 u104 104) u110 110),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4082 u76 76),(R (R Z7383 u110 110) u111 111),(R u1 Z5 1)⟩,⟨Z1095,(R Z5075 u78 78),Z1095,Z1095⟩,⟨(R u101 Z1889 101),(R Z6098 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2954 57),Z6906,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z130 65),Z4264,(R (R (R Z7582 u21 21) u85 85) u110 110),(R u65 Z130 65)⟩,⟨(R u72 Z1246 72),(R (R Z5211 u79 79) u96 96),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2163,(R Z6377 u110 110),Z2163,Z2163⟩,⟨Z3234,(R Z7013 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z481,Z4468,Z7739,Z481⟩,⟨(R u27 Z1404 27),Z5508,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2586,(R Z6618 u104 104),Z2586,Z2586⟩,⟨Z3495,(R Z7122 u110 110),Z3495,Z3495⟩⟩,⟨⟨Z903,Z4628,Z903,Z903⟩,⟨(R u91 Z1597 91),(R Z5812 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2795,(R Z6805 u128 128),Z2795,Z2795⟩,⟨Z3713,Z7238,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4118 u76 76),Z7503,(R u65 Z26 65)⟩,⟨Z1136,(R (R Z5098 u56 56) u78 78),Z1136,Z1136⟩,⟨(R u101 Z1938 101),Z6172,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6927 u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4308,(R (R Z7603 u21 21) u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1329,Z5376,Z1329,Z1329⟩,⟨(R u112 (R u108 Z2260 108) 112),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,⟨Z3319,Z7041,Z3319,Z3319⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4520 u96 96),(R (R Z7771 u104 104) u111 111),(R (R Z587 u16 16) u44 44)⟩,⟨Z1496,(R (R Z5604 u56 56) u96 96),Z1496,Z1496⟩,⟨(R Z2641 u116 116),Z6721,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3563,(R (R Z7147 u104 104) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z924,Z4698,Z924,Z924⟩,⟨Z1712,(R (R Z5902 u21 21) u85 85),Z1712,Z1712⟩,⟨(R Z2830 u56 56),Z6826,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3809,(R (R Z7267 u104 104) u111 111),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4168 u78 78),(R Z7531 u104 104),(R u1 Z42 1)⟩,⟨Z1167,(R Z5125 u78 78),Z1167,Z1167⟩,⟨(R u101 Z2000 101),Z6223,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z3123 57),(R (R Z6961 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u72 Z332 72),Z4360,Z7643,(R u72 Z332 72)⟩,⟨(R u27 Z1365 27),(R Z5432 u96 96),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2336,(R Z6469 u110 110),Z2336,Z2336⟩,⟨Z3372,(R Z7063 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z677,Z4554,(R (R (R Z7811 u104 104) u111 111) u128 128),Z677⟩,⟨Z1513,(R Z5704 u56 56),Z1513,Z1513⟩,⟨(R (R u52 Z2670 52) u56 56),Z6748,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3596,(R Z7180 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u27 Z953 27),Z4730,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1797,Z5993,Z1797,Z1797⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),Z6853,(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,⟨Z3841,(R Z7315 u111 111),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4214 u79 79),(R Z7559 u111 111),(R u1 Z90 1)⟩,⟨(R Z1200 u85 85),(R Z5154 u78 78),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z6350 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3174,(R Z6986 u110 110),Z3174,Z3174⟩⟩,⟨⟨(R u65 Z434 65),Z4424,(R Z7676 u110 110),(R u65 Z434 65)⟩,⟨(R u91 Z1387 91),(R Z5462 u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2529 121),(R Z6540 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3433,(R (R Z7098 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R Z749 u16 16),Z4586,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1548 u96 96),(R (R Z5749 u56 56) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2758,Z6769,Z2758,Z2758⟩,⟨Z3641,(R (R Z7215 u21 21) u85 85),Z3641,Z3641⟩⟩,⟨⟨(R u52 Z1005 52),(R (R Z5003 u76 76) u96 96),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u52 Z1830 52),Z6056,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2938 121),Z6885,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3885,(R Z7347 u110 110),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4090 u76 76),(R (R Z7391 u111 111) u128 128),(R u1 Z9 1)⟩,⟨Z1109,(R Z5083 u78 78),Z1109,Z1109⟩,⟨(R u101 Z1893 101),(R (R Z6117 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2974 121),(R Z6911 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z162 u8 8),Z4276,(R (R (R Z7587 u21 21) u85 85) u128 128),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5273 u56 56) u79 79),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),(R (R Z6401 u21 21) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3259 u128 128),(R Z7024 u110 110),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4476,(R Z7745 u104 104),(R (R Z507 u76 76) u78 78)⟩,⟨(R u91 Z1429 91),(R Z5582 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2590 u116 116),(R (R Z6627 u104 104) u128 128),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3527,(R Z7131 u110 110),Z3527,Z3527⟩⟩,⟨⟨Z907,Z4640,Z907,Z907⟩,⟨Z1621,Z5854,Z1621,Z1621⟩,⟨Z2799,(R (R Z6809 u21 21) u85 85),Z2799,Z2799⟩,⟨Z3722,Z7248,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4132 u78 78),Z7509,(R u65 Z30 65)⟩,⟨Z1140,(R (R Z5104 u78 78) u96 96),Z1140,Z1140⟩,⟨(R u37 Z1959 37),Z6189,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6946 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z247,Z4318,(R (R (R Z7609 u21 21) u85 85) u104 104),Z247⟩,⟨Z1345,Z5380,Z1345,Z1345⟩,⟨(R u108 (R Z2273 u76 76) 108),(R (R (R Z6426 u21 21) u85 85) u110 110),(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,⟨Z3327,(R Z7045 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4532 u96 96),(R Z7784 u110 110),(R (R Z591 u16 16) u44 44)⟩,⟨Z1501,Z5615,Z1501,Z1501⟩,⟨Z2646,(R Z6726 u111 111),Z2646,Z2646⟩,⟨Z3572,(R Z7161 u110 110),Z3572,Z3572⟩⟩,⟨⟨Z928,Z4706,Z928,Z928⟩,⟨(R Z1735 u38 38),Z5961,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2839,(R Z6833 u110 110),Z2839,Z2839⟩,⟨Z3814,(R (R Z7278 u110 110) u111 111),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4178 u78 78),Z7537,(R u65 Z62 65)⟩,⟨Z1173,(R Z5135 u78 78),Z1173,Z1173⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6241 u21 21) u85 85),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z3138 121),(R (R (R Z6966 u21 21) u85 85) u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4374,Z7649,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1373 27),Z5441,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6484,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩,⟨⟨Z681,Z4566,(R (R Z7835 u110 110) u111 111),Z681⟩,⟨Z1517,(R Z5715 u96 96),Z1517,Z1517⟩,⟨(R u37 Z2703 37),Z6753,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3613,Z7186,Z3613,Z3613⟩⟩,⟨⟨(R u91 Z970 91),(R (R (R Z4917 u56 56) u76 76) u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1812,(R Z6005 u110 110),Z1812,Z1812⟩,⟨(R u57 Z2915 57),(R (R Z6858 u104 104) u111 111),(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3860,(R (R Z7320 u21 21) u85 85),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4232 u79 79),(R (R Z7567 u21 21) u85 85),(R u1 Z100 1)⟩,⟨Z1206,(R (R Z5168 u56 56) u78 78),Z1206,Z1206⟩,⟨Z2124,Z6355,Z2124,Z2124⟩,⟨Z3193,(R Z6996 u111 111),Z3193,Z3193⟩⟩,⟨⟨(R u65 Z447 65),Z4436,Z7688,(R u65 Z447 65)⟩,⟨(R u91 Z1391 91),Z5472,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u52 Z2544 52),(R Z6568 u128 128),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3439,(R (R Z7104 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨(R Z852 u21 21),Z4600,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1553,(R Z5764 u56 56),Z1553,Z1553⟩,⟨(R (R Z2774 u38 38) u56 56),Z6776,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3660,(R (R (R Z7219 u21 21) u85 85) u104 104),Z3660,Z3660⟩⟩,⟨⟨Z1010,(R (R Z5017 u56 56) u76 76),Z1010,Z1010⟩,⟨(R Z1840 u44 44),Z6066,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2942 121),Z6890,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z3959 u56 56),(R Z7354 u104 104),(R Z3959 u56 56),(R Z3959 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4104 u76 76),(R (R Z7491 u21 21) u85 85),(R u1 Z18 1)⟩,⟨Z1114,(R Z5089 u78 78),Z1114,Z1114⟩,⟨(R u101 Z1897 101),Z6130,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2978 121),Z6918,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z167 u8 8),Z4292,(R (R (R Z7592 u21 21) u85 85) u111 111),(R Z167 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5321,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2211,(R (R Z6406 u21 21) u85 85),Z2211,Z2211⟩,⟨Z3268,(R Z7029 u111 111),Z3268,Z3268⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4500 u56 56),(R Z7756 u110 110),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1469 u21 21),Z5586,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2594,(R (R Z6688 u111 111) u128 128),Z2594,Z2594⟩,⟨Z3538,(R Z7136 u128 128),Z3538,Z3538⟩⟩,⟨⟨Z913,(R Z4680 u56 56),Z913,Z913⟩,⟨(R Z1632 u16 16),(R Z5864 u56 56),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2803,(R (R Z6815 u21 21) u85 85),Z2803,Z2803⟩,⟨Z3749,(R Z7256 u128 128),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4144 u78 78),Z7520,(R u65 Z34 65)⟩,⟨(R Z1144 u85 85),(R (R Z5111 u56 56) u78 78),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1969 37),(R Z6202 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z3075 u44 44),(R Z6951 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4328 u96 96),(R (R (R Z7620 u21 21) u85 85) u110 110),(R (R Z271 u8 8) u38 38)⟩,⟨Z1352,(R Z5404 u56 56),Z1352,Z1352⟩,⟨(R u37 Z2285 37),(R (R Z6437 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3337,Z7051,Z3337,Z3337⟩⟩,⟨⟨Z642,(R (R Z4539 u56 56) u96 96),(R (R Z7790 u111 111) u128 128),Z642⟩,⟨Z1505,(R Z5648 u56 56),Z1505,Z1505⟩,⟨(R u52 Z2655 52),Z6731,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3578,(R (R Z7166 u111 111) u128 128),Z3578,Z3578⟩⟩,⟨⟨Z932,(R Z4714 u56 56),Z932,Z932⟩,⟨Z1761,Z5974,Z1761,Z1761⟩,⟨Z2850,(R Z6842 u110 110),Z2850,Z2850⟩,⟨Z3823,(R Z7291 u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4186 u78 78),(R Z7543 u104 104),(R u65 Z66 65)⟩,⟨Z1184,(R (R Z5140 u78 78) u96 96),Z1184,Z1184⟩,⟨(R u57 Z2067 57),Z6254,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3150 121),Z6972,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u72 Z391 72),Z4386,(R Z7655 u111 111),(R u72 Z391 72)⟩,⟨(R u91 Z1378 91),(R Z5450 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2398,Z6497,Z2398,Z2398⟩,⟨Z3385,(R Z7089 u110 110),Z3385,Z3385⟩⟩,⟨⟨Z691,(R Z4574 u56 56),Z691,Z691⟩,⟨Z1521,(R Z5724 u96 96),Z1521,Z1521⟩,⟨(R u37 Z2714 37),(R Z6758 u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3617,Z7204,Z3617,Z3617⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z4955 u76 76) u96 96),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1817,Z6034,Z1817,Z1817⟩,⟨(R u57 Z2925 57),(R Z6871 u110 110),(R u57 Z2925 57),(R u57 Z2925 57)⟩,⟨Z3866,(R (R (R Z7326 u21 21) u85 85) u110 110),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4242 u79 79),(R (R (R Z7572 u21 21) u85 85) u110 110),(R u65 Z115 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5180 u78 78),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2140 u44 44),Z6363,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7001 u104 104),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z460,Z4450,(R Z7696 u128 128),Z460⟩,⟨(R u27 Z1396 27),Z5494,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u52 Z2557 52),(R Z6581 u111 111),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3456,Z7109,Z3456,Z3456⟩⟩,⟨⟨(R Z878 u85 85),(R Z4608 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),Z5776,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2784,Z6794,Z2784,Z2784⟩,⟨Z3689,(R (R Z7225 u21 21) u85 85),Z3689,Z3689⟩⟩,⟨⟨Z1027,(R (R Z5052 u56 56) u76 76),Z1027,Z1027⟩,⟨(R u108 Z1859 108),(R Z6077 u110 110),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2946,(R Z6896 u111 111),Z2946,Z2946⟩,⟨(R (R Z4054 u76 76) u79 79),(R Z7361 u128 128),(R (R Z4054 u76 76) u79 79),(R (R Z4054 u76 76) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4110 u76 76),(R (R (R Z7496 u21 21) u85 85) u111 111),(R u65 Z22 65)⟩,⟨Z1121,(R Z5093 u78 78),Z1121,Z1121⟩,⟨(R u101 Z1902 101),Z6159,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2982 121),Z6922,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4300 u56 56),(R (R (R Z7597 u21 21) u85 85) u104 104),(R Z191 u76 76)⟩,⟨Z1321,(R Z5348 u56 56),Z1321,Z1321⟩,⟨(R u108 Z2252 108),(R (R Z6411 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3288 u48 48) u56 56),(R Z7036 u128 128),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4512,(R (R Z7762 u111 111) u128 128),(R u91 Z554 91)⟩,⟨Z1483,Z5596,Z1483,Z1483⟩,⟨Z2632,Z6717,Z2632,Z2632⟩,⟨Z3545,Z7142,Z3545,Z3545⟩⟩,⟨⟨Z920,Z4688,Z920,Z920⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5871 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2817,Z6820,Z2817,Z2817⟩,⟨Z3763,Z7262,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4152 u78 78),(R Z7526 u111 111),(R u1 Z38 1)⟩,⟨Z1154,(R (R Z5116 u78 78) u96 96),Z1154,Z1154⟩,⟨(R u37 Z1973 37),(R Z6211 u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z3106 57),Z6957,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z300,Z4348,(R (R (R Z7625 u21 21) u85 85) u111 111),Z300⟩,⟨Z1356,(R Z5412 u56 56),Z1356,Z1356⟩,⟨(R u37 Z2296 37),Z6458,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩,⟨⟨(R (R Z666 u78 78) u79 79),(R Z4546 u96 96),(R (R Z7806 u104 104) u110 110),(R (R Z666 u78 78) u79 79)⟩,⟨Z1509,Z5670,Z1509,Z1509⟩,⟨(R u52 Z2662 52),Z6737,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3591,(R (R Z7175 u21 21) u85 85),Z3591,Z3591⟩⟩,⟨⟨Z936,Z4722,Z936,Z936⟩,⟨Z1773,(R (R Z5980 u21 21) u85 85),Z1773,Z1773⟩,⟨Z2856,(R Z6847 u128 128),Z2856,Z2856⟩,⟨Z3835,Z7310,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4202 u79 79),(R Z7554 u110 110),(R u65 Z70 65)⟩,⟨(R Z1196 u85 85),(R (R Z5146 u78 78) u96 96),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2096 121),(R Z6269 u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3161,(R Z6977 u111 111),Z3161,Z3161⟩⟩,⟨⟨Z406,Z4410,(R Z7664 u104 104),Z406⟩,⟨(R u91 Z1382 91),(R Z5458 u96 96),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2406 u48 48),(R Z6513 u111 111),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3413,(R Z7094 u128 128),Z3413,Z3413⟩⟩,⟨⟨Z742,Z4580,Z742,Z742⟩,⟨Z1533,(R Z5741 u96 96),Z1533,Z1533⟩,⟨(R u101 Z2734 101),Z6765,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3633,(R Z7209 u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u52 Z999 52),(R (R Z4980 u76 76) u96 96),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1822,(R (R Z6050 u21 21) u85 85),Z1822,Z1822⟩,⟨(R u121 Z2932 121),(R (R Z6877 u111 111) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3879,(R Z7335 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4252 u79 79),(R (R (R Z7577 u21 21) u85 85) u128 128),(R u65 Z125 65)⟩,⟨Z1234,(R (R Z5188 u56 56) u78 78),Z1234,Z1234⟩,⟨Z2152,(R Z6369 u104 104),Z2152,Z2152⟩,⟨Z3211,Z7007,Z3211,Z3211⟩⟩,⟨⟨Z472,Z4458,(R Z7721 u110 110),Z472⟩,⟨(R u27 Z1400 27),(R Z5504 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2574,(R Z6600 u128 128),Z2574,Z2574⟩,⟨Z3477,Z7115,Z3477,Z3477⟩⟩,⟨⟨Z894,Z4616,Z894,Z894⟩,⟨(R u27 Z1570 27),(R Z5783 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2791,(R Z6800 u110 110),Z2791,Z2791⟩,⟨Z3694,(R Z7230 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R Z1038 u116 116),(R (R (R Z5069 u56 56) u78 78) u79 79),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1881 37),Z6089,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2950 57),Z6901,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R Z4072 u76 76),(R (R Z7372 u104 104) u111 111),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4084 u76 76),(R Z7385 u110 110),(R u1 Z6 1)⟩,⟨Z1106,(R (R Z5077 u78 78) u96 96),Z1106,Z1106⟩,⟨(R u101 Z1890 101),(R Z6100 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2955 57),Z6907,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z139,Z4266,(R (R (R Z7583 u21 21) u85 85) u111 111),Z139⟩,⟨(R Z1249 u96 96),(R (R Z5218 u56 56) u79 79),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R Z2168 u110 110),(R Z6382 u111 111),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z3237,(R Z7014 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z484,(R Z4470 u96 96),(R Z7740 u128 128),Z484⟩,⟨Z1420,(R (R Z5538 u56 56) u96 96),Z1420,Z1420⟩,⟨Z2587,(R Z6620 u104 104),Z2587,Z2587⟩,⟨Z3508,Z7126,Z3508,Z3508⟩⟩,⟨⟨Z904,Z4632,Z904,Z904⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5813 u56 56),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2796,(R (R Z6806 u21 21) u85 85),Z2796,Z2796⟩,⟨Z3716,Z7239,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4120 u76 76),(R Z7504 u104 104),(R u65 Z27 65)⟩,⟨Z1137,(R Z5099 u78 78),Z1137,Z1137⟩,⟨(R u101 Z1941 101),Z6178,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6929,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4310,(R (R (R Z7604 u21 21) u85 85) u128 128),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1330,Z5377,Z1330,Z1330⟩,⟨(R u112 (R u108 Z2261 108) 112),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,⟨Z3321,Z7042,Z3321,Z3321⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4522 u96 96),(R Z7773 u104 104),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1498 u85 85),(R Z5605 u96 96),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2642 u116 116),Z6722,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3564,(R Z7150 u104 104),Z3564,Z3564⟩⟩,⟨⟨Z925,Z4700,Z925,Z925⟩,⟨Z1726,Z5954,Z1726,Z1726⟩,⟨(R Z2831 u56 56),Z6827,(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3810,(R Z7269 u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4170 u78 78),(R Z7533 u110 110),(R u1 Z43 1)⟩,⟨Z1168,(R (R Z5127 u78 78) u96 96),Z1168,Z1168⟩,⟨(R (R Z2009 u104 104) u111 111),Z6227,(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨(R u121 Z3132 121),(R (R Z6962 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z352 u79 79),Z4362,(R Z7644 u104 104),(R Z352 u79 79)⟩,⟨(R u27 Z1367 27),Z5433,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2348,(R Z6473 u111 111),Z2348,Z2348⟩,⟨Z3373,Z7065,Z3373,Z3373⟩⟩,⟨⟨Z678,Z4556,(R (R Z7816 u104 104) u128 128),Z678⟩,⟨Z1514,(R Z5708 u96 96),Z1514,Z1514⟩,⟨(R (R u52 Z2672 52) u56 56),Z6750,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3602,(R Z7182 u110 110),Z3602,Z3602⟩⟩,⟨⟨(R u27 Z954 27),Z4732,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,Z5994,Z1799,Z1799⟩,⟨(R (R Z2908 u104 104) u116 116),Z6854,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,⟨Z3854,Z7317,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4216 u79 79),(R (R Z7560 u111 111) u128 128),(R u1 Z91 1)⟩,⟨Z1201,(R Z5155 u78 78),Z1201,Z1201⟩,⟨Z2112,(R (R Z6351 u21 21) u85 85),Z2112,Z2112⟩,⟨Z3178,Z6992,Z3178,Z3178⟩⟩,⟨⟨(R u65 Z437 65),(R Z4428 u96 96),(R Z7679 u111 111),(R u65 Z437 65)⟩,⟨(R u91 Z1388 91),(R Z5463 u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2532 121),(R Z6548 u110 110),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3434,(R (R (R Z7099 u21 21) u85 85) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z830,Z4587,Z830,Z830⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5750 u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2760,(R Z6771 u104 104),Z2760,Z2760⟩,⟨Z3642,(R (R Z7216 u21 21) u85 85),Z3642,Z3642⟩⟩,⟨⟨(R u52 Z1007 52),(R (R (R Z5008 u56 56) u76 76) u96 96),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1831,Z6058,Z1831,Z1831⟩,⟨(R u121 Z2939 121),Z6887,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3888,Z7350,Z3888,Z3888⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4098 u76 76),(R Z7396 u128 128),(R u1 Z10 1)⟩,⟨Z1110,(R (R Z5084 u56 56) u78 78),Z1110,Z1110⟩,⟨(R u101 Z1894 101),(R (R Z6118 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2975 121),Z6914,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z163 u8 8),Z4278,(R (R Z7588 u21 21) u85 85),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5307 u56 56) u79 79),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2194 u44 44),(R (R Z6402 u21 21) u85 85),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7025 u110 110),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4490,(R Z7746 u104 104),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1446 u76 76) u96 96),(R Z5583 u56 56),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R Z2591 u116 116),(R (R Z6628 u104 104) u128 128),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3530,(R Z7132 u111 111),Z3530,Z3530⟩⟩,⟨⟨Z909,Z4674,Z909,Z909⟩,⟨(R Z1627 u16 16),(R Z5857 u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2800,(R (R (R Z6810 u21 21) u85 85) u104 104),Z2800,Z2800⟩,⟨Z3742,(R Z7249 u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4134 u78 78),Z7510,(R u65 Z31 65)⟩,⟨Z1141,(R Z5105 u78 78),Z1141,Z1141⟩,⟨(R u37 Z1960 37),Z6196,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6947,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z264,Z4320,(R (R (R Z7610 u21 21) u85 85) u104 104),Z264⟩,⟨Z1347,Z5381,Z1347,Z1347⟩,⟨Z2276,(R (R (R Z6427 u21 21) u85 85) u110 110),Z2276,Z2276⟩,⟨Z3331,(R Z7047 u110 110),Z3331,Z3331⟩⟩,⟨⟨Z621,(R Z4534 u96 96),(R (R Z7786 u110 110) u128 128),Z621⟩,⟨Z1502,Z5616,Z1502,Z1502⟩,⟨(R u52 Z2649 52),Z6728,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3574,(R (R Z7162 u110 110) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z929,Z4708,Z929,Z929⟩,⟨(R Z1737 u38 38),Z5962,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2840,Z6837,Z2840,Z2840⟩,⟨Z3816,(R Z7281 u110 110),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4180 u78 78),(R Z7538 u128 128),(R u65 Z63 65)⟩,⟨(R Z1174 u21 21),(R Z5136 u78 78),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R Z6242 u21 21) u85 85),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3142 121),(R (R Z6968 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u72 Z385 72),(R Z4378 u96 96),Z7650,(R u72 Z385 72)⟩,⟨(R u27 Z1375 27),Z5442,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R Z2354 u38 38),Z6487,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3380,Z7085,Z3380,Z3380⟩⟩,⟨⟨Z688,Z4568,(R Z7846 u111 111),Z688⟩,⟨Z1518,(R Z5716 u96 96),Z1518,Z1518⟩,⟨(R u37 Z2706 37),Z6754,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3614,(R Z7187 u128 128),Z3614,Z3614⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4918 u76 76) u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1813,(R Z6009 u111 111),Z1813,Z1813⟩,⟨(R u57 Z2917 57),(R Z6860 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3861,(R (R Z7321 u21 21) u85 85),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4238 u56 56) u79 79),(R (R Z7568 u21 21) u85 85),(R u1 Z101 1)⟩,⟨Z1212,(R Z5170 u78 78),Z1212,Z1212⟩,⟨Z2126,Z6357,Z2126,Z2126⟩,⟨Z3202,Z6998,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z450 65),Z4438,(R Z7691 u110 110),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),Z5478,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u52 Z2553 52),(R Z6569 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3441,(R (R Z7105 u21 21) u85 85),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z859 65),Z4602,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),Z5767,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6777,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3661,(R (R (R Z7221 u21 21) u85 85) u110 110),Z3661,Z3661⟩⟩,⟨⟨Z1016,(R Z5019 u76 76),Z1016,Z1016⟩,⟨(R u108 Z1846 108),Z6068,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2943 121),Z6891,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3962,(R Z7356 u110 110),Z3962,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4106 u56 56) u76 76),(R (R Z7492 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z1115,(R Z5090 u78 78),Z1115,Z1115⟩,⟨(R u101 Z1898 101),(R Z6138 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2979 121),(R (R Z6919 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u72 Z173 72),Z4294,(R (R Z7594 u21 21) u85 85),(R u72 Z173 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5323 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2222 u111 111),(R (R Z6408 u21 21) u85 85),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨Z3271,(R (R Z7030 u111 111) u128 128),Z3271,Z3271⟩⟩,⟨⟨(R u27 Z518 27),Z4502,(R (R Z7758 u110 110) u128 128),(R u27 Z518 27)⟩,⟨Z1470,(R Z5587 u96 96),Z1470,Z1470⟩,⟨(R u52 Z2597 52),Z6713,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3539,(R Z7137 u104 104),Z3539,Z3539⟩⟩,⟨⟨Z914,Z4682,Z914,Z914⟩,⟨Z1659,(R Z5865 u56 56),Z1659,Z1659⟩,⟨Z2804,(R (R Z6816 u21 21) u85 85),Z2804,Z2804⟩,⟨Z3750,(R Z7257 u104 104),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4146 u78 78) u96 96),Z7522,Z35⟩,⟨(R Z1145 u85 85),(R Z5112 u78 78),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1970 37),(R Z6203 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u108 Z3094 108),(R Z6953 u110 110),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z272 u38 38),Z4330,(R (R (R Z7621 u21 21) u85 85) u110 110),(R Z272 u38 38)⟩,⟨Z1353,Z5405,Z1353,Z1353⟩,⟨(R u37 Z2290 37),(R (R Z6438 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3339,(R Z7052 u128 128),Z3339,Z3339⟩⟩,⟨⟨Z643,(R (R Z4540 u56 56) u96 96),(R Z7795 u128 128),Z643⟩,⟨Z1506,(R (R Z5659 u56 56) u96 96),Z1506,Z1506⟩,⟨(R u52 Z2656 52),Z6734,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3579,(R Z7171 u128 128),Z3579,Z3579⟩⟩,⟨⟨Z933,(R Z4716 u56 56),Z933,Z933⟩,⟨Z1762,(R (R Z5977 u21 21) u85 85),Z1762,Z1762⟩,⟨Z2853,(R Z6843 u111 111),Z2853,Z2853⟩,⟨Z3824,(R (R Z7307 u21 21) u85 85),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4188 u78 78),(R Z7544 u104 104),(R u65 Z67 65)⟩,⟨Z1193,(R (R Z5142 u78 78) u96 96),Z1193,Z1193⟩,⟨(R u57 Z2074 57),Z6257,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z3155,Z6973,Z3155,Z3155⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4400,Z7657,(R u80 (R u72 Z393 72) 80)⟩,⟨(R u91 Z1379 91),Z5452,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z6498,Z2401,Z2401⟩,⟨Z3386,(R Z7090 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R Z694 u16 16),(R Z4575 u56 56),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1525,(R (R Z5728 u56 56) u96 96),Z1525,Z1525⟩,⟨(R Z2722 u21 21),(R Z6759 u111 111),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3619,Z7205,Z3619,Z3619⟩⟩,⟨⟨Z985,(R (R Z4962 u56 56) u76 76),Z985,Z985⟩,⟨Z1818,Z6036,Z1818,Z1818⟩,⟨(R u57 Z2928 57),(R Z6872 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3868,(R (R Z7329 u21 21) u85 85),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4244 u79 79),(R (R (R Z7573 u21 21) u85 85) u111 111),(R u65 Z116 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5183 u56 56) u78 78),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2141 u44 44),Z6365,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7003 u110 110),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z463,Z4452,(R Z7699 u110 110),Z463⟩,⟨(R u27 Z1397 27),(R Z5495 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2560,(R Z6582 u111 111),Z2560,Z2560⟩,⟨Z3460,(R Z7110 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z883,Z4610,Z883,Z883⟩,⟨(R u27 Z1564 27),Z5778,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2786,Z6795,Z2786,Z2786⟩,⟨Z3690,(R (R (R Z7226 u21 21) u85 85) u128 128),Z3690,Z3690⟩⟩,⟨⟨Z1029,(R (R Z5053 u56 56) u76 76),Z1029,Z1029⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6078 u110 110),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4058 u76 76),(R Z7362 u104 104),(R Z4058 u76 76),(R Z4058 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4112 u76 76),(R (R Z7498 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z1132,(R Z5094 u78 78),Z1132,Z1132⟩,⟨(R u101 Z1903 101),(R Z6168 u128 128),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2998,Z6923,Z2998,Z2998⟩⟩,⟨⟨Z194,Z4302,(R (R (R Z7599 u21 21) u85 85) u110 110),Z194⟩,⟨Z1324,(R Z5359 u56 56),Z1324,Z1324⟩,⟨(R u112 (R u108 Z2254 108) 112),(R (R Z6413 u21 21) u85 85),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,⟨(R (R Z3290 u48 48) u56 56),Z7037,(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4514 u96 96),(R Z7767 u128 128),(R u91 Z558 91)⟩,⟨Z1489,(R Z5598 u96 96),Z1489,Z1489⟩,⟨Z2633,(R (R Z6718 u21 21) u85 85),Z2633,Z2633⟩,⟨Z3546,Z7143,Z3546,Z3546⟩⟩,⟨⟨Z921,Z4690,Z921,Z921⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5874,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2819,(R Z6821 u104 104),Z2819,Z2819⟩,⟨Z3783,Z7263,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4156 u78 78),Z7528,(R u1 Z39 1)⟩,⟨Z1156,(R Z5117 u78 78),Z1156,Z1156⟩,⟨(R u37 Z1974 37),(R Z6212 u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z3110 57),(R Z6958 u128 128),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z322 u8 8),Z4352,(R (R (R (R Z7626 u21 21) u85 85) u111 111) u128 128),(R Z322 u8 8)⟩,⟨Z1357,(R Z5413 u56 56),Z1357,Z1357⟩,⟨(R u101 Z2320 101),(R Z6461 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3353,Z7058,Z3353,Z3353⟩⟩,⟨⟨(R (R Z668 u78 78) u79 79),(R Z4548 u96 96),(R (R (R Z7807 u104 104) u110 110) u128 128),(R (R Z668 u78 78) u79 79)⟩,⟨Z1510,Z5671,Z1510,Z1510⟩,⟨(R u52 Z2663 52),Z6738,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3593,Z7176,Z3593,Z3593⟩⟩,⟨⟨(R u27 Z941 27),Z4724,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1786,Z5982,Z1786,Z1786⟩,⟨Z2857,(R Z6848 u104 104),Z2857,Z2857⟩,⟨Z3837,Z7311,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4206 u79 79),(R Z7555 u110 110),(R u65 Z71 65)⟩,⟨(R Z1197 u85 85),(R (R Z5147 u78 78) u96 96),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2100 121),(R Z6273 u111 111),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3170,Z6979,Z3170,Z3170⟩⟩,⟨⟨(R u1 Z411 1),Z4412,(R Z7665 u104 104),(R u1 Z411 1)⟩,⟨(R u91 Z1383 91),(R Z5459 u96 96),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u57 Z2490 57),Z6527,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3415,(R (R Z7095 u21 21) u85 85),Z3415,Z3415⟩⟩,⟨⟨Z744,Z4582,Z744,Z744⟩,⟨Z1535,(R (R Z5743 u56 56) u96 96),Z1535,Z1535⟩,⟨(R u101 Z2738 101),(R (R Z6766 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3635,Z7212,Z3635,Z3635⟩⟩,⟨⟨Z1001,(R Z4981 u76 76),Z1001,Z1001⟩,⟨(R u52 Z1824 52),(R (R Z6051 u21 21) u85 85),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2933 121),(R Z6882 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3880,Z7340,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4254,(R (R Z7578 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R u72 Z1237 72),(R (R Z5189 u56 56) u78 78),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2157 108),(R Z6370 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3219,(R Z7008 u128 128),Z3219,Z3219⟩⟩,⟨⟨Z474,Z4460,(R Z7724 u111 111),Z474⟩,⟨(R u27 Z1401 27),(R Z5505 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2577,(R (R Z6605 u104 104) u110 110),Z2577,Z2577⟩,⟨Z3483,Z7116,Z3483,Z3483⟩⟩,⟨⟨Z896,Z4618,Z896,Z896⟩,⟨(R u27 Z1572 27),(R Z5784 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2792,(R Z6801 u111 111),Z2792,Z2792⟩,⟨Z3696,(R Z7232 u110 110),Z3696,Z3696⟩⟩,⟨⟨(R Z1039 u116 116),(R (R Z5070 u78 78) u79 79),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1883 37),Z6091,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2951 57),Z6903,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4074 u76 76),(R Z7374 u104 104),(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34047 ok34047)
