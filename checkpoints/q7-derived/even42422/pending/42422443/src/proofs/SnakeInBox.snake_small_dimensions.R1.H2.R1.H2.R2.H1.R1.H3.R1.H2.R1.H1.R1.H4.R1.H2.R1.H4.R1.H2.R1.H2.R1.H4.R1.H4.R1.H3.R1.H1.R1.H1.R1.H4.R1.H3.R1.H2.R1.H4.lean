import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s35591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 8191201133424225517600) (lf 57349)) (node (lf 123708011454617) (lf 9150666008041444212760) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570745373) (lf 8855446078252865290324) (lf 68723570745373) (lf 68723570745373)) (node (lf 136355549855972) (lf 6493947543058389352456) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 756688309476966532) (lf 3457381) (lf 999895880608284720) (lf 756688309476966532)) (node (lf 10920724719606218145800) (lf 8412670146501176623132) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115557171377) (lf 16576446476) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056437) (lf 846754799297871884) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 1144046255204073483) (lf 1071978764487606364) (lf 10671562903)) (node (lf 16040452263) (lf 1080956277062434856) (lf 16040452263) (lf 16040452263)) (node (lf 6241820741) (lf 87967104655392) (lf 6241820741) (lf 6241820741)) (node (lf 70926889558109) (lf 130849266434060) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1302559) (lf 1080969473349779520) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123072213014) (lf 9150593962542034059310) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 12013535300) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 999877191192526862) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3162439) (lf 87968178733088) (lf 1089541)) (node (lf 29140078370853) (lf 7084306414808068325404) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557073053) (lf 9372063005305799114848) (lf 106115557073053) (lf 106115557073053)) (node (lf 68727060930661) (lf 720650715760164872) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 81605370723245044522893318) (lf 3260783) (lf 1071953475720282160) (lf 81605370723245044522893318)) (node (lf 12416524425) (lf 9371972895929856196636) (lf 12416524425) (lf 12416524425)) (node (lf 97926681115941660810297348) (lf 16576937996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121131093) (lf 1071941381091704844) (lf 8121131093) (lf 8121131093))) (node (node (lf 31338296188937) (lf 864776900026302492) (lf 31338296188937) (lf 31338296188937)) (node (lf 62126769446957) (lf 783720897994670124) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430036119) (lf 135800692637732) (lf 14430036119) (lf 14430036119)) (node (lf 115457138711704186634616894) (lf 693632416530776078) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521357615247) (lf 1008923973939626070) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543157) (lf 8265006138411358617658) (lf 4362543157) (lf 4362543157)) (node (lf 1585337444088922204) (lf 122057803939932) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3162395) (lf 738675009874329626) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 792723702961012772) (lf 2617319431)) (node (lf 6641602578041397330052) (lf 9371720694350722990108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 1112479277041090568) (lf 8523358271) (lf 8523358271)) (node (lf 69826438324271) (lf 8781442887394336833544) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879587985) (lf 3424633) (lf 103362683699260) (lf 11879587985)) (node (lf 59926672416781) (lf 9297942726354516951070) (lf 59926672416781) (lf 59926672416781)) (node (lf 180324806475784) (lf 78073312280590) (lf 180324806475784) (lf 180324806475784)) (node (lf 991351) (lf 90166127788044) (lf 991351) (lf 991351))) (node (node (lf 102815008792731) (lf 1080950781652107294) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751766673) (lf 1135001672419442732) (lf 106114751766673) (lf 106114751766673)) (node (lf 136353804877976) (lf 98418102730800) (lf 136353804877976) (lf 136353804877976)) (node (lf 70927023743073) (lf 8781388847497343172622) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8191075032088930599054) (lf 1144046256412147824) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16711688377) (lf 8855392024062220468288) (lf 16711688377) (lf 16711688377)) (node (lf 59930162520101) (lf 135804585246814) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506467) (lf 84670985830426) (lf 3506467) (lf 3506467)))) (node (node (node (lf 1122313) (lf 3211615) (lf 1071946878650384420) (lf 1122313)) (node (lf 11342766215) (lf 8855274910680699322396) (lf 11342766215) (lf 11342766215)) (node (lf 17114325151) (lf 98415418376200) (lf 17114325151) (lf 17114325151)) (node (lf 139654017630382) (lf 891787500258377736) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3557007385) (lf 3178881) (lf 122053039210564) (lf 3557007385)) (node (lf 61027123601455) (lf 7822194198753371848744) (lf 61027123601455) (lf 61027123601455)) (node (lf 1843345) (lf 98416626204698) (lf 1843345) (lf 1843345)) (node (lf 8523849851) (lf 999902477677985804) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384569883) (lf 1008900884195442732) (lf 51131384569883) (lf 51131384569883)) (node (lf 1466531) (lf 9372080991117006307372) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 103362683920444) (lf 68725987057749) (lf 68725987057749)) (node (lf 116061638501487749844697152) (lf 78071500144654) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 10625756950164884652056) (lf 774702703623634968) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325083) (lf 9298276011418640646208) (lf 12819325083) (lf 12819325083)) (node (lf 16040911075) (lf 999873890375270408) (lf 16040911075) (lf 16040911075)) (node (lf 3309873) (lf 738678304382681120) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286727) (lf 3375425) (lf 891800691847757856) (lf 286727)) (node (lf 8265006124671490523280) (lf 9372062965723380514840) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557187765) (lf 9298185950421209350228) (lf 106115557187765) (lf 106115557187765)) (node (lf 136355549855912) (lf 693629116653715464) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 122891) (lf 3457383) (lf 891809489417191472) (lf 122891)) (node (lf 97318121824393) (lf 9371900838335818137628) (lf 97318121824393) (lf 97318121824393)) (node (lf 869299194305118384) (lf 16576643084) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2056439) (lf 999877188910170124) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 774702708455473176) (lf 130850474541148) (lf 14429642899)) (node (lf 131403384938639) (lf 8412724196293774934056) (lf 131403384938639) (lf 131403384938639)) (node (lf 16376307922) (lf 999897534305124384) (lf 16376307922) (lf 16376307922)) (node (lf 68727329366109) (lf 122054381387788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022421519) (lf 123154966773832) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515671) (lf 9298276001523035996206) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424395685918) (lf 108863664390214) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244303) (lf 6051252716781923729434) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3375433) (lf 8781650066171335786528) (lf 4630585349)) (node (lf 55528894341157) (lf 8412471988117571960860) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971885) (lf 9372081021903331885156) (lf 139100905971885) (lf 139100905971885)) (node (lf 13429788193594314408036) (lf 7305649318299359805448) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95667176464518) (lf 3441009) (lf 999902477678051388) (lf 95667176464518)) (node (lf 12550791331) (lf 9372026939125384740892) (lf 12550791331) (lf 12550791331)) (node (lf 98531217821735768226848834) (lf 738668407637180430) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8389566517) (lf 846764694902669324) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893321) (lf 1008892088102420508) (lf 10268893321) (lf 10268893321)) (node (lf 11216124835161333678124) (lf 9297969755648862617644) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16711868629) (lf 846775148047990832) (lf 16711868629) (lf 16711868629)) (node (lf 1148555360443678942) (lf 720654010268516366) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122606352326807) (lf 1026943870007279712) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543145) (lf 9298167921729048674362) (lf 4362543145) (lf 4362543145)) (node (lf 15101321377) (lf 130849266434099) (lf 15101321377) (lf 15101321377)) (node (lf 3326235) (lf 8191147086930162090010) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4764852231) (lf 3473751) (lf 90166128050212) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 8264925057125391384604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 98415418048520) (lf 4228243487) (lf 4228243487)) (node (lf 110620845065368920025317422) (lf 8191201120230085984264) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 221203) (lf 3187075) (lf 1071960072790048828) (lf 221203)) (node (lf 59927477723149) (lf 1008893184392626206) (lf 59927477723149) (lf 59927477723149)) (node (lf 647179) (lf 999877190588547086) (lf 647179) (lf 647179)) (node (lf 2040055) (lf 90168543707148) (lf 2040055) (lf 2040055))) (node (node (lf 102265051635858) (lf 774711504548495400) (lf 102265051635858) (lf 102265051635858)) (node (lf 132504104607889) (lf 9298113870836938735660) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241869907) (lf 96765614153776) (lf 6241869907) (lf 6241869907)) (node (lf 70926889590881) (lf 7305703364793423233038) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1318945) (lf 5829873772398985314328) (lf 1318945) (lf 1318945)) (node (lf 9150449853405299277976) (lf 9298122889031309770816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 64328208785445) (lf 12013535340) (lf 64328208785445) (lf 64328208785445)) (node (lf 3375401) (lf 891797397205205018) (lf 3375401) (lf 3375401)))) (node (node (node (lf 40134926082057) (lf 3342687) (lf 999889285820432420) (lf 40134926082057)) (node (lf 15503581351) (lf 864776895194464284) (lf 15503581351) (lf 15503581351)) (node (lf 35738222010417) (lf 98415418540040) (lf 35738222010417) (lf 35738222010417)) (node (lf 70926084202545) (lf 1071931485487595528) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10182836931263069306884) (lf 85771571191836) (lf 8590819396) (lf 10182836931263069306884)) (node (lf 11142328850567662002214) (lf 9371720700947792756776) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839167571) (lf 135800021843994) (lf 5839167571) (lf 5839167571)) (node (lf 8523833435) (lf 6174572556) (lf 8523833435) (lf 8523833435))) (node (node (lf 33537319477261) (lf 1135001673762045996) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094074917) (lf 864786790799114286) (lf 4094074917) (lf 4094074917)) (node (lf 12839492374438441861204) (lf 12013240388) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3252619) (lf 78073916063758) (lf 3252619) (lf 3252619))) (node (node (lf 10625756967207516209176) (lf 8265006119719660945432) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222026805) (lf 1117015860944044104) (lf 35738222026805) (lf 35738222026805)) (node (lf 15503777959) (lf 5682236760618164142088) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 738678307067035680) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 1071944679626932256) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 7895918118056491204636) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 9372081013107238862932) (lf 103916399665325) (lf 103916399665325)) (node (lf 8255283307) (lf 6493974564656153624584) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206988891270258698) (lf 3178861) (lf 891809491833110576) (lf 1206988891270258698)) (node (lf 97318121808009) (lf 8412724189696705167388) (lf 97318121808009) (lf 97318121808009)) (node (lf 869298094524989600) (lf 7248175116) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2056371) (lf 720660604922314764) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 1134990678645768216) (lf 130850474541164) (lf 7895918115861830975622)) (node (lf 26941189365801) (lf 9371954888128416448552) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248672278) (lf 87968917061664) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852565098911132447113276) (lf 5903651735997144842254) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 17044242358287) (lf 138548129792072) (lf 17044242358287) (lf 17044242358287)) (node (lf 1466519) (lf 9298023803242437673012) (lf 1466519) (lf 1466519)) (node (lf 123160269340830) (lf 108858899480627) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178773) (lf 7305631313796454940698) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3539273) (lf 1071944680835235872) (lf 303109)) (node (lf 88255274414894044026257412) (lf 6420241642551826022428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697948) (lf 9372081032898448162936) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314358828) (lf 8781388844198808289288) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 97316511015049) (lf 3391859) (lf 891816086486958140) (lf 97316511015049)) (node (lf 12483657890) (lf 6346436652957855711262) (lf 12483657890) (lf 12483657890)) (node (lf 98531217821735768159698950) (lf 846754799298174990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712114405) (lf 999887084514967564) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393353) (lf 1116978479159509020) (lf 12416393353) (lf 12416393353)) (node (lf 106114751783085) (lf 9150422824656682041388) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711868569) (lf 96765009756208) (lf 16711868569) (lf 16711868569)) (node (lf 9408965512754617893054) (lf 720654012952870926) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 87421577519247) (lf 1144037460319125600) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120639529) (lf 1008911876090298432) (lf 8120639529) (lf 8120639529)) (node (lf 6913040483) (lf 8590688307) (lf 6913040483) (lf 6913040483)) (node (lf 3522847) (lf 846761398515499034) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 90168543969316) (lf 11208302727)) (node (lf 3154452519) (lf 9150368772665060474908) (lf 3154452519) (lf 3154452519)) (node (lf 12953575599) (lf 74772965122056) (lf 12953575599) (lf 12953575599)) (node (lf 140203907735783) (lf 891787497708224520) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 3416479) (lf 999907975236206660) (lf 10403111059)) (node (lf 12685025453) (lf 9150593953745941037086) (lf 12685025453) (lf 12685025453)) (node (lf 12175328519692063621130) (lf 135799216373774) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2039929) (lf 96763197653004) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 1116985076229275688) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855301943827497287824) (lf 9150593961442522431532) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8255168603) (lf 999902483382517820) (lf 8255168603) (lf 8255168603)) (node (lf 70926889394241) (lf 8781442890692871716878) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 35736342749209) (lf 8855139800492854706200) (lf 35736342749209) (lf 35736342749209)) (node (lf 94905178124558541550665754) (lf 8855446067257749012544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547813) (lf 693629111150673928) (lf 16443547813) (lf 16443547813)) (node (lf 3457325) (lf 84670986027034) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205152083657170950) (lf 3490145) (lf 7305757426680649449520) (lf 9740205152083657170950)) (node (lf 26940786663433) (lf 9150449837458353291292) (lf 26940786663433) (lf 26940786663433)) (node (lf 35737953509409) (lf 135800021008396) (lf 35737953509409) (lf 35737953509409)) (node (lf 1974511) (lf 999873892657643528) (lf 1974511) (lf 1974511))) (node (node (lf 10182981059645553180676) (lf 1116978477548462108) (lf 1071965570348056646) (lf 10182981059645553180676)) (node (lf 11879702671) (lf 9297996775047603634216) (lf 11879702671) (lf 11879702671)) (node (lf 14295916691) (lf 806241101060374560) (lf 14295916691) (lf 14295916691)) (node (lf 16980598971) (lf 8590491660) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241361933) (lf 1026919680751468596) (lf 6241361933) (lf 6241361933)) (node (lf 134702859460773) (lf 1035923578652524590) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441811996) (lf 122057803939908) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3178761) (lf 8781541969884674048014) (lf 3178761) (lf 3178761))) (node (node (lf 106113677910169) (lf 9371810764144247308312) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860085) (lf 1117024657037197384) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711999717) (lf 6936615357632695353352) (lf 16711999717) (lf 16711999717)) (node (lf 3408183) (lf 792721499911225376) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 891800694397911072) (lf 1204359)) (node (lf 1859747) (lf 9371657643955939688476) (lf 1859747) (lf 1859747)) (node (lf 139100906021021) (lf 9150666047623862812768) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129722712165) (lf 720650713344245768) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 9961448981879698046982) (lf 3309933) (lf 96765613932592) (lf 9961448981879698046982)) (node (lf 11342749833) (lf 9371954881531346681884) (lf 11342749833) (lf 11342749833)) (node (lf 811075) (lf 130853897093132) (lf 811075) (lf 811075)) (node (lf 9224480056518695862450) (lf 891797393312530444) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619768329) (lf 774704907478728732) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695688745) (lf 9372026945722454507560) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134471) (lf 135800424497184) (lf 14430134471) (lf 14430134471)) (node (lf 16980541628) (lf 693632414114856974) (lf 16980541628) (lf 16980541628))) (node (node (lf 52231030431759) (lf 1080980468466057300) (lf 52231030431759) (lf 52231030431759)) (node (lf 1368215) (lf 9298167918430513791028) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 1071965570952183878) (lf 70925010329693) (lf 70925010329693)) (node (lf 3227927) (lf 8781370839695903424538) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11006967941) (lf 3293515) (lf 792723700545093668) (lf 11006967941)) (node (lf 125906229469349) (lf 8264916049926136627228) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 806232303356608520) (lf 1564735) (lf 1564735)) (node (lf 62129856897071) (lf 7305703361494888349704) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456911) (lf 3539315) (lf 891816088902877244) (lf 11879456911)) (node (lf 26941055082509) (lf 8855211861385427648542) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200121478) (lf 135799216046094) (lf 126458200121478) (lf 126458200121478)) (node (lf 16980549813) (lf 792723697592205324) (lf 16980549813) (lf 16980549813))) (node (node (lf 85231410240267290920763402) (lf 774706006990356510) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 132503030849705) (lf 8265006130714777223212) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950489) (lf 98418102599728) (lf 16711950489) (lf 16711950489)) (node (lf 70927023841345) (lf 738668408778031118) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122608365592731) (lf 1144039659342381156) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416622745) (lf 1116998268757803072) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 122053777522782) (lf 15504023779) (lf 15504023779)) (node (lf 3277089) (lf 84668569911322) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13355835527) (lf 3277149) (lf 8781541981979301953572) (lf 13355835527)) (node (lf 3154436103) (lf 7084360458003596869660) (lf 3154436103) (lf 3154436103)) (node (lf 12819325087) (lf 999873890375589896) (lf 12819325087) (lf 12819325087)) (node (lf 139654084813030) (lf 1071931485487398920) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1946361875) (lf 3383707) (lf 122052099670084) (lf 1946361875)) (node (lf 1433647) (lf 9298239963929923944478) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 78073916481550) (lf 7449862223) (lf 7449862223)) (node (lf 1693423836756623416) (lf 96765613572108) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 4093878299) (lf 864785696119324716) (lf 4093878299) (lf 4093878299)) (node (lf 417827) (lf 9298239971626505338924) (lf 417827) (lf 417827)) (node (lf 68725987057755) (lf 103362079850556) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926084087873) (lf 8191201123528620867598) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 53328528777241) (lf 711652308840333336) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559963) (lf 8855464081656258527296) (lf 105016045559963) (lf 105016045559963)) (node (lf 13208400242012121219142) (lf 846751500762972168) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522863) (lf 1071941381092376602) (lf 3522863) (lf 3522863)))) (node (node (node (lf 92919001391241) (lf 3342691) (lf 8781496952580097933360) (lf 92919001391241)) (node (lf 89462576903014139050622984) (lf 1080949679992668188) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 96718788228421268288241696) (lf 98417296834572) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1007699) (lf 693632409685573644) (lf 1007699) (lf 1007699))) (node (node (lf 2080563219) (lf 131948912115723) (lf 1071965570348187718) (lf 2080563219)) (node (lf 105015240155279) (lf 9298023796645367906344) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995625029) (lf 891800691847618592) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926889607277) (lf 1071965570347876364) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10738704538) (lf 1135009370343440442) (lf 10738704538) (lf 10738704538)) (node (lf 516153) (lf 1144009971320029230) (lf 516153) (lf 516153)) (node (lf 53332690001951) (lf 16576774212) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178765) (lf 1071934784022478862) (lf 3178765) (lf 3178765))) (node (node (lf 106113677893785) (lf 8855446045267516456984) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311925) (lf 1144050653250650184) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711999657) (lf 639585921125171208) (lf 16711999657) (lf 16711999657)) (node (lf 3522871) (lf 792721502595579936) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 846764698124124192) (lf 155653)) (node (lf 8264866511433774596240) (lf 9298239960631389061144) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 95507501207548606221221916) (lf 9298167936022699835476) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1117024664420122792) (lf 693629113969360904) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 756688309946753158) (lf 3539301) (lf 96764271558704) (lf 756688309946753158)) (node (lf 97318121824421) (lf 8855392004271011168284) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557171361) (lf 108863664209932) (lf 106115557171361) (lf 106115557171361)) (node (lf 2007267) (lf 78069889089548) (lf 2007267) (lf 2007267))) (node (node (lf 10268893319) (lf 1144052852273938443) (lf 122054381387868) (lf 10268893319)) (node (lf 12819226767) (lf 1134999473396187176) (lf 12819226767) (lf 12819226767)) (node (lf 7852499029) (lf 98417028857888) (lf 7852499029) (lf 7852499029)) (node (lf 70926889492573) (lf 8590688268) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18144022454295) (lf 1116998270368809024) (lf 18144022454295) (lf 18144022454295)) (node (lf 1515699) (lf 9298167915131978907694) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664186958) (lf 8590909508) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3326221) (lf 1071934784022609934) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3211591) (lf 1071944679627128864) (lf 872488965)) (node (lf 24741763391493) (lf 756690504137375772) (lf 24741763391493) (lf 24741763391493)) (node (lf 139101174472877) (lf 9372081019704308629600) (lf 139101174472877) (lf 139101174472877)) (node (lf 62129722662957) (lf 6493992579054663139336) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 96217938927759) (lf 3285391) (lf 96765614063664) (lf 96217938927759)) (node (lf 6789194545579406164104) (lf 9298194926834138529820) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11953940565910645915652) (lf 693632411363393550) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121131061) (lf 84670985486348) (lf 8121131061) (lf 8121131061))) (node (node (lf 10330428900450345598984) (lf 85771571232796) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 62126769446953) (lf 9150368781461153497132) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631495) (lf 999889285216452644) (lf 122609976631495) (lf 122609976631495)) (node (lf 115457138711701987074490430) (lf 6051252710184853962766) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 105014166282395) (lf 1117010364996714582) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825639465) (lf 9298023806540972556346) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401457348640) (lf 135804584968284) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195163) (lf 6936768489915630878746) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 8191201135623248773156) (lf 4764803079)) (node (lf 8412526040113757855906) (lf 6862972507520915324956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341807) (lf 806241099449761800) (lf 4228341807) (lf 4228341807)) (node (lf 69826438291503) (lf 792708309798223880) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 792721505079378056) (lf 3449251) (lf 999902478617788476) (lf 792721505079378056)) (node (lf 33538124849165) (lf 864777994706092062) (lf 33538124849165) (lf 33538124849165)) (node (lf 180324806459400) (lf 135799216242702) (lf 180324806459400) (lf 180324806459400)) (node (lf 1040503) (lf 999889283538255884) (lf 1040503) (lf 1040503))) (node (node (lf 837756402579759250) (lf 1116979578671136798) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 132504104607917) (lf 7896161321232462676012) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354475983000) (lf 1071955129416925232) (lf 136354475983000) (lf 136354475983000)) (node (lf 70927023743041) (lf 738668412804562958) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8191210140627843104918) (lf 1135043455203901560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 9298113881832055013440) (lf 12416524441) (lf 12416524441)) (node (lf 55531981545509) (lf 130853897093228) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522851) (lf 891797394789285914) (lf 3522851) (lf 3522851)))) (node (node (node (lf 22541666164743) (lf 3277151) (lf 90168544165924) (lf 22541666164743)) (node (lf 15503532199) (lf 9150422815860589019164) (lf 15503532199) (lf 15503532199)) (node (lf 9371810785588751483038) (lf 74774777528328) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1974385) (lf 891787501600555016) (lf 1974385) (lf 1974385))) (node (node (lf 5704491033) (lf 3211649) (lf 1071978764487606340) (lf 5704491033)) (node (lf 61026184060943) (lf 8855211866882985787432) (lf 61026184060943) (lf 61026184060943)) (node (lf 1974417) (lf 135800021549082) (lf 1974417) (lf 1974417)) (node (lf 8389615723) (lf 103361341259788) (lf 8389615723) (lf 8389615723))) (node (node (lf 2214830093) (lf 1026915282704957484) (lf 2214830093) (lf 2214830093)) (node (lf 1466515) (lf 810743595270570030) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 108856349327411) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162371) (lf 999877188910612494) (lf 3162371) (lf 3162371))) (node (node (lf 87046201075363972919820312) (lf 783709902878392344) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 16845856923) (lf 9372062987713613070400) (lf 16845856923) (lf 16845856923)) (node (lf 15504007367) (lf 74774038544392) (lf 15504007367) (lf 15504007367)) (node (lf 3326257) (lf 7305649331493499338784) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548871) (lf 3408193) (lf 87967104794656) (lf 548871)) (node (lf 1335331) (lf 9372080980121890029592) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 9298239993616737894484) (lf 106115557187757) (lf 106115557187757)) (node (lf 136355549839528) (lf 8781343808202534502408) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 221195) (lf 3506535) (lf 8191246178216592326704) (lf 221195)) (node (lf 11879653543) (lf 8265105201110486532124) (lf 11879653543) (lf 11879653543)) (node (lf 869299194305118368) (lf 122052099334156) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2023651) (lf 78072573444108) (lf 2023651) (lf 2023651))) (node (node (lf 10671546503) (lf 810731505474502680) (lf 1071978764487721054) (lf 10671546503)) (node (lf 131404458745999) (lf 8855446054063609479208) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 999887086193197088) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 130849266565132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52229017165847) (lf 125353990062152) (lf 52229017165847) (lf 52229017165847)) (node (lf 2023609) (lf 7084387492795500675124) (lf 2023609) (lf 2023609)) (node (lf 140202833862815) (lf 108859637858374) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 6493974574551758274586) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3408201) (lf 999887086797176864) (lf 106501)) (node (lf 88253503491431971867082756) (lf 8855193845887406506012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971869) (lf 9298276037806919712880) (lf 139100905971869) (lf 139100905971869)) (node (lf 13429734148749317144620) (lf 738665111853760520) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95668115996815) (lf 3457393) (lf 103361341325372) (lf 95668115996815)) (node (lf 102266259734690) (lf 9298275991627431346204) (lf 102266259734690) (lf 102266259734690)) (node (lf 98530627489893313900199942) (lf 806234502782550030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564565) (lf 87965493886988) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715631349897) (lf 1026906486611935260) (lf 101715631349897) (lf 101715631349897)) (node (lf 11216124835161333678120) (lf 7084387488397454164012) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14430150809) (lf 1112492473865175088) (lf 14430150809) (lf 14430150809)) (node (lf 1148555360443678910) (lf 7305631307199385174030) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105014166282383) (lf 1035951069262037088) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543129) (lf 9150611983537613340730) (lf 4362543129) (lf 4362543129)) (node (lf 15101321377) (lf 130853897093212) (lf 15101321377) (lf 15101321377)) (node (lf 3408159) (lf 792718204060696602) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 999889283538518052) (lf 4764917767)) (node (lf 8412526040113757855876) (lf 8412499009715336232988) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341871) (lf 74774777200648) (lf 8523341871) (lf 8523341871)) (node (lf 110621361578709332567638062) (lf 846751503984590856) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 679955) (lf 3219847) (lf 103362683830332) (lf 679955)) (node (lf 11068532865974057410596) (lf 1080950779504295966) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 745539) (lf 78072573747214) (lf 745539) (lf 745539)) (node (lf 2089207) (lf 846773490995822604) (lf 2089207) (lf 2089207))) (node (node (lf 102265185853586) (lf 837761899331797032) (lf 102265185853586) (lf 102265185853586)) (node (lf 8855301943827497320616) (lf 9371900847131911159852) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8255152219) (lf 135801498239024) (lf 8255152219) (lf 8255152219)) (node (lf 70926889590849) (lf 792711605917188110) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 18144022470681) (lf 7084252369413516525592) (lf 18144022470681) (lf 18144022470681)) (node (lf 1531963) (lf 9371909865326282195008) (lf 1531963) (lf 1531963)) (node (lf 13134604257418382426148) (lf 8590909548) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408169) (lf 999883785980575770) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 90168544296996) (lf 9740061028098481635332)) (node (lf 15503515783) (lf 8265006121918684200988) (lf 15503515783) (lf 15503515783)) (node (lf 35738221944865) (lf 98415820259340) (lf 35738221944865) (lf 35738221944865)) (node (lf 70926084186161) (lf 74775381377032) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10182981046451145162756) (lf 92368640958504) (lf 130850474541124) (lf 10182981046451145162756)) (node (lf 11142328850567594819598) (lf 783718698971414568) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704933395) (lf 738678303241830432) (lf 5704933395) (lf 5704933395)) (node (lf 8523833403) (lf 122052099473420) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129505521677) (lf 1144008873016803372) (lf 51129505521677) (lf 51129505521677)) (node (lf 93091568025198314593337380) (lf 8265006131814288850990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839366271999406669852) (lf 7986708548) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3260675) (lf 891790797719519246) (lf 3260675) (lf 3260675))) (node (node (lf 88521357631641) (lf 8855301930079440338968) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222026797) (lf 1135030259721961544) (lf 35738222026797) (lf 35738222026797)) (node (lf 131407143297191) (lf 5903597689503081414664) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473717) (lf 8781388857392947822624) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 87969520713760) (lf 1106053)) (node (lf 1351843) (lf 8264852999531353325596) (lf 1351843) (lf 1351843)) (node (lf 139100906021045) (lf 9150612004428334268512) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449960547) (lf 6936696422425988169736) (lf 7449960547) (lf 7449960547))) (node (node (lf 9887652997285959254020) (lf 3195245) (lf 999895880608481328) (lf 9887652997285959254020)) (node (lf 11879653541) (lf 8855446047466539712540) (lf 11879653541) (lf 11879653541)) (node (lf 565315) (lf 12013371404) (lf 565315) (lf 565315)) (node (lf 1859795) (lf 792718200033984524) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 1143997877900525592) (lf 1253401) (lf 1253401)) (node (lf 35737416622125) (lf 9298185926231953539112) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104419007622332438) (lf 135800424333344) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980590836) (lf 6493947546356924235790) (lf 16980590836) (lf 16980590836))) (node (node (lf 34636696870927) (lf 139647641436232) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564839) (lf 1080962874132201524) (lf 1564839) (lf 1564839)) (node (lf 139653010940062) (lf 108863664521286) (lf 139653010940062) (lf 139653010940062)) (node (lf 3195157) (lf 720660608948895770) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3162443) (lf 6936768495413189017636) (lf 565253)) (node (lf 88255274414894044227608580) (lf 6862963500321660567580) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808194401632412) (lf 98415417589768) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1957999) (lf 738665114269679624) (lf 1957999) (lf 1957999))) (node (node (lf 9731956873) (lf 3424627) (lf 8191246184813662093372) (lf 9731956873)) (node (lf 12483674274) (lf 756691603649003550) (lf 12483674274) (lf 12483674274)) (node (lf 15436792007) (lf 846754803257671694) (lf 15436792007) (lf 15436792007)) (node (lf 16712114357) (lf 87968178241548) (lf 16712114357) (lf 16712114357))) (node (node (lf 828750302635278472) (lf 1134992877669023772) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318524526737) (lf 9297996777246626889772) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711950549) (lf 135801497747504) (lf 16711950549) (lf 16711950549)) (node (lf 70927023841401) (lf 8781370833098833657870) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606218076311) (lf 1080989264559079524) (lf 122606218076311) (lf 122606218076311)) (node (lf 8120639513) (lf 1026926274868215872) (lf 8120639513) (lf 8120639513)) (node (lf 7181475939) (lf 12013535324) (lf 7181475939) (lf 7181475939)) (node (lf 3178785) (lf 846761399589240858) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 891802892347424804) (lf 13355786375)) (node (lf 6912548903) (lf 9297942725255005323292) (lf 6912548903) (lf 6912548903)) (node (lf 12953575583) (lf 98415418245128) (lf 12953575583) (lf 12953575583)) (node (lf 132507192058031) (lf 74772965261320) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 3441021) (lf 108858899480644) (lf 14161207443)) (node (lf 12684992677) (lf 9298167906335885885470) (lf 12684992677) (lf 12684992677)) (node (lf 6375989319) (lf 1071955127135223822) (lf 6375989319) (lf 6375989319)) (node (lf 1693423836756623476) (lf 999895880608120844) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 33537319477275) (lf 1134999474738790440) (lf 33537319477275) (lf 33537319477275)) (node (lf 8855301943827363070096) (lf 9298167914032467279916) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376087579) (lf 1112511166368432188) (lf 6376087579) (lf 6376087579)) (node (lf 70926621089889) (lf 792711608333107214) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 53328528793625) (lf 9150287705672744402968) (lf 53328528793625) (lf 53328528793625)) (node (lf 11585104750433446281242) (lf 9150593972437638709312) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 134155788370084) (lf 720650709317550088) (lf 134155788370084) (lf 134155788370084)) (node (lf 3359023) (lf 999883786920116250) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152083657170948) (lf 3514795) (lf 846773493143404592) (lf 9740205152083657170948)) (node (lf 31339370061861) (lf 9298023790048298139676) (lf 31339370061861) (lf 31339370061861)) (node (lf 70922862534689) (lf 98417028366348) (lf 70922862534689) (lf 70922862534689)) (node (lf 16175194289) (lf 1071931485487726600) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 86866250678283) (lf 108860241838150) (lf 1237015)) (node (lf 16040468655) (lf 864783492264230952) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 87965494042656) (lf 14430134419) (lf 14430134419)) (node (lf 17114816699) (lf 108857825738764) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241624093) (lf 1008908580776837178) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571364) (lf 1080959575597318190) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1826911) (lf 122053777408068) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 891790800135438350) (lf 3211529) (lf 3211529))) (node (node (lf 106113677910161) (lf 1008889885857742872) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570860077) (lf 1135039055815114824) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504023721) (lf 639585918440816648) (lf 15504023721) (lf 15504023721)) (node (lf 3424567) (lf 7305703374689027883040) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 8781541979780278698016) (lf 1335431)) (node (lf 1351717) (lf 6346436651858344083484) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 9298240000213807661152) (lf 106115557138605) (lf 106115557138605)) (node (lf 68726792478821) (lf 8191075019440519381000) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9961593097067773902854) (lf 3342701) (lf 999895881548021808) (lf 9961593097067773902854)) (node (lf 101716705222793) (lf 8855464061865049227292) (lf 101716705222793) (lf 101716705222793)) (node (lf 55531042054213) (lf 130849870561292) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007157) (lf 84668569567244) (lf 2007157) (lf 2007157))) (node (node (lf 2214797321) (lf 783712106733486108) (lf 2214797321) (lf 2214797321)) (node (lf 62126769446959) (lf 9298275998224501112872) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134423) (lf 806241101328810020) (lf 14430134423) (lf 14430134423)) (node (lf 2089087) (lf 8191048001141289992206) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550798358) (lf 1117009265485086804) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2023591) (lf 9371954894725486215220) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 108863664685126) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375385) (lf 720660611364814874) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3342667) (lf 8191147092427720228900) (lf 1105927)) (node (lf 125905424130181) (lf 8855211860285916020764) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592315) (lf 720650715156185096) (lf 4362592315) (lf 4362592315)) (node (lf 69826572574767) (lf 792708307382304776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97317584773257) (lf 3252619) (lf 999902477678247996) (lf 97317584773257)) (node (lf 59926672416805) (lf 9150359766565317345310) (lf 59926672416805) (lf 59926672416805)) (node (lf 126458200121478) (lf 891811142040076302) (lf 126458200121478) (lf 126458200121478)) (node (lf 16443547861) (lf 846766893925957644) (lf 16443547861) (lf 16443547861))) (node (node (lf 85232590831888008332066826) (lf 963857191340261406) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751783057) (lf 8855301941074556616748) (lf 106114751783057) (lf 106114751783057)) (node (lf 136354475983060) (lf 96765009952816) (lf 136354475983060) (lf 136354475983060)) (node (lf 70927023808625) (lf 738668410388643854) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 122606218043535) (lf 1144040758854008934) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711622837) (lf 1135012667535720512) (lf 16711622837) (lf 16711622837)) (node (lf 126459139874978) (lf 135804585082974) (lf 126459139874978) (lf 126459139874978)) (node (lf 3326241) (lf 999883785980379162) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13355901063) (lf 3293533) (lf 891802894763343908) (lf 13355901063)) (node (lf 6912598055) (lf 9297969746852769595420) (lf 6912598055) (lf 6912598055)) (node (lf 17114325179) (lf 999897532694511624) (lf 17114325179) (lf 17114325179)) (node (lf 131957436235950) (lf 74775381180424) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3556974611) (lf 3408255) (lf 7248511044) (lf 3556974611)) (node (lf 26941189316623) (lf 9372080983420424912926) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989263) (lf 806232304564568090) (lf 6375989263) (lf 6375989263)) (node (lf 2040053) (lf 103358656905228) (lf 2040053) (lf 2040053))) (node (node (lf 6241361947) (lf 94567664255020) (lf 6241361947) (lf 6241361947)) (node (lf 417811) (lf 9372026947921477763116) (lf 417811) (lf 417811)) (node (lf 53332555816989) (lf 135802303381564) (lf 53332555816989) (lf 53332555816989)) (node (lf 116061638510497148659695712) (lf 846754802519474190) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 53330676293661) (lf 8264852997332330070040) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685107355) (lf 9150666030031676768320) (lf 12685107355) (lf 12685107355)) (node (lf 13208400242012121219110) (lf 74771354189832) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178801) (lf 84670986158106) (lf 3178801) (lf 3178801)))) (node (node (node (lf 6198790635083801870468) (lf 3375461) (lf 846773495559323696) (lf 6198790635083801870468)) (node (lf 10920724719606218145828) (lf 1116978477548503068) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691421873) (lf 98418102239244) (lf 106115691421873) (lf 106115691421873)) (node (lf 811091) (lf 720654007852449804) (lf 811091) (lf 811091))) (node (node (lf 5838725143) (lf 139646433034251) (lf 108860241969222) (lf 5838725143)) (node (lf 131404458762415) (lf 9371810772940340330536) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241820755) (lf 891811143248035872) (lf 6241820755) (lf 6241820755)) (node (lf 70926889607261) (lf 108860241657868) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 103364831715482) (lf 105562780532800) (lf 103364831715482) (lf 103364831715482)) (node (lf 466967) (lf 9298113871936450363438) (lf 466967) (lf 466967)) (node (lf 69825498701855) (lf 130849266237491) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 78073916260366) (lf 3195149) (lf 3195149))) (node (node (lf 106113677893777) (lf 9150593950447406153752) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738221912093) (lf 1144052852273938504) (lf 35738221912093) (lf 35738221912093)) (node (lf 16712081637) (lf 8781289765007005958152) (lf 16712081637) (lf 16712081637)) (node (lf 3359035) (lf 8781442900588476366880) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3309885) (lf 8781496943784004911136) (lf 286725)) (node (lf 8265006124671624773776) (lf 9372026936926361485336) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95509714830349899919622172) (lf 9371954912317672259668) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 131956832239784) (lf 693629115579973640) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 756688309946753156) (lf 3359079) (lf 1071953475719954480) (lf 756688309946753156)) (node (lf 92919941079177) (lf 9150539909450900865052) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557105825) (lf 135802974158860) (lf 106115557105825) (lf 106115557105825)) (node (lf 2007251) (lf 891790796242665484) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 702645114417414168) (lf 130849266565212) (lf 14429659287)) (node (lf 16040583343) (lf 8265096200508301541416) (lf 16040583343) (lf 16040583343)) (node (lf 7852433477) (lf 87968916930592) (lf 7852433477) (lf 7852433477)) (node (lf 70926889492541) (lf 122053039210508) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18144022454287) (lf 1135012668878323776) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564857) (lf 9371954891426951331886) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 16576938052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 78073916391438) (lf 3162383) (lf 3162383)))) (node (node (node (lf 73733) (lf 3227975) (lf 87969520910368) (lf 73733)) (node (lf 55528357437477) (lf 7822176177757792567324) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472861) (lf 9298276031209849946212) (lf 139101174472861) (lf 139101174472861)) (node (lf 68727060930605) (lf 6936714436824497684488) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206245908614) (lf 3309935) (lf 1071953476928258096) (lf 783713206245908614)) (node (lf 11745468579) (lf 9150666010240467468316) (lf 11745468579) (lf 11745468579)) (node (lf 1630279) (lf 806232303759261710) (lf 1630279) (lf 1630279)) (node (lf 8389566565) (lf 738678302235164684) (lf 8389566565) (lf 8389566565))) (node (node (lf 88520954929289) (lf 954848892573876252) (lf 88520954929289) (lf 88520954929289)) (node (lf 11215908654132681343016) (lf 6862999537914772619308) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9076798001593970114710) (lf 1071955128611618852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578824415) (lf 6493974567954688507918) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606352326811) (lf 1135024763506229334) (lf 122606352326811) (lf 122606352326811)) (node (lf 3825639449) (lf 1080966172667084858) (lf 3825639449) (lf 3825639449)) (node (lf 1585337444088922144) (lf 12013371484) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3277083) (lf 792718201376342042) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 846766897147379748) (lf 1543626759)) (node (lf 8412490009117514285188) (lf 7084333436405832597532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 1112485874110955528) (lf 4228341791) (lf 4228341791)) (node (lf 110621361578709332567834702) (lf 846751501300236296) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1204243) (lf 3473785) (lf 8781650081564498575420) (lf 1204243)) (node (lf 59927477723173) (lf 8265006123018195828766) (lf 59927477723173) (lf 59927477723173)) (node (lf 745551) (lf 999877188910473230) (lf 745551) (lf 745551)) (node (lf 974951) (lf 90167201529868) (lf 974951) (lf 974951))) (node (node (lf 86871888846994) (lf 1134993977180651550) (lf 86871888846994) (lf 86871888846994)) (node (lf 106114751733905) (lf 8265096202707324796972) (lf 106114751733905) (lf 106114751733905)) (node (lf 136354475966616) (lf 96765613596720) (lf 136354475966616) (lf 136354475966616)) (node (lf 70927023611969) (lf 6936768483318561112078) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191210140627843104910) (lf 1144050654458658936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16711622825) (lf 9371900858127027437632) (lf 16711622825) (lf 16711622825)) (node (lf 64328745918533) (lf 135805658841196) (lf 64328745918533) (lf 64328745918533)) (node (lf 3227941) (lf 891797395863027738) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134925950983) (lf 3293535) (lf 999889284478255140) (lf 40134925950983)) (node (lf 15503515811) (lf 9297996768450533867548) (lf 15503515811) (lf 15503515811)) (node (lf 1581121) (lf 135798813720584) (lf 1581121) (lf 1581121)) (node (lf 70926084202605) (lf 999873890375925768) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5704687641) (lf 3309953) (lf 122054381387844) (lf 5704687641)) (node (lf 61026049777679) (lf 9150359772062875484200) (lf 61026049777679) (lf 61026049777679)) (node (lf 16175079569) (lf 1112511164086730778) (lf 16175079569) (lf 16175079569)) (node (lf 8389615707) (lf 103362683437068) (lf 8389615707) (lf 8389615707))) (node (node (lf 4093911069) (lf 1080958478233501740) (lf 4093911069) (lf 4093911069)) (node (lf 1482805) (lf 837765193034842158) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 108859637678148) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195139) (lf 78072573886478) (lf 3195139) (lf 3195139))) (node (node (lf 10625756967207516225564) (lf 8264952076524132401176) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9224227824150620029082) (lf 9372081002112122585152) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911047) (lf 1071931485486940168) (lf 16040911047) (lf 16040911047)) (node (lf 3375413) (lf 738678305993293856) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 999887084515262496) (lf 286739)) (node (lf 6644080675) (lf 6346391615862070296604) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187741) (lf 9372026969911710318676) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449976939) (lf 693629117995892744) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206980094170578948) (lf 3539303) (lf 891809490490933296) (lf 1206980094170578948)) (node (lf 11342766217) (lf 9298122869240100470812) (lf 11342766217) (lf 11342766217)) (node (lf 869299194305052832) (lf 122057803939852) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2056419) (lf 1071934784021839884) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 864774701003046936) (lf 122054381502558) (lf 14429708439)) (node (lf 8781505959783715618958) (lf 9150593959243499175976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641470535) (lf 87968178397216) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792889672658419772) (lf 8590819340) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 34636831121423) (lf 131951059927112) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564851) (lf 9297996781644673400884) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 135802974339142) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293455) (lf 6936696432321592819738) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 1071944679627259936) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 9150341751067296202780) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100905906333) (lf 9372063014101892137072) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429788193594314407980) (lf 8191093033839028895752) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95668115988614) (lf 3482023) (lf 1071960072789721148) (lf 95668115988614)) (node (lf 11678351522) (lf 9372062967922403770396) (lf 11678351522) (lf 11678351522)) (node (lf 98531217785703672605851654) (lf 738668412200583182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564533) (lf 891800691847462924) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780617) (lf 1035913685866692636) (lf 10805780617) (lf 10805780617)) (node (lf 11216124835161333661736) (lf 7822257251347178405932) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16711950551) (lf 96761587064880) (lf 16711950551) (lf 16711950551)) (node (lf 1148555360443547838) (lf 720654011879129102) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 122606352326799) (lf 1117015862554853472) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120705081) (lf 954868679756546112) (lf 8120705081) (lf 8120705081)) (node (lf 1843361) (lf 130849870561372) (lf 1843361) (lf 1843361)) (node (lf 3440927) (lf 8781442897289941483546) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 90167201792036) (lf 9597689991)) (node (lf 1368103) (lf 8486285986010308657180) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 135798813392904) (lf 8523341855) (lf 8523341855)) (node (lf 110621361578709332299202606) (lf 8781496930589865377800) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5570224147) (lf 3375485) (lf 1071960073998024764) (lf 5570224147)) (node (lf 11068532865974057410572) (lf 1144001175227007006) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 876611) (lf 98415821029390) (lf 876611) (lf 876611)) (node (lf 2023655) (lf 96761587040268) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 963862688898400296) (lf 1286173) (lf 1286173)) (node (lf 8855234388183685070992) (lf 9150548925446248644652) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6241869851) (lf 103366106251324) (lf 6241869851) (lf 6241869851)) (node (lf 70926889525345) (lf 8191147080333092323342) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 35736342749213) (lf 8264843990133075312664) (lf 35736342749213) (lf 35736342749213)) (node (lf 11584834534455804051482) (lf 8412724209487914467392) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 13134604253569890156580) (lf 130853897240686) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424553) (lf 84669643849754) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205143286557491204) (lf 3408225) (lf 1071946879858491428) (lf 9740205143286557491204)) (node (lf 8486285992611741450374) (lf 8412580074508629049372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 70922862567473) (lf 135799215603724) (lf 70922862567473) (lf 70922862567473)) (node (lf 13577380161132323242032) (lf 999873891315466248) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10182981059645553180690) (lf 1080949679992627228) (lf 999907975236386886) (lf 10182981059645553180690)) (node (lf 11879702695) (lf 837761894499958824) (lf 11879702695) (lf 11879702695)) (node (lf 102157552558725185994768402) (lf 806234503990509600) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255135803) (lf 7248314380) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384602653) (lf 95667175882798) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916265447589) (lf 1008901980485648430) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492374438441861148) (lf 16576643140) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3547567) (lf 8191246159524894654478) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910173) (lf 9150449835259330035736) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311931) (lf 1144037459110920264) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870067985174806694) (lf 6051171642093026263048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522869) (lf 738678308409212960) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 891800693324169248) (lf 1204357)) (node (lf 15235063971) (lf 8855148809891132719132) (lf 15235063971) (lf 15235063971)) (node (lf 103916399599773) (lf 9298185957018279116896) (lf 103916399599773) (lf 103916399599773)) (node (lf 8255299691) (lf 720650711733633032) (lf 8255299691) (lf 8255299691))) (node (node (lf 1171471) (lf 3244397) (lf 96764271755312) (lf 1171471)) (node (lf 101716168319113) (lf 9150593952646429409308) (lf 101716168319113) (lf 101716168319113)) (node (lf 581699) (lf 16576774156) (lf 581699) (lf 581699)) (node (lf 1859763) (lf 846761396367736844) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 711654512695427100) (lf 2214797335) (lf 2214797335)) (node (lf 62125695688749) (lf 9150666016837537234984) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248573974) (lf 1071955128343183392) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980590780) (lf 693632412504244238) (lf 16980590780) (lf 16980590780))) (node (node (lf 52228882915343) (lf 1008922874427998292) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564823) (lf 8855446060660679245876) (lf 1564823) (lf 1564823)) (node (lf 1144037465621446814) (lf 108859637989446) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227925) (lf 8191075029336124031002) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 792723698934480932) (lf 4630814725)) (node (lf 99517413531813) (lf 7822194192156302082076) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298010295745849426076) (lf 806222407751811080) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129856929839) (lf 6936768480020026228744) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 97317584773263) (lf 3473779) (lf 891816087560699964) (lf 97317584773263)) (node (lf 1417261) (lf 774706002158518302) (lf 1417261) (lf 1417261)) (node (lf 14362927238) (lf 78069889392654) (lf 14362927238) (lf 14362927238)) (node (lf 16980549861) (lf 1071944679626637324) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 1144000076923781148) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 9371783753541599313964) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239449) (lf 891811144321777712) (lf 15101239449) (lf 15101239449)) (node (lf 70927023841393) (lf 720654014295048206) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 105014032031887) (lf 1117018061578109028) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526453) (lf 1035933474257174592) (lf 12953526453) (lf 12953526453)) (node (lf 6778806307) (lf 8590909532) (lf 6778806307) (lf 6778806307)) (node (lf 3211553) (lf 846761400931418138) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10134610055) (lf 3195229) (lf 8191246171619522560036) (lf 10134610055)) (node (lf 3154436131) (lf 9371729701549977747484) (lf 3154436131) (lf 3154436131)) (node (lf 17114341567) (lf 74774777397256) (lf 17114341567) (lf 17114341567)) (node (lf 140203907735727) (lf 999873890375729160) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 3539325) (lf 1071965570347876420) (lf 14161240211)) (node (lf 103915728511141) (lf 9371954882630858309662) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 1112519959374577678) (lf 7449731143) (lf 7449731143)) (node (lf 13872528070710259515448) (lf 96764271394828) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129505521691) (lf 1144006673993547816) (lf 51129505521691) (lf 51129505521691)) (node (lf 434227) (lf 9150620983040286703660) (lf 434227) (lf 434227)) (node (lf 104576584825608357357961242) (lf 103361341259827) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621089857) (lf 846754799835119630) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 53330676293663) (lf 9297861658262689251352) (lf 53330676293663) (lf 53330676293663)) (node (lf 11585104751532957909018) (lf 9298167925027583557696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892455) (lf 738665108095467528) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 8781650062872800903194) (lf 3440943) (lf 3440943)))) (node (node (node (lf 84122371432583) (lf 3539297) (lf 8191201142220318539824) (lf 84122371432583)) (node (lf 26940786647049) (lf 9371810766343270563868) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862469153) (lf 87968916439052) (lf 70922862469153) (lf 70922862469153)) (node (lf 16175194289) (lf 74775381508104) (lf 16175194289) (lf 16175194289))) (node (node (lf 2080579607) (lf 105557948629003) (lf 999907976175927366) (lf 2080579607)) (node (lf 97318524477583) (lf 8265006128515753967656) (lf 97318524477583) (lf 97318524477583)) (node (lf 117661972979858) (lf 98417028661280) (lf 117661972979858) (lf 117661972979858)) (node (lf 139654890217658) (lf 999907975236206604) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 51131384569869) (lf 1026922979286351930) (lf 51131384569869) (lf 51131384569869)) (node (lf 1098981675520925874) (lf 1116988373153153070) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332690034719) (lf 135804584968260) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227913) (lf 999877188910809102) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454623) (lf 1080947480969412632) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860061) (lf 1144046255204073544) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712081639) (lf 639585920051429384) (lf 16712081639) (lf 16712081639)) (node (lf 3473719) (lf 792721501521838112) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 891800695740088352) (lf 1335443)) (node (lf 29139809902627) (lf 6420223628153316507676) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138589) (lf 9372026976508780085344) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930565189677) (lf 720650714417987592) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 9961593105863866925062) (lf 3162479) (lf 8781650074967428808752) (lf 9961593105863866925062)) (node (lf 12416589993) (lf 9150611967044938924060) (lf 12416589993) (lf 12416589993)) (node (lf 11953868501719538221060) (lf 135805658841100) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8389599349) (lf 999883785980035084) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825475609) (lf 810733704497758236) (lf 3825475609) (lf 3825475609)) (node (lf 35737416605737) (lf 9372062974519473537064) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038151) (lf 98417297096740) (lf 14967038151) (lf 14967038151)) (node (lf 70927023726687) (lf 693632415188598798) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 86441664369572614550765582) (lf 1135023663994601556) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9076653869361316282518) (lf 9298276004821570879540) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329633) (lf 108860242059334) (lf 70925010329633) (lf 70925010329633)) (node (lf 3424537) (lf 6493992588950267789338) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3162451) (lf 792723701618835492) (lf 1006706695)) (node (lf 125906229502117) (lf 9150359765465805717532) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 1112477078017802248) (lf 4362592303) (lf 4362592303)) (node (lf 62129856700463) (lf 8191147077034557440008) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10805715081) (lf 3375481) (lf 103361341521980) (lf 10805715081)) (node (lf 33538393350157) (lf 9297933719155262193694) (lf 33538393350157) (lf 33538393350157)) (node (lf 40136939708425) (lf 78071500005390) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547829) (lf 90164517175308) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590957989897477251082) (lf 1008893187614048286) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 132504104607919) (lf 9298023798844391161900) (lf 132504104607919) (lf 132504104607919)) (node (lf 123159665344664) (lf 135801497944112) (lf 123159665344664) (lf 123159665344664)) (node (lf 70927023808609) (lf 8191093037137563779086) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122608365592719) (lf 1117024658647875696) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526441) (lf 1144019866924679232) (lf 12953526441) (lf 12953526441)) (node (lf 1876069) (lf 1071978769118249054) (lf 1876069) (lf 1876069)) (node (lf 3391779) (lf 84669643653146) (lf 3391779) (lf 3391779)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 999889283538714660) (lf 13356032135)) (node (lf 11342766243) (lf 7084387479601361141788) (lf 11342766243) (lf 11342766243)) (node (lf 12819226783) (lf 999873892053663752) (lf 12819226783) (lf 12819226783)) (node (lf 139654084812974) (lf 891787499184635912) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 5704458259) (lf 3441023) (lf 130849266434116) (lf 5704458259)) (node (lf 61026184060967) (lf 6862963506918730334248) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731087) (lf 1112477079225761818) (lf 7449731087) (lf 7449731087)) (node (lf 2039993) (lf 891816085010481164) (lf 2039993) (lf 2039993))) (node (node (lf 33537051025421) (lf 954857688666898476) (lf 33537051025421) (lf 33537051025421)) (node (lf 1482931) (lf 9298276000423524368428) (lf 1482931) (lf 1482931)) (node (lf 68725718605909) (lf 1071960077420576828) (lf 68725718605909) (lf 68725718605909)) (node (lf 116061638510497148122693696) (lf 846754803861651470) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 53330676293657) (lf 7822176175558769311768) (lf 53330676293657) (lf 53330676293657)) (node (lf 16845873339) (lf 9298239982621621616704) (lf 16845873339) (lf 16845873339)) (node (lf 13208400238163494748198) (lf 891787497707765768) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211569) (lf 1071941382300352538) (lf 3211569) (lf 3211569)))) (node (node (node (lf 684626317392527492) (lf 3391845) (lf 891809487940780080) (lf 684626317392527492)) (node (lf 10920688686960707141640) (lf 1144000075715379228) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115691421857) (lf 103366105989132) (lf 106115691421857) (lf 106115691421857)) (node (lf 111830139851395718072385586) (lf 738668406630367244) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517438318590189256710) (lf 1144030862041055243) (lf 1071965571556163654) (lf 84023517438318590189256710)) (node (lf 131403519221903) (lf 1008898681950765096) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933445) (lf 891800695136108576) (lf 5704933445) (lf 5704933445)) (node (lf 68727732019293) (lf 122052099670028) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12617752730) (lf 1008911879311720512) (lf 12617752730) (lf 12617752730)) (node (lf 516135) (lf 8412724199592309817390) (lf 516135) (lf 516135)) (node (lf 52232909938719) (lf 130853897093188) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244301) (lf 999877189850349582) (lf 3244301) (lf 3244301))) (node (node (lf 123705863938193) (lf 9298167903037351002136) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723839311917) (lf 9298122900026426048596) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711983273) (lf 639585922467348488) (lf 16711983273) (lf 16711983273)) (node (lf 3391803) (lf 792721503937757216) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 846764699466301472) (lf 155655)) (node (lf 8265006124671624741008) (lf 9298275989428408090648) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 95509714830349899516968988) (lf 9150611997831264501844) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 136354878750888) (lf 8191047997842755108872) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 106507) (lf 3408231) (lf 96765613735984) (lf 106507)) (node (lf 11342766245) (lf 9298113862040845713436) (lf 11342766245) (lf 11342766245)) (node (lf 106115288670369) (lf 12013240332) (lf 106115288670369) (lf 106115288670369)) (node (lf 2007219) (lf 78071499702284) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 756688309945958424) (lf 8590819420) (lf 10671546515)) (node (lf 16040452239) (lf 9298113868637915480104) (lf 16040452239) (lf 16040452239)) (node (lf 12544308438262509879364) (lf 999887084515123232) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926889361469) (lf 1071978764487606284) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52229017165851) (lf 1144019868133081152) (lf 52229017165851) (lf 52229017165851)) (node (lf 1515687) (lf 9298185929530488422446) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 108857825738803) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 1071934785230585870) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 999887085454999584) (lf 2483101701)) (node (lf 55528894308389) (lf 8264898035527627112476) (lf 55528894308389) (lf 55528894308389)) (node (lf 103915996946589) (lf 9372063007504822370404) (lf 103915996946589) (lf 103915996946589)) (node (lf 68726792429613) (lf 738665110243147784) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 86871083442310) (lf 3342703) (lf 103360267583548) (lf 86871083442310)) (node (lf 12550791341) (lf 9298239962830412316700) (lf 12550791341) (lf 12550791341)) (node (lf 56630687899719) (lf 720654013691068430) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389566549) (lf 792721498568917004) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780631) (lf 963856091828633628) (lf 10805780631) (lf 10805780631)) (node (lf 11216124826914795126824) (lf 7084360466799689891884) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15101255893) (lf 98417297588260) (lf 15101255893) (lf 15101255893)) (node (lf 140203773386943) (lf 6936696425724523053070) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521357582479) (lf 1144031962760986710) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120639541) (lf 9150593969139103825978) (lf 8120639541) (lf 8120639541)) (node (lf 1843423) (lf 16576774236) (lf 1843423) (lf 1843423)) (node (lf 3293467) (lf 792718202986954778) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 846766898489557028) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 783712101901647900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341883) (lf 74771354509320) (lf 8523341883) (lf 8523341883)) (node (lf 110621361578709332567834670) (lf 846751502910849032) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 188435) (lf 3539321) (lf 999902479959965756) (lf 188435)) (node (lf 59926403915789) (lf 8855301933377975222302) (lf 59926403915789) (lf 59926403915789)) (node (lf 876623) (lf 999897533097164814) (lf 876623) (lf 876623)) (node (lf 974935) (lf 1071946878649925644) (lf 974935) (lf 974935))) (node (node (lf 102265185861787) (lf 1144001176435408926) (lf 102265185861787) (lf 102265185861787)) (node (lf 132504104607913) (lf 9150539918246993887276) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376104027) (lf 98418102894640) (lf 6376104027) (lf 6376104027)) (node (lf 70926889590897) (lf 792711604306575374) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8191210140627843072142) (lf 1144052853481914492) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16711622809) (lf 8265105220901695832128) (lf 16711622809) (lf 16711622809)) (node (lf 59930162274341) (lf 8590819379) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309861) (lf 8781541976481743814682) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134925950981) (lf 3318163) (lf 8781650068370359042084) (lf 40134925950981)) (node (lf 11745419399) (lf 9371783744745506291740) (lf 11745419399) (lf 11745419399)) (node (lf 35738356162593) (lf 1071931486091722760) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129856946225) (lf 74774039199752) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5704687645) (lf 3342721) (lf 130849266565188) (lf 5704687645)) (node (lf 61027123585039) (lf 9297933724652820332584) (lf 61027123585039) (lf 61027123585039)) (node (lf 16107962512) (lf 98416626335770) (lf 16107962512) (lf 16107962512)) (node (lf 8389615675) (lf 108856349327372) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241394717) (lf 1116987275252531244) (lf 6241394717) (lf 6241394717)) (node (lf 7852204085) (lf 8412553062806469427246) (lf 7852204085) (lf 7852204085)) (node (lf 68725718556701) (lf 6174572595) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227907) (lf 1071934784022282254) (lf 3227907) (lf 3227907))) (node (node (lf 10625756967207516225560) (lf 864774696171208728) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1548349) (lf 1080987063388209224) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 74775380721672) (lf 16040911015) (lf 16040911015)) (node (lf 3391797) (lf 8191093047033168429088) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 87968178536480) (lf 548883)) (node (lf 10699552943005363372067) (lf 7084261378811794538524) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139101174472891) (lf 9298276022413756923988) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315742819) (lf 6051252706886319079432) (lf 7315742819) (lf 7315742819))) (node (node (lf 1206988890263601156) (lf 3441003) (lf 8781541988576371720240) (lf 1206988890263601156)) (node (lf 101716705222821) (lf 9371909845535072895004) (lf 101716705222821) (lf 101716705222821)) (node (lf 869299194036617376) (lf 135804584968204) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2056403) (lf 78073915621388) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 1116976280136253464) (lf 1071978765695696990) (lf 14429642887)) (node (lf 1450033) (lf 9298167911833444024360) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 98417028988960) (lf 52232641372183) (lf 52232641372183)) (node (lf 114852675792889672658288700) (lf 130850474541068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52229017165839) (lf 136349106503752) (lf 52229017165839) (lf 52229017165839)) (node (lf 1466535) (lf 864790089333997620) (lf 1466535) (lf 1466535)) (node (lf 139653010940118) (lf 999907980940656710) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326223) (lf 720660607338283034) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 87969521041440) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 9297915703657241051164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401697964) (lf 9372081028500401651824) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13429788191944845590572) (lf 738665112927502344) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520417992841) (lf 3359091) (lf 103362683502652) (lf 88520417992841)) (node (lf 12483674284) (lf 9372080982320913285148) (lf 12483674284) (lf 12483674284)) (node (lf 98531217821732469624815622) (lf 806241099852414990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980582645) (lf 87967104499724) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458905) (lf 1080949682140479516) (lf 12416458905) (lf 12416458905)) (node (lf 97318524526761) (lf 8855274919476792344620) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101255833) (lf 98418102403120) (lf 15101255833) (lf 15101255833)) (node (lf 1148553160883421374) (lf 8191075022739054264334) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 122608365609119) (lf 1135030261064368224) (lf 122608365609119) (lf 122608365609119)) (node (lf 3825541145) (lf 963875879145504832) (lf 3825541145) (lf 3825541145)) (node (lf 1859683) (lf 135805658841180) (lf 1859683) (lf 1859683)) (node (lf 3490079) (lf 792718205402873882) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 1071946878650187812) (lf 10134560903)) (node (lf 2751782947) (lf 8855220867485170778140) (lf 2751782947) (lf 2751782947)) (node (lf 12953575611) (lf 891787500996575240) (lf 12953575611) (lf 12953575611)) (node (lf 110621361574202983892762670) (lf 846751505326768136) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5570256915) (lf 3391869) (lf 108857825738820) (lf 5570256915)) (node (lf 11879686309) (lf 8855446048566051340318) (lf 11879686309) (lf 11879686309)) (node (lf 876635) (lf 78073312411662) (lf 876635) (lf 876635)) (node (lf 2023639) (lf 891809487940616204) (lf 2023639) (lf 2023639))) (node (node (lf 2214830107) (lf 1008898685172187176) (lf 2214830107) (lf 2214830107)) (node (lf 8855301943827497320592) (lf 8855446056262632734764) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087635) (lf 135802303250492) (lf 6376087635) (lf 6376087635)) (node (lf 70926889525313) (lf 792711606990929934) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 53328528793629) (lf 8412417942723020161048) (lf 53328528793629) (lf 53328528793629)) (node (lf 11585104751533025091634) (lf 8486511185782886891584) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15369789605) (lf 639585914816921608) (lf 15369789605) (lf 15369789605)) (node (lf 3457321) (lf 1071941381092245530) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9740205152082650513412) (lf 3440993) (lf 846773491532791856) (lf 9740205152082650513412)) (node (lf 1384489) (lf 8855301932278463594524) (lf 1384489) (lf 1384489)) (node (lf 70922862567457) (lf 98416625664012) (lf 70922862567457) (lf 70922862567457)) (node (lf 1657395039200706608) (lf 8781650052977196253192) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 10182981059645553131524) (lf 1116978477548142603) (lf 108858899660870) (lf 10182981059645553131524)) (node (lf 12819243183) (lf 8412553059507934543912) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 738678307805233184) (lf 14430150867) (lf 14430150867)) (node (lf 17114833147) (lf 130849266237452) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878285) (lf 1008901983707070510) (lf 4093878285) (lf 4093878285)) (node (lf 134702591025317) (lf 1026916379263565870) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492372788973043740) (lf 122052099473459) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3383707) (lf 891790798793261070) (lf 3383707) (lf 3383707))) (node (node (lf 88521357598865) (lf 9298023787849274884120) (lf 88521357598865) (lf 88521357598865)) (node (lf 33539064504365) (lf 1080990361923141704) (lf 33539064504365) (lf 33539064504365)) (node (lf 16175128805) (lf 6493893499862860808200) (lf 16175128805) (lf 16175128805)) (node (lf 3359031) (lf 6936768493214165762080) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 8191246169420499304480) (lf 1335429)) (node (lf 1368227) (lf 9297870667660967264284) (lf 1368227) (lf 1368227)) (node (lf 139100906021037) (lf 8855473106447699329120) (lf 139100906021037) (lf 139100906021037)) (node (lf 13355992209000642732130) (lf 7305631303900850290696) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 43433863667727) (lf 3260781) (lf 1071953475720151088) (lf 43433863667727)) (node (lf 12416524453) (lf 9298167905236374257692) (lf 12416524453) (lf 12416524453)) (node (lf 680003) (lf 130849266098188) (lf 680003) (lf 680003)) (node (lf 1728691) (lf 84666958954508) (lf 1728691) (lf 1728691))) (node (node (lf 1677910025) (lf 756690508969213980) (lf 1677910025) (lf 1677910025)) (node (lf 35737416622121) (lf 9298239969427482083368) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038163) (lf 98417029152800) (lf 14967038163) (lf 14967038163)) (node (lf 139105000128700) (lf 7305604285601620901902) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 52228882882575) (lf 1026937272937513044) (lf 52228882882575) (lf 52228882882575)) (node (lf 2023615) (lf 9150593965840568942644) (lf 2023615) (lf 2023615)) (node (lf 1843297) (lf 135802974470214) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 720660610022637594) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3260747) (lf 7305703376888051138596) (lf 11074084997)) (node (lf 125905692598437) (lf 7895981168451274506268) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808193998979228) (lf 720650710592782344) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69826572574823) (lf 792708305771692040) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715087) (lf 3506547) (lf 8781541995173441486908) (lf 10805715087)) (node (lf 33538393350181) (lf 7822194193255813709854) (lf 33538393350181) (lf 33538393350181)) (node (lf 15436669062) (lf 98415820701710) (lf 15436669062) (lf 15436669062)) (node (lf 16980549845) (lf 87969520418828) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673631771) (lf 756691608480841758) (lf 32437673631771) (lf 32437673631771)) (node (lf 97318524493969) (lf 864785691287486508) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711852185) (lf 891809491229130800) (lf 16711852185) (lf 16711852185)) (node (lf 70927023841377) (lf 6493992582353198022670) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122606218076303) (lf 1135032460087623780) (lf 122606218076303) (lf 122606218076303)) (node (lf 12416622761) (lf 1080969471201968192) (lf 12416622761) (lf 12416622761)) (node (lf 106993846205060452603936802) (lf 122057804054622) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3244321) (lf 891797393312874522) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 891802893421166628) (lf 11208351879)) (node (lf 6912532515) (lf 6862999529118679597084) (lf 6912532515) (lf 6912532515)) (node (lf 12819325103) (lf 135798813589512) (lf 12819325103) (lf 12819325103)) (node (lf 140203773452463) (lf 74774039003144) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 945853788618670227) (lf 3359103) (lf 108860241657924) (lf 945853788618670227)) (node (lf 103365905588388) (lf 9298194927933650157598) (lf 103365905588388) (lf 103365905588388)) (node (lf 5302181903) (lf 98415821193230) (lf 5302181903) (lf 5302181903)) (node (lf 1693419988264583224) (lf 1071953475719790604) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1946378253) (lf 837764098355052588) (lf 1946378253) (lf 1946378253)) (node (lf 483379) (lf 9150666019036560490540) (lf 483379) (lf 483379)) (node (lf 53332555817045) (lf 103366106382396) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926620958785) (lf 846754801445732366) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 35736342732825) (lf 7084261376612771282968) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819341499) (lf 9371954901322555981888) (lf 12819341499) (lf 12819341499)) (node (lf 61029808365639) (lf 792708304429219848) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457327) (lf 999883788262293530) (lf 3457327) (lf 3457327)))) (node (node (node (lf 84122371432581) (lf 3228003) (lf 846773494217146416) (lf 84122371432581)) (node (lf 31339370061833) (lf 1008892084880998428) (lf 31339370061833) (lf 31339370061833)) (node (lf 96718788228421268288241712) (lf 135800423710732) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1974449) (lf 1071931486695702536) (lf 1974449) (lf 1974449))) (node (node (lf 5838675991) (lf 123151745351691) (lf 999907977518104646) (lf 5838675991)) (node (lf 131403519221927) (lf 8855301938875533361192) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 87968916733984) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 108858899480588) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638235) (lf 1116994971833925690) (lf 103914654638235) (lf 103914654638235)) (node (lf 1098979476296319140) (lf 1135002771931070510) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701911) (lf 12013371460) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 78072574083086) (lf 3326217) (lf 3326217))) (node (node (lf 88521223381137) (lf 8855392002071987912728) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738221977645) (lf 1135043453861691464) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175128745) (lf 8190993954647226564616) (lf 16175128745) (lf 16175128745)) (node (lf 3506487) (lf 8191147090228696973344) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 89070240841860) (lf 3342661) (lf 999887084515459104) (lf 89070240841860)) (node (lf 55528894275619) (lf 6862945485923151052828) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472885) (lf 9298276029010826690656) (lf 139101174472885) (lf 139101174472885)) (node (lf 68726792478765) (lf 8781370829800298774536) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593105864873598986) (lf 3211631) (lf 999895882890199088) (lf 9961593105864873598986)) (node (lf 11879653513) (lf 9298185919634883772444) (lf 11879653513) (lf 11879653513)) (node (lf 11953940559313576148996) (lf 12013535244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121131109) (lf 84669643309068) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410057) (lf 837755302262030364) (lf 3825410057) (lf 3825410057)) (node (lf 62125695672361) (lf 9372080988917983051816) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967038103) (lf 98417297293348) (lf 14967038103) (lf 14967038103)) (node (lf 115457138711704186634747966) (lf 8781343811501069385742) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572064459407374) (lf 1144030863249358932) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1515577) (lf 864793387868880954) (lf 1515577) (lf 1515577)) (node (lf 70925010313249) (lf 135802974634054) (lf 70925010313249) (lf 70925010313249)) (node (lf 3522841) (lf 738675007458410522) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1543577607) (lf 3342675) (lf 8781442902787499622436) (lf 1543577607)) (node (lf 125906229436549) (lf 9297933718055750565916) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 806234502379896840) (lf 4362592287) (lf 4362592287)) (node (lf 61030076833839) (lf 792708308456046600) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456905) (lf 3408249) (lf 1071960072789917756) (lf 11879456905)) (node (lf 59927477755949) (lf 9371720695450234617886) (lf 59927477755949) (lf 59927477755949)) (node (lf 180324806475844) (lf 98415820898318) (lf 180324806475844) (lf 180324806475844)) (node (lf 16443416757) (lf 891802890870751244) (lf 16443416757) (lf 16443416757))) (node (node (lf 85232590957988797898440714) (lf 1026907586123563038) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97318390276241) (lf 1080958476085690412) (lf 97318390276241) (lf 97318390276241)) (node (lf 1117015867253227672) (lf 999897535378866224) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70927023808577) (lf 738668411462385678) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 7010483411371519295630) (lf 1135039057157390448) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526425) (lf 8265096213702441074752) (lf 12953526425) (lf 12953526425)) (node (lf 59930162520133) (lf 122057804218462) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457315) (lf 1071941381092048922) (lf 3457315) (lf 3457315)))) (node (node (node (lf 7305658333200028598407) (lf 3162463) (lf 90167201988644) (lf 7305658333200028598407)) (node (lf 11745435815) (lf 7822257242551085383708) (lf 11745435815) (lf 11745435815)) (node (lf 17114325167) (lf 74774038863880) (lf 17114325167) (lf 17114325167)) (node (lf 1144046262788341934) (lf 8191246156226359771144) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5704687635) (lf 3539327) (lf 8590688324) (lf 5704687635)) (node (lf 34637904994319) (lf 774711499716657192) (lf 34637904994319) (lf 34637904994319)) (node (lf 1974497) (lf 806241100657721370) (lf 1974497) (lf 1974497)) (node (lf 2056315) (lf 103360267517964) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069837) (lf 963864887921655852) (lf 51129237069837) (lf 51129237069837)) (node (lf 1532083) (lf 9372062976718496792620) (lf 1532083) (lf 1532083)) (node (lf 68725718605853) (lf 103362683437107) (lf 68725718605853) (lf 68725718605853)) (node (lf 116061638510494949099438144) (lf 891790796243107854) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 10625612834976808796184) (lf 8264898033328603856920) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 138001394393243) (lf 9372026958916594040896) (lf 138001394393243) (lf 138001394393243)) (node (lf 13208400242012120989734) (lf 74772964802568) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244337) (lf 6493992592248802672672) (lf 3244337) (lf 3244337)))) (node (node (node (lf 756683911430455428) (lf 3424613) (lf 96763197816880) (lf 756683911430455428)) (node (lf 10920724715757726105608) (lf 8265096193911231774748) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115691323553) (lf 12013043724) (lf 106115691323553) (lf 106115691323553)) (node (lf 2023669) (lf 792711602964119564) (lf 2023669) (lf 2023669))) (node (node (lf 10268893331) (lf 1144037459110920203) (lf 122053039210588) (lf 10268893331)) (node (lf 11745419407) (lf 1026913080728682536) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045637) (lf 1112497970349654048) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732019261) (lf 7248510988) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12617777309) (lf 1026926277821235264) (lf 12617777309) (lf 12617777309)) (node (lf 516119) (lf 8855446057362144362542) (lf 516119) (lf 516119)) (node (lf 69825364451359) (lf 130849870561348) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260685) (lf 8781650056275731136526) (lf 3260685) (lf 3260685))) (node (node (lf 106113677861009) (lf 9371954879332323426328) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723570810925) (lf 8412724220483030745172) (lf 68723570810925) (lf 68723570810925)) (node (lf 16712081577) (lf 5903651732698609958920) (lf 16712081577) (lf 16712081577)) (node (lf 3440955) (lf 846764697050382368) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p35591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18aa3bbc8070eed4a5e28581130a79021614f80838106004c042529585e60ab2949c70b0ad94a460219202a27b0e0433e913d0fe1092e14b839c8487092c00b8242a51f015c18480a8a51b06c41ce528b85420e723fcc38110261fe23d1c8cb0f45464e1ce805705fe02b242ad19310a94a2630586090b7217b2910c1a1244149ee0db927aa50f4a1c7548e9502aa3b7a943d28702a205ac7d852879ffe057c7c64d4f8ee61dee465877a9a9b35346a7839ca50b11d4941c70313094a0623a870317b949fe2d3897ca14f429c38190aea2a7046c036511986be446242cc8591146206a3c1c783100e21748a9527d8e0a486293dc14502c30064053415d82ba3bf40b08e9c82bb05740ba8fcaa4f31c2c3165277a2c60cb293acb1b161e1cf458f5273a2c60ca2937c30307390f961af845907c9054e937816902a605b474d5271860e02b2937d26f02ea0584748526f9d5e05747c9526d8e162612935c98712fa1cf44c152698b3e15b2933c35f07c9499618382aca4c7167c5ea52618e0a1c2c7bd525f8e0a1c2c812525d8b3e39da92dc46b065149662cf9110a4af04b4103525584260ac23f1c8070fc5494e1028203077e1222928c4ef0d3122c6458867ca49f00640a5524d8036091291ec01b04811ebe183923c8f2721cc3d7407391961e4a038c073000201c2925c113040d49263bf92478f7207a2416c8c310594916077879591761e523d0c7a111922052423c8c3108d490e1098246a483013405980a6a47f0c1c32e47bb900e1eea91ec2b3003602b291dc11b004a48e606480e8a46f086415952358e4e164a919c03702560a54042523189222a9a917c213055548b61098240a45716642b6522980360aca913c04d016602a28e3c8070f05132626484c5238d489608d81de8f73228c3dc520185664804157522391962152910c3070155487e1839176a43b05b42b6521b809a02bc05352198046484290bc405242b0f2c15952138046023a908c4c723ed483e36786cb0b1d48360de845f0159482e109801ea4130bf40545207811e1de446487a102ae471a902c365048d480e011806ea38305448f380c923811e9645187a4a403084c16b51ff84260aca8fec1ad0b2547ee1698213048947e616091f7a3de023a8fac70b059205d43169121012147ce44c885aa3e30d8c1b0801ea3df448431651ed84ea08aa8f5c30701511f8643387e0a3d306840a251bd805e46f28f3c0870056058c04651e5834e06ac1ce511384a6444a8f1c02b01264786890862a9133219c44c518f8d96116c8c7472d8d961cb28efc6e10d861cd431d871ea3bb0d741dc8374a3b701b43c2c78511921dc241dc83b09a1476622a84888eeb22ec3ba51d78f0e224e4658892a3ab17fc2a143d186ae04dc1e851d386ae0f428e8c389070a06fa8e7c80911af236446b51cd8aa6065409d51cb872a123a8e4c1fb0919471e064813aa38b46ec04751c38f0e205e4658816a38304ec8dfd1250ef146f6046849d23771e0c403881ea373209445d8788a36f1b1488947e991861fa23fdc8d90ff546d607d84e90a2546ce096807ca36314742c851af88a6123a8cec6c1074e46728d4c45f0cb5210e36086a1223a1b5c8d48842a26f09ec1c091370f9146b635c83768fdb05cc74d476d8eda1fb28d5c6cb0dde1ca2420c8d110811fbe1c086d70fde46a646c88bca34b0ec436091a48f9f22b43e751a7901a230646188c0a34b0a0436b91a38f9e22b446251a186ba0ed41ba519f87621b041aa86a30442467636b836b23371f9c45f41c588c206fa0e0c1c1072a07128ccc15b1d21465e0f091958ef6464e46587b4a3231a3438948118eda2042457c455091d1e76461879c90932124444c8ad11111dbe3b788af0cf91f9e46887e6a31f1bcc396518d8ede1fbc1c047cd91861f32442c8d9110922ae45688aaa3171a441ce51898dde1a628c3c5e70739461635e8376a3071b2c22f872d0e5e1a4417b839ca3030d7c36586f30d310dde1ae8376a2ff110c8bec6e7079f0d5c1e7517b910a23643e451798dde1caa8bbc21305591c6638c80ea8f2f0844136471990361c56451879686e70d741b944918e321a0438a448d89220e14246517597ae30743aa8c20a2e72f6c6158739185945c622a872ca2df147425a516d912a206645d8818a2d70e4c24445158d8e14528b4c3bd0786081a3ebc8ad0fad459e01682b9011e459619391638ef6232c3ee516185e6196a3b4c08f0efa1da440c849ea2bf0ed4245515d8efe456e4518858a2b3124c2e3849ea2af124c2e38035093d455640e87c790ce1f1a8a9c5010add4546024914f85c6027288fc02d223e023a8a6c70b0c5d023e043808ea29700d413a84bd008601ba04ec0890139452617880a8a28f006c00b9145853e01fa8a1c3c5054545061df848ea27f144433e8845227b234445848219192208289dc6670c5544e61c087e5226f23643f75135852201fa899c01b2263179425b512f82360782896c049013944ae14c807ea2531de4893c8c90f090496092839ca24b23243d051238f46232c3c351219132219c3c0511f845e1f163be837f91761f121bdc37b06fe11e2438c87310e144762748510a2371b34131839ca233116c37983e4a22f1b2c32b82690bd944562d885ca853b0cfc16b428b853a0a2c1ce51138b62176a369c6c10da5) (ReplayFast.packedGroup 6 0x87610e8762a6b7058c9ad538180aa015c1ce528d836a4a329add35b011945ee129917b10e5048601e806f00da00f426b809b031204849b684d7225a12ac04d8251031a074c3fc884d0a22204c2a4856aa6ff09443fc52f78a9a061497b813aa6fb006c1234281a31a1f24140537b87c20f8c3955379911e24c29bbc18101354dd60f087b90f154dce02e839ca6db136c9b65371830a1326264809aa6df0324075536d831e026a9b5d1c723cd4d769ae8786a6d3012426b818502a24d9e04d9365a25202329b1c60d0c7218aa954c21325514d8601e806ca6bf4d14046535d8ef6479a8dcc4ad2372026a9adc77d0eea454a9acc2ad0562097c22b830ca6af16642b453558bca18129a9d1bb258d4d4638a877e897317a425c45bb8572023a10cc2190b75087e10f80eea69f0654456534da68644b29a5c0bb01094d2617682aca68f1144244521b835a486a9a2d1bb093d4d0e3c3877b011d4d06064815710f94cfe256933d85b2175432d5329897a4ca299dc30705654ce63fa8860a66f136c972533589b64732999c49326454cc6137806ea643136c990532f803a0912996c3bb06e94cae25691b92259478e15c82752426353c9014487816a478c17e928f0356069c8f2828b090e0d422e5c88710be172a994c49526454c9e3bc92bea5bb055c96e53258572452c6a79212a64705c428088b4a643065404d531f8a0203aa98ec4f72637142c29e46179072185a98cc7870ef6024298bc6ef0e614c5622d86f30e614c4e2e58879106d4c4644487c2a61f029c02a839ca40f1374903530d8aa620ec3d4813aa617153409f412b8a8e15aa092c12b02494c2640f9307a38e0232982c77901194c0e255849d2603208440a52ff8a021272976d2ed25f54bf614b83c8a5f703240ad813a82170e74083810b003d4be6893809aa5ef1e943c5809aa5eb1aec28452f38e0619ac318511d8b7e4472978d2c70c3615ba30fc5010066187c30e856f25df216496352ed8f424b1a975c6930ba54ba62f284b2a5cf20542a687f0822f045c03552e585b20272971c053003d4b86381866b0c594b7e28e84b2a497119492552158416485296ec0c902754b6e08980eaa5b312f424e52d7825a020a96ac8530ad5481e01e914e842b085490352d390ee221a968c50b09614b3e17880aaa59b151c41d52cb80b20b6405648df9006237a964c4cf0ad94b1e28084a2a58b13ec28680cb09d946062f09180a587175425852c1914a192295fc17101214af62a692bb819204fa95cc5d50e361912951c47f25454ade011808ca56b179432d52b38aa622b2958c03d01354a861609212a4170b048ce52078b9e17842dd51e3816a0bf4055421f843e1d8a8e6c03d0139470602c91eaa37b016405651b58ef64676015808ea26f0a64040511d841e1f0a889c2e3225923960ca887d000e026a46cc60d05c6192a468c28905360e72467c059014d232e01e8779224e0272464c0532415230e433870e9177083c41b48b984aa093c19348b7804644da45ac087237922ce04591c09163021c8f14769805e1da2456c02b240d22761609218911f1a8c8ce488189264a8243fc6c7236921f604591cc90e71b1488945dd8d8a17722efc6c50bbd176636285d88bb71b142ed449d89261272250c4930941128e24984a2893f124c24f43d586ae0f521e6c35707991446363851090271b1c88e46d98d821b6236ac6c10da91b5e36086d68a271b1c28947218d861c82391c6c30e451c7e361871e8963125425843d386ae0f4a09cc08b027104fe045813e827b022c09e44a9892a12a2257c495095d12b624a84ac8277022c09d409f8112027a1b5c35506d50266044809881430224050409b8112026a255c49509550236043808c8123021c0484093810e024a3ccc8130f31200e40988028fb3204c3ec47b190261ec23cfc8130f3d20e646188388f83230c3e04807918621fa3d4c8070f511e3e403878e8feb232c3fa476591961d92425c8731095083e456820e90f322b444047d1915a1f42417c8ad105d21de46888b08ed723443b5486791a2233a42fc8d110f91ff646887fc9067236441947d391b21f4a428c86711c920164338804906b22ec41a40fd917603f23b3c8bb0ecd209645d88248fef23243fb47f191921fc23b1c8c90ec5213e464889c907f232442f467d917219f241ec8b70cf920e6459867c906f22d433e4617911e185a2dbc8790b6d20d643b85b68aab21442aa4833909e1552276c83f09d91fde41e84ec89a320dc26847f5906a13423f9c83909a11fc641984d087031fdc1c047c38fea0e023e0c7f307011efe3f88380841f1efc10747bd8f82083a3ccc7c3041d1dae3de820e81fb1e6407e40118ed600423b2c76500211d9e3b380108ec71d8c008512d89ae022489651df8896477a8bcc6cb22f145c636591708e531b2c39447318d961cc2395c6cb0e551cbe365872e81af0d8c06b437586ba0dd22f6c6cd0bd914963678524a55f01648a448a38c96161c450c8a110c7228c4315207810e481a956c2cf22ed4aae40b8772a5530b3c12251a184821af48d0520b806e482a17ac2f50739229643388a4a54f0b3c12152a58e3a192a10ec21d01d14a8e243929ca54300bc16385c70ed14a7e37882b0a53b013c028839ca53718343255137a40601b41d79136a2f745ec13d5299a2da)) (q (ReplayFast.packedGroup 6 0x137404e551580a612daa89c8690f1e026aa88c0c929dd543e02680a8aa1b052c00e82aaaa1716648745509a2ca0242a83c707080954161699176aa0701648984211850a0844120550182be04eaa7fd15d0121228e05380a903020b6445154fd8e1618348f754fb84a617762d885dca9f3108c24854f7831a4ac2a7ac3db055d53ae26b94eaa9e71df43ba87791042010c26a806d252e12aa92bc0bd0b5a495aa78c60d0c2a4c4a99fc049224e208499f809ca9df15340aa813aa9db00bc24e53bd8a8e20fc893859b26da063c01d93bca9d720848938049288a026ca74c50b28b1539e10983db0561539602184aca9c70b0404754e185824842a6fc49d10b215a2a6ec81d113218a2a6dc6830a1153660b593078ada4c1c42e54d78182139aa6ad4550125534e0d688ce890312041478352a9a305aca67d4550121533607d8812a96f504c0e344b980ba12e29b9c05b26e552d6a5b94b4a99701e41e18132a99323943bc54c78e3a1912a62c03d26b5530e0f4919523cd530602184bd00d90106020918ca97f135425554bd8526090aa5dc27b23461b5aa5cc51d0a7552de237846d1ff152d6801847520ed52ce08d81e88fdf09c43f754b182a24e5aa57c059096952b61df848aa9570d2430554a980264df2a53c6770c15529600e8246a947142ca50c4d72889527e0ca92b0a93b05bc046549b82de52661618092a92f248c492849b125552564c48995093626a2a49c6a10da952062c58b3d88c21cba595c03d27e601ba594c0c90056520409f4b27a8f63b52592cb25167a2ca41f48b32964b2c9459583f1164d2c961f683f91649524688c865ca91f040c07f801ea91b00bc04751db807a476c04e548b86020c141ce54899eca43847de88e5a24a449c26d88e48a7f1b3c364853ea90f00f40248ddca6bf00bc9af54858212007aa41c213006e091aa40c7a50efe024aa3fc6bf06ed51aea358ecaa8fb0b241639032a8f751ec83b82c3207951ee15e82b920893b1615b8ec4a8f300f404c541388ba1164159476d8dc2504c387886711b519f63b6867ca8ef012426b80a0a8eb188451f4ebb85820aec15f8ebaa7631a8c9d854738ff62332a38c02f238a1272a37c6cd0d961962a36c03d00dd51ae1628eb8a8d3016c25b51b5a36a1f723b4c4930ed1519e19493dd225921f6891887ca8cb4a740404111802a004c08854638ef2023aa30d3b722de016406152f9807a4be43bc545f82ee50d2a2ec1b72481516e16086670c5951660c08590a8af05c4a199455a2ba15aaa29c81725fd514619487dd0fb61dec893808f00020262a27c02f27e9513603e807f04be4e42a25d15b0ae1512638e8586a88f471c45351efa3de024aa22c0490955510e0d28590a8831c2c2b752fb8a9a4beaa1fc8590add50f63d4885ca8770684053543983424902a1bc7810f1a023c000809aa86b0f6c0a4801d056150ce0158171011950c602184aaa85f057c9cbc02f01194bc6249802f0a0205c404687790efa1dfc3f8881922b64bc23c8c11b029e03240758791224e44949cb542d810214c425a542b8bf60912a14c69f0da5509e07a81d3024550960f780a3038d508e009801b0491508618581ab0155507e0299130a83b1bbc389541b8d461b5aa0cc6eb23a5499e2279266a82f1a9c2b3870ea82b016405454138dc21c7aa08c739281f110423c540d887e11e2a05c42b23b9502621f94078e960eb436a91a708f14f56377872ca457151c915517b811206542a993d5013545663be877b103245648bd849ea80b00b4a01c2c7011d5006000808ca5a74b4c2ed53ff8fe22244316517b80861dcc411806d00de12b41d7917aa77f010c2a393bea7fb089c1b5827b27f71f3c3f544878ce6121a9fcc02522a54fde01193f582d60232093c12f024e0e729f9d2f90ee14fc626893efa2b615a2301c6c90c054fb63b3877ca7d706042c953e9830a026a9f3c04326b7008c9ad53e5804618ac9f1d121011d4f862a687f4a61b032498653df839a0ca29eed1270fb54f6e26d818f013d4f66893809ea7af449c9e25205803202021bfc5bd240908be44a889b0eea0dfc3f1822f065a00240eb806aa7ab1e3c41d51c38052135c25e92b12386127a9d1c4dd27454b0696087f2a7a7002403753d18de2499a8aad155045d4f3e3bb806ea79b06ec05353cb800e01aa9e4c7f9118d4f1e01a85c709454f1602484d701354f0e29084b4a77f152c2a48029097a12ac03680f7277d4f0601a85c70c5e157425153898ede4e229dfc49d093e12ac25684ff0b6244fa9dec5852777142c25a53b985c6027a9dbc05322dd453e26e914ea76b140497f885902554ece381859f0ae14ec61d386d4a75f04c493753ad907e214a9d5c81b103e1c543bb93ab01d54aae0198043097a4aaa9d5c00700d94ea602c916ea70703249c153a78de6116c39553a590e220f29d1c18125614aae8a992ab25ff00cc97f53a1a2b613429cfc12b26da4e763c7885ca73719249ccc8a50f194e5e01e9370a72b061495840df81be08c29c9c5c72277183489d40b1809a02c2945c28d25154e46098812907394e3e26c87f085eb029c17a80a886130c24185839ca4df0bfc937538d837606f41ce42f588ba0bd2095c59b025502c60589148a7171dcc3bd92b6a713233438653878dba182a9c2c8030cf94e0e0c385530275) (ReplayFast.packedGroup 6 0x124c99190c0a713206497f4d61807a4db2090cee5215e358415a947528e2432c014808f2b4617143bf915b0f0222643bc81210c1a565c7ae90c109224e24a2d8991017241eaa3ad0af1dca00a46b082b5011e568c3bf915b097a126c85c95971eba430402c816b025645bc8634d61a196358477281c92b42058cad1849102fe51d451d55a1ab4216f4ad1d0af1dca00a48f3877d10324b1c86055a1a1963b941639047058241ec6b082930486567e305932d8d664cb2acec0a901560d341a7805508a60a2aac9c5470ad9563e05c92ae9ac3198c09090af1dca021c01484931abe3584865860d2b1e023c3c08779238e226445291270cee18ac316907b0b8a16fc9038f5d2b2612f485c805922de12dc86385d509b2191441d86e90a8e566e2a795998ede1c3e466870eab2704848658ee5215e00a4ac7808f0ef2449c30686630cee41ec9038f5d0f02226431585c50c5a1dfc8ad947121824e268578ee5010e124c6af8d6102d613e42ae85612712136426a9592ab1f3b94160867720f504868668671219a42bc77281c90052124c8608121289e05ac7ae87790efa0c1c41087750cb61754ac79503116a42e427b804329ca01b425784d30226142c86385a70a79565e77281c90241563e77281c9215e12f485c95032b1d56563dc912ea707053c9c153898ada1fc430d85b30dc64e22ac9d0c7275242e2ac8c14f26dd563e0908f5ca573147496f92b90b2956369ae936ca2c319cc8b0558b892a151c26987f0ab13151c2b7558789b64ef28aad155093d544e15a82aca88b12f4a224fb5831e136c2cd85472a250486803803d21824fdc3bc877d224e1dd49b690c70242433426e92b1030206147da85a72b0b164c9bdd37b2b0705fc0a355818a3a14f2090d007024256048574121a7ee1dfc8ad877d10321de4410912702d6008c01e8d5f1ac201b408981210b4e42e428e853d09ee53b48575581897a54cc85c557f89b6026a9e7d3cf103d55f62d684e6aa1f19dc273538f8a8e4e3aa26c2b90125466e0269241289a543a351c6a323364ec2abdc51f0b2155e617992acaaef1b9c387557182ae056c77f52878d4a55c20a9c153250d55d612d8639236d55ce1d886d4aae3189c37383f30e1955be1d886d8aadb4484048556b8d3a1b52ab4c25104f51a8e351836aaacf1d5c9d8556584020d4a8e9c6e723a5558e22f872eaac31ce43708720a5f34be495b555f8fce0daaaaec6d50e1e54de43388beaa331374a8c5403805e500c8dd93c68f8b1f1411854078d3a501aa94c45f27a954062a69501237e0242a93c6eb0e414e2e011803d271601ba11cc3b70d7a08e41bb5451a8a204eaa85c045008e1f02a44c0c901dd4cfe26b933ea8a3131404d51d98eea01aa8a8c3c123b1027e6bb8d792a52395c04f8f65009a4904059950f22a2513622e944ca2a33bb4a948e57013e3d94059950f05b219dc841950b201e43a423a8663004200dc826816305722ce619491630125027e04a86772106542c80790e908ea4544870818f0b3a3bb404f8fbd02a20794a4487b2813f4544a85900f21c23bb4874859d0cee420c23a9451013e42ac2468b39057a13944ac409fa8a24544a85900f21c2063c77690e90b3a549c33b908308ea0f6ca9b809f0f161ee40b181e4aa6f0b641574b398cee420ca85900f21d211d4855848d057a2ce2a28d1512a16403c870818f1dda43a433b908308ea198c15a945105c654da8a8d55d21a6135c33b90830ce2439c8a887870ef65474776550b8ce2542aaaed529276e395aa85d5291cae542c870921b1eca19dc84190e705c602f4331812d010609bc776916705324132a85d0db2a1654a472b867121ce43a42d68573017a1c744d8872f08aa118492b5527aa52395c26d84d32a4d556e32688a10b05544ea89858490d31e3c4345559860e543aaabc4210919549e7b2952721a555560b58090aaa700dc1b682950481554619383a9065116ee01685baaa9f0ad490f554d850e17a43cb554780d2074c5d8554580d2077aaa1c39d24de0f5c155553b84ea0ae419655298cc619dc8418eed21b654a485582bd2a863d940ba953b21d2124423687072a8a0ca4499898505b205fc0f680aaaa873bb433b90832a5242ac15e92130ef2449caa155299dda436c33b908328661de489395291eca550e9039536aa5319dc8418eed28661dfc3dc81712a523ef4aa3801921d2550c0d0954b82ee55261ed8142aa8f3bb4a19877f0f72551487480a703020684807859f225d54a677694330ef244940b892fb257a06041e59529014e55167768677210650cc3bf87b902e202dc8749543a01e52ce2cf8475296554a6a9d86772106198c00d82b305620b4c16c82b52a51010601f8040aa8322fc36b553f807e01aaa9ec059003d54ee77687dd0ef65472a9cc36d052e0902a9bc67121cd54d690382e32a61527e26d949eaa6714749745531a7ba0c9a897c167225d541e2369506aa5f0f0c151552d80b2233c25a81810a161612a95c39905450dce1dc8372aa530c9c13a904caa4f02cc02c8d771af25054467845d096a12dc2908269073a4e441508082aa33546404e552581764b5aa91c3e10555454e01e92b10f0a454aa90c2fd2829547e022818901354fce9f9806caa3b50cc86d551b807a4fe2926c013249954663c688a50c954aa601b92a8aa2f))) (q (q (ReplayFast.packedGroup 6 0x58f68f98630ac77142c0c093d8ac731534280815b0ad558de40a92feac6b158424e56338d9e1b2c2ca5631860e56eab17c7f5113d58b60d083db0f5d58ae36e839cac53446490054f18c2653c2b13c2b3055a0b5cb12c40b082a0822b11c2d322315886364854290eb18349c747b18f6221d2b0fc60d09aa1fc29e9c60d09aa1fd28aac02922ae171c15d8275103e45543bb93d2a27f13fc27c913ea75700a408d92ff0a02059c9d553ff857e1c2c9ff561d88aa1cbab0dc0550385585e335859f2c2d512e97f850102ce512c40d56198a2e1a62b0bc4750e061d82ae2c307247e5714056561586d208aab09c60d0c591bd639286f4ac2303743b145cb8b62172c2ed533990ee221c439424984260b4c1b682488cc31b2c36683070cc10a16306866705091616045855326721612b07c427048d44de01b9136a61b207444c8630a533022c98651a387f20e9a287d1a30da90a1601a85c705764a6207ec295050a0e72025c0c70096045428780fcac1b04041ce525b857e496ab05c2d3243d58263069298a5970ca40c092caac0f0554014811b01924c7a93cc2bf24f105860db81610295581624d856eabe319ac23a95f125e521560f488550ae1580e35a91910ba54ffe306866727fd5806125932eabff11d42ce81e4abfb0a342f38608abef084cafb55fbab164b562a3859b02ce140496a424b850e092aafcc0d10295237e46f95608a8313dc0898540abef0f6c16982aaabeb14042b555f3913218ba2c2c1870aa61612af8c32d11261f72af7c7fd0f7d57ae0b395eaabdb1c745ef55eb8a0204aaae5c08b2b9557a622c81c2abcf171c15d862aabcb1c7478655e388ea0cb2af0c84f1121577e23781e4abbb013401b91f0869f0be40558453069d576e0ab816302e23e4a997c015265d4cc601d9331249957668ae8092a79b01549e6524f836e493c05642f580ae0bd225dc6cd0d9e016425d55d78342051aaeac17102de3ffa3d0d2ff0f424beaae9c6910e59574670c95a5ab4a4bfaae7c6cd097557360b5812aa8631354a1855cb8aa61fc2ae4c11304de01c29fcc36502364fe400380e8ab8f139c29c8082ab87570c32e55c58302570e38d8586ab83169c2c955bf803a050aaded15b245556ee0d680aaab730db4121530fa3ca4c3aaa3c6cf021a0e7221bc42f028210da301c6cd0c0504e60ab8138a54b13649525155806a4552a80c1d12a8d53f616494fca2f7136c8bd5371829e4dc297bc15525ed4bb601992ec8023021c008544582be5402a16c05328594d3e2a9934e9653055c59454098d3a502230fc4cf0c3d4b1624a92c491b3199c46c51f5810e47d26bdc0bd1af547b601991eca33700948cd50cd804e4332351c4d728890e9e1d386a2ab6f1d1cab5549d80665272adac69f0dad52e62d394b88f2300943c8547d858251f2a12c45d284920d624c88348b6f12642db479986b21e62107c359041d1ef61ac87bc8ed70d643b547f7892e1fda276c49709d94b1e01992c6911f0d544474211806e0842ab0c4412ac1549e2239526a9cf0b4ca73541b874e506aa0cc44728314af60ad92bca5334a6424f547f877251faa05c6b9281556ce44f864aab6327144c3874b138d56be2428352ab5b0dd412155ab80a63b92ad4c4512959559605f84e6aab311d4194554b876a123aa24c6670c914fb614c8082a7b3151c2c25147817e451a320c6410b0d4d2e2cc9448a5df0b1c977524582be49128a2c0bf22893b9601b8ee4a6170bcca7a524586b60d5c98551a986b60d6401793ed272d36a68d4865880230d6c1ac8355005605c400880ee9af74d2c33b829f2aca139a64bcd7b192e49146d453b5805602329c9c35b06aa00ac0b880eea48b00bc1ad8355286614049225353805e4d4ca1952ef86b20d540168230a48b05c4922877c916b124c45a40118e2a0042968c501278d47b61ad83550a0203ba8cdc35b06aa44d608d80e8a19b0d641aa91eca1970aec9c950c782ce4ed2860c1a52a9542e616883d705de0aaa83dc3d7055d411e059919aa00f166c2a394569ebb21748e394329dcb02fc89a4e4f816655626afc0372269048682381211c9e43046af90b9283e43349db90c709b2014c772802b25de41ec01b8299010201fc09680b3011e401c7ae8779031e0b8c9ec50c1a5de41ec77282c12195357e77281211c9e357c05e900702c600ac0598f5d0092135c977907b01261de48938821229e027404d936d219a0b640c090c70ce2196c2d390af8baa4b442c84d5f8242393c6af8299208f411c85790c0ab4f0b8c8b350af9dca4bbc83d82b9215e4afc280877d10324f1c8654d5f9abe42ba9bcc17f1231357e77281211c9e020c015812d200e058c6af93970efa1e5440c90c102261404963817f01e2249448b8537044e4de2977c1211c9e3b9405f8677053e139c04190af005e16b42d38539200e4304863860b02d616f428092ef025556968dd92be8d631a0c35885ed0c0956869c88080a64723043ff41219dca048480390af00524c8c25e90b92196568405b80c11eba41eca718779224e481c86686712a661794863865b09b6568e16c91ccab4342bc9918121200e16b425e90b92196021c014849309ce198c33886772182433483d860d29c61de489392071eba0164a699415096e431c16c85d50a8e565e26c92c0a8eb353c0385323a15e) (ReplayFast.packedGroup 6 0x4ccc8105649809e37e479893ab1eed146e9998e6689eb146c27a564789ce3894aecc0510a724a22ae8c02f02ea5764ad7c707245556062d49580ab530bdc32d559d8b4e46c2a77c217056553165f3874f17614a563838570a28f51bc8a340dd8a8e037290bc0c12b5d476e0c294eea2b32c2c588874315e9037638e8582809f013c06e968b053e02fc33b84e70106456415a85392c8e529a8acc34d2b520d4a8a3c39d05ee0d4417dc4550cb90bde17b82fa809f037405f804f05a2256a712c6cd0d921822677c35d06c2090230ec1b7014d12060c093c4809f0ad406e861d052200dc05f8677228e45141a9848109ce020c1208051009e11ec1ae839d0a721b34304461d81ba02fc33b829f0106139c30e85392ce118764c6862513210bee17d839c8857103c157441388c2163a06ec42b0c3a19dc01780dd01261df440c8413093d037606e968b02c65742215ccef02c61874149867705920ad406e935f0b7a188c3138243266610ac7234cefad1603749998e188c3b456430e80dd005e33bc7129157103e471c049816902d602e417880a90036015433b8c5718a6476c7234e2581ba1874677867701ba30fc62091590c3a02e401782f10152006c02a816301261e0440291db1c4a38cc2378705242d476e16890b91c530a2c1a64cef81720ad41638c41187e19dcace461d99de0374017861d01261de43be881922ae37b433b929523b6458499f8e28a52b037401780930efa20648ab878111324a5471296811c654a5606e802f01261df440c91570cee0b4459f86651c65476e4408e308c3b0374b4588810c39456606e96c499df0374b45802f056a0b1c1648e251bda19dc30e808d26be1e043bc86230c4e22948938cef14f22fcc20c82ae99df0b641798e310c1a1374324912d013a17547148b41807612da30ec1631c1d180e2d384e681bb037430e86770ed2104e2de8293059e090c109860b167e1acc1dd86212b5a2d0420982b081bb00bc30e808f0efa1dd43b485bd11025a2c33b80dd01720bc405480ab0076015c02a920304de0d44229935b0c0533ae1ae96488c0719dc3018ced073a0f04a5340dd8c3a037245bc2f305650376440802f011e33ac18780dd116d33aeb45830f005e33ac6778f232cf63fac8ac91611fc518768ed82930c3a0ad4017929502c618728edc2b523b602e417880a900360ab28edc61d1102531445bd3ab1e75187615a96cb0c3a02e433b82932d751876b6595792d9a476c01e88812d160c3c0178087092646a4046935f0c461874b688781114a22dc26e9664a3b75b2cabc968b23b65b469999022a3b75b2c8ed96cf85b24ab28edc4dd005e47348ed87872d27205cb4956cdad164ccc796442b94f210ac5f9559d85e25672b65d68b11024ccc7f256c984de090ab63c2f30cb94fe60b18092a52b4d7c04685bd0efa090c3ba879527f10f961f29294ad8b5a2c4408e0ea54f0d94953448b88aa0f0424556c38e660e9a9aec4d700924d7404e56c18e0a11bc20356bf8e3649ac39f874513590f9617e82b3247e0b4437983e4ad7b0d7c1b082b2ad031c14b4054bb876252eab5dc2f106995ae617892ac816b02d417895baa3774afc8dd92c6ad6f06948d856b58c1a59529f1d3e30c615a163819684ab7b56f43bf56b3a31e052ab58c4db0fe15a6e26c969aad5f1c0cb4056ab8bca44c430486dd2d555ab616a834aad5736a49b956a990361c5407856a78036005c03e56a5818255f2b51c4d12d43456c2b7569fa49a45bab4ed16f25be004c02d805d0d9a0904a9c835d07395a6e381860d010e124c2cc854727e34e3c9f888912d33126cb4b538b8d1e1c4a3e5c5cf0f954aa635a87128f97178c10c424f85224aa206ec02f010e124c01e92132cfa1da4a38877901ba047c2df80e30ec64e2c127876b0f9609ea973d2e725fd5a5e30686650c514fce01e93f28cbf1b2c32f568b81825a2ab4ac1270a861b749b9569381c61272b48c5471c915a3e33294fca2b300bc8ac568d8cca1834b43568b8cee55f2b44c5ab09cd4c362e3930d22ad5a1e38291f6ad0b00bc8fb56838b7a47eab40c6652c2558262e386652c1159fe0b78092a2b3135c8ac567da426353c9b0567b916e484ab3cc1a502ee0f6c0a348b789ba00f43bc877d224e1dd404d809d116e01b29f1c02f27c559de9b9916e8abf021c40e8815103e22643f891c70c5e157c0495675829a060410254fd82ea53f2b39c181236159c6b3786b50c1559be30586090b72174a45bc0f508920b9445b51618bca4582b36c5d12cd7173c34c566982d649a2b33c151030e57fa934c70324d1599636186c50c89598e2808e68acc311940f4565f809a02cc895565d89763632b2dc29923f551d613a94750b755966a7d95610c8d595e0b595938b36564a1b6c21300b212dc2f484b50a420db2a20c5010a8e510245dc35911750f2636e83c8acab05c438191eeaca712f49485611ac2201b2b28c4d32b95556623a81e88cfb19acaac46158cfa0daa2a8c6150aa21fc2b27c6db0d31044628f8110a5fb0744194436daa860db4241812f0dba4bf2b26c6b50ba545968b294e2ab931514ae4860aac970ae482b5649876a0e72b23c5bd0ed144ae01b912aac8b1b742a155978116154cacb56438b8e4bb62a692ecac831364ae5563f8dba1822960c60d258150f6b1c943d25f5)) (q (ReplayFast.packedGroup 6 0x12c416c90c90baa19c432d532ba5624f1472593b721694a0689384db031e4ef49e290b4a43302fca875153831e454a8ecc4ff0b95447e13a80230b76447c3be800923b143168ca9396a1874ef47da8779280142eeaca878aa0eb463c900497b8cba196416c85d52655122e33b848b0a363d6c25e803d216a42f44bd80c120064fdc3bc912726da0bdca9985a721921374b39809a92f700f4301957d05ee400c9b6912927ed122e33b80b920ea55f485e84e720065aec9fb898d0efe456c2d382f70242564c39a874f0e8e264c4bd848b131d41d625e84e7216a4ea4a8185ad217a0bdc864900309b241d2859c4db0112449c3f8800b26d942a69479421261d41d62a393f70b361de441f952ca087183426c94489c531254b0f434fa412015417e8673069e38a2800c66b25013d6624a8029097a127424f914b277e13e427f94f110753b860b593f70efe1ee4a5945278a4e52ba724c4750241354e306945a9aa302f4abe42f7a18642ec090870305ed0cde25e933e85ef430c77082f72176048419b973920010cde19b90c50ce2430c17b81210cd612445f98ee1058242a4017957d016e02f47ac8e4929c6486425e87792166449cad192b4866f430c17b8ee1215200bc85d86672e550bde85d8d531aa241d4b4590012eea02e405f8ee11eb2392404393f70f021de43be8899224e206486184e32152124c28d84bd21660bdc862860d09ba1fc48e682d9255a410c16393c085ef44c42f292b500b60cdcb1f82f6aeeb430c85d968b20023b840b58121092205fc3818932ad6b0b1c33296b4a77313749dc5773817202a2985c2d126155dc6381976f8e160482b25c2c12c953036606976f178a1d3c608576f8e6a1d0c5e14c0d98162f0439c8c0ca4ab0b4c92a576da3161cb2bb5c2c9057a428abb4cf0d1db2199c78757678a0205c4a67576589362572a74c02d011d5286a3b94e92941583eb0782448cab1954bb1c45f0e555d8600a801900fd51f6a3e947aaebf006c00b807eab7b05c495f87032b795d7615c82c120bd5d6e2e391baaeb34c2404f5757aea245ccbaad7512ea95d4ebab91732ea25d4ababc73b0e861cd45f057558e9e30c2ba8c7550e7e5d42ba9c73b0e662f72ba8c74b185d4d1e399873d17a90cd619a83bd268d2cee59d8b590e722d6aba7cee700923a0ab70c02f2dc2024a984c2c7058240d292bc02f2612128a90dc09f1d9a0aec75e4339825a02f404185ad09ce0ce412f92570bfe19c42fb85430a8a0c34a8a84ef243649040d38524a4af114422e9256aa6354c404e48a1832a4bec89193c48b1316244508644ae9b120c104574bab9a05ac9cf885d00025d268e393f4a88305cca205611804a5842ba3c03d013a21a42c1574585c60ca2ba1d127229d5d060178493010e15343f887792e495cfe306866724f15cf63bd9724ae7706dc2c95739858255543c0877f1132456c97084cf2cd1534e05b94d2ae6f16cc30d86e3262553ce27b94f2ae6b06149e252c981221e043bf889922b64b2431751a38e96468ab99c36b27f609fa99cc6c50b624ce2b98d7312e662f4c3a18c20ae671d043ac8be2ae631d543a9873b17ad040e0808103014d3a5676f815b1d295cbe3998984ae5b5afc4d8572b824218341609654ae5302a422e80a6a6fb00dc9be8080ae4f1bac1e7572582be0232084c59f2ab1035e279810901ad55fe01e957eae47016425b57218f4604eab8bc35f06c65c5ab8fc5e50c1154f61b083632a795c766cd941f1b99514ea298786ae370104404571985b25af2b8bc1a502955c561b0835f2675272e1b0835f0561072e4e581d3039629aa4e5c9e9039e272a9eed3dd24b55c4e267856eae2344a49cb4231806208c245bc36106be22da9ebd3d70ef133be167829119dd5c3e0b88d02a5c70d841b192e2ae1b06040a54a5d94e60fc452e570b81465af21bcc379079d5c2609a8178ae0f032497b5691ad22391ab82d38f0ef15c0e249938eae030b24b4056ff905e20dab7ec1671dd1174638e8f0286df0dbc2e882428aab1fe42aa56d987665b62961d2c30c115b86b70877ca6d71c0c2cf857126d62172b7dc02300da353c8ce56f9836e1642b7bc76f10f61732b7ac8c128515b960c393830aa65b92b79c77b27ed5bc60629648a7cf12f49f356ef836e05122dbc54d02aa49a2106c20d0b6d5bb6b5790e4a59f06dc96756eb8e065a5ab74c2d129e95b9e1ed817ea7f300ac9fc5499805a5262118c36904611f160b783690f8a024a638c71b0b1d31be6388c6f073933be01b8ceeadcb1e8c4308586adc7133c2c356e19032128ab6fc35302fe05127d8c1571f615b760a88fce9b8b370c6e2839cadb71c744d84d139a1e344c1ce56d981ee210ab6bc17912315b5608081c28273032409c56d3a72209bc041435382960514206841506a55b4616882aca3171a248c556cd925e24843a18934ad97561c73653ebab3a45bc0dc9372a3430a4401b82132342093a147c71b27d50a0e147828307395b160c0959caa470bbca9156bbad7605a40ba9020ad77400c0b590bca987014c25a4d7b8a72529a28dc51b053e19dc05f8d7b09ce020c017808f0efa206424f85bd0a72182a6bdc677053e02fc15a83530106119427385970226013c9998d7b02c6530a6bdcd7b204159261ed814a8a37013c28d968b2c9200f4027935b2cf7) (q (ReplayFast.packedGroup 6 0x12f483852a3ae9221723d0d06f1d964ea483887a1097a38d4920945d2cbe06047d18f5911591e8683790c31c6a4904a2e81810f423e8a83cd0791d951eeeaf5816710ba1eec0f05079a0de41cc83c80bd1fde513c0b5877f22b6122c951906f0a0241ca98bc167273d4a8e9d98120a35b1c0c9155079a0de38d476590791fde02dc95150799c6a41cc0e490c3018612f48389461295e540c17b850b235a41e2978c59f0e062faa84fc51d213e45ba962c71d0b322fb2951cf4520e6122c99984bd20e2469c6a482f6a4935a6c83c51a7a34e3fbc2d6851d22de34ac694909f8b2206bc84f51a79e8a41cc8378ecb289e1de4ac382f7276e469c71a51ad8a8e166c26c8ecb27ee1de441f91ad0b0548ce01e8fb4a35b1c7409051a7a752169c28e916f2a663d1401d907909ba45cc3bc93f71d9545ce89394590135454e3c78d60a24700bc9a1936ca193136c8a950c3a75641ca85ec5fb0a8942d617b9073005e021c24990b51fde4fd43bc941f10ea41e285ac053017a14040b88233225640ca852c029268a484a4bdc04909ae25ea851d3f702d6492284fc4b92d294266093964493bb063c9dc447f85e60aba14dc25d003d08ce2e389dc82231404a2b40bb825a549414d8289017606bc0d495472c42234205dd525025a02ecb198207254611fc03e811111a1041e8c784610382071c0838148845b009c0354005846600141165091ad42225a56dc6810d1a174a560cad9158218ec56d508787260e14151504189b605ac8615007816e50ea7fed5870ef24fda7d7c15111ca1de4a584f538ff63552721d3412246527a6a5c5a92d6d185630a90869a8b44bc0c096488c2b185484c47c9876e08d48d646159db21f2424994330ef2428c6a280b71ea6352430a909e9a93021c2a384db25e13516043957d0c2a19c484f88752149277616396e08f93426476c93332132352c84f8ed91ffa058c01985010f92390c25e811b27ee42449a9877d28c24b7c8b785bd0f2a206430180130036428c07893c70bee0d9412390408f93140484f85a7010e35246a28061276e424485190071f5e51747a984d7009250cc9a992f10ef216f42e285c70b7e15242a59127104241043b78877278a44b4a8f82990f9221140c0818d0a22164425885d504b6181c3df827d0a5214c408e89dca00f00cc9b48f532482597c0c096432081352e7fe8ed92132351e28090068fef020c03f8051272118560b885ab210e140430a8faf034a351c85a8e432b4a12f48d890908c2b421c85185ab02e235246a2854d0c2a5dac1638121208249541e592bb0f4a1dfca19461581921534280817100564afcb708b29115a1de43be877f0b8a171c2df81810f2a456c2c880eb01de15bc28583f1074a1bf43fb86149a8f16ac05e8d471a9606942c990a3216a5b842e39041225648cc00c929d08b6052a85ad0a32ed60b1c09094e7208142ae0c092faa0ef006c8c782b2a0070d741db839c9f67114c0fa81c6971b117c98b4b8b888a45f223bc74318450fce1ff83f317150f8e1f182b287ef11dc8d393b087d70fac1fe83f717193d6e72791732ea22f7a7acc48b1d7651f47654ee380a60202727c71b2ea5392e39f93469ab719c49aa418b892a5942025c18b009535662a392c491b3137446c4d5782c65c3a6aac4472e4d0dbe14b836e92df0ec4adb48a3820250923f7c4d91145194636087ee843f00c410f421d80620872286c4d92ab5122e328850d20ee02c472590ab09163b8a286c65112de14347258d518672489a286c65112de16b477190ab016e139c33190bd0a1a43240908d51265242d26a8d3a9295e5c8ca0a82f70a16175416c84d90a8e1c742cc955a975f5204ab180aa92df42f4801850d219219446ac8d551dc6021c4b780b31c964fdc3bc877d238e208441f8775103204842cf90ab175e42d49d494af05ee142c06ec4d901b92ebe26a8f5892df400c77190bd1aae356c328830f12de392c9fb877f0f725aec08d8109024125beb5d904702fe00dc16b947b12311436328850d1c9e392a286c30f0ca2540c33890b5217a143427380b72156400c25e8121091a12442cf88f5a98a2faa286c6510ce242f4a8190b5061e35646aa85ad0b4e400c090848d09220bdca5a90ab097a2edc5dd88f50e021d1c5dc8ee30a5a4c94b5d93f7175e4d7c3bc850d2e6e562a328cf5b1aa242d432884db09ba4ef417b46519aa242d432885ad1dc642ac01790bd1eb625bc8b791b1007606040d2809b1f665cf43c3496f9aa242d43288ee321563d6c8228e4b12de122c83b496fa17a0bdc2d693bf09c619c409090c90b320b8c38e896f2ac626c29dfd0bd05ee411472585470b5a04842cc93bf25d2179495a850b0cb20b6438d9746a77f048417b90c905c619a438e928196fe558c60e50458b5a02f40969515010617dc2734d518ca23b8c8558f5b250241dc9df84bd1c9602f40968d510106198c338826f05324324ad39044a77f4ccc85e532b8ef24e5a940d68b0ca342f477190ab1eb6400cb5d93970ef2449c94082f70ca2146c9df932b0302567485a84bd1c96500633b93c1817e180a9dfc4d709ba42d49ded5332191194685e90031dc642acb5d93970ef24a0417b85a720ee4ef426b84dd216a432428e92df28c2139c328858ea77b169c410912726560604ace8591216a142c024912d2226) (ReplayFast.packedGroup 6 0x1dc3058349144a47ec9aa437988f60d244dc424f847a107c20e841b049e23441bc82010b2e1194089802b02e224cc4959497011a189c3bf9247201d23464b489190ace2572052c45308a20292420c1710465141e20d835d08f60e6c1bb867f11a21fda127c379040212e411e841b083a102420f83e70772141c420892b28760b04163813302c63fd41278fe490830ee411e83e7083e102420d84b906f2141c420898f1336270c24d862721b5210634f83b9047a0f9c20f8409083612e41bc850710820b0416386270c464d0c4ce89bf20fe19ec1a386d70762254a420c379040208f420e90db2876525a283c20112ce256c4b1896912ba1a7c24d8b550e661d1c4b589650a5e22bc4af834709d2252428383b1108255021bcc4b9047a106c20e8409083e0f9c1bc829b12ce258c4b489610e9224fc88d4379847a107420f89a106f1265e5438a5f150a29fc943893faa6e50a21cdc29119c90de61bc90db058e5174824824f073519ee46288bf10f221042e6867b0a0d0de625c823d083a102420f83e7292a525c9a1893f03e250ec31389b5132e25d43a4869d0dce0dcc46988cd11821fec1bc9492a877058c810493f883a10241f3893f0c4e051ca3d493f936a25d449f87490d3a4efe37383d128e60dca25cc23d08361074204841f07721b2435993bf0a7214c4a1d89a102660ddc24281f108fa33ac14384b9265e050ca2d945d292e4d0ca3d82c10c4e38ec844898b897a262aa3dd5711f99517686d82c120fd516e4ad896312ae24644ae8939093604dc7dc543ba77e0ee4a12c1ff02654efe359823d07720ddc01b935f00f247ea9afc6b3047a106c9af53bd81fa33929afc3b924d20dda1cdc23d090a0e6a9a3c393091d2d564b4896722361a945a9c8d311821b4a5a2cb830ac62dea591cb230fda2d52583c0610265289684a82c723f640e214dc29b144a4d1c5a94a258ace15945a24947960e251c2b2856114492c1e5838b0f0ac628ba9aad75d1dfe0aec7604947928e289a9a3c5631691446e4b4895712ce1a74abb49b9a236182a4cfc9b9133e126c4c95343933a26dc24d8990a6730d5c32193389f67114c7d980b1091d446e88d8600a10f421c247526985323396926912a92771b24367893b19ca37047acd34324d10e6e1dc813285eb0e6c17a47bb8b361eea4d0c9a11eb14d160ad81571e054d0e96b9341026e24a43a48932a68325e43a48972a5af24f43a48944a4d324c44bb81371285499e49492498e9224c28b5c1671d5530560b8943326a203c2278c4f10a110f4622283d087eb234c46086d486e70fd4abb423d847a0dcc1dc916a97ff2304ab74b05924a1a8449840a5809a0292550cf53119a55da53fca7f0e922a12546c69f0d562a12545c933126a1ccc4984a89947e28d45208a33147a286c35387331ea622f4ab94a7d8d421a9c555434386220d0a53dc3b12925285e3a487371559210e5558a17145e2a344218a868d7b2a2453e849b154109fe13f8a7b150a2a745558a51147a126c3138311210509fe36983b1118a22fc3e7886704fe09445258a4314a64a1c5184375803a0aca1b9c3750d7a47fc1b94a399472158c2b28c0894732ffc2b38c14934305345458a38928f2c142b38b0e9277268492489470aee24ea0aec15d05ed49262bc857b134d0dd61dc845106ea33aa8eec1f108a6070a133c45104ce33aa85ac1f1216946ce39e8aaea3432a5454b8733153145f68d387470e662aa27d8c749154d3a563a3917c86eb19fc1ba415982b23a540b88fb09d2b056474a434384a252ea11ec23d067a0d0c35e922f06e508f611e83728b031604a6643418516182a11ed1dd0d6608f41dc81ff06824684099423d8526182c304823d0fda0d324d0c9b11342160449e50a7a366429c24551b38e0e1c1486d51a7954e2aac39d8aaea2fb2aac3a98a96a187167c54b50b588a606fa83cc15320e7165450882f698531b2c22a8cea8a1f1cf43a48c2884f30ec428782788fdb1144366826919d506fe0a481be82b305bc0ac87eca0e31ccc5884c13984e309439b8c128d7b1af41b9506f80ae02a2547c0232cf92a2e2b3856513291af622786bd295928465088a191516160454c4a198af615e45474a11942628442bb8a189fdf015c05346bd83f207c40ff8201089e1af416792529eb328e44948561124928e6499899d0ac626ba421c0fb0762210a35ec44f07720dd433f86bd06ba580451c45cb8c72172a51cc1f103f20ee41ba8681028a499a14dca39147e158451a426184c20a6a765c7fd22f938d61e194cb00f254aa3d0d06f20e638d417b87a11fde41e47ac85ad09ce19c4090848b24923b2a7acc7a11c6a0bdc8398fef0b5a41e40908599131138d68378e351d964ccc8394e359eb238d425e90712752469a7accf590f423fbc83c92d69eb30a647ac503380a646ca7acd06f1d9640cc2458f590b8e46ec8394f458a8617fc2734d2b8b5a19c427347a1a0e61e8417b848b20f2169c09084910b3e1c0c4d747a18f423d142b9818f1a5638d4837848b1d9600bc85a93f527ae41c285dd15b2bd534ae3d08f451a53063c2cd90bb1ac11e863d082f70a8e3b2c0b58d291c6a4fdc3bf915b091649a40904d299d9605ac6958d29208e41bc01b90330a0208cc2454fa3897a431a3d0d07920de1e842a68fa328ba187471a80592186))))) (q (q (q (ReplayFast.packedGroup 6 0xee422a858b091e2ae41a4893884fb08045ad8abf08a6123c1a4896a820f041ca0b427b8a6a01cc11e841b08120f9c5708b47165a0ec4373827d16961ccc13d837302b650621b9cbff0ffd09f629a823d0812106c596835700e62d1c36083e7077230a4297858b049a2d0c55b844507a203ecaf7427b8a6a08f4204841b165a01cc5a3869d06e6041e5ff88d280eb14d4039823d0836107420483e707721af4083807515c22d1c596896f0d3a1d1ca9b837280eb0ee411e83e70812107420d8073040214d435e810700ee1a9c03a84551852123c126830f0b1609f43a3863712de0ec446287cf04f6086c8c2463795ba4efc558427d80ea30a4126807300ee08f420d840907ce0ee45728b310dce2aec1e887ff0f9a4614099821b00c209f22c5c2010b163ecc09940758d4e01cc11e841b08120f9c03a8b3116be1cd4223876d0c7618dc59140758e8e01d446988cd11821fec46b896f15d22b74370856307a22ac235ec6630a6a01cc11e841b0812107c5738b5d16922ccc1d886a114322d8439d86bd117a1b5250cc23d083e080429a841b169201cc5ae86a107721154614848f049a0c3c1a6cb072349041e33182010ace2b845a38b2d12de1d1c37388bd0ff6235c1e88ab708a6123c2b18b4b0b16460c08380b90699284611c80768d7b1fec46b86bc932f1a8434e8c0a8e3f1bac22387fb11ae1b4c38f8a530c6e1fb455148d18dce18943868a7d0d3a2a123d5ca3d12de28fa3cbca3314c229945338a5f14c618943708a7d16a61c32369c443079d1af611e841f07ce111c37583d12832549c38f81350ae647745608ad90fda18dc56b4679917a55ba1fac69d07ea55da2b1d4192a4e04d42b991dc89734c8ca0c40758d4e12e2039c3b90ac608f403b9185047214e429881330cf201d435e88af083a01cc457848f08a6165433d8a111dd64384872908121b25ce4806407380ee08e41dc9185047e158c099942d047a14e42988679016601d435e85fb083a1024089836500e619743f6865880e716f423286d311a200cc4b18ed10f561e1c3cb807324723a6a4b1c033258e1404b54493f95062a4c2b08aa691a31e5c28747b79da2059c75347ab9de63a1c8898f008f2f123c22981468da716f401786d302e2058c3cb8ff50f0e1deca7190208da700bc9cb87790efa1dfc89388190f72128c36992c70f2f3cb47fa902322264052369c1e903be060450c85950a023dd48499101222643b235ec6c908f60cec67585f10f2d19ee4da96fd1d55143eaed850f1d36053c7574679847e08e4364841b081201fc133922e8ac714e403b85fb03fe139a283ce9702b63ba2144ced90e063b5213fc0fb0af2066c3d687ab108e1ff4288867907a101de03b947f047a102492a424f8e9225820f1ceff1dd2171c7604077849e08f420d83b900ee078c13f81330ac63ba433d85070da608f420e8077077209fc099824f0ac63ba4757935f00c2078c204841f127e2a7454f862515363c0c39986bd185222bc144833d1495141e369823d083601dc1dc827f0266093c2b18c8906ba114c2838ed1277a4d52369c27f047a106c03b83b90266093c2b181e312c63ba433dc5c724d23b022b1c077047a107420d841f0ac62342283c23d083a10241dc85070162005485a456384fe01dc11e841d03c6093c20f8563268645ac49945638c4e1c0c75b81671255143e0b3919884ff01dc11e841d083e08044d0827e8537056c749427f847a1214127840904fe3b4492a935484ff08f403b824f08363ba44ad976512c5078e03b824f047a078c100841d083e268477f41e380ee093c11e841b083a102420f84650772044c1b2813326be3acc77f8eed053600cc2808167150203c44cb87950b2e1edc42b81e32c7206040a38e9e80ef08f40ff841d0836093c13f807705373acc77f8eed0a02059c51a4077877207fc0998077299608f414d827f03fe093c11e841d0812107c232811306ca3acc77f8eed0a0200cc0b38a8101e2265c3ca85970f6e07a213fc3b903fe04cc03b94cb047a09fc14dc6b323f60dda13fc3b903fe04cc03094cb049e08f420d841d0812107c1f386070c161fb41a488af09ca0a6c13f850f1472251c31382250ac61a7c1a18b448ac7307c2b18c0e8a1f19ec53f850f1826301c5d58c270d4e2a82287c69d144a2c24577850f0da654dcabb4a258d3a0ec436b88bf10ce28945be8b670a1e0dca53fcc09184a2c4c5c386a1144919ee313867b17ee2c6c5c48c0f0622126c83f467b8d3e19ec93a8af1163e1b4c7a988bc8cf71a7c11283b106861b5c5bd8b77093619ea13fca4b151a189c54b8aab155e28bc39e822504fd292e5148a9d153e292c34e8a2584a20c448d2429b88361074204841f07ce0a6c457848f08a63abc544893f829e051c74d44b986e6505c3708b3486f31a9c2b386e707621cccaae424f847a106c20e8409083e0f9c1dc84b9049e07fc1bc94cb0266182c1a4893e936b05c40b1900a927f119430588af151205c433181631fea467433880b30f02408c79687e12e890de649f84b9049e07fc11e83b902260d94a65813300ee0de4a5591fb0056289415c89b52105289601589b520990de60ff83b9026601dc11e94cb02260d9416082c706f247ec0159035136b140460a495f805630521bcc35d06f124fe25c824f03fe08f41dc94cb0266) (ReplayFast.packedGroup 6 0x4a9444f889325c2321a1a1c60d0b56323464392a52bc25aba19ec38d0d2219c43958c9f2d7a0cf411e8383091e31cc64f84750d221a1c643871325050cf63388c9904fe139405180b718e60e3c1c6838307220d7c1b1814b0b2631bc64681870e3a167456a433b98d209d4693423d8ce20cec11e8c7a8677350c3068d40847b09fc331823d06760cf43158d40867b34bc017889b238e024c0ab8d572872337a19dc23d0cc6310c9f28d40847b350413f833b2cbe08f219dc6150b7a198c6218023067608f41ae82432d0e0b4c3d0433b988609fc13785f72e4634d41278d2e861b484c890913a85d30b8c26e953084ff19c413f42cd8e661cdc5c0427f871a0e3c18696bc849f46746a79652847f11b4194423d9a36171c6974239a9c653a40178d1c8447056c2b740a58b1a1184086872d0d1e149203bc44901ea4632039c3b9014a509405283b900e604ca03ac9ad135e1ccc4d84073847a07c403a807300ee0ee48c2823f0a5608e420e8409083e0f9c111827f1eb2107c20d8409083a121411c83e7044609fc12789a1059a539c74d42cd93420f9c16694e71f4d0b3616082cd138625e44a9899d128a11141e683b10d424c8c36b42cd859a4d043a4869d0dce0f4c1bc894e859b25dc4cd86e707a61a9ca398710849f25a4127896684ff26849a294e71fa1088e1119267126508fe03b83b9230a086c11c823d03e2072403a807308361074204841f07ce08fa13cce3b02e2375a11fc23f126624c448f8917124e245448c869d0d820ec41ab80fb088a1b5c1a188bd123646343f68253125908fe11f897312ee25e49a08565268a051c7e8423f847e24f449b8943128a4b5c1d8856507e908fe09b844504f209fc11f89ae84f3269411fc6e7026e0f443ff88c1047e26b44d7894f07621a7436b423f888a09fc4a689a3134a0ec43a486d8814b04b405242239342249448b8933160a24c448f95772a6e29ea052c2cd0149080601791c50945029611e82e90836102419d83b9047a107417480a500ee08fc508840906ba08040a480192255080603f87f700a2080411140a5877208f41748077047e284403a841b083a102420f835d04f214ac16680a500fe5d8485a8051028630a42ca833d08f624ec3fb433d891e0cee228922e859b0ee411e82e90812106c16642ed85da2a5474a8a9285db0bb4555874d154909e61dc823d05d2106c20482cd04f10bb63a98fb084f30ba403b823f142201d4039835d04f2114429d86cf0fed09e611e82e904362844030807500e6106c20e841f04f1029605880a5091d09e648d891712662c14498892912320c44128874904f10ba61dc918500ed01d603b823900e908060ab816319b901d61dc823d083a106c1008077230a04cc03a850f08120524bb082cd84fa48ba165c73312a9088e637814f18ed01d61118075047a107403983b9040209f4498407580e608f420e83b90402088c08380750a6a102420f83e705960b345178a1f14561d1c5a988d0859b08f420f841d00e6080429a82cb0772088c083807508120f9c1668a65154e0ba48be8aaf2ae61c7c45e42e984021144247852f0b16460c2b98842859b08f420f841d00e6080429a83b908a2123c083841b08120f9c16682ed18510b36165917d2ae61e5c45f886711a22aa42238eca844708f420e8223143a08f420f841d14a6102452186e700e6294434e820107ce0ee41b988bd0ff60b34187848f08720f3a166c201047a10740398a51083e294c34e83b9069a107c20e8a53049a094c6148a4d14aa1b343998ceb08f61852111c0750a6a01cc11e841b083a102420f83b904450b2e53e869d150d088e1f38223122e24cc5828931059a247a111c2010446123c22a84e505950b361b9932322fd0b2e1658aa5145645f4188861485970c5430a917d234e09ee39a8aac84470f9c187847b06920cf41118aab14ca2a1c5178a7d04a209ec45e837284f7110c3fd87d30da6355417486df04f62aba111c62506762a1447888ef14c628b453e86e7088645fc128880110061f5c3e888d505d20b2c16687110c7a18d4111855d0fe24c1219dc7470676287c8bf947311a10cee19d896e867b2a945538a2b132e0dcc19dc69d117a231445f87fb1156219c8bf8a610e8e18943cb870d0cda1b7c13dc6330e5501d61008073047a106c20e8409083e0f9c1dc8075147a28fc5198a1b0d820ec448c827d14620cec1a48a3b0f5609ec45e433b8402286c5198a3f147a123c22a8a410e663d4c33c427d88a20cec247427b91ae0d5c8ef844304a229048c6852f0b1628dc07d8a0c820f114419e848e80eb14d4039823d0836102420f83e7077201d40838b5915ce2d745a48b3312d21a841008349091e22bc2298b61157a1bac31d410780ea01cc11e841b04f6041c5ab827d0a5e2d3213ec073047a106c1dc840916621b9c2b1820107ce159c229827d091d159e5af8abb07a21ffc42385808ac70804457827d8692259a083c27b00ea080411e841b08120ee413e8b2f15ba041c59a88af0692255a083c23d07ce1ccc370810684fb09ec353856700ea08f420d840907ce0ee4373827d15c61af457487330c6e505c46687fb11ae158a35ec201115e0d244a4427d8dce1a9c11e83e704fa18ee1e883798ffe23041b9c3b10dad09f611e841b07ce0ee41b9837904f90dce100823d0836)) (q (ReplayFast.packedGroup 6 0x59ea3f6ce1d24aa539c8bb83cb0d660b640ab900f272e1de48939125257613142a991cd204e4ea479847d78582403c16085bd0fa34d4c81047cf87ba49523e6c7cd14e229d439e8a6a8f9b1f34556874515291f3639f875715311eae35297368d671b7c3598f8b1d220b047cb476d805e1db23cbc4db05c61c74326471fae52070a2f5c05d0bd612da36fcf8f0dbe37fc0148e910e3e3e4425e808f0efa206497f8f928dbf3a447c787971f3200bc36f8f890e3e3e44b2f86711e224d3416c821323fe0ab4b11865c8f2f00bc38f8f910dbe3e243598f8b011e1de4893965f22263c4238fc6df1f121c7ca6180d711911c7e7488dff1f2e1acc7c592a10f0222943cb950327525c8c7cc8f950baa199c30684d90e3e19123cbce911bfe3e5c3598f8b25421de489386df1f12337466d8f110186481c7cc8f9b0ce2179497496ab0cd62594273852d0f0b08dc30046df8dbe3e5a3b6d33f28c51c7e38e8f9a8e2300f4a368785229d1b7e36f8e908e1b151c97987030b324fbc44b46eb8cce54d236fc02d0d663e2c7c785c71f26023c3c0889925e63e6a36cc11312bd1b4e1b289628d7b0b1c90946b38d663e247cb8f8f0b8e3a4416391bb1f251ace35995791f311ace7488f9719ba18cc14986771f1e013c3598f91097a37fc05f8ee50106576427346b39f363e5c74882931f1e013c7c9802f2d3619947ca94fd22de14742d38f8d0036163c16a969d08c246c234ac0892d6119e61aa843f227218f2085c45d021519b622e960c8c7b1aa41fc836a83fb07f40bf463b8d660eec1bb410f821e521231bd48f00e517be43c87ea8b2b10649e8458b897a146a2c0c4bd29c90cbe02f80212d4a1604197805f00420e3c1c683830722162c05c86031b4a344c6db8c9327ee42ec3bf458b8b020cbc2c5838f071a0e0c1c88d931a264aac6d2458b871e0e341c18391199a344c6d28c931ffa4fdc6db87792a6614742d391271b8a4e8c2c84581865e129c6304567ab0e1de223dc5bd258d0cbe19789ca8667017c06080212af90cbe02f86950d0e0cbc16785d2865f017c167805f00425a9402f832f06665af2198c60d09ba20ea197c2b5094e017c01086910d0e0e34197847b005e023c3be877f1032456c1988c3f0b8e4f1c4d984f70c061cb43898c69133e1cd44db43318662013a23dcc3318f2320c2e3898a8663008425e8cfb1b12180c0b58d9b235a363a197c05f065e0ad4253805f071e0e341c1836107220d7c1ae8d5b0ace4abc15982d9066211ec2c085c712ea25c44bf83e918fa4d4c6a6458198f230fc655921309ba232a23dc47b0b8e34922b3c2d100bd158e287892e894f129c677805e894f1a1c02f80bf00420a7cae3966e88f722dc34886870e2e36ac6ae870b136d0cbe19796bc888f44a4abf444380d200121e7c18125710d8e0fd8bdc869b1c74b72405f80be310c1a68d1b006e0f3c67892e31a6a34bc8f895dd1a7231ec01d8caf02d600bc9b28362879f16b402f8c43017a0084273405f9a8234bc63d805f00260f3c67893e723ce34d43bf915b1a7245bcaf58d3e879f34e402f801318f634bc0109333097a34d48b7957d1a7e02dc6a48cae80bf34bc1e78d3500c231ec010838f072247c402f93e719e20fd605b957c879f31ec69c953d195e34bc1a68d1b0d0e0d8434b835d0a124d4c6a485bd1a7e091c96f85f929710f3605e968886c7135c1af836301365cd4b868cde869b34bc4e58d410b8e31ec15a91bb1a710d0e727975717c90cf633286148043008415a89ca804319dc010433b804647da13fc5ef2e4508f6465921284731564714402184fe19c433186950d220e3c1c682391b86008405b872b1b9208f42f6833b035a16ac2c9433b9b261a5c1c88db70a4a1c744dd89a7094e264a11ec0b700b2534ca0a90071b6e0b64b9194af19ce154c38e8da50baa142c2cc850c804308e40108d93047a324c1c68391071e0e0c689827f0cc6372423a919d0f021f8419482d9244e31849f38d76804308f411c8c93071a0e441c783831a2609fc331953d0042372423a808f0f021dfc3f087b906520b6491391bd18c206040b19224847308f413f86710cc61a441c683830e560cf41a1848f047213941a68dcd1a2e0cec3c093f88677183444c833b2cbe3604af38d26867722646a986f70fc21834043838f07060d7c1ae8c6900464a843bc8db329fa048421782d306760a8c475894b12aa0cb49c788df1aa90d361a68d15079a1e0467a802f2e1e024a11cc343067a19c4348823d04fe1a543438239069a34541e68781103a484c61c965f19da33d42e9802d0b8e4f1c04984f70e2628e468143cd91325abc681434da7f21e043f097190cf908e611e827f0ce2198c6e6860d069a31a4b2f8d811a4e08e489095e6869b08f43388dcd04fe4a843c088a5069a366cb9185d5275236fcb8c904286f3166c9ec434d9b020d2601184bd29e651c21a1c33d010e19c41c686910e5608f413f83431b9a18342d68d5118d24a843bc8db323fa3604b818dbe868716b4b5e827f016e0cf4338838d0d221cac343834323fa1c4c6d58dbd0e0616644d7434385b209fc1c686910ce21cac11e86630c1a0d0c44f92a523fa3684b428d70868718343bd889324264b8419c8c52867b19c41c686910e5608f413f86631932327c30696bd05b20cf41a191fd191a) (q (ReplayFast.packedGroup 6 0x7925a6c60b1697179cb154b4988ea167c5e84b478d1e1a042844b45a67e58da5a1c4bd166b00a49e7849e96670b2416087a0847f0af411f4b318db6182a135c26b0bd92cbe14c8037128a4954a8283d7253a0c04ad04b2da4de57da593c7252c9d2c8e8c791fe96271c944bd4b098e0e122a1efc17707be051a582cdd129ce3762578c01529492bbe71880b11e81200e40193c495d313dc29d4ae79e7602c47154ae58d8e12c2551caa302fd2b8e857865a890f19842434ae182de2b76b3c87a095b3224c911870b24f22b5e0b9971295834bec7e0430986121b7a55fd6e702952af60ba95ae94970f6c525491fa516247a55dc7270cb92ae6107811f0f8521f6024887c956f55e46fd4ab18a3e522a557c3db02c1212612d88131092176a556ca8d0c2a11bc3d04aa98e722702551c2d107b654321bac37502952a862a389ac953f11d4acc4a9da4c23d5a54dc70b243912a636286c709512a5e88982e327b9247e00a920482db05b448f4a8d88d63922544c08b27c104fe8928007027d0f761ee82ae950f19740518592950b47dc11c87789503057c3594a7f87ae0c0c1574a7d85b2541243ec87d26411b36abc8e0e87cb0bf405592090036504c15980550ce60a2cb6383e506a21bcc0db91708cbf1b3432f4a7ba71a1b7a533d1fb1d51299601180291d55298e0ba929294c306040db92fb0d651aee2a286bb0a85297e32b8b8c8a1b175438e86690a1614321add62f25490d661ac835b0ec5297635f83b706ed273622f865722f107363eb948c8397072c0ea81d1039a273235dc6bb24a1270e2a688b2868f00a425140f18e721cfc4e140ed8c1a199c1a3400381e2000c0764a558d5a4ff2529c49b009d09ae132826b003d29460a893192e690146028826c949b0f6c0bb8a4bab7e0aca521c2b308220ab24bfc16b12fd0ba636782e883fb10b40fe4a418526174a518c383071a28c251fc2e3147b00bc9a642278746089a51cd28b0c1501e603c952e946f4f1c8b695e6946b0754a064a338202150a518c32f061e123a1fbc3ad07d20fda517c2bf107528b6245947d1d8a2c9a512c10111890b0e01882c2937700a4a6043b1876255aa4d9c2ff20dd0fce1fe83f2915f1d0c4dd45cb805626ca1d9c3b30b951a861e088ae86e71a841b94a1f80ba553250dc45522f10db625d836c8ca309dc32847c59c4a5aaa161c2c30f89286601596549423124c8d449cb9c4a4a224ddc6632ea926de012913493670b24b46455189b215424d6c49527a5269e0a4850e84430e8c11049a5832a1aca0d4c1a92af5102622783b5081212224d1c4272659267e357941c933b107c8af42fb88a20bea4cdd7592435141e1a48506932f1adc284498b88c245e231ec3a10c7925fe0c7936692f358e4ac881d325f525de024912292eb098c2f64973ab4a40924b8c3bd210d25be006822a8793049c1e449638712472a4a7ca5d07d20fe4532484b82ee06940a346d78a8e1664a6f41659096059436b494d9eba15ba4a5d43f258d0ba6364853a8003199c16082e905c600048b24259860a0acc15683d705ad095612c82550ecd19b61e1866c85370d2414d8ed086670ccc1978cf4928b084c16995529097575436b81731d5d1c5e37887168773059c7684295852a00dc041975f0772090236bc6d702c6059c76f46d7abaa3aa22f7c45308a202aa2e5c6a10dad0886354822106d64fec425459584b6172a22cc36b0bde44520a0c14108b21652425c3112ad10e063638381109614524a1c3b32b691b7e9c080ac826f04dc0e786de844f1ab4113973292770dd40a4493983fe450249bd3c9283524be3668269073924b65db8bf307da2e92493c02d293521a64348586850310f412883a9050124962a2853d0db6586248fc59f25290d1e90382e309ba4e6a096d1e1280902ee09680bd067216b448d80832d4e139c01080bb040e45a41a39045123e4a7403e80372c4d02ee05e812d010616b47a285ad017a139c010812d2d4e020c48d8339021a249434289272c4e16b405e84e7004204b404180bb0a4a17dca8a4927821a00dc07e9033035e1492492c5ad017a139c09680830bfe15142778508923f16b42738395040e11548ea891f09de17fc2a2491f8b26149248dc6cf2c41245602d8da9049519b612f866c91e300bca7148ef9832306c3a58bd086930d240b181570d6605c40a681591c0a02f46718ce1025a16b404182030412139c1378465090a120c22986631f4e4a7403e80371f3e0ae493b85ba91d7449c30687f10016453a46fd30f024e5d32469c6cf0d9a12ca1a4c17102ae234c0ac81630d6600ac46f8f191f9a02dc7dc85ad1f4e338c67082c129c61e0444c957d0ce23f3c1a490cb1f863e7c169836c91bf055c0b888d31f4e00ac01e88df28f6538c3bc9127229e3f3c7dc83371f864ad4a9982d91f96136c04e48df807a055c0b888d31f4e05c401581570ce251ec7e788d5a9c644a48a748d382c6055cb4586b291a30ae488f48cd9842308c3a58bd69197151c3819356918b114c0e348b7887a501a455c5470d29219e381963d235902ee2d480ba90870b0489d88911136449c8e3914f0002538a375c2bb04ea1baa41dc7d71d65200eb9087868fdb142c25947d785720b0415e848b1fd21f5c3f680372cb51fb616082bd09160ae47f482b51c3a1fb480c900f097a) (ReplayFast.packedGroup 6 0x6147625087a596077a374d07729e21fd432586490dd216c498950778d861b143265071a7324a6a837c26f254d411614987c49f2f084c3e782d31f2e550a81ad5791c4d2d661648b58a0670b2493e436f86de0e727fec06916153fa634191909fa306144e14fb382ca05fc4994a4fa132293a7d8c12f2c89298e1648a628e3f0164290851d0e3d3e7e2a390b29f37234c339c673175717946d48baa9f3354cc8694f9786de1a627cac52f295d1c6606480330a9a05545c392c725da074c38c4f938cce5cfc171889b0fc6496a7c8c70b0b8e4f1c7c7881d099e57ca7c7d43f278d2a5e3338a969f1b15341984b8b97163daa7c5c70b0f021dfc44c915b2e2649e27c4c8c907c2035a7aec7050e0e42527adc54d02be5154a17455f8abe4f1a7acc2bd0582122a7a9c36902de03a2100c2c104013d168ab8f11a9d62052771c6dd0c0d3b6636e810e9a7334e49054b8ba1de538c3bc91270f0222943f08d87171643ba765c2c11a72023a762d129277134e63c08d390ef13a5615e927301213a4623682bd236a0ca2727c4911835392ea4595049c934cb49214dffa9ba4b1a6e2c1710e064afc50c877f099e5a825c6c3491719363e236870506c5355e4cb86b727150d8e1b18aa687e303bc1f8879c9717362c6ab479d8a9a032497d92bd0ade03ac0778b8b074a1ffc3ce94269abb59e4245447d890611f41ce4d57800243c2234c29926f909ce23482730649355638d95189aa305dc1024d1b892a346a6a7d49124013536016944c9a870ae44564d41a7ae024269fc8532b991b1ea7386c69a731f84452912700012e461839629247d03f607e8b9095e30aec1608ebc882310445784d35806e34d2363c63b0d8d34d614c8ee29a5f183451b49b7818a0d944db447b902e11ea693c5c71c1d349618392b4821f151408785429a3b510442c92fe88ef124c23b920689df124c23b89dc821f13bc0874d1b88ee444a279c4f302911b1e1ed84308aff15fc36346958ef21dfc34a915b0c37186cac44cf1884a050a677d4e7069133b615e92128ac705e42b1457f91b215fc9dc4ceba95e58ec8de4a6382ea298a673d48b0cb5298ea7f8a6299cb1834b824ce38a8e05ac2cd94ce94b7296c0bf426184c20a8a4bac60112ea182a670c02329b1337e183907691a3046c4684cdd8cb611748c34983803a260a66dc2d9256911362f287852e3d000616086670c1a0b8c26e88430002453c46c911327725544324825329f60114226931088ef1e3c19843ff87fe11dc5ea4caf89ba4e52655d667232a52c263ec02f29b131ee2468aad17a12d7642684730ff110065ae816921890d6e2a3835a87f710041fd875c98f30af4939948c98df3074b0e8bd0888f111c9094c2d924e457455e43efae620fbc63787570e8a30b2637c3ef2e622f7c39e8bda98871b3c5274c298a3212ca613c177028d30965f38bb10e862fb2611cbf117ea1ccc5f94b7d976e2df45c94ad3976e1d445f94abb86162aea530c75517d11b9e15e86e694ab0e8c52a4a25835a29821f2c66107c928460458c2293070054569494f8e9a260a1ffc74f129d0fce36583f284430ffc11042f5871e0bd24bcc087142124960f88a248a7f14fc49248eb806625e2363c08911d50db6169836c8d3f1b1c89f46518d3e194222cc6ad08b10a0618b82808cf30e8433c4c2389264b9a3cbc6690f2d0cc6044833085eb0e6417a4bd38da245f20d1c1a302952e8e3a98bb8852b00dc03f829525392b564b389690e6625aa040c03728ca02041da923c95a713cc0874991876a090a4c7c98f132114965f68beb0e662fa2087c10f0a492b4656a8ad30e662b425c8c0530d9e17acad04a2b8e9a28aa5c2c8d3149d2c7693a87370e922c724e2d26b2d7e5cb43ab89c4970724cc494875112412d6e5c18b5b154a1d5c5374b5b8eb22d6a5c1ca9515261d545354aa9a49224ca52dd4e702f1296660e8c1b0e722f42527d37327860e72522c981155226fa4dec92112621cfc49a48af915e26f43aa8743138926f64de873f138128ae3a9875917c128865fb875317e5287650e8a6f14560c5c5274a1d943a0c6c18c8a20943b28741918a4491df23bc52b8c1f0eaa2f5252bc74f0e9a1d1c5e949838eb21d045f2494f8e6a1d345eb43ed929e295c52d83ed14b103c6ad880f12e5e260a165c95305962542166cb83059a2e12592d27520e22c32555d1a1142f285c8d98aaa931f263c3998992919b23347258c1f0e722f4a367c6cf2b9d22be4c089830e76261a22ec46108ba19721f9c6b723110fbeb98917518321cfc5e843eb87d62c941f98b9107de2e8a1a1ce4f06863d6c457874717c530565f5874717d10fae23283eb1649304e0b38b8696232c4457a4c0f88c24f52588cb0f0e722c425aec18f02d22d72604d5331c59301e2b393f4975744c402d8baa97ff05ccad74baba6e60a2c36e971e8e3f1c7c0534b8da9924e5a5c4c59f030a50f25c3d2c710b257d25c0c2bd2ba1252e280894a96fb0fe45f94b7b9b9e146c6f94b678a9a057ca6a4b61860e48fc8f59119245125be280836912de03ba250c5bd09412d7e8c7923e96bb1674aef4b5b8ea629c24d2c18f13492d66015967e838b07142c746e782ea541a201c403080e1ffc37383d496af13f4282887696ab166430a491fabf2247c0a54b45897a2d125a9c4750b3e)))) (q (q (ReplayFast.packedGroup 6 0x166c2a387bb262e304c089803b0b8e44dc75f4acf8a0219c402493171da63c242cf866b0e062ac66008d5718350c066e28ef3190e19c4a37803309c22b3c562909915c6205425184f723c20c049c885450a7a1b7455851e1a8de196c32e85e70bc21c949c8853ea28f05fc0b2848d14dd2b8e02484d7224e20849e2912d03020b645715099990e16f411881e2959f19c405d80951dfa063c77e8ed11e0619ac23a859d17a22b3c7c4c963118908c614c80370c0a182c2f386dd0461371633a80bf09ce0c3c2538131853e021409881290a7257f48a34c0981763a9a3cec79d2c710c162de8dfe84634a74ad040fd81fa0c14a0f82311cae389c72982c7257e1de48938671226254cc95a803b266e3952118d41f060a3714182941f01fa08c46048f89058e46eca028779224e19c48989533256a00ec99b8e649f13388c7c48e2a981316f48a14231a83e0c3c8f083052d1603f460482c70b8e46ec70c9403280a13dc3c087c70cea234cb6382311cca14742d3916f29721c9c29e83c726e508c69a7958d1c0a002498582311c8d30267078e2b2132302293ad0e1201e410486d5239a09641048245115a0be426488a4f898a020802619c18f2bfd0c16a0f8ddb283e378c07e941f1baa171c1828dd70576377c963881d11324bcc6f343058cea377c18296a51ba50c16963881b22b614040b393b31bcd03f6abc8c3301fa0c1472b8e372a6600aca71877f22b60b0472a934f1c06539c7228e5317fe396a182c3051b8b316ca998e6c98b7399c2a38111171b166473a4915971a3822182d5330609186e3358dc4860b234c1828c5b1cca4d4c2de86712262356c91c92b4860b0c14478877f22b61de4249861b11a6314c48a461b82e214049a9861b11550c1602f88d3122903f6a61852100a61b3c01b830525c603f2619d41f11a630cc48ac6712262179448a87c490b321649d94305860a3e248ff41a387c2068a939d0970cd6442236bc7030dad49ae342938aa4d3151c531526780465c949508fa4a4c300ac0648b29242a1d8a832d0f5264a4192625c02903c63bcc24f84d7102a205c4108c4b267a160291ec68525d5450e2f585e50ce2356c8a18600a4730a5c02d948aa0e7539c7ac43cd8ce20f32725c21305a654e472543ed87da41ca1bac3db06e9283e91c8f0e9393072c4e4923d141d496e0c08b52a4a31e54ac84a519e02491c7e78a5121e13f1e7ec8fc705823502924d1051e0223c486e5197a32e05540b58ea0a32f5b747804a4982d6465a513ca1d09ca29ac5248317144d491e88282c11e01490e0b181671e0148f608981dd03ad48e67ee910f1f5e43aa584d77116112b1639384e309c211742c94a1382f6054c49049db861e2ccc15f8dd883af276c56281d7142526564ca84df1331489623a870310a948768f993b2a32f465c048521ba2ba5552904d3b30c294816755802b19e541de54584e5155513be2a384ee81d3058c01582e309ba199c160920b11aa48143be800720ee1e5407483551a71481644f88a7114a1dec3f1943727be02428f8c9dd21fd47861978c48a3bf10640a543dd85a20f72551caa30289477648789fb09ca28028ead375256127560bf8165092227444ea86652edd451605f95ab052200dc8a251cf95121e1c9f451458cee4514b2393ec8453059c30686650e064ecc42d885711321e54b5786290452000a6b5c81529d9359e6b38d6b1d9641fa6b7cd731ade3b2c84051cb85ee5a3c87251c59cb6391455e91f32e01311e0158c46a36b420487282c1143146ce2e58614a1235cfc38590908c5b0b8c306866711b218b4aa883292822473cab051a98c1a51223cec15b0f39337632f8cdc8aff13742bf496f82e625ba1e4c38b079131ee0e48c7a856f00b4b5a4273856e09ca1f2d71507c9469610b934885eb0e1c17a51a1826a143a4b7c03312dd0f261c183c88d77246c35d48eb8a0223aa8cccd651ac634e28c8cb33242530ee6808d0520423b2c7fa40f981f21d8a61bcc3b186e38747658e10908740844218ff48abf124c016860d058e171c2af48419082426a8c4c02d058e5a6cb045187acf23802096c60d058e1994096518585761c328c1ce3b1cce31546288ecaa2ff5bb48704927924e122a67bd1f32dd5312e3c3882329410f569c283d4988f38dc6238c4b1d96395a679ccf719e6403c7658ff0a2fb172c3d0492782de146c493935122513d4e0168f52a2eb0b240495171865e31fa575cb7315d60c8c5b4516b85de4ab2697c6671a5d262e4c58590a2d3199c30682e30092444ca8c87890e362094a51858ea2cb2fb48d58beaa2bf3bc4766846d1db5262e4c5858ea2834e0c78c513fabd63c0a642c3cb027112ee25d8c84a27316f460951358dba272a895c16f22530da4017800301d2126c00682c29ebb1e847ae8614a2471194b564f918c8a1c7475b49458a8e304a162c2c50a0205cc7c8410b806e084c17f894502153ee67b090d911ca3ee285cd0b91ead1c662808718a23f4ecc77d511b8b8e37fa75dcebb28d544663818efaa22b4edc832447f85a20f5c23f50c59d3259e477a50bb837a0c0c8de4c5998ba37dc62c8d388aff449c2bf50b584ea3b1a4d9c54d2581092610989b305a60924aa150b3aa0a42da482c069120942be9d98e76a133561c96a4ec5803200ec9bb814498f311ac63c4185a962) (ReplayFast.packedGroup 6 0x1512254c67100c2025475780c312810dd6b45830f065e00a47578f9b21920c0625e8ef28447140436b41958052538c3be87750ef2208489382c1007a022426b8a3d278a1a8c16f82db01f600a4249835910420b0425e9325049e4294a3884a92c2209dc88e40fd897a135c01480c9293e065443e87872d264fca06fc0fd01be088c72b8e51060239547298ddb00560dd42bc8e3686eb376c2d3867506ea535c70a437580564fd45718778860303f406f82231ca2395c1808e371ca6376c01594e302e21dfc8ad91ad1cb50c0602486751bb65634b528e148447037c07e82231cc20c046f18e6702e21202180c0df044639b462d8de28447037c07e822306020dd416091e11cba140430d8e628af3292ca7143758446037c07e83751c725a2c70b91e702c61dfc72e915b0a024ecc73143758602088c06f83750af209e4240c671090115e633a968b1c3205c4240cae326550dd604a81c923ce1de438a867515c50c06111802f0926037c07e830129c6120472f83751cb912060248481058228f416c86710af239942808171046619745918e2c8af30b0451e82d9005e538c3bc9127278a060402484d710420c3c9a7865d0cb6175425885790afa04447028e190d2b293483a4481ab1a3994b9c8e708603088c06f80fd060238e472f968b1c2e447c72e430189260c0471e8e3b04f21a52180d68b00920c0470c850102e208cc3664301a3ce058cac6877f1cca456c28093b31ce1088e18080df01fa3774a438dd70902377c280867115c620549e38dd51bce214c381879d29ce37442a682228f3b1c0c429889113b6376456b92e08e2b030c371c6710c0512066f08ddf0a024c5c6e98de11142374428086710dc6375416293c71bb220541ed91270902309a371cde111423744a738dd92882214c893912d05b21eea180c0df0066377c28095791baa0b149e38dd9102a206c98591250e2a456c3ce8dd081bf03f406f8301013e434c05d84d70092403c86d8eed005650cc4bf877915c64382180cdc501fa037c3718301017640247f8900b136a1f5c95f87790efe456c89b8cfa8337031c0cd4cfba01a238e8d690128dc703f406f8dc5060202ec755430186021b8c83e90cf2e72435a371c1c9136a1b8c47182c114960242471cd8920fd1b8e02481c9136a1a941608d41031e4364b9c90e48d4b56348404617891a12445394301812a19c4773974f1dd2135cb838e971d9a072433d8ee91de2167c33584750e06451ca738af128ce0b6432e871b0eba238c470922315c646b477542478a164b0a06fc24701fa371418080df213202ec67d8cff0b6640540b8850126a608cc2de8fe30ce2180c56282308b673fcc4788493202e40541bac17106e9037e6e280df01763fe40e687790efe471c8ad85b3226e409a2d9cd111a1a124c319902102e214049a98d591156562437185b30d4a185a06fcdc501be02ec6cb91e1949623c26cbcff51b1350cc525d1370ef1037e6e280bb165e23c41608a3d0ef20b6489393c50302037c0a681651496143a1bac50106ea4d4a06fc0bb165e0b0451e82d9009219c459782c111e2124c06f850126a60dd430d902a81bf2cbc47887810f8e1de4160802f0926022432e918f056647fc10580df1fc92cbe2498ff51fee05c434ac50126a650cc1bac5470d290c0607e82471b8a0dd4597908d21f6479c3bf915b02c61ee487795eb21ea169c3bc91250efa1e544758fc50a022d4c084816d0302044c24592351b26365c1804b2fa4fa169c3388603158a483c8f3877f22b61e043f081630c664a24597850126a65ce411985bd2e3a08c482d4b2f8582483c0e490f31b1219f4335847505b2451c8f08b2f25054a2684492878502185293ed27d24ed4a0e27b823320a549f68f3877f22b61ee40b1927d2bd65ce487b527da1da30cc8795277a112422c88fc5012e950dd61238dc5223e479c3bc8375226f19c45714375805e4da48f38779224e4f140c080492b1a44b416c8fd30ce219748c783752401447e8f387790ce2447c571c5a715c5447e8f38779224e44b416c8671009256340b1877f22b61e043e380890cba463c15791ff056a447c2808233276641a288fc02f09260acc8ff820b20ba037e3b185c701be500a84cc0bb20312b3e041835102265982140c501276500162e38369080e0a04002424781fa37141238ed51dee3bfc280804901763acc98b8f050b4e19c43018ac515c61ecc4298f0d0a02012426b97071d3e059c6498c9502da2d4c084848b0302044c180c3db123d091e05d867106023abc7568501159e180c1234acf8a0202ec6398c770ce22b3c2d38ac515c6205496393c70b7a08c47524acf8a0219c405d82479d62091c963881b22b6232c75b424798e631dc2de85c71d4a00dc1098299165e567c12343018ce202ec6e283010c06139c2cb89410a02059c7c485c7159e3b3c77d8ebf244a044c9f64f8982ce14049638c131036151c8ad93b31e112b3e28086710c06171c0248167273e2b3c78489818f0e488c9d94941812a3b4477e8f03031e19ac23a89411f122602567c049225a4c5c16c8ec30f772c8c32e43018602059c280867128de13843dd8ac5159e2b8c84c92c71036456c88f5099990616f42e382311d7d2b3e0b385010ce2205442992c7278e4ecc2de8ec9193e08c23ddc3010a0237145678ef5031e)) (q (ReplayFast.packedGroup 6 0x56348cd806b1ae635c46ba867321a2135c89694f72a3e0b64128865b0baa12c4872859f276607a45ae8812882343646b0900a8327037c0728192866f3fc4694908083273bac7558d291dd1039619b80e501be1044b4586710a3616ac6958ac50dae12f424085b30326038c6b546d7aa66483c249803d011243bc6c9908d0a0250cc9a987790efa1dfc2de879522b61bd47e281a50366510c36b85930a2e09d439286cd20ad1bd689285bd02e254cc6c9920f0192153496e92bd043e15bc0c083cb20ae1bdcabd85910dea1db628b86cc8daf50cc3be87950f021f1c9a985bd2a66364c90781a50366510c2c985170e4a1b34b25905712de3572366c21504962cc434c451baa663bfc3ce8ef688230cdc07280df082200a401e8061012a1c54a99830f0a3612f480c90ef21f6046c8f3850126a6257c2cf87790efa044485191270eea131423791cd00d6094452a44119d66046c2d395330b663bda19bc0df01ca0cdc208867128de1b3499984bd0dae43d46db857c8daf50cc3bc9127266612f42a3933502220b642cc92b521f51b3633880df01ca0cdc208946f2d1643fc6d290951c8615f47e690ef097a1db48399354882319c401e8061012a10441b180c328664ccc2738779097a165c8938111098a151c8e68cdb21e9104604a851b097a0c3c197803d06c6104487a8dbb0ce510466948f9b20310d8e87f958d20410cde33880e501be32546498f051dfe34a4759857d168a3bda0c9c4bd29d503f642c849c81cb19c406f836301fa15cc0148493007a02242d395330dc6483c56286cd03925a2c19b80e50a0250cc9a981710022500c3c087790efa1dfc2de85c50b7e1f843ca915b0dae0b0430d8d9d1b36416c1ba97710c4210447e480c9288a1d9c0c9819111721e42208c1b302ee4304425824b082228ea36bd127241e54cc19790370c2a1c0c2b784c5013a45cc16c851f0cb6092c5a640e5ad16169c84482c121e619ac36b8a8f28e22cfc08980e509ee038c2a28b93134629e236bd68b211200f401494e30ef2449c879866b0efa1e5489287810fc20b046c38d8b0926022436b83491f860324a2887670326064445c8791093622c426384cf047a206e16c92608f2300a4a01925701d616fc55c46d78dae05bcb3c90b08daf5a2c84490f30cd659e485884911b1d0cdeb4581950f3a12040ab83368d9b1b8c56285a7241e54cc01e8061012a1c54187851b065e12f436b850128664d4c0b894030ef21dfc2de915b1036407482d879105263f240d986cc90371b8c56285a7241e54cc9d987031fc615bc14984c50d9a147c8b946d7812a018438a84bd2a6600f480a811b02c6479c3bc877d224e44943ca93711f8655e49859053225242c2366c671294e2d2c30241b3836655ea32bc5c50b7e0dd21b1c0fd103616ac36b80df007a54cc424879d0d9a0d8c88c815b0a9a0324a998c830a021b8c5628671241e15bc4a58f8f10a616f475f9127224a514495e81810796164cabd91ff0496195c30243638dc654cc33885731df619ac38190c51dba12440b9846d06c52126a99867100523bcc64384bd226e2c4c2d98c4b102a044c10a849d09ee14fa40dc6d701fa037c3ddc061012a1c52382c4bd1e224bfa203c46d0e0a101a36bc0fd01be1b5cb4585012a661e747568efb0236059c381859f2766215442b846f0f2a206476e8003258e4f1c1b285bd1d7e0b54a5e479d897a44dcb1b46d781fa037cb4585730c663abca998ef3097a135c014811b2a364fcc3b987710312205c8938821093e127489686a30b0216fc42445b3897a26eca758770895317542c043758ae215bc2d2854b0a924e9207ec0df06ea03f401e80950952140499984bd0b661b5c03080c3266612f4280867128de1e7430d90f71b7e15f230dc2c10c351e76197857d21151b5ea19877f22b61de489381710ce2139c2cb94570ae21314381809d05b24ad487b45b3a8661dfc8ad877d0eea4ccc25e93530b7a1404a01817100520c3cb45832f0ce216cc7f39045202d16ce08d93b300d609bc6ad90f6895319c406f837501fa00a403080951b42368c254909329c606543bf90ed0f7215f480f80c30236058c27391030b2e5562254cda1012a146c25e8f9b21d9111e2cf922486eb03f406f8efd06ea19c46468c8f0afa2d1477a437581be03f42238efd0a0219c47698061012a0dd4061811b02ce139c78485972449111e77e968b061e0cbc75892ab1f363bd207ec0df09b603f401e958d1a92390c25485b30ce20cdc1608195088e08f40c082d90cba4ad434a8fc2866f19c4a37832f1f4e15f484484bd066e22043bc903929ce46422d9c671165e1f5c0ca823d19b616ca254c095061e5a2c28d832f097a3e6c80a40fd895219c4a3780fd0bca15f40e0c6591b52574a07ec0df038212a433880fd168a1b342d685011df619ac381859915611b36338946f065e15f476744a981be070407e8d290a0219c41bac061012a030c7538eb70cd61c0c4cc8d57137d070607e968b0ce234a426d8493012a0dd40e089a502f2143c3598a15253218649764375861e0cbc7cd8ead097a34749858ea881fb0dd425486710052322464385ad0afa3bcc25e897b066e1dc440a89bb093a044c27b853d1306463c052814b01fa3a6a2bec5ad0ce217942f592b5185251a46d4948b024e1b743008579a5ea) (q (ReplayFast.packedGroup 6 0x22445091051b5a49240ca87790efa43c489391250f2a352c96f83491f9e17d40649451032252e43b384f70f212286331802b02e250cc28093330efa12f43ca88a10c363e2ca0181212a0a41b2450c5ad21f2352c96f851d1fb217d406492db0a8520c684b8501266612f48478d4b1f5a428430a854d0e06193240dc6630b5a037c02281c9005620c474888a1220a491c92490bf032a206c11e87810ef243c42de85c724221f848938d4b25be45bc830832928f20d242fa85f70026006cb07875128122a52450c5ad01be0114a19850126661de430d84bd224e43e4b399478906316b406f804500564424888817128661c14280933305821df487e95090f2a352c034936f1fb91e7e02284dd239a1e1c3bd94330cae41fa1e7c4dd0c1a0f3c97c479b9ace4372369c2b522ee266a32bc0450cae00f48a787870ef60d249da4657808a00f432b914f0f0e1dec90982b528bd195e022803d229e1e1c3bd8ced00562354245464d82e22532022c0df008a193405d8e588c9b02ecb458045188d18d63818e768c5b460c06f8e68824716f4b754045ad1602ec02286351c7e048c8d987a086eb2d643bf915b02de14046a493530e16195a091c045017638fc31a802b024638f46a49182824738fc30684dd230e5d048c14045817618d40e4802b008a538c16087810ef222643f088a5230615fcb9f862c808b18d405d802b008a398436981712305011601585ad0c6a02ec3cf81c906ea01147ac81230f0e1deca199182824718d405d82e309ba027401d916f29ce2454736404598c6317c17184dd092600ac044948d0f021de43be87e1114a449c3ca83292aa202749dc843f2a1600ec0038047008a203425b916f0f7e46342ea8e6d0f36192432685510f2e048c309940f16ae05bc075479f8c6a0b8c05d84dd0392317c6318e2f0b5a0ae42dd8a3f0f021de43be8e610fc22294893879506ea02749dc83292aa200ec0038047008a10fca85918d096e45bc406879b0baa39b4091864d0f2e3d4ca0746d3ae22444a120c5bd0da6090231ac0bb0c6a037cb458e408c6b037c31a80bb1cd118d606f8501017639cc1d2c61b1ced0dd601580df074a325c7398c671c8239a4b3194e31a9219ac10081710efe18842e285bf22b60dd21d2c4a5092600ac26e91832866140499981710ef21df48938795098220c43cf83a526ce02748a781810c6a46c44558e3c874b001c02280eb01de0e94091487dae7e47cc54d48698baa410a42cc6670652558494d4855882a05840bc484b8c1a199c8fa419389b6063c0c98d6090930b041638e2290374f94263823c9027063c26d8f031bbe167408d91d49007022426d915308e51eee72b97391cb5159e71f8e671c3a39b42b386d68f5738647328faf1c091e7672d97391c291bd693681208daf513c0e646958e06581497946738e06167c964461789ae01248dc45b382d62a022bece212ba2384a28dcebb1459133625e866b17e512a6248848d0c2a2ab49314481a73a16da23fc4bd09ae00a495891c316561e242de826f104a0f76254860485e75b1c179847f07ba1cb2239c493259910a6385846b0c2d0cde02484d71caa38544bf8e528327166c43440e58f56564a071ce6526da386206fc0df01ca038c0c98f9903263bb404f8ae3066d064e0c985ad1dda009404f803d21c2136c7218fbd21b650cc0b8877926ce449c0c0933505b21974a6b869483273bb404f900f032643842d3842915c6434c8d890db030243a4a19859f2b2a1dfa214ceed066f1de4a8e41939a52436a071c33701be064c07180e52d16009401e953308521e043bc8899226e41f46b28d63219e435c160861b25c24bcc27d85030c1e18443b7882910f612fc8f185cc885350cca71907e882306042644337812a037c03080e30e2a19d406f80e501c6064c012803d2a6626d404687790efa1dfc8938ae30eea456c8048d651ac6433ca8d90d7023659a425f859f00d6131441890a3239a53dca8f847326fd064e07280e303265a2c7748c7f190216a4a9986e30ce23b9c5718853066e141c74b80c90a9a200c0c085910b2655ec77887250e0615bc27b841103ee07fc2988b5a8823151429f86dd0bc2339a19bcee91d9a3bc4381866b2cf23b6c248915f02e62a9c8e48bdc8327064c06f87bb01c5064e06f80e51d56046c071803d2a663b9c33d8ee909ae44dc77897070f66167c74b81e908de4c2c76d40e381c6064c06f80e50ce2009419b8507011a1dfc8ad80950ef23ee48938781113251bcb45803d011210446b890811f7643942be82c10a9a4b8486884cd103644b2208ce43235a3f0219bc0e301be03940c9867128de5a2c19b8d71210243642be82c102e243446a084d70302104411e43378ce25a2c26d8025066e50cc0b8877925f2449c0c0933508230b6434a865c866f136c83f94e305821de411e912705b255fc32e81810d29038e07281930ce216b4a378d2b2d163ba47668c7f1dd615f477388a11d2e3bac7748ef10cd61c0c2cc8c1b0922355c0bb83db28be30045498147127610a407180e7114627920c9c0df03260394012803d136a02343bc877f224e456c2088481066e33ecb9c958d21c9120606f80e5032600944da808d0ef2449c208877f22b633ec06f80e5032600944da808d0ef2449c208877f22b61ee43be87950eea2084338803d0236) (ReplayFast.packedGroup 6 0x18bc31584fd0a0a19dc33293c11cba32bc0c8811e81d3011c8f3877f22b61df440c8779224e1e0444c91c701be124c93b80e91ac257acac690ef1cba002401d8ee520a643c40fd833081d3058c87a90ed0a024ecc87b404781be011c11380e90a024412074c22701d2011c8f38779224e037c01590f9278a06049b4801101be479c3be802b02c6495c3ca87791042449c249808909ae0124a8f83471fb2068c173821e83470b7c16d8c970112068c173c0c5157e05120d1c7630b6a068a113c0e905be0b6c06f8047192e479c3bf87b90efa1de441091270f022014249816300560224160822709ae01244bb951f05ce495ca0185bf0b8a0d1c0d180cb06ea12c42888845109a211c43b87f910de184408e84710fe207a4372854b0b4219ac8fc437585be0b6c16c8c97011246dc1778887111a1fc443b87f90dca1bb42a58471080a294483095f7217d0d1e3628ae485cf089c160897701be011c173850509fa14048f38779224e089c9e281810092135c16080e905b6037c0238c97061e20843c088991b5a169c2c894eb0a16126c25882ef24e618aa177c60f0c224b4a173c501220109ce260849c844f037c02391e70efe456c0b1802b012a2e2c2808185a76643f2074c04723ce1de489387810fc2037c89690f9058219f487e4047a3ce1de48939113030a011c160964b1eb2539c7e24047a3ce1de489393b9030a444c3c087e1008e03a482b8fc5044e19a487d422785c631e4a73848a81d30b8c33392fd01d1011e8f387811132432c3bc9127277206348a78047000e061488982e3240e1df43ca88050fc2037c0b180951b223654113848b04e611ac1b482e6844f058c01583e7171614049a980ef01d6089c0e8832485cf542c20142c38cca4a9211ed3970ef2449c97296e88417126c26080eb01de20ac08e955e83f7183416394030b8e455c26085010a0a0b0c315862f1056199437288c283471e543b380eb041e04743e1411f8dca20cc38740058c1a0b1ca0185c722ae140427e85050c5618bc9b180050cca1b94106959881b7126c52a8002800b0b240b18233058a44ac00284fd023a1bfc2aa40d58b36151c0c78f9f0c824f6a04bd6e902fd01de16c96e8808b0bbc83d4011812e195c06f80450022136c7218077220a3f640b8943325f21de43bf8181224e456c99a82d9149a122c5ff911080ef011400880df012e195c950877f22b601dc0b88d49235a43aa03bc011008a025c9508779224e55fc0cb818109b60b0411e82db05be0b643be88190f2a1dd43c087c71c86037c32b8c97061e16b401e802b011236b46d78dab1f9e1e6c5268493032a42fc878816f032241841098a1f0f960f8c06a86850d361b6c0d1854509ee265c35f834729da16fc0fd806b023e01dc3df88bd0ed6250c3b380cb01b621dc37f8b9c83f70c5c0348651121e274c0fd89ec8347084c09383e1056503562d6869901aa14640d18a4e8023037c04b86570022442c06f80970cae004488090e30a02186c8874097ad160114008809701be427426d909728661de489391cd05b205c497c81811c863eb452694330efe456c3d08bff0c29066e25e92fe812f004426e80972d1618540cd820b2136183433297412369082e00880972d16066c02284dd28661de489391cd05b205c497c81811f52293410587a08337025cb458615008a50cc3bf915b09ba05c497c8181002216b406f8e43033646b47d5420ba366426a0cdc61517fe166438e87a102ee0f7c3948a98812f5a2c26e8045012e4ac40c091cd05b200448498e431f4e29343d091b3212906461b491570b8e110c8954097808a1e1c3bd968b20fe52743d093970692425435e94e720710046b458191012e137400885ad008a00f401580890f3e41fc16c817128664be43bc877d2106060489288210c1a56742c8907d0a16125425882e70c723e948fa8adc8323025c008830f05c61e7a04bc0110b5a037c022803d0056022404b819128661e043bc877d0f8e449c89290e70582066c86a8495225a4f1416c81810b260b9c7df9679215a0dd41058213209e09d4b0a4375a74e0aca173c0c9257a48543b3419b9a9646c48558fbe8323037c86e409781be0044b459084802316b406f804500220644a6b8097212e50cc3828779211e44946a591b121563eb204bc0110b5a037c022803d012e441492481950ef243c489391251a9646c41a484111f9d025e00880df008a00f4a19850126661de425e9127012e02640c0959d21f2186c87e40978a0201140cd84c50c9a50cc3bc9125224e4ccc25e803d02e2004406f809709920b9c6a58fd90c363f72173d0f91f8e1c2cb3c90b683370114a198779224e4ccc25e850102e2004406f8c9703924be48e6818105b256746cc90f90c36500c1ba90b320b10046b4580112d16066c32b909483371374b4585ad008a00f40b8943326664be43bc84bd0302449c8a791b12119004626e84930ae616b4022803d039200ac04488d50c1a1e440b894330a024d4c00887052e824be43bc877d0abe16fc2e291270fe245cc8e6854b0a92147417382e51a6e22ec41e87670f26066a3c8c045005600f446a84dd0b5a1e4457083488f2300f49cb92f90ef2060441091732b3a142c35190888323037c02281912d1620c20c8c30f1036011406f883105b60b7c16c80df192e124c022803d0056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6447f38e1b007a062208fc02b011a1dfc8ad87790f022294008857f023e087c471900a843f0044015808d0ef223943598781114a471c30684dd000a022423990250b96199438e8fff0c8a08f42ea8b40823f06340088b2f023d08760088d0b1a0e409c69c8ff6831b13740c6819582e200148b7803b00565b149b3418d800a45bc01d85a70a3a4edc26e80112016408470c91730ef21af45ac93971fca33bc7ff416f805605c498f411f802200ac10e4005802200140b7811f01be406a08fc011000a05bc08f80df2021047e0b7811f000a004404a80df0b163fec0ca902c82df00140b7811f002202540c690150b16402a0c6c11f02e205bc26e803d000a004404a818d0b16140480c82330c1a06247f1418d800a00448079013023e1374a198779224e473416c8171238e05bc33b800500221c0c332818d2dd205e435988ed1f1906360bf923082df047c01e8005002200ac9028c3b02e24ccc4bc84bd044d047e0028011023e38740b78e0f058e38542e391bb1c3105be08f8005002238540088005023e037c70f8e1d0c1a385c0b7804909ae38640c4c2cf052600440b893532e8216f435994bd294e08f4996416f8022037c70f802b186d047e002811f031a064400880df20223fec0e68781100a1f5c81681890b8e3fac01b8299290640c48fd8365200a05bc20341898022037c80893530311063608f8005002200ac0c8818d19f2089a0c6c011005633cc008818d1ff209cc10f8037053218548fd917c84e700440c68ff90b8e4d4c421422799fa3fcc7659018843f3f840c68fde832302fc33b829f010a35ecab2411f800a047c06f85bd002200ac0c89353043b33cc8084191802200ac61d8188831b1f5c51f418981be0044811411f81be16f40028011023e40449a99022823f00142de8011023e1f44807411f81be004404a85bd0056047c4da90132016023489096ea823f02fc2de9353204a19942e591450cee0a7c04285631ffe3f9456d96030c065d841a9892505a20b1c3948b3a81ab00ac4af80eb0c9a0e8c06586a92279025e41f912709ba0352028c60d05924532002c051000a047c04b80df00564da47df804909ae058c00890dd27ea25fc9b3877921c6060489385a70311025e08f8051000a025c01593690092479cac6877921b23eec8709127239601dc896409780a2500408f8051000a025c01593691c06012426b80df02c60044729833727ea169c9b387790302449c0c4c593225a0b64b74937a812f047c02880050092025cac6811b00564da402484d7092a058c008808921b23eec9fa92f90ef21df40c091270eea1e54896806b05b25ba40bf8145255a031410e904a812f19dc08d804909ae058c008802b0b4e479c97c87790efa060489388210eea1644896806b0a160b6413784b10baa18e4304853113a2025c0bc411f800a433c00280df21aa1374028801100564fd47e887791f6e449c869860d1f3e43442d394011ca2473495882d901d30604b74958480a3001408f805101d241f2028c11f01be0014015805103121e6c86d418980220254061804900564fd43c087791132449c8a7912d0d4a0b6430190830c2a1b4cb5740518092125426e816300560224030805127ea4d9c3bc818103120634893882106b2453c89683470d4a0b942d3859129d6142c258863f0bae130c3f888290a92152c8c6876f023a140c1b3895e80a3014483f411f823e037c002908521ce5ce48754185ae72443a08fc0df000a4372074d19921a50146171935c808f1e842008614800b479c3be88190f2a1de441091270f0220143e38899238e037c0b1802b011203a426b804927ce4da489693c52a3e25e4ac6834705b206040c6804700a2061408f8e2b1cd20014733411fa3ce1dfc8ad877d0f2a1de4008849302c602242809353032238bc704811f043d0646a0193b31c6506168f38779224e44b416c81630efe1ee40c2400585ca00147144185817e19dc14f95650b2e2b3a028c04700a203a208fc0c5154501468f38779224e5b3c8964047a3ce1de489380e9278a06340c0912d05b2208426b8049068e56340b189792a3e00ac9b493e7008e0cbc3be88190f2a1e0440287c71132471c00880df0112047c84b9095212634f47d38e3b05ca38a42d39173000a164c2859039096200dc14c82132bee17540bf958300a23b1422d95a0823f479c3bc912701d24f140c080492b1a058c0159369008e1dfc8ad877d0f2a0044249850126a6047c30a816301124ecc0b6903d1f561e84b78821e823f4f140c0912d05b2037c943909b1f56169c2c993a72bee560a074c04723ce1dfc8ad816301d24a2484640e981d2479c3bf915b0efa20643ca91c701be058c0158095023e14049a98fd1272606140c884dd04e63f1482b86772782089c01e811b047a249a139d3b32806416a0c8d0f9280641620c2c11f0a02479c3bf915b01be058c0c8818521f1064608f850126a616f40c891e70efa1e549c988190eea471c0158227007a046c035906f12bd089e2498e61189e0cc40d1c2730b7e17142a4854b2dfd064605f8d5f052252a404183650db1047e023832f23ce1de489380df21e2363426e811f20a60b3c0c88e5d017e0a448b5829483235b3c8e6411f8926479c8e380df21e243bc198860d01d215cc3be88190f2a1de489387810f8e22642e39403058e) (ReplayFast.packedGroup 6 0x7ee00080df0176379426e8195092616a40448dd705c6378c33381fb1a964b7c6e885d5136507ee0008de5290e377468d80011bca199c30682e30a9a37440d281c79aaa164a050c4dd20e202820d1c03d05c654620cac5a901be000405d8eed1dde376c306803d2d163b341718667032a54642a6871b1d2e06942c94195800203b468d85d525be3b9a0c2c0912242354a08fc32f1ad1038e8ca8b5281b745749d940d5a75a004204cc7d71ff5011e5998f5d23ed00462a3934a801b38647108abd1c25001615e95d11ced000600680df0002004472c80df023e011c002916f0076169c0b1802b09ba59cc9b340478022003406f811f000200ac0238e531caa4fd404b8778808f003400280df023e00040234011801a001406f811f0002479c3bc80d50132004473495871cdd0266b658e668023001406d803b096a148400480d50132037c08f91e70efa20643bc91270f0222648e38493001a058c00084a50022025419881fb01c639943d58e2b031e4f6c167821305b2548cafb81c72d2205fc1648a0c81c7037c08f91e70efa20643ca8779001a00140b18001094a561c8f68c5d0345036e06a80df023e479c3be88190ef2449c8e38493001a058c0008005094a0044071958d12f2317473681a30661035606f811f23ce1dfc8ad8779001a0014000851d0b4e45bc01d80d509ba45ca06ac1631ce639a4b3190ae8133037c08f91e70efe456c006800502c60004015862d013245bc01d959d03024d9c26284dd24ba57d204cc0df023e479c3bc8005001a0004015862d2b0e004404a85671c7a31647374047805639a46038e6e801b011c06f811f007a00448f387790efe449c892915b26e2061400680991fa6442c26e91cd21c20b641b196e90a02122c0b6910c8133003406f811f0236479c3bf87b9000a058cace818125f2078426e9259220900360c280df023e046c01e802b23ce1df43ba806b04de058c3ca919b0ef2449c3bf87b90f02226400280db0a3a169c8b7805b00ba0654ace818125f202640ef84c5098e0b6421e825108ca163c230867706960ad400686dd23161caa006d2df0baa09bc3ca802b2972182c27b85bd01d6495c317800d018e43746bf86fd106a03520cac0df023e00140b184dd2d8a4be206dc18501be047c08d803d0056011c8f3877d0eea01ac0b1879523361de4893912526e24d6c00284a50022065426e91cd2a3e53dc16c82e5041a036c7dd96e92395036e33b830f04de14049a9895f0b7a036c1d194a707ce1c2c1c089d5092214c429b8bfc841b037c08f804723ce1de4893819509ba473416c8185007a44949b8878111323f2cb7482f72e02440a0cac0df008e440406f8047221e037c08f804723ce1de4893803d224a4dc47ea81850efe456c3dc811b02c6167cb3481e9098a11bc0ca91cc830b037c08f804723ce1dfc8ad8779224e083410e821f240e0614880421f808e037c08f81630056427484992871add08760028011012a000406180df023e046c01e802b23ce1df43ba806b0efe1ee43ca8779224e1e04452935b02c6169c27386632b3a0f3c0c092f90132077c263831704a2421484b91f501b64d4a106c0df023e046c01e802b008e479c3be877500d61dfc3dc8779224e058c002820d2b3a060497c809903be137418b90a0841b426c903910a808f037c02341a3805614040d19352808f00f4ac6811e8003037c00293b7023e058c02394c30a1601842528189043a479c3bc877d0efe449c3ca881922b6083482091ed0a024ccc9a984c1105e087c00093c70b8617244208db9229e4ee402980072bea074c0b74001a3ce1de48938781114a1f840238005222a40ec6918000843f140483393c72215083608f91e70efe1ee40028189276e058c1069097220230cc884420d823e08748f38779224e1e043e38899238e00140c493b7008e08f414a90cb0b8e4bbc69d820c843b00140c493b7023e011ca61850b00c20b9c91c821f0439062633b80bf0312559210fc005023e530c285802b27ea41043c08899000a4edc87082c722fd083624980052a2a175403084a50c1a0cc416394030b8e2204317820d09821b945ab882a80a715242a58836808f001401b941f25c6047c0b182992a2a17a402380530d9e530c9db95a105ce479c3bc877d224e1e5440c8d350226507c14c80371192084c06b827307c2440410f82b285cf001408f94c30a16438c82090dc808f00149db80050c66047ca61850b05ce410446480d72b56018410e91e70ef2449c9ed89dd05b257dc023421d8056359c10e42e7800a18ccad5806100560b9c6b7821c85cf047c8f38779224e001426e8781114a1df43ca95ab05ce453c00395150baa0b8c8d48295023e479c3be88190f2a058c0158501258e05bc07785bd02260d9423442e791920314ad590931a6a044c0b74295a3e24252001c00324ad09ce28092c700070dfc001423da0ba277481c422795662bf40ea8af2843f0b649ed421d800a004472b94c30a1649d20cac2d92dd20bda0c6c59d0699047e008811f202240b481181711a9250cc28090290efe06548ad84c50ade1c0c818411f802200ac08f814d02e20d240b28c3b05a250d20c4d4c30a5e021208fc18d0022047c80790272042151c0888599205d047e0c684dd002200ac306808d0efa206408f900d043a407c96385bd0b8e)) (q (ReplayFast.packedGroup 6 0x214c904419380a6017404d80df0002326476b81970326065475a9243023614042238f0e832f0e241ca805b1885017602e85e9096d064e01e80df00023c1c0cc809b01b2014c46981930bc6065a0ccc0df00023b5c029809b1d6a3ed42cd818f2b0e3c3c28587b310a62384b0b847503ce232c3688540832f3c1c76b8c990b5a3c3c381866b0b32065c2fa84e3135e12448d5847d1389065e7878c99183649ac24891ab08fa0fbc36d85f90d3245643e790b48327000406f8ed701363c1c02984b30a1648cc75a8f0f0b5a19ac2cc8c1709c626aa06cc05311a6129404d80df0002175496f84b728d2006402e80d91e0e151c0c9878724463c3c381859905cd064e26d80011932325c362803d2562527c04e81810332065c750825b0bbe22343fc839f073a0f840a540d98baa12cc28592df092600f4000808909ba183406c8ed30a8e11cc268878f10c6545c3218b550b05036630685d525be1b140148493007a12940008089240e0b8c333847703461e1c3c687890a8e15242a59223102e1f843ba8c8b0a024b1c2e285bf106e20e444488dd0bba53ec1be82572a6a0cac03587210eca189c3a280d90ae1014e04d80df0002064c02985d5033637946ee8dd709ba183433382e30c92229c3c791128337064c02985d50136037c0cd80011df203b4767419b8326014c2ea84d7097a16044118827102e1e3c16d819b22590b6e04d80df0002022476b861506ea2a84769419b85c6066a0c9c001290e026c06f8eef1bb63b3477386eb1a36453c75e854d0f0e3a5c449973f29ce3b6a029c001290e014c0c9835b112200046eb80df1bca026c333860d2bce0b7c2de83670c09064e0298001290e026c01482db0ee2205417785bd0c0a09bc0c984bd00dd064e40a82ef01be000477c8efb1d9e19940c942db80a6037c89383af097a449c249809b01be00041a98ed71e1e4554381866b225a3b1c5f982d92a0a1242029c4930002521c04d80df00a616f416f82db05de207440a8899224e0ebc25e83531dae3c3c979831122590bbe014800105dd0b7e04d80df00020d1a029c6630002521c04d80df05be09bc02982db068f0f3c1ad889085b7026c000802905b62054177c21f07463b3a16dc001290e037c8938b43075d014e13784930002521c04d80df011217142e385bf06ce00a41bf912710420d641d784d7097a0d1c2c083531dae51b4896877305b6205c2ed849d111213e402982ef0fe10d4e893809b000202243068353240e4e3c1ba8ed2875f000477c92071d9d0dfe06f800106fe12f477c8ecf03263bea1bfc771005251b20c9c60d102a1f6c171819303461cfc19543678002379c6ea835b1122026c00080df1bca0254b5782b504264d621adc00101be3794ba18dd685bf198c2498001290e026c06f80890c0e1b441bf835b103a205440f8899224e1ddc1ef82df1bca379c3068367271e06546f042df9042449c2498001011200a4903835919363be426b84bd0d4616044dd912d28da03dc43983af05be0b6c98843df8136037c00083cf240e3be478784bd225a4bcc1888afe879f3794b758de686b70dfc2498001290e026c06f808906b60e8c6f28de70c1a0d9cb75819511224e3c6f043a381be0004014821f1df23bec90391d72dd50dfe249809b01be000476b8dd71d9e1854144860d097a0dd4769871d0b3222ac470875a86eb000404a81950b4e030c1ba8ea686b7066c26e835a8337000406f8de503363be21bac59f13110d6e2498001290e026c044860d05c6064c6f38367032a0d6c6f04367813600046e99617229e1e3c4734193800211dc01492070a8e1e344288193093a12f477a8efb032a585c7564193a40e1e344288787112611dc2a380290002126c2ae85570e22584c18e87611e123bec2d391688137037c00080891e1632446f18eed09ba124c014809b1daa0b8c90387870f1a1e2440b88a50eea20940c98ef7097a087c8a585810e2212742de85d504de13fc27c86050cc61ba20c9c0011bc6037c7858eed01363b54903878b10c61e3445281931e0a3c341b1c54709ba1c743cb85990baa1fb42c141938002378c06f8f0b1dda026c76a92070f161ee40ca8eb302ce046c0848f0c813700f400080df1e1613746498c9506c63bdc0c985a722de147402d91b10b1e0604230809b043a0a2c3c386dd08f6529a0c9c0012d163acc06f8f0b1e0a151caf2819286c70004955968b1d650d4e0008de7240e185204bc001012e214c0b38d29235a379a1a6c54d274216da1a5c0011de2376c38e81a2866f15cc38e85990cd24a02198c6692bd90b9e280856885cb3c4410f42c3a272064214dc60d05850a562a384930c1a0a52139c29b00161374139829b8a9a183426e91cf0662001c3d491da852b4e84a204273801e4bda11ed1d10439087e25e849e843b234cb3b41fb899e31c43274195832a16a400081fb2d16087426e821f1daa183411e8ecf097a284474994430a164bfc98086a2847b000476a860d032a137424980891a963a4c14d854d0a021fc442982890add087e0ca85a90ae6000490387870f46087c28e8d4b25be17540768e9f28b24bea10fd2070f0e224c26e84930002087c25e8ef70c1a5cfc54490c51db9087ea299206843b07ec00080df193a32642d4821d213e3be210ec1950b521c120fdd68b03f5083606085a92a1d) (q (ReplayFast.packedGroup 6 0x3ac06f8f011d5e35843c3878d0f4622949c18e9b10263c0c0b280770535021607580df007a0004780860d09b602ec7578f03031e1674332871d010a3bcca8a94c30baa142c2c44085800200f407580df1e023c0c26d80bb1d5e063474d871d0cca063c2b980950092028416c80bf017619dc14f80852ec20d44b6f81291189048e3a88bec81d3277417180e881a7034c27a40e98cd203a206cc789104a012426b84bd095a1a8c2ea850b00521e1c3c488170eea4d84037811301b103ae01e80011dfd03a63c588630f1a229426e871d0b3a063cb7192a481b314f413784f70942181204ec71d0b3a2f5a04dc11b01d5025e67b93b280a70c3c0e48491091a2ab494286f4807b025c029803d01be0004044809b1dde3bb47788eeb09ba167c38e8547031e161c4308865135a229477388d903123b3204dc05300023bb402980df00023bbc01e9401276e169c04b80530176000404a860d1de25d3c7738ecd0cca0b8c88995190f161c6c3dc85930cf6496a04bc053007a02ec0008eaa80a700f405d800100a6025c7589401007a02ec06f80011d6a30241718eb31d6e199438193b71d5a01242d3860d0a0237fc69785bd1d4a00dc14c81c7030251dc3c38ad914cd025e029803d01be000404b809b1e163b5c78385a7276e3be428081671e1e167c38184750cd64ecc42d885310a2449c3ae828f2789026e04b8053007a000404d8f051da618343338f930a0228dc17b8ec3053200f400085011da63c1451b8ec3006e3c248fd87030609026e26e8097092600f40008089276e026c6488ed51dee0b8c889850102ce1e1c3c69223102e1f8445292c71e1a19a423a859f28ce0cac2b8856b044a1c042a486e8813700f49db809701364b1c40e88151132449cb7580010c2a444c77d409b82ce140401e93b7012e00042e3809b1d723afc76489812225026e01e85bd0b4e0a6404d803d053200dc04b80bb00020a248fd84a8813700f401b81670b4e02ec7c991fb024212440bf87032185025e029803d000202fc0c886770b7a559430185971f123c12029c03d0a8e014c2cd82c300a6025c96a818f09b6037c0009127107e4db49e2837900764eec77c409780a6063c26d8001012e3b544ee878b10c60044786409780a6063c2a384db0926022430684ef0fea2184008861480a7151c26d8493007a02ec06f800101123acc75a860d11561fd4448889f00a63024171829b1d6d014e05d819102463ada01ec09b0326183426e813301d2014cb4580d9007a000404480971d623aac239878f013a0b64b7482951d510656332859f1c9d025e00080e9012e3bac0c980530cee036404d8f090cca1c0c2cf81950332140408d8c0b0a6a280a0ccc097000203a404d805303263c242cf81950cee0364784859f0cca3bac6ab85011f12059c08d822913322a0c2de89f71d8607f4a0594bc832b026c00080e900a6064c7758f090e06199433b8c1b1aae06e204bc09b012e064e07480532d16036406f80011d6a34a4783413381d2014cb4580d9007a026c06f800102663ad47838a0f1d4212049b641338136183407480532d16036401e80010336124c0998eb122f61aca099c09b0c1a0364000880304e63a72074c0530cee5a2c06c8001061e45c404d85a701d21b7436d8133032a066c0c981990a3a46c4209821c8337026c0008eab04e63a5a099c0e90db61b7402986770b4e483cb4580d900020c3c8b8809b01be4fac099819b03263ab477d86650e06167c60d926b0a1206e62808c0083373aac77886650e06167c60d898b0a62046c4fc419389ba022401484bd29d61dc440a946d043e127413785bd0c0a17542c08617104606044d685930aba155ca0e8bea82673bbc75a92ab1df103a602986770b4e483c06c8001061e45c406f819303360714099834101d216f47778ef9005212f417241338b4e19dc0c986032d160e4c1c281b91396164c1a2833f05264e9cac181330a8a355c52e842e81d3037c0298001061e45c40cd81c50b4e19dc0c9920f2d160a2c1a08609139616f413480e909ba014c33b80d901360004958878711265bac778847f1df507162d386770326483c28e91b12972163c0dc872b06821a3c97a419b8b4e014c0c9968b013602540ca819b033214740e291b0833706542d380530cee5a2c06c809b0002066c3598ea31d2e19942cf84bd17cd066e24a809b0c1a137402986770ae65a2c06c8001011215341398a890fe23aac5328eb70ee6208c40a84bd13761994351849d2db22fc20ccc0011d3209cc756419580a65a2c00080df1dde3ad47878b891d41064e28f8a332af5036600080530136037c6ed819301b237820c9c00100a65a2c6e98ddb0926026c06f8de50c1a13740448547031e1fd443080111bcd036633b85a72d16374c6f2860d1bce1994381859f18362f9c4c580d90b7a171c24d8dd518020a4c29494a681b3379c3818dfe80a7014c04d80df000203646f28dd70c1a0b8c33381931bc2169c8b7851d007631c4a8c41938002376c249809b01be379430684dd0112151c26887f310c622941b18de681b3014c04d80df000203647778ecd0c1a03b433385d525be0d2c77540d981360004044849301b2064c26e860d01da065476985470fe6229430a8665298d065604d80d9032603b426e803d00a600040ca85a70a3a3a9c1dc91730a02) (ReplayFast.packedGroup 6 0x111c2cd864f00564c1a327c29f0aaa07fe381837883ef05c406080bd06ce0dc495081ef8efe456c8d68378812b044c1f8829f0aaa138c27081ef088e05ac1bc87030c82167c1b8802327ee4c1c3bc877f098a153441087b922b613d40f093b30366060427b91b10b220cfc29894cb008602520f7c3f1053e138c27081ef03fe07dc2c881710a622d6c1bc4641817e02ec1b39739088d18fe95195cc89974874b57413b806615349cb88b328ae1df40e99250801f003c265813a800300048a0463180022dea317c00115dd18b60008ab68c2f000465145df800232ca2e8c001199d17260008cca8b87000466645b5800233422d4c001197116860008e7a8b130004662457f8002331a2b5c0011e4115a60008df88acf00046fd456380023dda2afc0011e3115760008cc8833f00040cf42eb80020baa0cec0010339155e0008f6e8aab00047b2454180023d3a29dc0011e6114d60008f4a8a5f00046f7451180023a1a282c0011981140e0008cb689ff00047b844f580023c52277c0011cf113760008f1e89b7000478944d7800237a2268c0011e2d13260008f1a898f000474044c380023d5a260c0011d0912b60008cba895300047b544a180023cda240c0011be911fe0008df088fb000479c447b800237b223bc001195911be0008dea88d3000479a445b80023c92223c0011e51110e0008e8c882700046e7441180023a3a203c0011cfd10160008c6c8807000478e440180023dea1f8c0011d050f8e0008e8a87bf000474443d380023dfa1e7c0011ea10ebe0008f8687470004799439f80023de21ccc0011ea90e260008f2686ff0004796437980023da21bac0011ecd0dc60008df286cf00047a3436380023db21adc0011e990d660008f2e86a700046fb435180023d8a1a5c0011ee90d1e0008f7c868b00047c0434180023d2219fc0011ebd0cf60008f2a860b00047b942ef80023e0a173c0011cf90b960008f4085c7000479f42df80023c8a16dc0011e850b460008f3a859f00046fe429f80023d8214ac0011e790a3e0008c3484e7000466142578002329a123c00119b108f60008cd4844b000465e420d800232c2103c001197d07f60008cb483f7000465441e7800231aa0e3c00119ad07160008cd28373000465241a3858255b4318419b92a20c744b341998e3a13642ce96e4832705a4a4c404585a24694022839c831f1c7ca57417d825e081c101848302f90636064854d02b600cc28094331eb619343bc877d0efe44943ca915b07e24aea0c2c3d312ad04ce00d933a8253166c934409b804a026a092ca030e662802085c63308ea1c742ce8c6e81db00043068e290fe2124c7af40eb85820612074c0011f0900f601e804901d200047a58d3d20fe129c05d90471fea00dc768903902c6425430682c70b8e0cf445840e9800201240588f77000201240588f7b017e330c01e84a70c1a19940748ee5052200dc743801b0fee172c85c40e9800202c45738e8700023d8400082c701763cb406fc5c70c56226c8e393f88093000401e8e3b1bea0124050c0b92a1d012600086331bea00f471d80b90b4e2ebc7328e6b0e3a399c33280011bea02e433b89c0807b0124050803d01be597c00080df006e199c3068e8705323d84017948d23ee1e0444c913b0b7a47ec54e40df8cce037c02680b3244e5ca416c82ff01d2348468f90491d8200bc04787810fc20c9c194826f010604947f2847520c503a602680b3244e0b64b9486670c1a03a4af3889b238e1f8c4788327190e3224b6940e985b2199c7748d6d1ad2459c2dd826f0f02020c3f081250652402c23a90de81bf0004333860d1e763a1c2dd87811132579c7b040a180023ddc02480a101664904913965f05b236946d3905f1dfe459c137808302024eba06cc0b309cd028633491068093377c02486691cd50126733860d009238aca0287811132579c72940499ca6399c01e920b0f02226489d85bd0ef222940008493042644946fa8c5318ae39acb408e470f9e0b4c03b804907320e4c17f8b2d232648bc702808983023212024c0011cd618346fa8c5318ae18cc0249543072a1cac36f95c105b20a6c7324077852e56e2024c00118a6315c6fa928d271a3814b208e64807b000401e80491d0e0b047bb4049a482489c9aa95dd00923d641608da7021501269aa95dd244e490477f8c89057e042c76f403d9cce0b046ef4001807a0004774808901d6037c01e80011e020b8c06c80bb1d5e01dc77e93b71de6444c3c687e10f0e224c02486670c1a546438d8a971dbe169c6448c8721963b042c78299006e145c781867d056a02843e7966b23f5036601e807700023bf42d380eb01be3c040448ddf01da175496f8ef31dd212f48b440a1806e0a641b8922c812b091c29d408981be00f40008f01007a000476880891de600f400080771dfa037c106851d0b4e321c04a91b10b1e118410e823d0dba0712044c03d0002022476080a11bbe01dc77e85a701d63ba425e8f44811300f400080a11bbe01dc77e85a701d6183426e8089059e19dc774849322ee0b648e687870f1a03643fa88a51de64b7c28e85d503f5028601e800100ee500477e4085ac2645b424e407780ee037c01e80011e023b440428eaf01d23c0a042c0eb01be00f40008f010c1a3b4433380bb1bbe17440d14077ad1600f400080851bbe)))) (q (q (ReplayFast.packedGroup 6 0x19a468484751ae2368401086870d2e14242808bc0845f046c85141c18bca00840e041af80ba234c2cb8197045e08740d7824107a634ac33885e51b520b9c022823905290b9e12587c48483165c117821d017606bc1a992a10f02226416096af068908e605d835325420cfc3be41af8b2e06ba10ec347035f14747d8821d035e5672117c5730b3203a42cc80bb059e4a843bc859900ba065c469808706f2124c43a83af0ce244cc2f292b50cb236a4a45918f0e5a1b7415886810d1a180422685d2808f5a2c30a859906b61c0c05d852f004608bc11c83cf0c1a199415b80470942539c1b384db0a9a057c3c19724847302ec2978d2b2a66011425e8340845f4ccc1b34211817614bc16092be83ef0b04333860d010e008c0fb420b8b3611a20ffc23901d507de54292a083cf18343818665010e5abc8f788910ab638a2092c1251409074e58c8b150e662c5a0dfc03d1cd106264f38bb103a62b0a040c4bd010104fe57d873715f103f62a6849f166a04fc40a40c180360904926402784ea009c15d8667045e44ea018c03104ea046c9e5809a817b18341b884d7059e124c019808b0e32032428085b7069a171407e885709aa1e5410540858d820d5449b408180862cd201ac081006a02142099145017a16842888167010a104c01a80370102110c1f180c107e2140414c91fb082216f404b40c187c6101c05e85a10a22059c263817f0851021605e85a1010a130428880c107be3e8c1f840c187e2021426084bd0312208c40b80c08313169c04284c10102110c1f184bd017a168428894310a1610444c592f081834bfc28840bd8102110c04284c109aa0f8c3068511017616b42098043017a0fc425e80290182284427740c18102110c04284c109aa1444a21850b0a024c0a05ec0bb082616b404284c107e212f4060408587e2021428e83df017a14440c490c70b410626042851d017a16b4060c3df0102110c1f1851108221c0c38e859922c9021605e94c308260f8c28884110e0602042218665005212d401a80c1093a021440e881f056a22643bb96970b7a4cc2060c5010a2102f60c484b30baa0f8c04084430c1a144420886650e060fc405e83df09b21c7432280c1113d02f605e841307e20f8c28884110e0602042218665031212d402d801b00260064306803503ce10142d3959d03ee163c9d384611bfe06fc12585bd2c1e05fa0c4c51d07be144428581890b3210420c4c08108860f8c1f883df0a22104426c85470e061c742c188610183488c4499699119502f61f18081088618342888035017656aca6193b70b42101c28583df0a8e13642cd83f110fa124c263858529ce13ba040c08107e200d406080bd0a5a14e497484c1097a104c27093ec817b030433885110102169c1ef854707e2165c05e85a1006a304c2de860b0c020a642f281890825030604083f107c6144420887030b2e02f4a2585a08103030420981ff0ce255942038035053202f42d083e30a22079c20284110b3e19ac5a48c7b183653e420f82fb010208449c841ff87c614443818410818319c403080bd006a0b9c27340bd87c6144401a81e7080a19c42088703017a130489885e5283e004c02d84130b5a535c20392b51b5219643358e4b2916092c2638491162e18242368bf300d245441e389ea817b16b4338841107e20f8c28894d709ce101c05e8413097a07fc1ef8501018116a634994da85cf55e40614189897a130201ac3f10a22062426080350c8216842d480bf2556104a01ac64f088619042d085a905ce00d40c484c10cae104c25e86510821195e33a93c109ce0f8c2cb85c71f11193e32085a10b52144432784130822167c0c894010b7a25141ef465182ce140407e83e28c9f0f8c0c484c105ce144425e85c722ae207444c96eb08211906b4585a985ce101c1f182bb0b8e144432085a9103919061f192d105cd16a644c92f3082106262d485a10a220fc40c4841305ce0f8c2e384110c82101c13a82bb2be11906381916108861834332911a8b5314441f882e707c61044b4585c7080e0aec9798895067f20649684215829a46b20c4c2e72a2a179422185d5276e06241ef840707e20f8c26c90cb0c1a199c448884f0c8a1c7420841ff8cd616645f340c1808a02f420980290182101c0f383e3080a138c27081f7093a455440a881f05ce20843bb81ff0982010c4dd806f022609bc19f850b0a2e52fc25784430baa085432c8b270c110cfe2708045017a104c0fb80c1080e14441f184e30b1e150c20886db0e0619aca0e8bf283ff079c202909e83ef079c20284bd213e13020d4c7030b3e19ac5a48a93084a306a095c5010256065630d84692bd60d12095c45b02560d6a04ad4e7008a05c49cb877d10324b4425082df2e720b6a022c29f07e205c404a85a90a060fc414f855509c613840228447018202f41b3837105824a843c087790efe2264410915b06f21c0c8d6866b25c25abc44e8351099e0dd40d4856f09ee14f42a295810a160cfc02184b10baa1b746734045853e01142cf8378808b0a7c2aa81ff039202542d4850307e20a7c2aa84e309c207dc1b880c300464fdc98387790efe13142a685471042456c27a83510ae206cc27b853d0a8a142c28e833f008612c42ea86dd06f256a41ba8045032907de3208378812b0fc414f8555012a0d442a3817103ee) (ReplayFast.packedGroup 6 0x43948818501016240ac0b3802520d23c24119910c8163066487b8345016e009483480b11ce25a2c6958615221a439488784bd050906661a280b7004a41a402c88cf200e440c0c08fd70a9a5a2c7848d430c2900961a281f304720d140cc82411e124394a5780b11ce2092430a81f3221e009408d91e70efa1dd43ca8819220605bc9638501000e16f4035826f0c1614a429889f70cce4432124c3452b1e090687b8f09016239c40f9834521ca4f9c11cc3f5205507ce78481f3220507fe33b861483e702c473881f321ee4ca487241f3816239c43318199221e00941a28dc11b7e016425b94af0a4214642f1805d221a53f47cb812083330d140c3c67102ab0c1c591923e816344341a290e501621854b2f90690b8e0aec78491bb220504fe09f87510e8a2c7a0a8cddf1cd632ac71d4129ac163752085c6711cea39cc02781bf0216169c0cc8e6c8217167c0278155039205e4494404f9ba2024426b810b1c0202e4704804f0cee38143018e0d1c0e5a6c1f28e0a8217381470697391c1102460948e031cae07cc72a80911cb20dc46268c491bb60544085800d016e42a495981810b5a05f2085ce571bb6042c0a8c0911cb20b0416382408217394c6ed81f31caa166c0948e0302a2061c2a9810b03fe024472c8371247e582c38d8e27005a024c3bc883f0b0e134c6928e508253395c08580911cb20dc498583db1c6e376c72987af03421e72085ce5306e204a405b800d1c8a376c0b480b91c6e0af40f98e5502161c1c72d41299c8a07fc0488e5906e2376c72b8e530252003411c8b60825307cc0948e54848340d471b423981223964910837083ff02443388e5883e7394c1b881ff017207cc71b41ff9cb60dc40488e59016a394c72b8e3703fe0034b9c8dda83ff0dc404896311cb102d605c83e48123376c72b803d016a02444258e36816b00f40488e3706e202d40f9c0b7001a1eec6ed41c7810e07fa0e0c5992db504f616c850c816b391401e80911c6e395c05a8e551bb6021c1609327007a18340488e3706e2213cac58e51282a5c8c16c8868816b376c01e8e57012238dc333860d06e2021c05a8aaf1c06153409e800d2b76534c8fe82d91ca21c6c26a89ad2b6504f601e80910f7638da05ac03d012238dc2d5879c81230dc405c80b5255e024205ac371016a04f2048ce5109aa12541b88633017204f404881b91c06022c72d8e570c1a00341a6803c837305849d3973a81230dc405c813d0b564b3c048413d837216b472b8e55007a151c6ed808709b206e409e8e511c52214c4d6886106e202e472d91c5002246b42429674837300f46ed800d1caa151c0438e57027a394471488532cd2396a09ed58f06e10246701800d0b4e39540cc8e5a801b003470f81b91ba5003609e846f1c32374c05c8e110fae05c40488781100a22647108e1d25c2133c00687af07961b9c70983db16521aca006c46f001a386c70c813d1ba602e470887d702e202443bc9125144904f62378307001a386c7108e1923d602ac009801b030206dc15992650d660f941e582b51c3a38446e9854d08de4f3461e8c3902e204f43d387a5113220143bf92f30dce35342de8e130492383a006c46f060e15cc00691eb0156006c02a9413056649940e18e1507b60ad46e9857d1c3100366e98e1d1c2a386423780b91c221b5c3bf915b0f0222643eb81c11c3e388400692f32c16349a0dcc1b91c39070623780b91c22385436b878111321f5c71096af1c3906e67108e151c32183423786650e06140430d911b1c225ae4707411f89c22eba085d55522ba564a06cc0d90142008434886870c06042c02f8713023e54cc0dc9715051e140c10384ad038e1c0c26641b9823e0d841af933b0b85047e01080a10c06042c02f80d90b4e1a441c683830e5657042c7851d023e170c6e18da51b9206b4334848f1692343a08fc05f023e1a441c6872b0d0e1c4c010970b051e030c10384ad038a071c0f9866703ee296208fc6870d221c4c01a8c93035a047a085c30f01720cbc28140d98142169c01084a70176036401a81b90482081a050c239006a08e405081c1095a081c281810b01764ca4147410b8472081c08581b90483071cb9c85c284735c54050411f87060c3c1c6848f004231cc6439001193d042e05080210d220e3402f832f0a060bf4396865c8143047c085805f065e0284281410b823e0e343488731004208e427380b70482042c6db8da52d7a0b6419b8dc882170084333810b18e63234643859b183a1c7464f410b821635a467a97391b01042e1608087092652343bc810b1a1221d4681410b810e199c01082fb10ea042c6d942fb9b425ce46df4241993236ac6e18d152e72373211cc1c7071a07142bf811f0d221cc4010871d0cd230742cc8206823f16b42cb838d0d221cc411c811f1b0236cc68b8547048231f464f4241871a1a443988239023e36041978dcd09b236cc2a385ad1462345c2cb835f06ba1bdc6e4887d0c1a0484218814d193e021c9cb91c708e5047e2d680210d221a1c1c7838d07060e4408f83331a06345438e86690e26344c3818c2e823f165c120832f094e047c624854718fe05ac01193070e0635da120c5ad00420e341c1830f08ea123c1988d7d1b56090428080210d221a1c3898c0c8483008434b8533132e0d0a11cc5ad1ae228c46df832f1b7a)) (q (ReplayFast.packedGroup 6 0x377c02f8047001a02d40d985a7027200446eb8de708ea1c0c2cf80c909c6014a064c59f0191014e08f80528367004402f8dd7016a19ac6f3411f925225f421289ae819306a463d405f802202d408f82c1008e00341638e23166614bc9d48e390b4e0ad490f8e41010e479c3bc8e290112017c55780c91c7502260dd957a80bf02d408f82c1002214bc9d482c71c460ad490f8c4500be2ccc1098089033a550c14b86dd09c6272a0cec21300ae0a1c17f826c811302d4023800d023e0b0400891e70ef2449462282c71c46017c599852f27520ad40ce8387072609a45969193245e0224027419d8426487c2f695430b7201da08fc0b5008e0034008811f0a5e0b3cb9c8480823f02d4023800d00220244120811f0c2a38ec0b580930efe456c140411f808e003404880b5002223c43c088990fc206743388abb28de047cb9c84750cfa19ac62a8c5118a60cb416c826f0cba196c39285e10bce29ec36e81b30c1622fc2de93e3040218ac37c860f16ad06ce47887810fc20cb413786710b4e1b8c36e860b0b7a1aec100893906e62f6a08fc047001a19c4a378abb016a0244478877f22b61df440c87950ef244946348e6b0b4e1b8c543872511d64b1c968804f0b7a047c0d9876d2df10676023800d016a23c43c088990ef2021c0df816b2e7239dc07590cb2ee2047c0ce854d1c524ea4731419da9ce013a0c9c14b0032483208fc0b5008e003471997391c5502f639989fc816b02d42718047001a399c05e859f1ce9042e1c383bd139502f6023800d0b4e378c7338171017a39cc0088e3f1cea19a40ce8b4918f62a4c5a7840d0572495471740bd816a011c00680111c7e378c6328c610ad2399c0b88e75017a167c2d38091158a1b5c543877f0e4a1ee48ad810916a6044c0c0957b0b22145c08586dd0611042e2a284f724ae15c42de8a570d9a25c430540bd808e378c0068e6702e202d40088e3f1cea167c2d38a931692067463d8ac5083a123c5a783e7172a1b7415c888f183102d63018569008e00342d3810b036e0584b9d80ab0de61952008c0b50ad202e433b80110c0639b2008c0b50ad20bc405a8e671bc615a405c86772afa00340b580bd1ce639d426c82412ee602ac00d8181002221843bd9513012502f605a8e670a8e378c2b482410cee02e46328c61090e0bf4a90834f001a02ac73082b502d6166c0c084d301261de441f95c2816b064c0488677017202f40f98de11bce377c2a38599016a3794306871d0cca1fbc02c8ddd2afa543c006811f120257ea05ac0b5032507ce0f98193017202f41f282f122924ab40df8e771cde006c31796d1185a39320f9c19301720244b45800d0482021c24980bd0c1a00f40b582f12292006c15696d1056a5dc404991ef0ef219940d6c8750049064e24080bd06a600d40c98677012218c4167969b05e6159a0c9c1932d1600320c9c1ad08f600d423f82c902d2064c3c0880506d25b0416741ad806a11fc16482412d1600340b491750f0222640f9862c817b092424081ad0492159c1678035008e00340b5828f05920b1c23f847b29ce02f2147c703006a05ac332860d048247ba124c6770172180a10ec08b069906b605a81ad008e0034319803509020244381859f02d618b423d82c70b8e4b220d6c0b5059d069626c8010833b2d242cf9557152504e60238167001903de0b5921b0ad903262a6804e808f06b4064968b006a03dc26d83670a8204e428080471eb503de09c968b035a03242a08367006a140401980f7257e1df440c80bb1a9614bc96c834081ef06b401a968b2cf22cca064c1ad019200d4b8b85ab027215cc07b8555043a06740b7d3290aad03de09c80c9058203dc95f8781113205ba07bc139035a03dc0d283cd058204e40d685012b4a186c16784bd1a960c120d2c3af0a02186a07bc02f058204e4319860d0cce53f42d581a50b2604e450c8248819306b4064840301ee02ec26b40f7835a13d401481390c2e15cc01a82c125421e043be88990eea206415e84dd2a6615ac268870325e64b8496c89bb051e16fc30880f70d3d0af60d68139006a4a84160878111325abc2b5428fa5421df440c87750ef220840118043097a087cb2984ab095e16f413794e10baa198c30240f581760dc2064c1ad006a06b40648573027216ac2aa819d0b864ca410e8556819304e42a681ad039215cc14780c9006a4a841608b29115a1e043be844511321e5407a816f835a00d4160813906f25abc1ba80451a5503d6280811102de186c07a87b10b490a3e09c80bb0122140405d8139035a00d430d82ce84a71c0c1d7424982424e9c613419d817615a207ac0f5033909060178023012107ce167968108fd04e609c81ad08020a7c2b180352d1614d433581f325421e043bc8899104208fc1cf8671256a196c25485d5264a160416890332a0a130a11fd7012196130ca8282d083e706b405d848082730b640d685ab0672483c103856308020a7c01a84812d1614d447882c10cd61e043bc88990fc24494193823f04ea130c16896790f9e49542af83cb07ae04e45948181099e164c2c885172af618ac9d386550b7a1b320d6c0b7035a16acb1995bb279a07cc0dc80d902fa49ba11cc029097a50c42579291093a127c12991d883e702dcb1841998046484c3c0877d0fc21dd4194924b00d902c63578712804b) (q (ReplayFast.packedGroup 6 0x23e17b80470711017e23887bf00b70464a9f40538cce183442c8329064e1354b2c404f8022000c33380350582183400292a10efe456c01191f70e061bf48fa830f00160b4c02781c9008e1694a7383512c721322027c0350186013c0bc85b31231013e09a83db030900ce01a8357248a16240fd820d0c2e011c16983db0186255a005c0030022183401a80050046021c2a384d900664a84160866723ee1e043bc91c70e121bf444c88a51c524e3c239862b2cca12640058497009e07f4b7b404fa5421e043e382c1219a013c8f1404980464334a9d82750ede01ac193880907560b8423c4033800a000c01a8011006605c495b4033806a0124019404f8ede013a019c03506f21dfc8ad8032809f20a425f404989b21834043849308e621d48e3881527ee4bfcb4d86152d1611a2008c0110a82000c0028049068e13642a385d10b9200d401180872d1614ec9fa816b0b361de43bf91c7260e20fc3dc915b2b9a1a9c0278555092611cc27c85510c2621dc422805310fe144c08c81e080a70d1c26c85830e3a03a2027c58b0aa901260088541000a00d42aa85b50b86162c2ab805d0b4e147433b81972b3a163c230935305162e142de9386802300d4001800500220b8c2dd877d0eea1e542aa8049068e011c29d816b0a0200c2024c0490572151cbb385c3035e166c29d40498b761df43ba8779107e09d42ab804309aa08b4089811b0a76011c2d6834701d2151c2cc871d28ae4c742c14011802200d4002830f0aaa013c2458f5902ea4ca42ab8049068e011ca3093788093012401a404f8aaa05bc2aa85c326a616f403b805d170a0f5c92a401185a6155400280350916008c15a808f0efe456c18780110186011c1a38049aba203a2008c48b02ea0c3c0748491157a1c1c2368347126626140239556800700d4008800500060bbc1e983cf00465a2c1d1839f0a8e166c0b58253260d000e00883cf000a0dd402383a305de479c3be88190f2a046c0b185a7047a07142c584ff0a3a45bc1cf85910b1e004c00d805b25a2140423082e50506000a008c04907a60bbc02383a300220eba024c3af000a0bbc950877f22b60e7c019c17123590046b9c839e800b001401a8569002214bc160805306a60b3cade8480801b06846a84005806605340248ddf000a059c0ad800d00be3742019c091002201246eb8de3009e3794333860d1bbe014c6f080050066124c0a887cf1bce1ca438191ad0e3a216c429889910ea18a447e849b11f505460298de10022375c6f186671baa0aec2e388671bcd013e0248ddf0022375c0298de11bc60014b058dd5057602442e38de70cd6219a024c00500a600440c38c5318ae06fc02480b704010126048818700a63994008800d009205440274049830e00440068049048206cc108824901261dfc3dc81bf00a6399471d800507b61ebc0c095ff1cd509261248163001909260c381bf060e02dc05581a10691061e002824902d60d240c3962d0019092602481b3042202442498241010e0014029801101261de41248e2d188230fc43a8e310402351c05b800c8493012412081b30422024c3be881925a20242108c011109106ce002960b030e06fc0488049036614040298011016a38f430d8e7083670014b0581bf012201240088e412cc60e92024c00500a600446308c65009239cc10081b301210806b05830723d64a3c055801b00aa499499d825907b60e740e1812f0b5a58920d9c0531cda06cc73084d3009239cc7338547002238fc05b86d7001a1de42cd883f0ce248fc66f95c483670124a818e728093399c0298e6d0c6602446a3800d0b5a14042a38005006639d42cc871d2ece301415a8a7f0e5d001604880050092014c00881b31bc637846eb8dd92e7e07ce44b915b288106ce00280490c66021c0d9802f03e608040c380928403124c02980110f021de444c88751c7a5cfc17b41f3800a012402980111c7e39b42458b811ce90016048800500a6004418392010ce22d7a0c6c307016e02ac0d0818c800b014c00881bf1cde39346f280051c8106ce0088f59166638fa0c6c6711a9d05ce9328417267504a626c972319d6175416c91a880bf401c0d080192a9100ce048805f037e04a427b8053006639cc7378de5005e0b040b980930efe456c31a958882e7061c6f2403380be06fc02980331cda151c6f18173171a5d9a0b9c03300be06fc6f181291eb20ae471794e7031a3822019c05f037e04a427b80530c1a199c0b9803303660b0405a91ef0e0639c20d9c1730c1a13dc0948d2f00be06fc0298de11baa151c26c90911bb2017c0df84f70366539c6e841b380a637842a3849301165a8c3818de682e713dc0948d2f00be06fc0c38dd502b605cc582418782e206fa09cc171006904a602f84f700a6004471e8dd71c7e39040df809104f202d62a384d90c1a021c249802f08e621d4b5191c7102a024c31384a280bf017c27b80b5059e12042b480110a5e014c1a997391196003442e91c70421032633595e2816b014c00880b50192006c9388671247e11745a3872c81930c1c33080d904b2499499d82d7231e0f6c20a923f09be138c94791eb0156237cb0d40b580a6061a02fc09100a6377c6f1803509ee19c402f85c702aa375202fcde70022375c0298de11bc61c344ed80111bae014c6f08de3006a4614094405380be) (ReplayFast.packedGroup 6 0x111c01f80348123002405d80350a0205c404780b51a8e0e8a047cd470a75018e1a58351001202ec031835b068e019601a8171272e1dfc8ad85010329018e1e9803502e2002405d835906a2140405f8345068e08cc04b84cb052a16f415a839a80bf16f40c8405b86965ce41a34053810e0b4417282e305be21d469f40518c561994200404f84a204743e087d505d50126024885d238e513c01a40498a02059c23a859f2c7257ac9d98403068e170c2da803528664d4c3bf85bd0f7204240f281130236060400285a72b8255ec2c8851700920bbc9d38669123e11545a440498e4e4a2c51c891f0c0a1b6c8c0404588d20d146a38378807f0de4b9c855480230c5c580400b807a0e7a001c0090ac603642d38009000a00d400186770066483c2c584a90a3a46c48b7858f08c24dcc36e94b9168e1caa001c003008e030c01a85a70012001427386630a6a0a7c1bf92a105821e0420088990fc211d419482d9047d002601f800b008a0d1402384690012011430a800b008a0d1416d800903fe001401a802327ea1dfc8ad8781113205ac008800305260de4197858b1c4a012438580510b7a294c305856f0a9a1b7418293eb0ad5012600280350b160a4c02485bd02420b54926916f060901269a98034808b00240058011000a00d401180030e061994a7e804505ee0a541ad82930cee0b5490b835927ea05ac2cf87810efe4c1c44c915b0a9a5bac02793b2808b000c0088005006a008c33294fd0e060024005860d008a0ad402493f502d6167c3c0877f260e22648ad854d2dd64ecc027850106cd013e2de802327ea1dfc3dc8a5308fa0a4c1cc84f5265e3512024c0470122116c14984471bfe162c2de969f0679011600180110cca1c0c3068005067600d201fc003002200d415b803500220b1cbad800b001200fc0ff8032807f169c1a24033808a139a004c00b000600443068035000a008c04392a10582199c8fa91f70f021de43be87090dfa1c0c44c87e10f8e1dd43ca862b030a00cc86590cd2a7609d42e0832705c2091c01f822b0012480c03583ab0092016c02f918d10ee20a42a4804e80934a843c087e10cce54ec13a877d0eea008c03583ab24060b0419382e10c1a226431585c10f8e432c8fb87030dfa1c243bc91f5010e11e4024880d0a9220b4027ce29097d00fe011803f02d6017c43b84fb0196026a01fc3a108f22034404803f0aba011c12b403f8f82010408b40338022000c33380350582183400292a10f0222643158779224a22943f0802323ee1c0c8fa830f001600cc031804f0b6216fc16d8213007e023c169805305b257dc15583cb00ca15340af92ba80cb06bc35940538cce1834aa88329030e191c404940e807f00d400292a10f020b0433387e1030a183444c862b0efa1dd4452802323ee1c0c37e91f5061e07240b580c300a60b64aa883290c92061c323846709aa20a439088dd0f82046401f84bf00d9014e029839880c700d418786c30d8a177c2ae84770c8e011c16c80c304ae05ac029d5f705a65b5a027c00300160c3c01a800500220b04306866723ea4a843c08779224a00cc3f08185113218ac3bf87b90efa008c8fb91c7010e03e424b85491c52013c196832904ee0b8402980cb00c61d8c01f80410f7e21ac3fe815080c7001401a80110016000c3338023058218348fb92a10efa471c3bf87b90f02226431587e1030a0c3c8fa8779224a00cc07c80870a9238a4027832d04ee0ca417080530f7a083c438880102a1014e40c87090046021c0b5805300c6033c27580cd0f7e1f0442f87ad0b9a067caa2849c80c7152424b8767041e1e643e18883023217340ef84f901f613b2029c549000e00fc031838121461584276404f806a004400292a10ef2000c30680f9010e1524714800b061e0b0433391f50f02449401987e1030a2264315877d0eea008c8fb8709238e013c0b5846708e2014c18b815b10be1dac02d8065000e15241c0816f09d901962a484970046021c035876303ba13aca684053892e0b0433392a10f021f840c2860d113218ac452802323ee1c243bc8087064e061c43d85cd09f222d403281bf00a6221c446876b03661fe20dfc49711b623743b587c1036703343b14187910a235c029404f806a021c008800525421de400180f90a9238a416086670f021f8430688990c562294027843d08820c9c32394fb110e222c3fe887102a1061616e8271064d013e07c81850ffa000c008800b006a199c3068187101e21c404891f5009e023a0d7c04729ce13220c3c00b000600443068667006a00148fa92a10ef2021c2a48e2905821df43ba802323ee1c0c8e3847906f60eac13b806b00e2001c0a8886f105a211c28a84ed09f212fa0c2c00b000600443068667006a00148fa92a10ef2021c2a48e2905821e0444c862b0efa1dd445287e1004647dc3818709238e236c443880b108a21b4029847906f60c5c1d5806b000e054428a87ff09da201c0b7c4f90b9903e6001800b061e00d400280110582183433391f525421e043bc912500662264315877f0f721df43ba88a50fc2008c8fb86fd0e121dbc41c883710ee21ac43d88dd0ffe222402982e105ba22ec0a88023010e05ac0ad832d0b9a09dc24987bf023200fc07c81de82b70c5c02f4151806a004400186670c1a47d4005808f009e024614a804705bd))))) (q (q (q (ReplayFast.packedGroup 6 0x4b60298ed1212a04b481c4151856a10dc01a404f809e0544505875113e1054639b874513dd02f64ff80bd23b904ee93780008273014c2468a8d142500d602980348263000402b825f015104aeaa78000823b014c1c39346822f3afc8298fe319c6415208ac05300020ad430a82b90582487c8354109a4ca000207dc0530c2a3e8483690631d9241ac82d81f716cd03e646680f90e921cf43ab8be481f303e43a28751186103e65f0873717c503d602984332a9610d2077c00101465522076c0530f6d03a6029976881b7014c7f887d71d55035600082c1272e1dfc3dc87810fc222643bc8493010e136489d866701d615443f885bf0b8a421c2a7846b153d003e892800f2b95014eb458052819f403c25e9018819b43c425e90dc80a719dc02940cb8cc20002061cbd3234e09ec55240b9831e0002029c0010172180c00080b900a60bc48a480ab00360154af482b28183412c7f0859d20a102fe7ca8000816b149c00040a1800206dc9d3819322f1025e611809717f61cec5fb40978e6a1d1c5fc409591de28ac04a87510e922f6a04aca2b17ba1d5c6154091804618fa047c3ff14b10236000928d0dbd02164918905122d014e33b800101724abc00080b900c6014c1f280010172036417a8085071619fc34586c91c4a29044dc4085873a0a2c89a40658002169c0dc4063800201540d880a680bf136406a922a80b7103c6784053800202e417c81b50155014600080470a1e05e42d380530166000405c805080a724ac91e960325ea2682028c0390b4e0364023850f02f2014471a805b09ee16a45a3805f0d762a444e7805312e229b40ee90131d6e08cc817405f8dba1b6c278826080b714f42a280d70dba0982028c001000a169c9d480470a1e05e4028923d25ea580c029894704ea1852029d05126a63b22028ca290c2a09d482d8fed25564142027c9ff13fa1ce44f4404b808e05e4024c001008e0584b73927a808b2ad459b81d113c100fe1698076806b51f428d40338002011c9d490188043000405b8d2a80172e44000400985820c32001c9c90396075c0ec81db13ad0006004829f006a00040058003000a011c004837f27ce54cc254400b8002011c004837f04e6081c030800b0b4e00d42b181630ce21b8ca008033158a14d48f3840105821e043f0867d05b2196c32e85e70bc21c949c8853f09ee08cc92b82d10b7a08c2004c001001200d401f80450cc60084338867705de15040748555008e14ec09c94330efe1ee408493b70aae135424a85a716a6060408a811d0226456c3be87950f022144452859f08ea16d401580870a0204ec088816d0806133c24583db0b26052c48f871b018a10e4325875f01de09540424045807e03a401f800900020114a008540808b00fc00080470a7600042d38049006500fe01a8009027201141bc8501046600fc33881ff075e0b6c075803705324d4cb419770807f002409c8035000201141bc850104660b6c14c8037007e011c301940126a604ec2de856b0c1602547244045807e00d400480012e720114a008366808b00d401f81390a024daa01fc0350012000402384470a0211a430d940108b5002600080030ce2001402385a72a661c5401980350b1614040b89433060a155c06d833c800300242aa8001001204e41a88035005607bc0464009800200d4025804f000a02ec04780350002002401f804b009e001402881710a0202ec2a3808700a6011409585990c36214cbb383410c3e562a029c1710a8e19d4273859700be2e1a028c04f000a02ec0258001017e00d401785010c7e023c032845a809f00040258547006a00fc28093290c9a155c3818304809700d401f800106c6012c9948004809700d400081710a02002405d8347068a08cc02595790529012e1ad805b06b100fe01f80090cea234c0508baa807f00242f588d3014219c4a0f85e525d2065c02580c309ce19646d4852d05ce1cb456d8600800300240508273007e17ac0cb85631f36012c29a941f000a00d400091bf2541012e2f28c290bd6065ca0f86710b5a4ad46d4948b05ce049c36e85792285000689880190bca44cc338834b06fe0004a5b96b30cb100fe254829f0696002431980a1007e001405d80350ac6013c90c840106fe1674025404f800a00d405d86710c66165c200804b017e04c2025c37f02c60894282853511e20b0423a866b0f021df43bf87e100961ee433e832d03d20794224804e807f158c338834b09a600d425e858b0a6a4a841608779049e4294410826f0b7a0f72004c06300120a7c005839f006a00fc29a805109524f9c25e804306fe16b42b192a105821de4a3896fb104213dc089931b286101462528535053e00d4043800b073e136424982250a0a158c950860d0cce0b043c087790fe222643f088a50aa2153c89d81850b8a16fc43b88870bba191438e8400807f00d4005839f0ac65a2c1bf86770236058c8f387810efe226445287b9007e0b4414984010b3a172c14d81e909860b64891403f8c1a171c16380508013018c0048061007e014c07a8447006a00241bc837509b2151c04385550c1a59a43328a1910a60b1c07695ab08f9014e01a8171001202fc2a380bb00a600dc1488ee50106044c06082b52ece16641054053801202ec0b885010926151c02982330a76166c161403f80c6002405d809106ce) (ReplayFast.packedGroup 6 0xc240ac8111057a060406480bf04a606bc12b811b0a0208a209ac0c9041e0a040d385c702b502fe184805f034a1c0c14488612de6096205cc30902220bc40ac80c901da058c04c823d034209648c48252816b044415e82f1167a02e4469830302de03641ed83e7026a0b5c134805905fe0bd4290839d0dba062c05a80bf12ce255c484895d12d612e41d9418b82220b5c181826901b2016417f88d305ea14841ce86dd057a0bc459e830902de02e4a1a8ad5084a27120b7c159006a0714248835d12d10566088805905fe0b5c89881ef01b20af417a9547021a1f2c46982f10a321b741848b3d06b212440b780f903c20c5c0f68159155505be08880d905ae07bc15e82f5021a1f2c469851906b212442d6835d1f6504ae0df80aa81cb4fdc3bf915b0ef2021c072958a82230444095816f01920954023823d27ce08fa0b7c111037904ae08881bd0612032425e8111047e4f9c11e80b71a5609e4120860d0b961c74095830a82af2cf4ab180aa825702dc2b980c9132604ac98a8b3d184e07fa095c15703164caa088c1110192140409581b702ce09840b793f70efe456c9d983088257032499492ab02d904460648047022206ec9948186822302dc0648111097a16b409589888223151c064811102dd06ce0b880ec82230444095c5990611032610880c9044a06cc09591250192011c1248181033e544410541b3842a02ac0f480c90b4e12540238249042a083426a8273061206e4306821d0415032612880c9049208c42a382150256449412380d90366082c96e81810156029c02a85ad02fa04ea0d9c251010e032412482310a8e08540958317032a016405581b304e638a40f4820c819308c412880c904060012064c283030204ac41f8309034a0324106420382d64fdc3bf915b040609ca112c2f10365085613982150c1a18cc12880b7049202cc00293f70efe456c3c08851113205ac043812b104208941158307036638a402184d52b16152c2a4854d0462169c10583050682142c38d84b10bae0c2405093a70b3e4ecc38186652dd62ea43ae86ab08760f52183c27304a202dc12480b3000a4fdc3bf915b02d60bc41018230842b083410a82d503650856106867104e6094405b8249016600149fb877f22b604ac4108043042a08c42d383092cd216dc262820b060a142c25885d505b707a432d421582d6080e8d6830882571de40958249042a02cc101421586120854095824910a609cc2db820b00ca08c40b391ac842b04ac12487790192080e00293f704a104ae429824701b2011c05b85ad04620b6c095834d04e604bc184821504050b6e1848273041a02ec0028047046216b405b88e110a61de44488599235a1c0c38e96af0cca1d741fd846506160944000836682571de412880c9000a008c9fb8249032a082c0af8273012604ac183413f800a03260f482da80a704fc588400da542458c064400b80a6002a000c00d000106e60dc800084030004029820086eb2abc000419d833a0002094c129000102260448000826704cc000418d8002014c0c6415582aa00020b9c173000109fe13f80008133014c04c4373adde00021b8c85500010db602991ae86d3014c939436780a6499a1b1d0bb00010d868e0800086bf12ec000435d80a63d721add08700010d667cb800086a74cec0004351a3d200021a7cabb00010d3685480008697014c5564347ac1600021a2ca7f000101e602980788687014c2044341ae76000219fd19300010cf693880008677014c1dc433980a6258a19bc8df00010cce36f8000866317bc000432f80a624e2196c0530d410a260298288862f401c000430f9fde0002186c0531c690c2e02987a08613014c30a430780a64c22182d6f90001040e081800086075c8c00042ffae52000217ec61d00010bee9c6800085f30db400042f5a95e0002179d65d00010bc69d4800085df47ac000416182c20002173d30f00010b96946800085c7493c00042e1a37a000216fd5d700010b76906800085b7489c00042d7a82a000216ad50300010b46aa18000859f014caab42c980a652d2161d42100010af646780008547014c900429fa51e000214ad23f00010a4e0299252852349ec000428f8f5e0002145d1e500010a0e9208000836b06d4000428180a64282056c0ad0001015e02b800080ab0154000427b80a63b5213cc053212909ce029908284c3014c846425980a63fe212bc05321350956029909284a7014c7fb425180a63b32124c0531fe1091e0298d328483014c84b423f80a63b4211ec0531fe908ce029909c8463014c840422b80a634b2112c0531a610846029907e841f014c7fd420d80a64212105c0531f49081e0298faa83ff014c7d341fd80a63e720fdc0531d2507de185800083df0bfc00041e9860e00020f0c0530919075e029848e8397014c24441c580a60b5a0dfc303000106f602990888377014c84541b780a63fca0d9c05320f906c602982a2816702cc000404d809a00020d7c053207506ae0299038834f014c81f41a180a63f7a057c0af000102de05b8000815702ac00040a7814e0002054c0a90001067e0db8000832f06f40004195834200020c9c1a7000106460dd8000831f06ac00040a3814600020c3c0531da506160298ed682df014c767416d80a63a9a02cc0590001056e029903f1dae425c163816b0ce5)) (q (ReplayFast.packedGroup 6 0x1dec40b92131d663aac310849e80df0c840db86251775010616c826f17ce2edc565843f03aa02fc532804117e601bc1fe87d7036e036c06f8ea91d5e539c31392550aca1acc1e580fc80df299405f83270fba1dec40b92131d5658d4757404194ca02fc16c826f00f2010459f8327054e1f243ee87df174a2e4c3bd877506ae0fa41d0921300de11e463a971a808302fc15a87d701be28bc1098ea90562539c20c86b3234229e2013c4e109c602cc05b808d17ce2edc5b9802700f20104189830880832cfc02081db03aa29e41448aca80832cfc3e48b9307420d5403c8b73087a09bc53280f317e21b0475b92130efa1dd40378041117a559a079cb7304de17e44cf865b06062fbc5fa864320363ad4127901080f31d5c3a28bf1133e2fd2013cbb716e610f45f38bf3004e2fc41e285f90cb60c0c5f781110d8a096c1898b3f00f2071403e816f082a29e40ed85652046402c81082851fc901e65f98261176e086c11a8b9316fa0d541d0863d0fca1f9c8c6880b01e60dec08c94cb13e9009e5f98be704c22dcc5db86d10d3a09b41898b3f046e01e412e8263049a2dcc1898b3f075a1b4421e82870c021b540e285bd117a22fc463816f14860f9c3e987e7102210545c9836b08f20bac0138a7880f31b445f98bb7047201f403c83b704cd08e610d823523462e4a046c26f09c2138c05980b705062ec45b4828d17721d4c046826d17760c5411b86210cce2ecc2f9865b060603a4875824f21f908de87491071e1a039e2b09470811b13841418bb1016e02cc271828d17721d4c5b48237176a17cc5d9808d166e0c54311866f2dea22a2046c283016e02cc27184e117620a345dc8b690ea608dc5da82630f922e3c04680e707ce10b41d38a690436038403c89e681cf1c5c151408d850602dc05984e309c22ec41468bb90f922e3c3a98b69046e2ed413186870d061adc5d682990bda039c0e2800b052e08e404640e7885a039a14cc2830f922e3c170828901cf039c53442378baa18e412d830302220c5459b87c9171e4ec445e88852aea176c5d985af046e5932146cb690bf2196c5da863904b60a345dd899f177a0a64aba85fd17650a66225888d0fb20baa146c5f90606044418a8b37176a18e4146821b046a08dc5c78bb30d5a18842ca428d878a071403e85fd02de2ecc20a83db0c4229a48cb902c8507138427180b3016e0a0c5b6828d0cb60c0c5b8811106422c8414c83c5053a071403e85fd02de2dbc20b841516ee291c31081db0aca408214ec32116421d64137821b046a08dc5b18b6f07421ab42d8829d08b20dac31086670fca1fac3f38b77110a235c43c880b133e46dc2ec85cd16f20df4127940f0e46166c780429d87ce0fa41fc8b6516ee1abc38b4299860604441908b210f0a180491e830d0af10a36270828316da1d6405b82630bf22dd41848321051a01e44f181dd1d6e25cc809428d86120c84590821b046a2d8c8d183a716ee0f9c2484289828210b48ff829c85071384059831b02220c0c2fc830904e71d64530426d812a0c22133cb7d176e2dcc4fa8bf317e2077445b401195d6099c0088bb684cf0c6418d8af284c32b4c3ac874d1775096657b8751162d09467fe89f8849307b4167424785ae194c181423d80c60a7c1ce408d8cbe023211cc3e1037508a60888f0d21d243ec992906a81db03b40b8823c83ff067c0ff407f806e02cc114807e8363013405980a8821b01fc336800480c3084c16980a3021a0aacafb835907ae148c0e1403980c200e203ec0610361001603e800480ff01fc002407b80f60012041c083000908c6150800484570a3400242298532001205dc0bb000902ce0598004806f00dc00240af815e0012026c04d00090896992823881cb05ac0724199833202d210ed66d0d99080606c82008273072409c4215a0ca0442108c6b11395083e1b8817e818741dc061420d82ea3a52105c3850791042e1e0810a8407491c12041ff808e560a0a7c14f247506f657880c8837707a415140a1814246aa0dbc83b04b106ce02a8266834b02dcabe418b80ae09b203ec04d00f901fe026807e80f7013403d416f83de53ba0adc1e9055d05664698d9e81df0424205835281bf05b475982bb1d49037622a80d7877a075a068c0bf27ee1dfc8ad8779107e1e0444c816b02220bd4290851905e20c0c2f185e90a16016489888d301b2034406e82572e020adc1858359035d034614091ad046502fe05a80b7022203240b680bf061603440ba939705e21dfc129915b157a0c22068c0b5016e08f205fc111016a02dc02c9131041e03240b682590c1a02fc359823d2e8213641788252817f02d405b811100b244c410782590c1a02fc05a80b702220164898820f019205b40438493029a4e5c11e82f10ef24e3c12940bf816a02dc06c811105ea0c0c2f483db0bc605b446980c909e602fc07780d1047a0d642809403034102fe05a80b702da0324afb94f503420ad42e391bb047902e60b1833a816b04441b08111016a16b402c82ff11a6036416b830304d2049c18b82f50a420e741788159057a018406b8039003e1b741528309167a15146ab80f915aa120c01a40b582b20c2409a80b5056a032405c8279035608f411f860d0cca037a05cc11105e206cc05f40b582220bc40ac8309016a02e409a80bf04f206ac163823e817f) (q (ReplayFast.packedGroup 6 0x5b6c05b80211df20af40c0943c807f01dc1af80b701b23bd402c82bd05ae0b5417f83171dfa064c0f7813b1e0a3c1c74e854d0b5a069409386dd04fe151427b8d2f1d8600fc17b815d212101de01084bd005201dc7838f011e16088c7874077897a01dc0458eff191202dc2d681571e061c7447d8bed01d626b407340eb8aa615d474d81951599039e05b85ad1046227ca18829b0a160b647d880e6811712f405b84930a8e16b40d2866302ae4b140758f0d0216046404588f71d4615ec0ca88f28233183425e84930231042e26a88fb135a4ffc44f812114fa4a6a075c4bd094a08a41428ec880ef12f477e8f05191e0a14761802500ee12f49c4889480ef02dc04680d92e7e5abcb7582f7056a16f41a2807705cd00ce75980eb1d6a002c75880331d5a12f424980bf0cce1834757810b11f204669c7963682173ad475884e309be3adc0ab92c481d73acc0198ead097a02fc7578eb70cd61c0c0758ea501be4c32075c00b0ce20552019c2d51d66002c75880bf1d6a1364333860d060617540198ea52bce22444278f9080673ad418185e30bd20bd4759800b1d6231dc05f80d90a3214841ac8ea90c1a199c75781f324f1002e00586e3008e03ac359803305e23ab475a8eb3026e0462075c5a7001606e40058161033e02ac15382fd00360422019c0330b4e002c0dc85a7001603ac30140338dc6002e2d38033008e002c1788eac801712f4023810b0d6600cc05f8eb322aa3a9408c81371d6a19c41a3800a826f12f430684d5142104660238eae8217011c0198c77017e03641828341033e0bc404485171d5a12f42718eb30022455422a832d1d4a092c30586090b9e59b488b872502160cca019c047006604dc25e8118826f011c05f87d7039a1df43ba81368067011c05f81cd0efa1dfc8ad87750f0222643eb8137017e12f401980470fae0bc40b88141099e4b8480e414185e2011c3eb8695203904de2718047002251c485284f70b7a5724095c6dd065a0db42c9411985e24052075c2f10ce2011c05f87d7039a1e0444c8573020a51c485286ab266613f41a481791a0a34048119021204a03ac53b85bf0df24e942d14105897a033c80a901b2d5e4072073c08d01565af4145408d80ae07bc0544081851604ac1734079842e062a038c383071a075a037c339077e2c1a022c04d016606c401b810d014d010602c8316804f477c0a2401189c2138c05980b7004e010405f8011014601e4038806f01022bcc561831f166e01141538a69173e051c09b408186460c8456f8ab3008a0a9c5118147026e2bb2038cafd06462ec2037c0b700f202cc02080bf00de138c01380110146020413b832304ea2cdc5dd807114d2159480590211d5e1884852407180e22b0a040c0b7160602048108eb301ce403a03cc4e3004e02cc02080bf0022028c27080b717ce2edc5808acb07520c7413a8b3f00f22fcc08c808d14f2050451a880d020a23041d88bf082830a9c4964105901a1fa431e89a3172502362b2902480f32cfc5658045054e29e40a381371749010601384e109c602cc0208be7176e07540ee81db159627d453c80a300222dcc088843d05ea14c45f8826d0eae0504a058ba507ee2e4a020c02709c2138c05b804100f202340088105014604641138323063e2ec411b8bba820b0044051822706460c7c5d88ac3166e073c0228a6880f3138c270804100f2309411a859f04f101e6020821b0165010601384e109c602cc05b807902220bd408280410a62093c1844105816e02cc27184e1004e01e404680a30cba0c243328c250b3e0902046c0b302220bd427084e3011a1634230810502320c22082c0b302221bbc16a8730811b02cc088830305ea234c06c84e109c60b84020826908be04141ce83c704da46c452f40798022028c1138277064609d418f8bb115862cdc0e78a69008a2eec038c2a702fe2e7c1f38427088a2e3c354836b0fca1fecb8491d2808b10b40bf4041808206244ec81d513e50106089818903ba0744564402780f202dc05984e309c2009c051804104de12440468239049a011408980710ee61dec12790e9220e3c3401493f4849f09cc5d18bb0849b08e40468079004e09bc27084e3016602dc81781b71d66403c1f7824f08be00cc9ea423980f21244059802704be0f1405887cf00f908d623a8c250e822ef2046c079016e02cc27184e1004e028c020826f01e608d42fc899f06061964088866b011908d613780b70166138c2708027014601040798079092201141e1823502220c2418189cd07dd08d6059811300e21dcc40b877b01e6138433592a1011a3bc46508c9f291600a424e810515d103ce05980b7017e19ac33390131d6e03f4160824e808b000c0c4842d04e60114190830880f302cc01384e309c2046403c80b701460104079821ba1d24eac883411984c223d2079c26f03d202361848667016603a41b490eb0582484c852824f0efe188487e915b05e2595c01240798166009c05b84e309c2028c020826f05b201e40468beb0eb202fc817866701e503f681882d5203903ce0f4903081b70edc11a807c811b02dc059826f004e0b6427184e10146010403c80bf00de1d3c8178081816602fc05b86210cce020490987690efa40443ba82d525224022040c0b3016e3aac75a808105aa3ab203cc0bf00de29941928bbb0fba) (ReplayFast.packedGroup 6 0x24c200ac07500ce105c2168423008207040e880152d9a22bc0cd80190152143c03180d90dba04ea00ac1c103a200546ab84df138a17fc0528103078e2c1a052c0850a7a066c4c185f50605005606c804d0362029c17f810d002a066c0a496cd137a5b542ff808280eb124403a804103c205940bf8133013f169c5c14075808207840b2817f0349015e5848fff24be4082020c5ad00ea015c24880410371015e03a806d0b5a011c03380010a0e02940e0842d00ae24d43a2892880af03642d68209040a063c3e686c9024e015c05482d909ce198c097806d019202ec53a8193013d029603a85ad0002011c06c81ef01f202540ab81eb048e04bc0be80a50a8507be03a85ad008e1b240dc810f8402055a03ac06d017616b403380d90662043c03a84830846102c16f850703d62aac364833702620c3c0f8808483d7011c36581ea80eb043c19885ad0396124414983c1032a010403a806d0a0e285a020c0470082055a087c3310b5a011c033842103da07e40e582bd014e0f04009801b021d07ae1a6815683cf076c4c241dd948a254c191898483b729143a78735130d074633f86890e25073623081f7015504ce0ab918f02650706a948c0f015506f60de81c1180a1ce460141c18e8a1d4460841bd978a2f0c39b8bbe837306e44c389850e6e25f20dcc1b9138e1d444d841b98e721d144d741a5926a248439c8932833705344d3409f80da011c06c8c811dd60d3438e8eee80b7029c00c805a80cf06944b5806712b21d0c3a2873f12ca25844b385ff0a72027a033c0670196022c0cd41a580ce06e40d28958837306e44b284df12c21d5c3a881bc837306e44ac87550e9e06f64b3899f12d106e603381a581ba032c0cdc3bf013f24244a4895b00d2020a033c0d9008e01b4064806712d61b2c8c7815705860d349ea8969214e120c2178959076e0eec3a5819a80cf01b402385ad12c21d04033896521b219c438e90dc80cf01b402387410e7a16644b289670ce217fc2fa80bb013e256c871894906063bac03381e721a1068e0248179027224841f380cb01160ed41e08917123a467c49841a18212006c177413382660bba0ccc047041d064e0118b38831b17e42f894a8831748a4056418987160e5c0eb417782ee023c3a88745185d05de0478bdf0e6e2f720b0c88f1735057639b8bb082ab03240de8eed057241320a3c5e3060505162f682110ba618120a0c3e7016a022c06583c10836108c483890f1216244413a96c2827b02d418e890d07820ed4487919f121504de16381a082331f5c06f410b845608c41ce401f8072007a07dc9e913f20c8c4ef40e78e8e27ea06bc913121e1ccc488403380663aaa065c33103ad022e19880d680db022c05d806d016e011c06c90ff1b4e00840d2910502ae441c38e8993097a43bc02c830300ba0bfc2fb812712aa01a4489408b839202ec05f80290b5a01b405b80d90116016446982bd05ae0c0c17a84e70a420bfc18b80cb05b209a44978663048e049c0738209029a4e5c3be8795016e16b4104814d008e03342fb85f502ae13dc10589c506ca52247ed40e788ca120c106848a8117008404580bb00da43e425e93330195022e05d85ad00da02dc023815701964ccc25e90fb038243d2036c0cb00da011c07380410115039e05d81c9017e4a843c088990ef20b040438047092621d4073408b80da022c06580bb039202fc95085ad016e14040b8861b2652139c3318f8b01b243f417c81208117022c065c1c9007e02ea045c06d011603ec08585c7062e0134950877f22b61de405b819501560b6401d80190582021c02384930b5a00840d2866306a206640a6817709363e2c06582f682170b048dd806c81f701b404582c12376171c036808b016e042c0c080a7009a4a843bf915b01560b6401d82bd058200bc02385ad004206943318199093612f407d88cb20a9042e036808b058200bc04380470926046404987810ef21dfc44c915b021601b404582c102325b8427b80b70b5a139c33181a30dee15844d0893d135207ac85e411982e201b2085c5c70042032c83380e7ad5e0092065c875235a41b2045c0b7016a02ea036c0bb039200fc0e480bb017e02dc02392a105821e043bc87e1114a2084065806d0b5a069401089890cc625b4ab1832913261d140129109011615dca1890f280db072405d80bf0582032ca3884f725421df43ba8029016e0b6405480ab0076015c0368113019b03642d682e90a8a1b7414540cb817602dc02380d9097a0bcc06582d905ae02a405580130036015c0c785ad0516049c76c40cb817612f40e480bf25421e0445287e111320b0402380cb004a0084876866b0606440419485d51aa6183439c86468197072405f808b21e6008414d80cc811702dc02380d900b20af416a82f506060bfc59e808d2a8e1754821910906d216b436e832908ca271201fc0bf001600fc0194077837e063c0554041816e032c100818c807f00fc03b80b7092606940108663011601047808eff1de6183402c82d706060c5c16c85d52b2e3a6a045c0b71e1e3bec786860d00b20b5c181831705b21754acb8ea2808300fc2a38021016e055c2d680770b32039c04580eb1df2010475040eb8e0616642a3849309b24b1438e860d11fe4fc2073cf0b1dee0b5c181813d05e9022e01f8599004202dc0ab85ad00ee)))) (q (q (ReplayFast.packedGroup 6 0x40e2801f014604040e183db00f5007e19f833300aa03fc152801e811f01dc39786db000202cc03a80b700ee004c0138053003201a40278531078e17ec29b80d90d9217d410c819d073a015408080ad011e1f3c0698698811f56b40bf8165265a0a9c1f640778002138c03b408d84260b4c168408b978e2f2439b8bca810b000405b80b3019e3f947f08feb01d63f9a03dc07b20c23f9404e905c80f701ec2cc859f1fcd01ee5ea8bcf16d62f5c5d08bcd0d4e1bec99c4077837e0e4c03a8001016e01dc8c78461246e0a8c147925505c2051203bc1bf070a0e4c14a802703c20db4227950505c248dc0a24027804e05da03ac4e10001019612c8b0a80bf43bc25e90da8093000405980b7019e11d425e90ef1dee167c024405b800202cc16a811080930194851950115e900d6816910b21ce351c78540278cc6253c047401980322eec0ae8bbc803300645f5874517f5006639c8122802b280c5f98069162d004e1e081d68003005400980350032012415a81a10002009c0bc850f00be01d402682ff01ea4e9c02d4075802a004c01380b5001611d40d1405f802a0ad40d080010026009c0ab805b951602940d24019811a005415a81a1002600d4a7a83db06ea06fc0ab82b1002a004c01a83e70002009c00d8017014e016c00c80cb014a0efc03d80b502320b2c08d813c80330054000801302a218ec00c405b80c6022c0a883b7200619fc1bb404980260212013c06d02a9004e0138013002a0ad406c808d00ee0124364805b05ce0f141214049802a0ad4109805f000203c40098015056a0124a118343245e005415a80130092508c926821300be009c036800103660cd4640841d29ce0d245454049802a0ad4109805f0092009e0098015056a00040138075002e017c07880cb0116264203ac0270026005415a80010426017c122808b01e1009e0098015056a000406c86c9014a009c109805f048a17fc02280750169009e0528017006e02d40008015056a017c013807583ce0c8452240278002137c0dc4013802a0ad4000821300be004c0138037047602d408185fb01e1016e36483bb05cd009e00a82b5004e004c109805f0002036400c86c92856011408180b4804f004c00a82b50426017c00085fd01e1004e046801501b20cc4009802701160ef403682e7019232041608d78804f0cc400a82b5042648b41da86370396032c20e94e700b5004e00a82b50426017c0468001002600dc11d802707820efc165898f00d2035a02fc1a1274e0ac2024c0a7000201b418b81f503da141c5554027814e0cc406c80cb03ea07c448d82e6803303c4000c01900be000401380d9006631dc022402781b2005415a808d00be084c03a81a10032009c0244075872a0e5c1c282d10921009e013849100c6023400a82b500be03643e781d106de1c4a013c015056a11d402f800102721f3c0bc850f1242022c4ce92a90485006600a82b500021bdc03a80b505821f5c04c809f00ca167c67081810a8e153405380ab003206840df849122f2009cae08fd2813f000400a8075016a1f5c0b1849100ea02d404c8001272e1e043f08015056a06843eb847500be1f3c04f922f04061c4c16c86690d6a1ae4b64832a8133005403a80b50582026486d409f8832103c4904099802a01d405a80010fae11d416086f70b3e05ac670854721c2068c05a408181b2011203ac05f01b20744022406582d6038c9cb405f80021bdc00a808100be02d416087d708ea00d40aa935500ca05ac2cf818119c2047c15e85470b4e0852032c0150fae05549aa86d702d6038a02fc081002a0ad40d08001009a029c0208181010a027c03a805f00ca04dc0db4065802a167c03282c7287a07f2032c9c3040d017e00a82b5034200040408041009a029c0c08085013e01d437b8065013202e402f81af058e095a02fc01500be069c16382808133026412980ed00bd027e00a82b90fae058c23a939712421dfc0bc87b900ca57fc5a9905c810b055400a4081802a055400a82b5034201249aa8015056a068402480811d8e0aec785408180020204019859f002a0ad40d080490cd2355c28089948103000400a80810b3e037a040c0010082005415a81a100921bdc06f847524fe059c02680a70302005402f8ec305763c12024c0010dee032405a818502da08fc026859f014e02e40c0805f287a061c02481fa80eb00f412040018b5a12440008075070e04bc0be8d57019901d60e880d9011a020202dc0d900da16b405d850712360cdc09880848003065402d800080cf2c7459240418196022c1df8082802b027c03a80150d96043a00ac0a9002a010407880cb01160efc041801501520104078808b0596032c1df807500ce263c0348141122502a600a806700ea010436480a50dba036c05481a5082a05e409381b5037e118a093c17900c60364046839c81b71b74364809f0082036428780db02ae073411e40db8082143c03180a50d92005406c81b90a72036c026808305fe042a06dc06700ea01042878063029a1b7405286c9002a0364093813101b60b941ce843108ae02aa093c0b50082029400a81b909be040e0ed81dc81531b2404f810f00e902961e080ca813f005403380410b4e0664148850f013e24a406583c11551005603380750082108c21680150b4e0a44287892112521d143ab8935133e) (ReplayFast.packedGroup 6 0x4c00080d9016e047419c83588027005400f8012802b004c02d81e9002a000405b801300aa00344cf8671002e037401a93d5003213845ad401988320b8c0bc4017802619c40068015002e108c2154017943a10b420c815a802b003400a8417000202dc0098173003a066a00ac001016e004c0ad83db0a1d004e00080b300ae0034b018015004e000405b801b01b2005c03a84e30c0a59c400c80b10de2004c01c816f0bd900e6006967101621bc4b0186050bd20bd429086dd007204ec1a282b3085a00740cd8a1c8073016436e8c428027047401c8013028a11441704019800202dc06480bf026a00642cf80d104f603ac0c34049800202dc0bc850f0f99005e00680150036005cb0182f100ae0e1c2f68ee2803707440064017801a005c20b80d9004e006c027813b0565006e00b80d90036085c17d82a50159005e06c8027002a0034024801d002e580c027805300ae181c00b801d04d609941b1839c80af3fa40064053801a0004058868d05e2138c1358604809f169c0c8859280930034024929f0161012600680150002138cb384027801a1bbc9d39763246e000400691ab008e45e41ca838d070a0b7402c81110dde5d8c50d80a1002a009c216926b133e0fcc583850f144e165c2a24027801a45e41c991ab05ba1b2c1ca838d070a006c1684015801a00548d5917905ba0e4c1c2807d0099006603780c8802b00540008019078a009c2fb84e107dd009e00696030002138c300401980aa01f412e825f001a0ab420b82b2802b0ef400a811d00fa015200ac00d081e108c1de8001015e01f412e825f0555003600080b7001a062408e81e1002a0ef419c807100aa023403e400d800202dc05980d9002a09bc27084e30022025401386c90bfa17e418181110092013c335801900a611d45ee8bd117b2073c0ec8627158e27ac00684610202092c0f14053a02a12f48054019800202cc00a84e109c602542fc8303022202dc0088049009e19ac0a68019169200cc36385b2809f033c029816b00bd012600080b3002a138427180950bf20c0c088801104de012402780531dc2017a027c0010166005427084e3012a17e4181811104de004402484750bfa00640d4866b17ba2f64313800d06023ba2024c0010166044405b80330fae033c90980f30f02542444c82d90cb6041480596af2021006600a826f0002006405b817b02a61384271804905920d2c0798057154d012600a8a6b14e61d243a68a710bfe29ba00cc00109c2006201ac393070a01f200cc0190682005400084e303fe02549d385f905b5006600c8035002a000402484e30129012606c918f0d960f142fc85ff00920b94ac140498726097c32d872e806b005407c85ff004d006605b8000802b000405b8015003201d40248094802b005401a804f2b81005602480550032000422a832f09c20054032806700e601a460a407380322c3c3a38b0c80cf039c4fe4015803201dc00a87530e9a2c6c0348a06802b006403b80150e922c540348a0080cb09445f34035809e078401a833d003603ba011d3f70efa2064048802309f24c94072821e806b119402780550032587401a80c9022202fc17082d900ca053403381850482351c11940678192124c05f80730b3e01e403380d104f501e605f822f030d01ce064823f04f209549cb9447053501be0d582790b8e04b2033c7030c1a1c7426c829b0a8e240cb1740658172030a01ac0650cd619a401a4065ac3a00040278055003201e4272806700e60194034806f00f6282c3a48a0880f71cdc39e8a0680df01bc02a407380aa09d413b800109ca07841f3833915a2149403480bd077e01cc1978107089e0b34188808500f605846104085983e223c5cc407b83c20f9c39986e1172e2d445d386a906d60b3c3f28a950ff60f4203cc04f00aa0064b0e81d30002025c0348125077e0cbc13e844f031501560598000809f0004051804f036100d601a910480a73bb425e8ef6809f01d41b683bf0032013c029806900aa012403bca210e9a1d245f8406580ca1cdc3a48bf880cb2fdc39e8bfa80ab0db41df805300d22fac1b683bf00a601a45f4874706da0ed41df80530002028c0248b9516fe08845a7824901c20bb2029c00100a627f44fd874709c627e2029c00100a6281c3a984e31405014e000874d0e92138c500404f8032019c229836d077e0ce4027819f0e5a2d1c2a2404f8a8616340e1403987820db200cc075000202dc00c812b009e19c40278039067a006c0848055051e07a400080b300320bc408880b701b21b2432d834f067e0eec0c681c507b610542878a1c809f01d40248027274e006406c808902de1b2436e839d02760acc00d82dc8093138c000403980320bc403a80010146065c01c84e3004e1cac9d3868d23fe05bc0a240398032064400080a301b219c436e8cdc803301d400080b70166036403b80130032007c8c784e3002206ec147815b24aa05bc15a805b0dba0b54bb69547020214f427b803900ca19ac067804921b63bb467190e0807301a413a80fb022e12f4060401f8ce20a5200cc001016e01dc009807501660364364872f004e014c00c8069009e0f1c29885370bf60bd40de811104ea023c2fa86db010a11d404584e9003e01e419f833301fe00e4a4782a902960ddc21783eb02f641e203cc0a3020201e41ce401f8e5e)) (q (ReplayFast.packedGroup 6 0xcc00d8001010e4a842498ce4801b001c00687b50ef64a84008400d8076001c15d82bf058201740a382f50a321484469800d00e600ba01dc03b00230bc401c8011001500ee178803b004a001c950816b0f021f8402782d905c20604037859b007100ee16a807905e200e403e802580c601b403f82f3000e009c01d806700d6051c16a92a105820c0c17a80690f021dfc2f486670fc21ee4038804f004a0b6416b82e100c200340b4811b00e901fe031806d00ce018c9f3806a80fb166c0014047a556011a03dd1630095000600080fc80c303640304079800203a2001c003045d01de06c821c80eb000c1ad407381b20d62038c0032a7501be00181e480d70004781406980024422033c0012049019600090d680c7000486f405f8002361202dc00303bd015e00090ea80ab00047d0405380023f02028c0011f91013e00183288097000c192404980024072023c0011df50116000905a80770004879403180020562017c0011d9100a60009050804b0004831402380062482005c0011de100260008ca0800f002c0008029094a0444004806d000e441c6e38dcb205e008c012400b8002001c01484a50222002425e804300da169c00591070dae05ac3bc877d116a20843ba881909ee26ec94b82248053000487d802900020bc40124029800200240368007220e351c8174009800243a2003c0011e19000e00080d90012000c0038029009a02cc6508f0300560bf4786804500a2171c764402b80023c0c65080b3009a029c0d880d9004a57ac42b8819021a00dc76492d11e1900a60008009000e000c0148f0325560bc477d4029800200240018007004a004600083091e063c3489f92ab0b36216c4298efb114a20fc16a81291e1d001e0008003001200440128029289e1dfc8ad877d0f2a1de48928781113200ac003804d01660bf4000830901b223ac7ee8ce91fb601148658fa0800f00040018009061200440128029289e1df43ca877502d600bc233846b08e2140408d800701360c749e5402b8002000c004830900220094014846708d611c408a813f000f0004184944f0efa1e543ba816b005e466c28091bb02364f9c018809b12be001c06386ad00d60dac13887e5231a0bc46ce402980020bc487993e7016600f4371910880230004001800906120d2c6a391071b6236d40b18011221200f4306811b27ce0354879401182c607a41a381b100020c249cb877d0f2a1dd4831811b0062234424d947480070004004834b0392000c778817900520044012800121be50cc3bf87b90166166c89781810f0222943bc808707b60a3c87590e90002437c2a3883f061238a409490d68023000400480290166046c86f80031de20c24a19877d0eea00ac0e482f121ae010c00840298002000c014804b004900a600080090392000c0bc806321be3bc41848d8501b2166c014804d008a0bfc053905103020ae452481130216020a014c00121be00242cd80031de20c24a19877f0f721df43ba802b0392046c8978181014e00ec008c06b04ea296c828400380023bc400090df00120d2c184802b28661e043bc877d113244943ba8011004a169c17890d700061bdc01480b30236010c035827521d241446a9834721d500a600090df0012059c494829103aa2b02001c0010b4e437c00494330ef244940b3800312520a4449981d51f82156496e400380020bc486b90df06120024a19877d0f2a1dd401581671b0602cc08d804300d609c413a8323063a000c7e089c3029e060c2a681d50cf203da001c5a7001211940cf830509c6000c295893e8023000486f800928661dfc8ad87b90efa1e543bc912502ce0d2c23296570b364e0c37b8fc1002202cc897818107b610c44db814280230004004834b21be50cc3bc808702ce23a400085731b0a437c10090e910ea43aa004c0010022002403680c900420b048744021800201b486f92bf0ef2449401090d7002a43a2010c00100da437c02380250a8e02dc02c82bd062e060496e8fc0802b000403690df008e00942a380871c5200848754011800200240368ef0801300a4019801b000200a4013801508ca409400e8001001600243eb8039009240c400080090fae19c400884bd01f9004685280110c322632024c001291a1de4043958b01f900e60008024801300043eb948d0f0222643bc800b0926021c1f3801d0c1a00246a985c50b7e06b40008d011a0a407c26c85512b361fc2014c00120260004817802900fe00d60008fec8053004c01387d70362171c0f491bb007a408a013c0010611005600080150611007e0009030803b0004817401b8002404a00ac0150b2e00342d38001204a00942a38eb714c640ba00ac01508ca006c0008633202603f433884bd0022139a00dc001002a404c0149025001a40c4817866729fa00fa00ac015038a020400cc0011a31005e06c810c802b003400a801702ea02cc5179378802f02cc0268016802b02cc0268015002f00f41779022802b3acc7558c7701b20b140228ea48027000475b400d82420006006849100260b4c009800d00021ae400b400180320054009800d28461f3c1a380b100360004a7380488003000400680130f9e02c400c834701b2090c02b81d124d613944ba830305ea14841318358803700348d582dd22f10066009800d0d6a005e3e78712802b015c00681d124d6) (q (ReplayFast.packedGroup 4 0x1b40208011002600ac0b382fd02f2008a008c0070002007401382b90036044c041826f0022009c03d919c803b000401e80688037009c15c800b00da006c00f85011a5e007200dc015233a05ac8ca805a8017002c000805f00360204014401b802a004400380010042009c01682b901261e043bf87e10f72009400d805b0096044c1378082804b000405d40218006018c0b5815f00360c5c02940158302003a008c2d90019003e0018007014d003600081b0800f00040594003809a000600380010222000c00692a10ef21df43ba800f00ca00a40218275045a005408d801a801f00040888007001a4a843be88190006009400792d10089003e008800c80070004012800d001e01b400193290091000e0008111000e0034950877d001e01b43ca802502d6004401885011a8e581c001809b007201442cb80c5033e0c141a083730296147c28b86f302fe4e9c1ec867100ed00469948024801f00040888007001a4a843bf87b90ef20b04012805f00ca00840b8801b0236000c02d8597038e166c0c08057007219c43718593158a1c9404485910a2e01da006c001004a0034023800a80030004013400d807e002a000c2f105aa003402c84a5000e009401c8001016e01b418b82bd00ae002c1b380530302183426c877902be003a000c025000e) (ReplayFast.packedGroup 2 0x3400a8003000e002400881e9003a002c0368001006a351c4e1803905fa0152000c00d002a0004003800903d20074005806d004e00dc007816b0dae1dfc3dc805b02260012007c007001a0004007800b00da006400b4009800e0034000800f002200bc0048037002d004600680010006001c0f4801d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35591 : (runProg 6 (evenMask 217) (s35591,get4 s35591 0) p35591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h74 h85 h102 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,Z7439,(R u1 Z3 1)⟩,⟨Z822,Z5051,Z822,Z822⟩,⟨Z1520,Z5798,Z1520,Z1520⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6767,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R Z191 u100 100),Z3780,(R Z7647 u98 98),(R Z191 u100 100)⟩,⟨(R Z1014 u52 52),Z5159,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1643,(R (R Z6064 u70 70) u98 98),Z1643,Z1643⟩,⟨(R u121 Z2931 121),(R Z6890 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4717,(R Z7835 u110 110),(R u91 Z544 91)⟩,⟨(R u85 Z1187 85),(R Z5378 u100 100),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u10 Z2135 10),(R Z6325 u110 110),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨Z3170,(R (R Z7025 u70 70) u110 110),Z3170,Z3170⟩⟩,⟨⟨Z724,(R Z4855 u8 8),Z724,Z724⟩,⟨(R u27 Z1377 27),Z5569,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,(R (R Z6566 u98 98) u128 128),Z2401,Z2401⟩,⟨Z3378,(R Z7166 u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z7476 u110 110) u118 118),Z35⟩,⟨Z894,Z5077,Z894,Z894⟩,⟨Z1540,Z5851,Z1540,Z1540⟩,⟨Z2764,(R Z6792 u128 128),Z2764,Z2764⟩⟩,⟨⟨Z326,Z3822,(R Z7685 u118 118),Z326⟩,⟨(R u116 Z1035 116),Z5182,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1736,(R (R Z6100 u70 70) u128 128),Z1736,Z1736⟩,⟨(R u57 Z2949 57),(R Z6930 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z582,(R Z4757 u8 8),Z582,Z582⟩,⟨Z1216,(R Z5421 u100 100),Z1216,Z1216⟩,⟨(R u108 Z2205 108),(R Z6380 u110 110),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3234,(R Z7067 u128 128),Z3234,Z3234⟩⟩,⟨⟨Z752,(R Z4876 u8 8),Z752,Z752⟩,⟨(R u27 Z1395 27),Z5656,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6654 u110 110),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3441,(R Z7319 u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7511 u128 128),(R u1 Z91 1)⟩,⟨Z930,Z5101,Z930,Z930⟩,⟨(R u27 Z1560 27),Z5976,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2821,Z6827,Z2821,Z2821⟩⟩,⟨⟨(R u104 Z399 104),Z3860,(R (R Z7722 u110 110) u128 128),(R u104 Z399 104)⟩,⟨Z1111,Z5233,Z1111,Z1111⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z6147 u110 110),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6953 u70 70) u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z647,(R Z4780 u8 8),Z647,Z647⟩,⟨Z1241,(R Z5471 u100 100),Z1241,Z1241⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z6482 u118 118),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3272,Z7093,Z3272,Z3272⟩⟩,⟨⟨Z772,(R Z4900 u8 8),Z772,Z772⟩,⟨(R u91 Z1427 91),Z5721,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2548,(R Z6688 u128 128),Z2548,Z2548⟩,⟨Z3485,(R (R Z7361 u98 98) u128 128),Z3485,Z3485⟩⟩⟩,⟨⟨⟨Z141,Z3752,(R Z7555 u110 110),Z141⟩,⟨(R u91 Z970 91),Z5134,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1598 91),(R Z6018 u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2858 u103 103) u117 117),(R Z6853 u118 118),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u10 Z471 10),Z3887,(R (R Z7760 u98 98) u118 118),(R u10 Z471 10)⟩,⟨Z1157,Z5318,Z1157,Z1157⟩,⟨(R u104 (R u102 Z2052 102) 104),(R Z6270 u110 110),(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,⟨(R u57 Z3106 57),(R Z6987 u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z681,(R Z4806 u8 8),Z681,Z681⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5508,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,(R Z6531 u128 128),Z2341,Z2341⟩,⟨Z3290,(R (R Z7131 u98 98) u110 110),Z3290,Z3290⟩⟩,⟨⟨(R Z799 u8 8),(R Z4956 u100 100),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1487 85),Z5750,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 Z2621 116),(R Z6726 u70 70),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3550,(R Z7401 u98 98),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3614,(R Z7444 u98 98),(R u1 Z10 1)⟩,⟨Z829,Z5055,Z829,Z829⟩,⟨Z1527,Z5805,Z1527,Z1527⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6776 u118 118),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3789,(R Z7654 u110 110),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1021,Z5164,Z1021,Z1021⟩,⟨(R Z1654 u128 128),(R (R Z6080 u70 70) u110 110),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2935 121),(R Z6896 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4736 u8 8),(R (R Z7842 u110 110) u128 128),(R u91 Z554 91)⟩,⟨Z1193,Z5397,Z1193,Z1193⟩,⟨(R (R (R Z2168 u74 74) u98 98) u110 110),Z6330,(R (R (R Z2168 u74 74) u98 98) u110 110),(R (R (R Z2168 u74 74) u98 98) u110 110)⟩,⟨Z3175,(R (R Z7030 u70 70) u128 128),Z3175,Z3175⟩⟩,⟨⟨Z729,(R (R Z4861 u8 8) u100 100),Z729,Z729⟩,⟨(R u91 Z1381 91),Z5584,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2407,(R Z6578 u110 110),Z2407,Z2407⟩,⟨Z3385,Z7293,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,Z7481,(R u1 Z39 1)⟩,⟨Z901,Z5082,Z901,Z901⟩,⟨Z1544,Z5862,Z1544,Z1544⟩,⟨(R Z2774 u38 38),Z6797,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3828,(R Z7692 u98 98),(R (R Z349 u69 69) u103 103)⟩,⟨(R u85 Z1079 85),Z5189,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1786,Z6113,Z1786,Z1786⟩,⟨(R u57 Z2953 57),(R Z6935 u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4761 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1225 u8 8),Z5441,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2252 108),Z6450,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3258 u128 128),(R Z7072 u98 98),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z757,(R Z4883 u8 8),Z757,Z757⟩,⟨(R u27 Z1399 27),Z5691,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2468 108),(R Z6665 u110 110),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3449,Z7338,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,(R (R Z7525 u98 98) u110 110),(R u1 Z101 1)⟩,⟨Z934,Z5108,Z934,Z934⟩,⟨(R u27 Z1570 27),(R Z5990 u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2829,Z6834,Z2829,Z2829⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3866,(R Z7730 u118 118),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1115,(R Z5270 u100 100),Z1115,Z1115⟩,⟨(R u37 Z1881 37),Z6151,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6958 u70 70) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z4784 u8 8),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1247,Z5479,Z1247,Z1247⟩,⟨(R u37 Z2281 37),(R Z6491 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3276,Z7109,Z3276,Z3276⟩⟩,⟨⟨Z777,Z4904,Z777,Z777⟩,⟨Z1446,Z5730,Z1446,Z1446⟩,⟨Z2561,(R (R Z6706 u118 118) u128 128),Z2561,Z2561⟩,⟨Z3508,(R Z7369 u128 128),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z161,Z3757,(R Z7560 u128 128),Z161⟩,⟨(R u91 Z980 91),(R Z5138 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1617,(R Z6026 u128 128),Z1617,Z1617⟩,⟨Z2868,(R Z6872 u110 110),Z2868,Z2868⟩⟩,⟨⟨(R u10 Z480 10),(R Z3979 u8 8),(R (R (R Z7767 u98 98) u118 118) u128 128),(R u10 Z480 10)⟩,⟨(R Z1170 u21 21),Z5326,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u57 Z2067 57),(R Z6292 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3117 57),(R (R (R Z6995 u70 70) u98 98) u110 110),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z685,(R Z4811 u8 8),Z685,Z685⟩,⟨(R u10 Z1324 10),(R Z5532 u100 100),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2350 u38 38),(R (R Z6546 u98 98) u110 110),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3322,(R (R Z7136 u98 98) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R Z803 u8 8),Z5005,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1501,(R Z5771 u100 100),Z1501,Z1501⟩,⟨(R u116 Z2630 116),Z6732,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3566,(R Z7408 u118 118),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7451 u98 98),(R u1 Z18 1)⟩,⟨(R u65 Z859 65),Z5065,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1531,Z5816,Z1531,Z1531⟩,⟨(R u37 Z2708 37),Z6781,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3810,(R Z7659 u128 128),(R (R Z271 u8 8) u38 38)⟩,⟨Z1027,Z5172,Z1027,Z1027⟩,⟨(R Z1658 u128 128),(R (R Z6089 u70 70) u118 118),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2941 121),(R Z6917 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z560,(R Z4749 u8 8),(R (R Z7852 u118 118) u128 128),Z560⟩,⟨Z1202,Z5402,Z1202,Z1202⟩,⟨(R Z2193 u44 44),(R Z6339 u118 118),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3183,Z7053,Z3183,Z3183⟩⟩,⟨⟨Z735,(R (R Z4866 u8 8) u100 100),Z735,Z735⟩,⟨(R u91 Z1385 91),Z5606,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z6589 u118 118),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3412,Z7298,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3660,(R Z7488 u128 128),(R u10 (R u1 Z43 1) 10)⟩,⟨Z908,Z5088,Z908,Z908⟩,⟨Z1549,Z5872,Z1549,Z1549⟩,⟨(R Z2779 u38 38),Z6804,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z385,Z3835,(R Z7699 u110 110),Z385⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5193,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z1791,Z6125,Z1791,Z1791⟩,⟨(R u121 Z2974 121),(R Z6941 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4765 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1229,Z5451,Z1229,Z1229⟩,⟨(R u108 Z2259 108),(R Z6455 u98 98),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3263,(R Z7079 u118 118),Z3263,Z3263⟩⟩,⟨⟨Z761,(R Z4888 u8 8),Z761,Z761⟩,⟨(R u27 Z1403 27),(R Z5710 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2490 57),(R (R Z6669 u110 110) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3467,(R Z7347 u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R (R Z7530 u98 98) u128 128),(R u65 Z117 65)⟩,⟨(R u27 Z941 27),Z5112,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1584 91),(R Z6005 u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2837,(R Z6839 u98 98),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z443 65),Z3875,(R Z7736 u98 98),(R u65 Z443 65)⟩,⟨(R u85 Z1123 85),Z5295,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6160 u118 118),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z3052,(R (R Z6976 u70 70) u110 110),Z3052,Z3052⟩⟩,⟨⟨Z673,(R Z4796 u8 8),Z673,Z673⟩,⟨Z1252,Z5491,Z1252,Z1252⟩,⟨(R u37 Z2290 37),Z6514,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3280,Z7116,Z3280,Z3280⟩⟩,⟨⟨Z783,Z4917,Z783,Z783⟩,⟨Z1470,Z5734,Z1470,Z1470⟩,⟨(R u116 Z2582 116),(R Z6715 u70 70),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3531,(R (R Z7387 u110 110) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3762,Z7634,(R Z166 u8 8)⟩,⟨Z995,Z5145,Z995,Z995⟩,⟨Z1623,(R Z6040 u70 70),Z1623,Z1623⟩,⟨(R u116 (R u104 Z2891 104) 116),(R Z6877 u128 128),(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R u10 Z485 10),Z4179,(R Z7785 u110 110),(R u10 Z485 10)⟩,⟨(R u85 Z1177 85),Z5361,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2100 121),Z6302,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z3138 121),(R (R (R Z7000 u70 70) u98 98) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4832 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1351,(R Z5546 u100 100),Z1351,Z1351⟩,⟨(R Z2355 u38 38),(R Z6550 u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3351,Z7143,Z3351,Z3351⟩⟩,⟨⟨Z809,Z5011,Z809,Z809⟩,⟨Z1507,(R Z5783 u100 100),Z1507,Z1507⟩,⟨(R u116 Z2675 116),Z6737,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3574,(R Z7424 u98 98),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7458 u118 118),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5072,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1536,Z5847,Z1536,Z1536⟩,⟨Z2754,(R Z6787 u110 110),Z2754,Z2754⟩⟩,⟨⟨(R Z321 u8 8),Z3816,(R (R Z7677 u110 110) u128 128),(R Z321 u8 8)⟩,⟨(R u116 Z1031 116),Z5177,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6094 u70 70),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2945 121),(R Z6923 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z570,(R Z4753 u8 8),Z570,Z570⟩,⟨Z1208,Z5414,Z1208,Z1208⟩,⟨(R u108 Z2198 108),(R Z6348 u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),(R Z7062 u110 110),(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z744,(R Z4872 u8 8),Z744,Z744⟩,⟨(R u91 Z1390 91),Z5636,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,Z6595,Z2438,Z2438⟩,⟨Z3425,Z7305,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),Z3668,(R Z7506 u110 110),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨Z924,Z5095,Z924,Z924⟩,⟨Z1553,Z5970,Z1553,Z1553⟩,⟨Z2813,Z6820,Z2813,Z2813⟩⟩,⟨⟨(R u104 Z389 104),Z3841,(R Z7704 u128 128),(R u104 Z389 104)⟩,⟨Z1107,Z5218,Z1107,Z1107⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6132 u98 98),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u121 Z2979 121),(R Z6947 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z639,(R Z4769 u8 8),Z639,Z639⟩,⟨Z1234,Z5457,Z1234,Z1234⟩,⟨(R u108 Z2268 108),(R Z6470 u110 110),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3268,(R Z7085 u98 98),Z3268,Z3268⟩⟩,⟨⟨Z766,(R Z4893 u8 8),Z766,Z766⟩,⟨(R u91 Z1423 91),(R Z5714 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),(R Z6679 u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3472,(R (R Z7356 u98 98) u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,Z7537,(R u65 Z127 65)⟩,⟨(R u27 Z953 27),Z5116,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u91 Z1591 91),Z6009,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2853 u103 103) u117 117),(R Z6846 u98 98),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R u10 Z460 10),Z3881,(R (R Z7754 u98 98) u110 110),(R u10 Z460 10)⟩,⟨Z1148,Z5308,Z1148,Z1148⟩,⟨(R u37 Z1972 37),(R Z6167 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z6981 u70 70) u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4802 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5504,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2332,(R Z6523 u118 118),Z2332,Z2332⟩,⟨Z3284,Z7123,Z3284,Z3284⟩⟩,⟨⟨Z790,(R Z4927 u100 100),Z790,Z790⟩,⟨Z1476,Z5739,Z1476,Z1476⟩,⟨(R Z2615 u52 52),(R Z6720 u70 70),(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3543,(R Z7395 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z184,Z3774,Z7641,Z184⟩,⟨Z1010,(R Z5153 u100 100),Z1010,Z1010⟩,⟨Z1629,(R Z6046 u70 70),Z1629,Z1629⟩,⟨(R u57 Z2924 57),(R Z6885 u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4573 u100 100),(R Z7794 u118 118),(R u27 Z524 27)⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨Z2122,Z6313,Z2122,Z2122⟩,⟨Z3160,(R Z7007 u70 70),Z3160,Z3160⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R Z4847 u8 8),(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨(R u27 Z1363 27),(R Z5550 u100 100),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2389,(R (R Z6560 u98 98) u118 118),Z2389,Z2389⟩,⟨Z3372,(R Z7161 u110 110),Z3372,Z3372⟩⟩,⟨⟨Z815,Z5038,Z815,Z815⟩,⟨Z1513,(R Z5787 u100 100),Z1513,Z1513⟩,⟨(R u116 Z2682 116),(R Z6745 u118 118),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3579,(R Z7431 u118 118),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R Z7441 u118 118),(R u1 Z5 1)⟩,⟨Z825,Z5052,Z825,Z825⟩,⟨Z1521,Z5800,Z1521,Z1521⟩,⟨(R u116 Z2695 116),(R Z6769 u98 98),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z192 u100 100),Z3783,(R (R Z7649 u98 98) u118 118),(R Z192 u100 100)⟩,⟨Z1016,Z5161,Z1016,Z1016⟩,⟨Z1644,(R Z6066 u70 70),Z1644,Z1644⟩,⟨(R u121 Z2932 121),(R (R Z6891 u70 70) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4729,(R (R Z7836 u110 110) u128 128),(R u91 Z546 91)⟩,⟨(R u85 Z1188 85),(R Z5380 u100 100),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u10 Z2136 10),(R Z6326 u110 110),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨Z3172,(R (R (R Z7026 u70 70) u110 110) u128 128),Z3172,Z3172⟩⟩,⟨⟨Z725,(R Z4856 u8 8),Z725,Z725⟩,⟨(R u91 Z1378 91),Z5570,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2403,(R (R Z6567 u98 98) u128 128),Z2403,Z2403⟩,⟨Z3380,(R Z7170 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R Z7477 u110 110),(R u1 Z36 1)⟩,⟨Z895,(R Z5078 u100 100),Z895,Z895⟩,⟨Z1541,Z5852,Z1541,Z1541⟩,⟨Z2766,Z6794,Z2766,Z2766⟩⟩,⟨⟨Z334,Z3823,(R (R Z7686 u118 118) u128 128),Z334⟩,⟨Z1036,Z5185,Z1036,Z1036⟩,⟨(R Z1737 u38 38),Z6105,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2950 57),(R (R Z6931 u70 70) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4758 u8 8) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1219,Z5428,Z1219,Z1219⟩,⟨Z2207,Z6383,Z2207,Z2207⟩,⟨Z3236,Z7068,Z3236,Z3236⟩⟩,⟨⟨Z753,(R Z4880 u8 8),Z753,Z753⟩,⟨(R u27 Z1396 27),Z5661,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2457 u40 40) u44 44),(R Z6656 u110 110),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3443,Z7332,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,Z7517,(R u1 Z92 1)⟩,⟨Z931,Z5103,Z931,Z931⟩,⟨(R u27 Z1564 27),Z5982,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2824,(R Z6828 u128 128),Z2824,Z2824⟩⟩,⟨⟨(R Z400 u70 70),Z3861,(R Z7724 u118 118),(R Z400 u70 70)⟩,⟨Z1112,(R Z5258 u100 100),Z1112,Z1112⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z6148 u110 110),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6954 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4781 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1242,Z5473,Z1242,Z1242⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6486,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3273,(R Z7094 u128 128),Z3273,Z3273⟩⟩,⟨⟨Z773,(R Z4901 u8 8),Z773,Z773⟩,⟨(R u91 Z1428 91),Z5723,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2551,(R Z6702 u118 118),Z2551,Z2551⟩,⟨Z3486,(R Z7364 u110 110),Z3486,Z3486⟩⟩⟩,⟨⟨⟨Z149,Z3754,(R (R Z7556 u110 110) u128 128),Z149⟩,⟨(R u91 Z971 91),Z5135,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1603,(R Z6019 u118 118),Z1603,Z1603⟩,⟨Z2859,(R Z6855 u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u10 Z472 10),Z3888,(R Z7761 u98 98),(R u10 Z472 10)⟩,⟨Z1158,Z5323,Z1158,Z1158⟩,⟨(R u104 (R u102 Z2053 102) 104),(R Z6272 u110 110),(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,⟨(R u57 Z3110 57),(R (R Z6989 u70 70) u118 118),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4807 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5511 u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,(R Z6533 u98 98),Z2342,Z2342⟩,⟨Z3317,(R Z7132 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z800,(R Z4969 u100 100),Z800,Z800⟩,⟨(R u85 Z1493 85),Z5751,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u116 Z2623 116),(R (R Z6728 u70 70) u118 118),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3551,Z7402,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R (R Z7447 u98 98) u110 110),(R u1 Z11 1)⟩,⟨Z830,Z5056,Z830,Z830⟩,⟨Z1528,Z5812,Z1528,Z1528⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6777,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3791,Z7655,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1022 116),Z5165,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1655 u128 128),(R Z6081 u70 70),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2936 121),(R (R Z6898 u70 70) u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4738 u8 8),(R Z7846 u118 118),(R u91 Z555 91)⟩,⟨Z1194,Z5399,Z1194,Z1194⟩,⟨Z2170,Z6331,Z2170,Z2170⟩,⟨Z3178,(R (R Z7034 u70 70) u118 118),Z3178,Z3178⟩⟩,⟨⟨Z731,(R (R Z4862 u8 8) u100 100),Z731,Z731⟩,⟨(R u91 Z1382 91),Z5587,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2418,(R Z6579 u110 110),Z2418,Z2418⟩,⟨Z3386,Z7295,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3653,(R Z7482 u128 128),(R u10 (R u1 Z40 1) 10)⟩,⟨Z904,Z5084,Z904,Z904⟩,⟨Z1545,Z5869,Z1545,Z1545⟩,⟨(R Z2776 u38 38),(R Z6800 u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3829,(R (R Z7694 u98 98) u118 118),(R (R Z350 u69 69) u103 103)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5190,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1787,Z6114,Z1787,Z1787⟩,⟨(R u57 Z2954 57),(R (R Z6936 u70 70) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z608,(R Z4762 u8 8),Z608,Z608⟩,⟨(R Z1226 u8 8),Z5443,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2253 108),Z6452,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3259 u128 128),Z7073,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z758,(R Z4884 u8 8),Z758,Z758⟩,⟨(R u27 Z1400 27),Z5695,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u104 Z2470 104),(R Z6666 u110 110),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3462,(R Z7340 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R Z7526 u98 98),(R u1 Z103 1)⟩,⟨Z935,Z5109,Z935,Z935⟩,⟨(R u27 Z1571 27),(R Z5991 u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2830,(R Z6836 u118 118),Z2830,Z2830⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3868,(R (R Z7731 u118 118) u128 128),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1117 u21 21),(R Z5273 u100 100),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1882 37),(R Z6157 u118 118),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6971 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z4787 u8 8),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1249,Z5480,Z1249,Z1249⟩,⟨(R u37 Z2284 37),(R Z6492 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3277,(R Z7112 u110 110),Z3277,Z3277⟩⟩,⟨⟨Z778,Z4910,Z778,Z778⟩,⟨Z1447,Z5731,Z1447,Z1447⟩,⟨(R Z2563 u52 52),(R (R Z6707 u118 118) u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3509,(R Z7383 u110 110),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3758,(R (R Z7565 u118 118) u128 128),(R Z162 u8 8)⟩,⟨(R u91 Z982 91),Z5141,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1620,(R Z6030 u70 70),Z1620,Z1620⟩,⟨Z2874,(R (R Z6873 u110 110) u128 128),Z2874,Z2874⟩⟩,⟨⟨(R u10 Z481 10),(R Z3987 u8 8),(R (R Z7768 u98 98) u128 128),(R u10 Z481 10)⟩,⟨(R Z1174 u21 21),(R Z5330 u100 100),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u57 Z2074 57),Z6293,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z3118 57),(R (R Z6996 u70 70) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z686,(R Z4812 u8 8),Z686,Z686⟩,⟨Z1329,Z5535,Z1329,Z1329⟩,⟨(R Z2351 u38 38),(R (R Z6547 u98 98) u110 110),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3323,(R Z7139 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z804,Z5008,Z804,Z804⟩,⟨Z1502,(R Z5772 u100 100),Z1502,Z1502⟩,⟨Z2639,Z6733,Z2639,Z2639⟩,⟨Z3568,Z7409,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R (R Z7452 u98 98) u128 128),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5066,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1533,Z5840,Z1533,Z1533⟩,⟨(R u37 Z2712 37),Z6782,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z272 u38 38),Z3811,(R Z7673 u110 110),(R Z272 u38 38)⟩,⟨(R u116 Z1028 116),Z5174,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6090 u70 70) u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2942 121),(R Z6920 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,(R Z4750 u8 8),Z565,Z565⟩,⟨Z1203,Z5406,Z1203,Z1203⟩,⟨(R Z2194 u44 44),(R Z6340 u118 118),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),Z7056,(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z738,(R (R Z4867 u8 8) u100 100),Z738,Z738⟩,⟨(R u91 Z1387 91),(R Z5613 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6590 u118 118),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3413,(R Z7301 u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3661,Z7501,(R u10 (R u1 Z44 1) 10)⟩,⟨Z909,Z5090,Z909,Z909⟩,⟨Z1550,(R Z5954 u70 70),Z1550,Z1550⟩,⟨Z2806,(R Z6805 u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u104 Z386 104),Z3837,Z7700,(R u104 Z386 104)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z5198 u100 100),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6127,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u121 Z2976 121),(R (R Z6943 u70 70) u118 118),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4766 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1230,Z5452,Z1230,Z1230⟩,⟨(R u108 Z2261 108),(R Z6456 u98 98),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3265,Z7080,Z3265,Z3265⟩⟩,⟨⟨Z763,(R Z4890 u8 8),Z763,Z763⟩,⟨(R u27 Z1404 27),(R Z5711 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2493 57),(R (R Z6670 u110 110) u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3469,(R Z7350 u118 118),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R Z7533 u110 110),(R u65 Z118 65)⟩,⟨(R u27 Z945 27),Z5113,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),(R Z6006 u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2839,(R (R Z6842 u98 98) u110 110),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R (R Z7738 u98 98) u118 118),(R u65 Z447 65)⟩,⟨(R u85 Z1126 85),Z5296,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1969 37),Z6162,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z6977 u70 70),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z674,(R Z4797 u8 8),Z674,Z674⟩,⟨Z1253,Z5492,Z1253,Z1253⟩,⟨(R u37 Z2291 37),Z6516,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3281,(R Z7117 u128 128),Z3281,Z3281⟩⟩,⟨⟨Z784,Z4918,Z784,Z784⟩,⟨(R Z1472 u21 21),Z5735,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z6716 u70 70),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,⟨Z3536,(R Z7389 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3763,(R Z7637 u110 110),(R Z167 u8 8)⟩,⟨Z1000,Z5146,Z1000,Z1000⟩,⟨Z1625,(R Z6042 u70 70),Z1625,Z1625⟩,⟨(R u116 Z2892 116),(R Z6881 u118 118),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z512,(R Z4213 u100 100),(R (R Z7786 u110 110) u128 128),Z512⟩,⟨(R u85 Z1178 85),(R Z5363 u100 100),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2106 121),(R Z6309 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3144 121),(R (R Z7003 u70 70) u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4842 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R Z1354 u74 74),(R Z5547 u100 100),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2382,(R Z6551 u98 98),Z2382,Z2382⟩,⟨Z3352,(R Z7144 u128 128),Z3352,Z3352⟩⟩,⟨⟨Z811,(R Z5014 u100 100),Z811,Z811⟩,⟨Z1509,(R Z5784 u100 100),Z1509,Z1509⟩,⟨(R u116 Z2677 116),(R Z6738 u98 98),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3575,Z7425,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z7459,(R u65 Z26 65)⟩,⟨Z883,Z5073,Z883,Z883⟩,⟨Z1537,Z5848,Z1537,Z1537⟩,⟨Z2758,Z6788,Z2758,Z2758⟩⟩,⟨⟨(R Z322 u8 8),Z3817,(R Z7679 u118 118),(R Z322 u8 8)⟩,⟨Z1032,Z5179,Z1032,Z1032⟩,⟨Z1726,(R Z6095 u70 70),Z1726,Z1726⟩,⟨Z2946,(R (R Z6926 u70 70) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u10 Z576 10),(R Z4754 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1210,Z5415,Z1210,Z1210⟩,⟨(R u108 Z2200 108),Z6354,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3211,Z7063,Z3211,Z3211⟩⟩,⟨⟨Z747,(R Z4873 u8 8),Z747,Z747⟩,⟨(R u91 Z1391 91),Z5637,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,(R Z6598 u128 128),Z2439,Z2439⟩,⟨Z3432,(R Z7306 u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3670,Z7507,Z88⟩,⟨Z925,Z5098,Z925,Z925⟩,⟨(R u27 Z1554 27),Z5971,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2815,(R Z6823 u110 110),Z2815,Z2815⟩⟩,⟨⟨Z396,Z3854,(R Z7718 u110 110),Z396⟩,⟨Z1108,Z5219,Z1108,Z1108⟩,⟨(R (R Z1817 u97 97) u103 103),Z6134,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u121 Z2980 121),(R Z6948 u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z640,(R Z4776 u8 8),Z640,Z640⟩,⟨Z1235,Z5460,Z1235,Z1235⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z6471 u110 110),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3269,(R Z7089 u110 110),Z3269,Z3269⟩⟩,⟨⟨Z768,(R Z4897 u8 8),Z768,Z768⟩,⟨(R u91 Z1424 91),(R Z5715 u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z6680 u118 118),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3475,(R Z7357 u98 98),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R Z7538 u128 128),(R u65 Z129 65)⟩,⟨(R u27 Z954 27),Z5125,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1592 91),Z6010,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z6847 u98 98) u128 128),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨(R u10 Z462 10),Z3882,(R (R (R Z7756 u98 98) u110 110) u118 118),(R u10 Z462 10)⟩,⟨Z1154,Z5312,Z1154,Z1154⟩,⟨(R u37 Z1973 37),Z6234,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6982 u70 70) u98 98),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4803 u8 8) u100 100),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5505,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2333,(R Z6524 u118 118),Z2333,Z2333⟩,⟨Z3285,(R Z7125 u118 118),Z3285,Z3285⟩⟩,⟨⟨Z793,Z4930,Z793,Z793⟩,⟨(R u85 Z1481 85),Z5747,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2616 u52 52),(R (R Z6721 u70 70) u98 98),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3545,(R (R Z7396 u118 118) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z188,Z3775,(R Z7642 u128 128),Z188⟩,⟨(R Z1011 u52 52),(R Z5154 u100 100),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1634,(R Z6054 u70 70),Z1634,Z1634⟩,⟨(R u57 Z2926 57),(R Z6886 u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4585 u100 100),(R (R Z7795 u118 118) u128 128),(R u27 Z531 27)⟩,⟨Z1183,Z5372,Z1183,Z1183⟩,⟨(R u10 Z2124 10),Z6314,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨Z3161,(R (R Z7008 u70 70) u128 128),Z3161,Z3161⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z4849 u8 8) u100 100),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u27 Z1365 27),Z5557,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2392,(R Z6561 u98 98),Z2392,Z2392⟩,⟨Z3373,(R (R Z7162 u110 110) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z817,Z5039,Z817,Z817⟩,⟨Z1514,(R Z5788 u100 100),Z1514,Z1514⟩,⟨(R u116 Z2684 116),Z6746,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3589,Z7432,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3603,Z7442,(R u1 Z6 1)⟩,⟨Z827,Z5053,Z827,Z827⟩,⟨Z1524,Z5801,Z1524,Z1524⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6773 u110 110),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R Z193 u100 100),Z3784,(R Z7650 u98 98),(R Z193 u100 100)⟩,⟨Z1018,Z5162,Z1018,Z1018⟩,⟨Z1646,(R Z6068 u70 70),Z1646,Z1646⟩,⟨(R u121 Z2933 121),(R Z6892 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4733 u8 8),(R (R Z7840 u110 110) u118 118),(R u91 Z548 91)⟩,⟨(R u85 Z1189 85),Z5383,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u10 Z2137 10),(R Z6327 u110 110),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨Z3173,(R (R Z7028 u70 70) u118 118),Z3173,Z3173⟩⟩,⟨⟨Z726,(R Z4857 u8 8),Z726,Z726⟩,⟨(R u91 Z1379 91),Z5571,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,(R (R Z6568 u98 98) u128 128),Z2404,Z2404⟩,⟨Z3382,(R (R Z7171 u118 118) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3645,(R (R Z7478 u110 110) u128 128),(R u10 (R u1 Z37 1) 10)⟩,⟨Z896,Z5079,Z896,Z896⟩,⟨Z1542,Z5860,Z1542,Z1542⟩,⟨Z2768,Z6795,Z2768,Z2768⟩⟩,⟨⟨(R Z347 u69 69),Z3824,(R Z7687 u128 128),(R Z347 u69 69)⟩,⟨(R u85 Z1069 85),Z5187,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1765,Z6110,Z1765,Z1765⟩,⟨(R u57 Z2951 57),(R Z6932 u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z596,(R Z4759 u8 8),Z596,Z596⟩,⟨(R Z1222 u8 8),Z5431,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2222,Z6394,Z2222,Z2222⟩,⟨Z3251,Z7070,Z3251,Z3251⟩⟩,⟨⟨Z754,(R Z4881 u8 8),Z754,Z754⟩,⟨(R u27 Z1397 27),(R Z5668 u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2460 u40 40) u44 44),(R (R Z6662 u110 110) u118 118),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3446,(R Z7333 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R Z7519 u118 118),(R u1 Z99 1)⟩,⟨Z932,Z5104,Z932,Z932⟩,⟨(R u27 Z1565 27),Z5984,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2827,(R Z6829 u98 98),Z2827,Z2827⟩⟩,⟨⟨Z406,Z3862,Z7725,Z406⟩,⟨Z1113,Z5261,Z1113,Z1113⟩,⟨(R u37 Z1879 37),Z6149,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6956 u70 70) u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4782 u8 8),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1244,Z5474,Z1244,Z1244⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6489 u128 128),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3274,Z7107,Z3274,Z3274⟩⟩,⟨⟨Z774,(R Z4902 u8 8),Z774,Z774⟩,⟨(R u91 Z1429 91),Z5724,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2558,(R Z6704 u118 118),Z2558,Z2558⟩,⟨Z3491,(R Z7367 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z151,Z3755,(R Z7558 u118 118),Z151⟩,⟨(R u91 Z977 91),Z5136,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1606,(R Z6020 u118 118),Z1606,Z1606⟩,⟨Z2861,(R Z6869 u110 110),Z2861,Z2861⟩⟩,⟨⟨(R u10 Z475 10),Z3891,(R (R Z7762 u98 98) u128 128),(R u10 Z475 10)⟩,⟨Z1167,Z5324,Z1167,Z1167⟩,⟨(R u104 Z2057 104),Z6276,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z3111 57),(R (R Z6991 u70 70) u128 128),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4809 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1307,(R Z5522 u100 100),Z1307,Z1307⟩,⟨Z2345,(R Z6535 u98 98),Z2345,Z2345⟩,⟨Z3319,(R (R Z7134 u98 98) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z801 u8 8),Z4984,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1496,Z5752,Z1496,Z1496⟩,⟨(R u116 Z2626 116),(R Z6729 u70 70),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3563,(R Z7405 u110 110),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R Z7448 u98 98),(R u1 Z15 1)⟩,⟨(R u1 Z840 1),Z5058,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1529,Z5813,Z1529,Z1529⟩,⟨(R u37 Z2703 37),(R Z6778 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3792,(R Z7657 u118 118),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1025 116),Z5170,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1656 u128 128),(R Z6082 u70 70),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2939 121),(R Z6899 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4740 u8 8),(R (R Z7847 u118 118) u128 128),(R u91 Z557 91)⟩,⟨Z1199,Z5400,Z1199,Z1199⟩,⟨Z2181,(R Z6337 u118 118),Z2181,Z2181⟩,⟨Z3180,(R (R (R Z7035 u70 70) u118 118) u128 128),Z3180,Z3180⟩⟩,⟨⟨Z732,(R (R Z4864 u8 8) u100 100),Z732,Z732⟩,⟨(R u91 Z1383 91),Z5596,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,(R Z6580 u110 110),Z2427,Z2427⟩,⟨Z3388,Z7296,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R Z7486 u118 118),(R u1 Z41 1)⟩,⟨Z905,Z5085,Z905,Z905⟩,⟨Z1546,Z5870,Z1546,Z1546⟩,⟨(R Z2777 u38 38),Z6801,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3830,(R Z7695 u98 98),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5191,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1788,Z6115,Z1788,Z1788⟩,⟨(R u57 Z2955 57),(R Z6937 u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4763 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1227 u8 8),Z5445,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2255 108),(R Z6453 u98 98),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3260 u128 128),(R Z7076 u110 110),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z759,(R Z4886 u8 8),Z759,Z759⟩,⟨(R u27 Z1401 27),(R Z5708 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 (R u104 Z2479 104) 108),(R Z6667 u110 110),(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,⟨Z3463,Z7341,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R (R Z7528 u98 98) u118 118),(R u65 Z115 65)⟩,⟨Z936,Z5110,Z936,Z936⟩,⟨(R u27 Z1572 27),(R Z5992 u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2831,Z6837,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z421 1),Z3873,(R Z7732 u128 128),(R u1 Z421 1)⟩,⟨(R Z1119 u21 21),(R Z5276 u100 100),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1883 37),(R Z6158 u118 118),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6972 u70 70) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z671,(R Z4791 u8 8),Z671,Z671⟩,⟨Z1250,Z5485,Z1250,Z1250⟩,⟨(R u37 Z2285 37),(R Z6510 u110 110),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3278,Z7113,Z3278,Z3278⟩⟩,⟨⟨Z780,Z4914,Z780,Z780⟩,⟨(R Z1468 u21 21),Z5732,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R Z2565 u52 52),(R Z6710 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3510,(R (R Z7385 u110 110) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3759,(R Z7566 u128 128),(R Z163 u8 8)⟩,⟨Z985,Z5142,Z985,Z985⟩,⟨Z1621,(R Z6032 u70 70),Z1621,Z1621⟩,⟨(R Z2881 u52 52),(R Z6875 u118 118),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u10 Z482 10),Z4175,(R Z7782 u110 110),(R u10 Z482 10)⟩,⟨(R u85 Z1175 85),(R Z5353 u100 100),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2086,Z6294,Z2086,Z2086⟩,⟨(R u57 Z3124 57),(R (R (R Z6998 u70 70) u98 98) u118 118),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z687,(R (R Z4816 u8 8) u100 100),Z687,Z687⟩,⟨Z1344,(R Z5544 u100 100),Z1344,Z1344⟩,⟨(R Z2353 u38 38),(R (R Z6548 u98 98) u110 110),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3339,Z7140,Z3339,Z3339⟩⟩,⟨⟨Z806,Z5009,Z806,Z806⟩,⟨Z1504,(R Z5773 u100 100),Z1504,Z1504⟩,⟨Z2646,Z6734,Z2646,Z2646⟩,⟨Z3570,(R Z7410 u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7455 u110 110),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),Z5069,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1534,Z5841,Z1534,Z1534⟩,⟨(R u37 Z2714 37),(R Z6783 u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z300,Z3813,(R (R Z7675 u110 110) u118 118),Z300⟩,⟨Z1029,Z5175,Z1029,Z1029⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6092 u70 70) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2943 121),(R Z6921 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z566 10),(R Z4751 u8 8),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1205,Z5412,Z1205,Z1205⟩,⟨(R Z2195 u44 44),Z6342,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z7058 u98 98),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z739,(R Z4869 u8 8),Z739,Z739⟩,⟨(R u91 Z1388 91),Z5634,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2433 u103 103),(R Z6591 u118 118),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3415,Z7302,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R Z7502 u98 98),(R u1 Z45 1)⟩,⟨Z920,Z5093,Z920,Z920⟩,⟨Z1551,Z5958,Z1551,Z1551⟩,⟨Z2810,Z6818,Z2810,Z2810⟩⟩,⟨⟨Z387,Z3839,(R Z7702 u118 118),Z387⟩,⟨Z1095,(R Z5212 u100 100),Z1095,Z1095⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R Z6129 u98 98),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u121 Z2977 121),(R Z6944 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,(R Z4767 u8 8),Z618,Z618⟩,⟨Z1232,Z5453,Z1232,Z1232⟩,⟨(R u108 Z2262 108),Z6458,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3266,(R Z7081 u128 128),Z3266,Z3266⟩⟩,⟨⟨Z764,(R Z4891 u8 8),Z764,Z764⟩,⟨(R u91 Z1421 91),(R Z5712 u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2497 57),(R (R Z6671 u110 110) u128 128),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3470,(R Z7352 u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3743,Z7534,(R u65 Z125 65)⟩,⟨(R u27 Z947 27),Z5114,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1586 91),(R Z6007 u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2841,(R Z6843 u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R Z7739 u98 98),(R u65 Z450 65)⟩,⟨Z1132,Z5297,Z1132,Z1132⟩,⟨(R u37 Z1970 37),Z6164,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z3074 u52 52),(R (R Z6979 u70 70) u118 118),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z675,(R Z4798 u8 8),Z675,Z675⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5500,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2299,(R Z6521 u118 118),Z2299,Z2299⟩,⟨Z3282,(R Z7118 u98 98),Z3282,Z3282⟩⟩,⟨⟨Z787,Z4919,Z787,Z787⟩,⟨(R Z1473 u21 21),Z5736,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2594,(R Z6717 u70 70),Z2594,Z2594⟩,⟨Z3539,Z7390,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z172,Z3764,Z7638,Z172⟩,⟨Z1001,Z5147,Z1001,Z1001⟩,⟨Z1626,(R Z6043 u70 70),Z1626,Z1626⟩,⟨(R u104 Z2895 104),(R (R Z6882 u118 118) u128 128),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4513 u100 100),(R Z7788 u118 118),(R u27 Z518 27)⟩,⟨Z1180,Z5366,Z1180,Z1180⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z6310 u98 98),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R (R Z3155 u109 109) u117 117),(R Z7004 u70 70),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z691,(R Z4843 u8 8),Z691,Z691⟩,⟨(R Z1356 u74 74),(R Z5548 u100 100),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2386,(R Z6552 u98 98),Z2386,Z2386⟩,⟨Z3353,(R Z7158 u110 110),Z3353,Z3353⟩⟩,⟨⟨Z813,(R Z5017 u100 100),Z813,Z813⟩,⟨Z1510,(R Z5785 u100 100),Z1510,Z1510⟩,⟨(R u116 Z2678 116),(R Z6742 u110 110),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3577,(R Z7428 u110 110),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,(R Z7460 u128 128),(R u65 Z31 65)⟩,⟨Z885,Z5074,Z885,Z885⟩,⟨Z1538,Z5849,Z1538,Z1538⟩,⟨Z2760,(R Z6790 u118 118),Z2760,Z2760⟩⟩,⟨⟨(R Z323 u8 8),Z3818,Z7680,(R Z323 u8 8)⟩,⟨(R u116 Z1033 116),Z5180,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1734 u38 38),(R Z6096 u70 70),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2947 57),(R Z6927 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z577 10),(R Z4755 u8 8),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1212,Z5416,Z1212,Z1212⟩,⟨(R u108 Z2201 108),(R Z6362 u98 98),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3219,(R Z7065 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z749,(R Z4874 u8 8),Z749,Z749⟩,⟨(R u91 Z1393 91),Z5650,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2445,(R Z6599 u128 128),Z2445,Z2445⟩,⟨Z3434,Z7308,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3697,(R Z7509 u118 118),(R u1 Z89 1)⟩,⟨Z927,Z5099,Z927,Z927⟩,⟨(R u27 Z1558 27),Z5972,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2816,Z6824,Z2816,Z2816⟩⟩,⟨⟨(R u104 Z397 104),Z3858,(R (R Z7720 u110 110) u118 118),(R u104 Z397 104)⟩,⟨Z1109,Z5220,Z1109,Z1109⟩,⟨Z1822,(R Z6145 u110 110),Z1822,Z1822⟩,⟨(R u121 Z2981 121),(R (R Z6949 u70 70) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z642,(R Z4777 u8 8),Z642,Z642⟩,⟨Z1236,Z5462,Z1236,Z1236⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z6472 u110 110),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3270,Z7090,Z3270,Z3270⟩⟩,⟨⟨Z770,(R Z4898 u8 8),Z770,Z770⟩,⟨(R u91 Z1425 91),(R Z5716 u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2541,Z6682,Z2541,Z2541⟩,⟨Z3479,(R (R Z7359 u98 98) u118 118),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R Z7552 u110 110),(R u65 Z130 65)⟩,⟨(R u91 Z964 91),Z5127,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1596 91),Z6011,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2856 u103 103) u117 117),(R Z6850 u110 110),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R u10 Z463 10),Z3883,(R (R Z7757 u98 98) u110 110),(R u10 Z463 10)⟩,⟨Z1155,Z5315,Z1155,Z1155⟩,⟨(R u37 Z1974 37),Z6236,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z6983 u70 70),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z679,(R Z4804 u8 8),Z679,Z679⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5506,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2335,Z6526,Z2335,Z2335⟩,⟨Z3288,(R Z7127 u128 128),Z3288,Z3288⟩⟩,⟨⟨Z796,Z4943,Z796,Z796⟩,⟨(R u85 Z1482 85),Z5748,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2618 u52 52),(R Z6722 u70 70),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3546,(R Z7397 u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3776,(R Z7643 u98 98),(R Z189 u100 100)⟩,⟨(R Z1012 u52 52),(R Z5156 u100 100),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1635,(R Z6058 u70 70),Z1635,Z1635⟩,⟨(R u57 Z2929 57),(R Z6887 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z534,Z4617,(R Z7796 u128 128),Z534⟩,⟨Z1184,(R Z5375 u100 100),Z1184,Z1184⟩,⟨(R u10 Z2126 10),Z6315,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨Z3166,(R (R Z7022 u70 70) u110 110),Z3166,Z3166⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R Z4852 u8 8),(R (R (R Z722 u70 70) u74 74) u110 110),(R (R (R Z722 u70 70) u74 74) u110 110)⟩,⟨(R u27 Z1371 27),Z5566,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2395,(R Z6562 u98 98),Z2395,Z2395⟩,⟨Z3375,(R Z7164 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z818,Z5040,Z818,Z818⟩,⟨Z1515,Z5794,Z1515,Z1515⟩,⟨(R u116 Z2688 116),(R Z6747 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3591,(R Z7433 u128 128),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z7443 u128 128),(R u1 Z9 1)⟩,⟨Z828,Z5054,Z828,Z828⟩,⟨Z1526,Z5804,Z1526,Z1526⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6774,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3786,(R (R Z7651 u98 98) u128 128),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1019 116),Z5163,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1649,(R (R Z6078 u70 70) u110 110),Z1649,Z1649⟩,⟨(R u121 Z2934 121),(R (R Z6895 u70 70) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4735 u8 8),(R (R (R Z7841 u110 110) u118 118) u128 128),(R u91 Z550 91)⟩,⟨(R u85 Z1190 85),Z5388,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2138 u44 44),Z6329,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3174,(R Z7029 u70 70),Z3174,Z3174⟩⟩,⟨⟨Z728,(R Z4858 u8 8),Z728,Z728⟩,⟨(R u91 Z1380 91),Z5575,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,(R Z6577 u110 110),Z2406,Z2406⟩,⟨Z3384,(R Z7172 u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7480 u118 118),(R u1 Z38 1)⟩,⟨Z898,Z5081,Z898,Z898⟩,⟨Z1543,Z5861,Z1543,Z1543⟩,⟨Z2771,(R Z6796 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3825,(R (R Z7691 u98 98) u110 110),(R (R Z348 u69 69) u103 103)⟩,⟨(R u85 Z1070 85),Z5188,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1773,Z6111,Z1773,Z1773⟩,⟨(R u57 Z2952 57),(R Z6934 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4760 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1224 u8 8),Z5432,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2250 108),(R Z6398 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3257,Z7071,Z3257,Z3257⟩⟩,⟨⟨Z755,(R Z4882 u8 8),Z755,Z755⟩,⟨(R u27 Z1398 27),Z5690,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z6664 u110 110) u118 118),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3447,(R Z7337 u110 110),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R Z7521 u128 128),(R u1 Z100 1)⟩,⟨Z933,(R Z5105 u100 100),Z933,Z933⟩,⟨(R u27 Z1566 27),(R Z5989 u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2828,(R Z6833 u110 110),Z2828,Z2828⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3864,(R Z7726 u128 128),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1114,Z5264,Z1114,Z1114⟩,⟨(R u37 Z1880 37),Z6150,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6957 u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z4783 u8 8),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1245,Z5478,Z1245,Z1245⟩,⟨(R u37 Z2278 37),(R Z6490 u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3275,(R Z7108 u98 98),Z3275,Z3275⟩⟩,⟨⟨Z775,(R Z4903 u8 8),Z775,Z775⟩,⟨(R u91 Z1430 91),Z5725,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2560,(R (R Z6705 u118 118) u128 128),Z2560,Z2560⟩,⟨Z3495,Z7368,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z157,Z3756,Z7559,Z157⟩,⟨(R u91 Z979 91),Z5137,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1614,Z6023,Z1614,Z1614⟩,⟨Z2863,(R (R Z6871 u110 110) u118 118),Z2863,Z2863⟩⟩,⟨⟨(R u10 Z478 10),Z3892,(R (R Z7766 u98 98) u118 118),(R u10 Z478 10)⟩,⟨Z1168,Z5325,Z1168,Z1168⟩,⟨(R u104 (R (R Z2062 u100 100) u103 103) 104),(R Z6282 u118 118),(R u104 (R (R Z2062 u100 100) u103 103) 104),(R u104 (R (R Z2062 u100 100) u103 103) 104)⟩,⟨(R u57 Z3112 57),(R (R Z6992 u70 70) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4810 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u10 Z1323 10),Z5526,(R u10 Z1323 10),(R u10 Z1323 10)⟩,⟨Z2348,(R (R Z6545 u98 98) u110 110),Z2348,Z2348⟩,⟨Z3321,(R Z7135 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R Z802 u8 8),(R Z5002 u100 100),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1500,(R Z5770 u100 100),Z1500,Z1500⟩,⟨(R u116 Z2627 116),(R (R Z6730 u70 70) u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3564,Z7406,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R (R Z7450 u98 98) u118 118),(R u1 Z16 1)⟩,⟨(R Z852 u21 21),Z5062,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1530,Z5814,Z1530,Z1530⟩,⟨(R u37 Z2706 37),Z6779,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3805,Z7658,(R (R Z270 u8 8) u38 38)⟩,⟨Z1026,Z5171,Z1026,Z1026⟩,⟨(R Z1657 u128 128),(R Z6084 u70 70),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2940 121),(R (R Z6900 u70 70) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4748 u8 8),(R Z7848 u128 128),(R u91 Z558 91)⟩,⟨Z1201,Z5401,Z1201,Z1201⟩,⟨Z2188,(R Z6338 u118 118),Z2188,Z2188⟩,⟨Z3181,(R (R Z7036 u70 70) u128 128),Z3181,Z3181⟩⟩,⟨⟨Z733,(R (R Z4865 u8 8) u100 100),Z733,Z733⟩,⟨(R u91 Z1384 91),(R Z5598 u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2429 u103 103) u109 109),Z6582,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3390,(R Z7297 u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R (R Z7487 u118 118) u128 128),(R u1 Z42 1)⟩,⟨Z906,Z5086,Z906,Z906⟩,⟨Z1548,Z5871,Z1548,Z1548⟩,⟨(R Z2778 u38 38),(R Z6803 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z384,Z3833,(R (R Z7696 u98 98) u128 128),Z384⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5192,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1789,Z6122,Z1789,Z1789⟩,⟨(R u121 Z2973 121),(R (R Z6940 u70 70) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4764 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1228,Z5450,Z1228,Z1228⟩,⟨(R u108 Z2256 108),(R Z6454 u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3262 u128 128),Z7077,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z760,(R Z4887 u8 8),Z760,Z760⟩,⟨(R u27 Z1402 27),(R Z5709 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2488,(R Z6668 u110 110),Z2488,Z2488⟩,⟨Z3465,(R Z7342 u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7529 u98 98),(R u65 Z116 65)⟩,⟨(R u27 Z938 27),Z5111,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1580 91),Z5995,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2832,(R Z6838 u128 128),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z424 1),Z3874,(R (R Z7735 u98 98) u110 110),(R u1 Z424 1)⟩,⟨(R u85 Z1122 85),Z5294,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1885 37),(R Z6159 u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6973 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4792 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1251,Z5490,Z1251,Z1251⟩,⟨(R u37 Z2287 37),(R Z6512 u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3279,(R Z7115 u118 118),Z3279,Z3279⟩⟩,⟨⟨Z781,Z4915,Z781,Z781⟩,⟨(R Z1469 u21 21),Z5733,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u116 Z2571 116),(R Z6713 u70 70),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3512,(R Z7386 u110 110),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3760,(R Z7633 u98 98),(R Z164 u8 8)⟩,⟨Z989,Z5144,Z989,Z989⟩,⟨Z1622,(R Z6038 u70 70),Z1622,Z1622⟩,⟨(R (R Z2885 u40 40) u52 52),Z6876,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨(R u10 Z484 10),Z4177,(R (R Z7784 u110 110) u118 118),(R u10 Z484 10)⟩,⟨(R u85 Z1176 85),Z5357,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2093 121),Z6295,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3132 121),(R (R Z6999 u70 70) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4819 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1348,(R Z5545 u100 100),Z1348,Z1348⟩,⟨(R Z2354 u38 38),(R Z6549 u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3341,(R Z7142 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z808,Z5010,Z808,Z808⟩,⟨Z1505,(R Z5779 u100 100),Z1505,Z1505⟩,⟨(R u116 Z2674 116),Z6736,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3572,Z7423,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7456,(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5071,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1535,Z5843,Z1535,Z1535⟩,⟨(R Z2722 u21 21),Z6784,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z320,Z3814,(R Z7676 u110 110),Z320⟩,⟨(R u116 Z1030 116),Z5176,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6093 u70 70),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2944 121),(R (R Z6922 u70 70) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4752 u8 8),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1206,Z5413,Z1206,Z1206⟩,⟨(R u108 Z2197 108),(R Z6346 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3209 u110 110) u118 118),Z7059,(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨Z742,(R Z4870 u8 8),Z742,Z742⟩,⟨(R u91 Z1389 91),Z5635,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2435,(R Z6592 u118 118),Z2435,Z2435⟩,⟨Z3417,(R Z7304 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,Z7503,(R u65 Z64 65)⟩,⟨Z922,Z5094,Z922,Z922⟩,⟨Z1552,Z5969,Z1552,Z1552⟩,⟨Z2811,(R Z6819 u98 98),Z2811,Z2811⟩⟩,⟨⟨(R u104 Z388 104),Z3840,Z7703,(R u104 Z388 104)⟩,⟨Z1106,Z5213,Z1106,Z1106⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z6130 u98 98),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u121 Z2978 121),(R (R Z6945 u70 70) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z621,(R Z4768 u8 8),Z621,Z621⟩,⟨Z1233,(R Z5454 u100 100),Z1233,Z1233⟩,⟨(R u108 Z2265 108),Z6459,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3267,Z7083,Z3267,Z3267⟩⟩,⟨⟨Z765,(R Z4892 u8 8),Z765,Z765⟩,⟨(R u91 Z1422 91),(R Z5713 u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2511,(R Z6678 u118 118),Z2511,Z2511⟩,⟨Z3471,(R Z7353 u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,(R Z7536 u118 118),(R u65 Z126 65)⟩,⟨(R u27 Z951 27),Z5115,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u91 Z1590 91),(R Z6008 u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2850,(R (R Z6845 u98 98) u118 118),Z2850,Z2850⟩⟩,⟨⟨(R Z455 u74 74),Z3880,(R (R Z7740 u98 98) u128 128),(R Z455 u74 74)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5305,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u37 Z1971 37),(R Z6166 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6980 u70 70),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4801 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5503,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2330,(R Z6522 u118 118),Z2330,Z2330⟩,⟨Z3283,(R Z7122 u110 110),Z3283,Z3283⟩⟩,⟨⟨Z789,Z4926,Z789,Z789⟩,⟨(R u85 Z1475 85),Z5737,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2606,(R Z6719 u70 70),Z2606,Z2606⟩,⟨Z3540,(R Z7391 u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z178,Z3769,(R Z7640 u118 118),Z178⟩,⟨Z1006,(R Z5150 u100 100),Z1006,Z1006⟩,⟨Z1628,(R Z6044 u70 70),Z1628,Z1628⟩,⟨(R u116 (R u104 Z2904 104) 116),(R Z6883 u128 128),(R u116 (R u104 Z2904 104) 116),(R u116 (R u104 Z2904 104) 116)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4561 u100 100),(R Z7790 u128 128),(R u27 Z522 27)⟩,⟨Z1181,Z5369,Z1181,Z1181⟩,⟨Z2117,(R Z6311 u98 98),Z2117,Z2117⟩,⟨Z3158,(R (R Z7006 u70 70) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z700,(R Z4846 u8 8),Z700,Z700⟩,⟨(R Z1357 u74 74),(R Z5549 u100 100),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2388,(R (R Z6558 u98 98) u118 118),Z2388,Z2388⟩,⟨Z3359,(R (R Z7160 u110 110) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z814,Z5025,Z814,Z814⟩,⟨Z1511,(R Z5786 u100 100),Z1511,Z1511⟩,⟨(R u116 Z2680 116),Z6743,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3578,Z7429,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3641,(R Z7474 u110 110),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z892,Z5076,Z892,Z892⟩,⟨Z1539,Z5850,Z1539,Z1539⟩,⟨Z2762,Z6791,Z2762,Z2762⟩⟩,⟨⟨(R Z324 u8 8),Z3820,(R Z7681 u128 128),(R Z324 u8 8)⟩,⟨(R u116 Z1034 116),Z5181,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1735 u38 38),(R (R Z6098 u70 70) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2948 57),(R (R Z6929 u70 70) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4756 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1214,Z5417,Z1214,Z1214⟩,⟨(R u108 Z2203 108),(R Z6378 u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3233,Z7066,Z3233,Z3233⟩⟩,⟨⟨Z750,(R Z4875 u8 8),Z750,Z750⟩,⟨Z1394,(R Z5653 u100 100),Z1394,Z1394⟩,⟨Z2451,(R Z6600 u128 128),Z2451,Z2451⟩,⟨Z3439,(R Z7314 u110 110),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3706,Z7510,(R u1 Z90 1)⟩,⟨Z929,Z5100,Z929,Z929⟩,⟨(R u27 Z1559 27),Z5974,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2819,(R Z6826 u118 118),Z2819,Z2819⟩⟩,⟨⟨(R u104 Z398 104),Z3859,(R Z7721 u110 110),(R u104 Z398 104)⟩,⟨Z1110,Z5221,Z1110,Z1110⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R Z6146 u110 110),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u121 Z2982 121),(R Z6950 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z643,(R Z4778 u8 8),Z643,Z643⟩,⟨Z1239,(R Z5469 u100 100),Z1239,Z1239⟩,⟨(R u108 Z2272 108),Z6474,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3271,(R Z7092 u118 118),Z3271,Z3271⟩⟩,⟨⟨Z771,(R Z4899 u8 8),Z771,Z771⟩,⟨(R u91 Z1426 91),Z5718,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2547,(R Z6686 u128 128),Z2547,Z2547⟩,⟨Z3483,(R Z7360 u98 98),Z3483,Z3483⟩⟩⟩,⟨⟨⟨Z139,Z3750,(R (R Z7554 u110 110) u118 118),Z139⟩,⟨(R u91 Z967 91),Z5129,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1597 91),(R Z6017 u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2857 u103 103),Z6851,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u10 Z469 10),Z3886,(R (R (R Z7758 u98 98) u110 110) u128 128),(R u10 Z469 10)⟩,⟨Z1156,(R Z5317 u100 100),Z1156,Z1156⟩,⟨(R u104 (R u102 Z2051 102) 104),Z6246,(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,⟨Z3105,(R (R Z6986 u70 70) u110 110),Z3105,Z3105⟩⟩,⟨⟨Z680,(R Z4805 u8 8),Z680,Z680⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5507,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2339,(R Z6529 u128 128),Z2339,Z2339⟩,⟨Z3289,(R Z7128 u98 98),Z3289,Z3289⟩⟩,⟨⟨(R Z798 u8 8),Z4945,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1483,Z5749,Z1483,Z1483⟩,⟨(R Z2619 u52 52),(R (R Z6725 u70 70) u110 110),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3547,Z7399,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3778,(R (R Z7646 u98 98) u110 110),(R Z190 u100 100)⟩,⟨(R Z1013 u52 52),Z5158,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1640,(R (R Z6062 u70 70) u98 98),Z1640,Z1640⟩,⟨(R u121 Z2930 121),(R Z6889 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4669,(R (R Z7834 u110 110) u118 118),(R u91 Z541 91)⟩,⟨(R u85 Z1186 85),(R Z5376 u100 100),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2134,Z6316,Z2134,Z2134⟩,⟨Z3167,(R (R (R Z7024 u70 70) u110 110) u118 118),Z3167,Z3167⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),(R Z4853 u8 8),(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,⟨(R u27 Z1372 27),Z5568,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2398,(R Z6563 u98 98),Z2398,Z2398⟩,⟨Z3376,Z7165,Z3376,Z3376⟩⟩,⟨⟨Z820,Z5041,Z820,Z820⟩,⟨Z1518,Z5796,Z1518,Z1518⟩,⟨(R u116 Z2691 116),Z6764,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3593,(R Z7438 u110 110),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35591 ok35591)
