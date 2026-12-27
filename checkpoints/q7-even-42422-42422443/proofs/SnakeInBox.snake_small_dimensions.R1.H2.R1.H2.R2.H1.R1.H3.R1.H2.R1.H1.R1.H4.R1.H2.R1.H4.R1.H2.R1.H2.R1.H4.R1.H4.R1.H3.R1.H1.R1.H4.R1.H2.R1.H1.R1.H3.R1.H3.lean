import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s34391 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 115457138711704186634616894) (lf 9445624775231123537968) (lf 155653)) (node (lf 1333096279248805926) (lf 810733704162213916) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1859779) (lf 9297870667660967264284) (lf 1859779) (lf 1859779)) (node (lf 15504023779) (lf 1112511164086730778) (lf 15504023779) (lf 15504023779))) (node (node (lf 113811198828687) (lf 3227927) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189365801) (lf 954870334661230632) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925339) (lf 9298275991627431346204) (lf 1925339) (lf 1925339)) (node (lf 16712016041) (lf 114359142055956) (lf 16712016041) (lf 16712016041))) (node (node (lf 1269787) (lf 3375433) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 1026927929504596020) (lf 2023575) (lf 2023575)) (node (lf 14832804037) (lf 7084360466799689891884) (lf 14832804037) (lf 14832804037)) (node (lf 15638077617) (lf 129755526299716) (lf 15638077617) (lf 15638077617))) (node (node (lf 6509813785) (lf 3506547) (lf 6509813785) (lf 6509813785)) (node (lf 103916399599773) (lf 1026937276360065108) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555767837) (lf 9298276011418640646208) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018101) (lf 7231916391796985692180) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1204363) (lf 70927023808577) (lf 8707854102468317904964) (lf 1204363)) (node (lf 32438613270563) (lf 1035913685531148316) (lf 32438613270563) (lf 32438613270563)) (node (lf 56630687899719) (lf 7084324429206577840156) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132963) (lf 990890336124108848) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 10403111059) (lf 3424553) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 810742500255236140) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906611405) (lf 9298023791147809767454) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429613) (lf 129752707727386) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 8043618171440365453450) (lf 3490133) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 1008913531397734458) (lf 16711622837) (lf 16711622837)) (node (lf 14967038103) (lf 9298059827641410191404) (lf 14967038103) (lf 14967038103)) (node (lf 2007267) (lf 15571058780) (lf 2007267) (lf 2007267))) (node (node (lf 2885984291) (lf 3473789) (lf 2885984291) (lf 2885984291)) (node (lf 9298023808194401632412) (lf 1135024766928781398) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298167940976811344028) (lf 9372081019704308629600) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816747) (lf 1071941381091835930) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1543626759) (lf 141304358772929) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577765) (lf 878304192522305566) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012103) (lf 9297942725255005323292) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229124) (lf 1071964475467087940) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 117108525703317) (lf 3375413) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337380) (lf 1144008872681259052) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966972615) (lf 7895981175048344272936) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 12616957994) (lf 1957999) (lf 1957999))) (node (node (lf 121508719730837) (lf 3162463) (lf 121508719730837) (lf 121508719730837)) (node (lf 1126004373065261234) (lf 1008913531800387648) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14295834777) (lf 9150611975841031946284) (lf 14295834777) (lf 14295834777)) (node (lf 8121131093) (lf 1044919785474965518) (lf 8121131093) (lf 8121131093))) (node (node (lf 125906229436579) (lf 756688309610414104) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 1035953271707844708) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612319) (lf 13154803780) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792889672658419772) (lf 7674638258362913259556) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13490266265) (lf 3449251) (lf 13490266265) (lf 13490266265)) (node (lf 61027123585067) (lf 1116999920575774750) (lf 61027123585067) (lf 61027123585067)) (node (lf 647179) (lf 9371846795140289593372) (lf 647179) (lf 647179)) (node (lf 9076870068535266394310) (lf 107761669537806) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10671562903) (lf 3522875) (lf 10671562903) (lf 10671562903)) (node (lf 516135) (lf 1135002772938129454) (lf 516135) (lf 516135)) (node (lf 14295916691) (lf 9298023796645367906344) (lf 14295916691) (lf 14295916691)) (node (lf 16040960209) (lf 15570698288) (lf 16040960209) (lf 16040960209))) (node (node (lf 122606218076303) (lf 3195245) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977629) (lf 1026930675532202056) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241869851) (lf 9371846805035894243374) (lf 6241869851) (lf 6241869851)) (node (lf 16443547829) (lf 1044938477172916238) (lf 16443547829) (lf 16443547829))) (node (node (lf 6912598055) (lf 1026927927625547800) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 1144052856904466556) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321745) (lf 16577822828) (lf 6510321745) (lf 6510321745)) (node (lf 139104664527069) (lf 127555160375338) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 548883) (lf 140204578824415) (lf 1044957171152568368) (lf 548883)) (node (lf 11879653543) (lf 864776899690758172) (lf 11879653543) (lf 11879653543)) (node (lf 97926090784102505085681668) (lf 6862945485923151052828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1112496871106445348) (lf 1876069) (lf 1876069))) (node (node (lf 927837191354310794) (lf 3162395) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3288719401) (lf 1008913530189774888) (lf 3288719401) (lf 3288719401)) (node (lf 1679437) (lf 6420223629252828135454) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 129752305074196) (lf 7449976939) (lf 7449976939))) (node (node (lf 85231410240267290920763402) (lf 3260747) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825639465) (lf 1116999922052169780) (lf 3825639465) (lf 3825639465)) (node (lf 14295802005) (lf 9150422824656682041388) (lf 14295802005) (lf 14295802005)) (node (lf 1071986469257216176) (lf 120959567364166) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 237593) (lf 3408249) (lf 237593) (lf 237593)) (node (lf 106115557138589) (lf 1117009268907638868) (lf 106115557138589) (lf 106115557138589)) (node (lf 105181121531399715726983244) (lf 9371909869724328706120) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17249018041) (lf 1044938477575569428) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1597587) (lf 70926889394241) (lf 1071984267817238596) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1134992877333479452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7896134315035445444742) (lf 8412490002516081475612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497681061) (lf 135805256728624) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 29139004497941) (lf 3162411) (lf 29139004497941) (lf 29139004497941)) (node (lf 864788446912544936) (lf 878307491996762156) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7449747535) (lf 9150539910550412492830) (lf 7449747535) (lf 7449747535)) (node (lf 13429788191944845393964) (lf 96768029491236) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 4093878299) (lf 3424599) (lf 4093878299) (lf 4093878299)) (node (lf 12416524441) (lf 1116999922454822970) (lf 12416524441) (lf 12416524441)) (node (lf 16711868629) (lf 9150539918246993887276) (lf 16711868629) (lf 16711868629)) (node (lf 2023651) (lf 15571075166) (lf 2023651) (lf 2023651))) (node (node (lf 1351717) (lf 3408255) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 1026943873429831776) (lf 4362592315) (lf 4362592315)) (node (lf 1826911) (lf 16577101844) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 8781442897289941483546) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1171591) (lf 17249050817) (lf 1171591) (lf 1171591)) (node (lf 1062952877965025444) (lf 900827138461597726) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128107132035269) (lf 7822257242551085383708) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074083391570215076) (lf 135805256990800) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6641530511650192507012) (lf 3506485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 864786795295408174) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966972559) (lf 9371720700947792756776) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538449985582) (lf 14764703786) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 120958896808084) (lf 3318163) (lf 120958896808084) (lf 120958896808084)) (node (lf 1548349) (lf 1035935129564659776) (lf 1548349) (lf 1548349)) (node (lf 16711950489) (lf 9372062976718496792620) (lf 16711950489) (lf 16711950489)) (node (lf 8389566517) (lf 7231862345302922264590) (lf 8389566517) (lf 8389566517))) (node (node (lf 99517413499013) (lf 810731505138958360) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325179) (lf 1135032463510175844) (lf 17114325179) (lf 17114325179)) (node (lf 8265145767599913156766) (lf 13959299123) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792886373586534460) (lf 8707745998485074772004) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 900812294652477572) (lf 3383707) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 91277957943850287122137102) (lf 1144021518340046878) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99740291233317385855844362) (lf 9298113862040845713436) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9076870067985174806694) (lf 122055320911886) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429642899) (lf 3350935) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 878304193998700596) (lf 1515699) (lf 1515699)) (node (lf 1744981) (lf 9298113868637915480104) (lf 1744981) (lf 1744981)) (node (lf 16040927409) (lf 107764756545596) (lf 16040927409) (lf 16040927409))) (node (node (lf 855771350710796430) (lf 3342701) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33538661785629) (lf 1117002671837872200) (lf 33538661785629) (lf 33538661785629)) (node (lf 104576584825608357357961242) (lf 9150611976940543574062) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040503) (lf 8781532962685419290638) (lf 1040503) (lf 1040503))) (node (node (lf 15503532199) (lf 1134990678310223896) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620231151800) (lf 9371846792941266337816) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025212113) (lf 17180917879) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445872513900345131228) (lf 990899676335603754) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138821) (lf 9445881521099734106302) (lf 1044942878306500668) (lf 1138821)) (node (lf 128104984289445) (lf 954848892238331932) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747322053) (lf 8412471988117571960860) (lf 117111747322053) (lf 117111747322053)) (node (lf 64328745918533) (lf 114361222430762) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 5436219407) (lf 3293467) (lf 5436219407) (lf 5436219407)) (node (lf 4362477613) (lf 1035935127954047016) (lf 4362477613) (lf 4362477613)) (node (lf 6241755205) (lf 8264916051025648255006) (lf 6241755205) (lf 6241755205)) (node (lf 7449960491) (lf 10335109146) (lf 7449960491) (lf 7449960491))) (node (node (lf 87421711769747) (lf 3211601) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543129) (lf 1144021519816441908) (lf 4362543129) (lf 4362543129)) (node (lf 52232641470535) (lf 7822284272944942678060) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007733) (lf 130855172161606) (lf 1007733) (lf 1007733))) (node (node (lf 794653) (lf 3506553) (lf 794653) (lf 794653)) (node (lf 139101174472861) (lf 1144030866671910996) (lf 139101174472861) (lf 139101174472861)) (node (lf 105181121531399715324264476) (lf 9372062992111659581512) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8389615723) (lf 8707745989688981749780) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630683653) (lf 141304359002361) (lf 8781650087062056714310) (lf 4630683653)) (node (lf 59926672416811) (lf 878294296917508126) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 6862972507520915324956) (lf 1646665) (lf 1646665)) (node (lf 130307766132901) (lf 882808889044140092) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 83417800140907063963435012) (lf 3309867) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482931) (lf 1008913530458210348) (lf 1482931) (lf 1482931)) (node (lf 5302181903) (lf 9371954882630858309662) (lf 5302181903) (lf 5302181903)) (node (lf 15906726061) (lf 114360215797796) (lf 15906726061) (lf 15906726061))) (node (node (lf 51131384569883) (lf 3490139) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064422427) (lf 1144021520219095098) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101255833) (lf 9150548925446248644652) (lf 15101255833) (lf 15101255833)) (node (lf 2056403) (lf 15839592556) (lf 2056403) (lf 2056403))) (node (node (lf 55528894308389) (lf 3178881) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 1117015862219309152) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451415) (lf 16577232932) (lf 69825364451415) (lf 69825364451415)) (node (lf 68727732019261) (lf 1044942876024799258) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 10134610055) (lf 17248821441) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877965025444) (lf 1008893187278503966) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15638012101) (lf 9297996768450533867548) (lf 15638012101) (lf 15638012101)) (node (lf 61029808136231) (lf 130857454428270) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7822230220957683957892) (lf 3424567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 963877534318641198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632502292552) (lf 9150368779262130241576) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040911055) (lf 15972810794) (lf 16040911055) (lf 16040911055))) (node (node (lf 6375596059) (lf 3391845) (lf 6375596059) (lf 6375596059)) (node (lf 68723839311931) (lf 1135014321366990912) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117015867253227672) (lf 9150395804158429397038) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980582645) (lf 7231916388498450808846) (lf 16980582645) (lf 16980582645))) (node (node (lf 8412526040113757855906) (lf 878307490654584856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 1117019164512288870) (lf 1581121) (lf 1581121)) (node (lf 9371950412022486253726) (lf 14765416540) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067180221) (lf 1044949473765752868) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 122891) (lf 3260687) (lf 122891) (lf 122891)) (node (lf 131403384938639) (lf 810740301231980584) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925325) (lf 8412724189696705167388) (lf 1925325) (lf 1925325)) (node (lf 15638257865) (lf 140747018862606) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677910037) (lf 3522881) (lf 1677910037) (lf 1677910037)) (node (lf 2023609) (lf 900827139937992756) (lf 2023609) (lf 2023609)) (node (lf 12544308438262509879364) (lf 9372080988917983051816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248919785) (lf 15570796604) (lf 17248919785) (lf 17248919785))) (node (node (lf 999903581552427150) (lf 3285391) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 95509714830349899516968988) (lf 1144024265844047944) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 14832853147) (lf 9298276001523035996206) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 693635709294297108) (lf 2089207) (lf 2089207))) (node (node (lf 15503581351) (lf 711654512359882780) (lf 15503581351) (lf 15503581351)) (node (lf 1597507) (lf 6420178592157042720796) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 806241099852414990) (lf 15101305041) (lf 15101305041)) (node (lf 9335178535360133824700) (lf 7231970450385677025328) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138823) (lf 70927023841401) (lf 8707755023276515573828) (lf 1138823)) (node (lf 15637815465) (lf 1008892087766876188) (lf 15637815465) (lf 15637815465)) (node (lf 8412670170696942895236) (lf 9371702679952213475356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604257418382426148) (lf 882803945067020336) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1812111379) (lf 3227941) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 1135014319756378152) (lf 11879702701) (lf 11879702701)) (node (lf 14832771277) (lf 9371720695450234617886) (lf 14832771277) (lf 14832771277)) (node (lf 1126030764565946594) (lf 108861986488346) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 120407194820755) (lf 3375445) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639513) (lf 954865384912748602) (lf 8120639513) (lf 8120639513)) (node (lf 12618104419007622332438) (lf 9298023798844391161900) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 811091) (lf 129756331606096) (lf 811091) (lf 811091))) (node (node (lf 6510092313) (lf 3375485) (lf 6510092313) (lf 6510092313)) (node (lf 139100905906333) (lf 1026938375871692886) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218653) (lf 9150621006130030886998) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 1044956069761875988) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1613957) (lf 17249067257) (lf 1071986469256413292) (lf 1613957)) (node (lf 33538393350181) (lf 878297595452440606) (lf 33538393350181) (lf 33538393350181)) (node (lf 180325276262468) (lf 8264925057125391384604) (lf 180325276262468) (lf 180325276262468)) (node (lf 134706081079493) (lf 936856486645727300) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 83418980840616371454885892) (lf 3457327) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482805) (lf 1116987274916986924) (lf 1482805) (lf 1482805)) (node (lf 14027448519) (lf 9298275992726942973982) (lf 14027448519) (lf 14027448519)) (node (lf 16980484301) (lf 129753378816036) (lf 16980484301) (lf 16980484301))) (node (node (lf 51131384569877) (lf 3244381) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 954870336271843392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101239497) (lf 9150593961442522431532) (lf 15101239497) (lf 15101239497)) (node (lf 9224480056518695862450) (lf 140753327095916) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88255274414894044026257412) (lf 702645114081869848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 1144037459983581280) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424395685918) (lf 12013928496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889361469) (lf 882795691481841700) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 11342651527) (lf 3293443) (lf 11342651527) (lf 11342651527)) (node (lf 61026184060971) (lf 1026927928028200990) (lf 61026184060971) (lf 61026184060971)) (node (lf 1908937) (lf 9371810766343270563868) (lf 1908937) (lf 1908937)) (node (lf 13208400242012120989734) (lf 90169483231246) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 5838675991) (lf 3359035) (lf 5838675991) (lf 5838675991)) (node (lf 9002857884217955877012) (lf 1026927929101942830) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229322191048) (lf 9297996775047603634216) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773452463) (lf 108863462883376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52228882915343) (lf 3408231) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064438813) (lf 963880284506996808) (lf 33539064438813) (lf 33539064438813)) (node (lf 1794139) (lf 9297996778346138517550) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 8191147080333092323342) (lf 16980549861) (lf 16980549861))) (node (node (lf 8412526040113757855876) (lf 963877532842246168) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268288241712) (lf 1135043458626453624) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010329681) (lf 1900723) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719037) (lf 1153049058962571300) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1269899) (lf 3195157) (lf 1269899) (lf 1269899)) (node (lf 1071961176731410574) (lf 864783496760524840) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1925327) (lf 9371954881531346681884) (lf 1925327) (lf 1925327)) (node (lf 15638241449) (lf 96766955749396) (lf 15638241449) (lf 15638241449))) (node (node (lf 1253527) (lf 3227973) (lf 1253527) (lf 1253527)) (node (lf 1564823) (lf 963877534721294388) (lf 1564823) (lf 1564823)) (node (lf 12544308438262509764628) (lf 8412499018511429255212) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17248919729) (lf 114362363281476) (lf 17248919729) (lf 17248919729))) (node (node (lf 4362330141) (lf 3359091) (lf 4362330141) (lf 4362330141)) (node (lf 139101174472891) (lf 963886881576763476) (lf 139101174472891) (lf 139101174472891)) (node (lf 14698569883) (lf 8265096213702441074752) (lf 14698569883) (lf 14698569883)) (node (lf 1693423836756623476) (lf 6493992585651732906004) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10920724719606218145828) (lf 774704907143184412) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 811075) (lf 7895918118056491204636) (lf 811075) (lf 811075)) (node (lf 1859683) (lf 1071955127135223822) (lf 1859683) (lf 1859683)) (node (lf 70927023726687) (lf 1044942877501194288) (lf 70927023726687) (lf 70927023726687)))))) (node (node (node (node (node (lf 90119) (lf 115457101795695841518534718) (lf 1044949474571059248) (lf 90119)) (node (lf 1333096279248805924) (lf 878300893853155356) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1613893) (lf 9371657643955939688476) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 98417296883748) (lf 15772475619) (lf 15772475619))) (node (node (lf 783713206178758790) (lf 3375385) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622125) (lf 963862688562855976) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794187) (lf 9372062967922403770396) (lf 1794187) (lf 1794187)) (node (lf 15638012073) (lf 120956211920916) (lf 15638012073) (lf 15638012073))) (node (node (lf 32437673631771) (lf 3457353) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 1035926879670681652) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16443482325) (lf 7379508371979579588652) (lf 16443482325) (lf 16443482325)) (node (lf 17248690353) (lf 130855037943876) (lf 17248690353) (lf 17248690353))) (node (node (lf 532511) (lf 3539315) (lf 532511) (lf 532511)) (node (lf 139100906021037) (lf 1035944471856726100) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057693) (lf 9372062987713613070400) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114409) (lf 1044931880505704468) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1335435) (lf 70927023611969) (lf 1044957172494745668) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1035935127148740636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56629748359175) (lf 7379472334386467536924) (lf 56629748359175) (lf 56629748359175)) (node (lf 128108474425541) (lf 999897535378866224) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 14161240211) (lf 3457321) (lf 14161240211) (lf 14161240211)) (node (lf 11879686313) (lf 878300894926897196) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 9150485867354883948574) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590604) (lf 130852219371546) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 8043618172539877081226) (lf 3539285) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 1026922978950807610) (lf 12953526441) (lf 12953526441)) (node (lf 9076798001593970114710) (lf 9371846803936382615596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 129757136912476) (lf 2007251) (lf 2007251))) (node (node (lf 11208532131) (lf 3539325) (lf 11208532131) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 1144031962425442390) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9298167940976811278492) (lf 9372081032898448162936) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816731) (lf 7231916395095520575514) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 2617368583) (lf 17249050873) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 864777999202385950) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646791) (lf 9371729701549977747484) (lf 1646791) (lf 1646791)) (node (lf 9003074085041039229092) (lf 1112519962998456388) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 99516071190661) (lf 3391797) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 1144021519279570988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040714439) (lf 8264916056523206393896) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 13153894442) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103364630364308) (lf 3211615) (lf 103364630364308) (lf 103364630364308)) (node (lf 9224227824150620029082) (lf 1026926277485690944) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711852185) (lf 9298185928430976794668) (lf 16711852185) (lf 16711852185)) (node (lf 8121131061) (lf 8781343811501069385742) (lf 8121131061) (lf 8121131061))) (node (node (lf 99517413531813) (lf 878294296514854936) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 1117018061242564708) (lf 17114341567) (lf 17114341567)) (node (lf 140202699579551) (lf 16577495108) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658288700) (lf 7231970443788607258660) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92369178378372) (lf 3482023) (lf 92369178378372) (lf 92369178378372)) (node (lf 61026049810447) (lf 1134993976845107230) (lf 61026049810447) (lf 61026049810447)) (node (lf 745539) (lf 8265096193911231774748) (lf 745539) (lf 745539)) (node (lf 9076870068535266394278) (lf 108861181181966) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10268893319) (lf 3178813) (lf 10268893319) (lf 10268893319)) (node (lf 516119) (lf 1135014320159031342) (lf 516119) (lf 516119)) (node (lf 14430134419) (lf 9371810772940340330536) (lf 14430134419) (lf 14430134419)) (node (lf 16040960177) (lf 129754184122416) (lf 16040960177) (lf 16040960177))) (node (node (lf 122608365592731) (lf 3244397) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311925) (lf 1026930679290298440) (lf 68723839311925) (lf 68723839311925)) (node (lf 6376087635) (lf 8265096203806836424750) (lf 6376087635) (lf 6376087635)) (node (lf 16443416757) (lf 7305793436785970806798) (lf 16443416757) (lf 16443416757))) (node (node (lf 11342766243) (lf 1035935126880305176) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728433) (lf 6420241640352802766872) (lf 141300197728433) (lf 141300197728433)) (node (lf 8657838173) (lf 15973376110) (lf 8657838173) (lf 8657838173)) (node (lf 139104664527037) (lf 882808885621522474) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548899) (lf 140204578693311) (lf 1071984266475061296) (lf 548899)) (node (lf 15637749927) (lf 878307490923020316) (lf 15637749927) (lf 15637749927)) (node (lf 97926681079912863791333380) (lf 7822176177757792567324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162520133) (lf 936847139790258212) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 7600842271574514024582) (lf 3195163) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362477615) (lf 1026913083346157608) (lf 4362477615) (lf 4362477615)) (node (lf 5436448837) (lf 6641602572536254922782) (lf 5436448837) (lf 5436448837)) (node (lf 7315742763) (lf 130851816718356) (lf 7315742763) (lf 7315742763))) (node (node (lf 85232590831888008332066826) (lf 3293515) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825639449) (lf 1135006071473012788) (lf 3825639449) (lf 3825639449)) (node (lf 121510330671253) (lf 9297996777246626889772) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153052362329948336) (lf 122059079008326) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 4362313753) (lf 3424633) (lf 4362313753) (lf 4362313753)) (node (lf 139101174472885) (lf 1135023663659057236) (lf 139101174472885) (lf 139101174472885)) (node (lf 105180088500219139439820828) (lf 9371954905720602493000) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445854497302812360888) (lf 7305793440084505690132) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597603) (lf 70926620958785) (lf 8191291226307494019142) (lf 1597603)) (node (lf 1417261) (lf 1135014318951071772) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 9150359765465805717532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 125909316706469) (lf 1062947930162167856) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 46731190542357) (lf 3195179) (lf 46731190542357) (lf 46731190542357)) (node (lf 434227) (lf 900827139401121836) (lf 434227) (lf 434227)) (node (lf 5436465167) (lf 8412724190796216795166) (lf 5436465167) (lf 5436465167)) (node (lf 13429788191944442740780) (lf 103365099356196) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 6241361947) (lf 3473751) (lf 6241361947) (lf 6241361947)) (node (lf 16711622825) (lf 1135009370007896122) (lf 16711622825) (lf 16711622825)) (node (lf 14430150809) (lf 9298113870836938735660) (lf 14430150809) (lf 14430150809)) (node (lf 2023635) (lf 129757271130206) (lf 2023635) (lf 2023635))) (node (node (lf 55528894275619) (lf 3441023) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362592303) (lf 1035951068926492768) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701911) (lf 12013748250) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 7231970438291049119770) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1237127) (lf 141304224555201) (lf 1237127) (lf 1237127)) (node (lf 129754184655012) (lf 954849991749959710) (lf 129754184655012) (lf 129754184655012)) (node (lf 14027399365) (lf 8264979100320919928860) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041038983332) (lf 1071971072536854608) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7822122132367603810436) (lf 3522869) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460773) (lf 878307492130979886) (lf 134702859460773) (lf 134702859460773)) (node (lf 16040714383) (lf 6641611585233067819048) (lf 16040714383) (lf 16040714383)) (node (lf 17114718443) (lf 14898937898) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 1116998270033264704) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711753881) (lf 9372080991117006307372) (lf 16711753881) (lf 16711753881)) (node (lf 7852564565) (lf 7305649321597894688782) (lf 7852564565) (lf 7852564565))) (node (node (lf 125906229502117) (lf 878300893584719896) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 1144039659006836836) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194654) (lf 13960110160) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768221) (lf 7674737337554715590692) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 109962438312070) (lf 3162383) (lf 109962438312070) (lf 109962438312070)) (node (lf 97318524477583) (lf 878296496611885096) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695949) (lf 9371900838335818137628) (lf 1695949) (lf 1695949)) (node (lf 15638257893) (lf 15570419726) (lf 15638257893) (lf 15638257893))) (node (node (lf 10671546503) (lf 3375425) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 864790093830291508) (lf 1564857) (lf 1564857)) (node (lf 46734814781461) (lf 9298167911833444024360) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248936145) (lf 114361826410556) (lf 17248936145) (lf 17248936145))) (node (node (lf 999886538786652302) (lf 3162479) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723570810925) (lf 1135017066589290568) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967087323) (lf 9371972905825460846638) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 1044949472289357838) (lf 974951) (lf 974951))) (node (node (lf 11745419427) (lf 1135014318682636312) (lf 11745419427) (lf 11745419427)) (node (lf 1153027620231151792) (lf 9371954879332323426328) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321425) (lf 17181892736) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513900345131196) (lf 127556502716458) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1204357) (lf 9445881521099733975230) (lf 9445615774628938547260) (lf 1204357)) (node (lf 12416524453) (lf 954870333855924252) (lf 12416524453) (lf 12416524453)) (node (lf 8412670172896167502018) (lf 8486258964412544385052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162274341) (lf 135804584968234) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 663601) (lf 3326235) (lf 663601) (lf 663601)) (node (lf 4362477609) (lf 1116985075893731368) (lf 4362477609) (lf 4362477609)) (node (lf 7315497029) (lf 8412490003615593103390) (lf 7315497029) (lf 7315497029)) (node (lf 16040960235) (lf 96767358402586) (lf 16040960235) (lf 16040960235))) (node (node (lf 102815008792731) (lf 3244369) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 864793392365174842) (lf 8120705081) (lf 8120705081)) (node (lf 52232641372183) (lf 8265006130714777223212) (lf 52232641372183) (lf 52232641372183)) (node (lf 958563) (lf 120960238452816) (lf 958563) (lf 958563))) (node (node (lf 6510092317) (lf 3539321) (lf 6510092317) (lf 6510092317)) (node (lf 103915996946589) (lf 1008923973604081750) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103322218709) (lf 9372081006510169096264) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 8781541973183208931348) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630814725) (lf 17249067261) (lf 1044956073788407888) (lf 4630814725)) (node (lf 33538124898341) (lf 774706006654812190) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120453701) (lf 7084333436405832597532) (lf 44535120453701) (lf 44535120453701)) (node (lf 134705812644037) (lf 1112511166368432188) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 83418980732527781374738436) (lf 3326251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532083) (lf 1026915282369413164) (lf 1532083) (lf 1532083)) (node (lf 7449862223) (lf 9150611968144450551838) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639781) (lf 120957285662756) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 4093878293) (lf 3539291) (lf 4093878293) (lf 4093878293)) (node (lf 67624059232299) (lf 900825487919087680) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711868617) (lf 9298122878036193493036) (lf 16711868617) (lf 16711868617)) (node (lf 2056371) (lf 15973810286) (lf 2056371) (lf 2056371))) (node (node (lf 55528894341157) (lf 3309953) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 1117015865977405536) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418591) (lf 1466410) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889558125) (lf 1153049058291482650) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11208351879) (lf 9482770506747171569856) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1008893184392585246) (lf 1433647) (lf 1433647)) (node (lf 15638077641) (lf 9371783744745506291740) (lf 15638077641) (lf 15638077641)) (node (lf 13208400242012121219142) (lf 140753059078272) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7822230220957885309060) (lf 3473719) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 1008901983371526190) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206735) (lf 9297942731852075089960) (lf 15101206735) (lf 15101206735)) (node (lf 16040911023) (lf 17180917802) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080563215) (lf 3457381) (lf 2080563215) (lf 2080563215)) (node (lf 33539064504365) (lf 1144019867797536832) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117010369560772760) (lf 9297969756748374245422) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16712114405) (lf 7305703364793423233038) (lf 16712114405) (lf 16712114405))) (node (node (lf 8412490009117514285188) (lf 900827138058944536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 1135033563021803622) (lf 70922862567473) (lf 70922862567473)) (node (lf 1843297) (lf 16577691740) (lf 1843297) (lf 1843297)) (node (lf 139105067049149) (lf 8781587017975575740452) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 221195) (lf 3293455) (lf 221195) (lf 221195)) (node (lf 855780697969049742) (lf 878300894658461736) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679499) (lf 8486511165991677591580) (lf 1679499) (lf 1679499)) (node (lf 15638257833) (lf 84672327663636) (lf 15638257833) (lf 15638257833))) (node (node (lf 1261038683667218452) (lf 3547567) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564851) (lf 954862086377865268) (lf 1564851) (lf 1564851)) (node (lf 12544200348022960848916) (lf 7379481350381815316524) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 15906709713) (lf 129754989428796) (lf 15906709713) (lf 15906709713))) (node (node (lf 8191210140077751713934) (lf 3309935) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187765) (lf 1144024264971190339) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967070931) (lf 9371846808334429126708) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 7231817312605183361044) (lf 2023655) (lf 2023655))) (node (node (lf 15503515783) (lf 878288799225069596) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 6862900449926877265948) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 882803942785318926) (lf 17248821469) (lf 17248821469)) (node (lf 9445872510601273245884) (lf 7305793455477668479024) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1204359) (lf 70927023841377) (lf 8781541999571487998020) (lf 1204359)) (node (lf 15637881001) (lf 1008913529384468508) (lf 15637881001) (lf 15637881001)) (node (lf 8412670172895966150788) (lf 6420241642551826022428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134568224772871192612) (lf 1112496871911751728) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 5570207763) (lf 3309861) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783081) (lf 1144006673658003496) (lf 106114751783081) (lf 106114751783081)) (node (lf 15906513101) (lf 7084333437505344225310) (lf 15906513101) (lf 15906513101)) (node (lf 1941613) (lf 114359544709146) (lf 1941613) (lf 1941613))) (node (node (lf 6862900449933387776138) (lf 3391829) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 954870335869190202) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248573974) (lf 9371810775139363586092) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 111830139851395718072385586) (lf 130855843250256) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 794689) (lf 3391869) (lf 794689) (lf 794689)) (node (lf 7084401006900703232156) (lf 1117010364661170262) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139103053717661) (lf 9298185957018279116896) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599019) (lf 1044957169273520148) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074183301) (lf 141304358969537) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 810734803673841694) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 8412499009715336232988) (lf 13490512069) (lf 13490512069)) (node (lf 134706081079461) (lf 1112503470323793988) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 83418980840616371656237060) (lf 3178801) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538930286613) (lf 1116999921515298860) (lf 33538930286613) (lf 33538930286613)) (node (lf 14966989007) (lf 6862963506918730334248) (lf 14966989007) (lf 14966989007)) (node (lf 16980484269) (lf 130852890460196) (lf 16980484269) (lf 16980484269))) (node (node (lf 103914386186389) (lf 3277149) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 963875882702389312) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950549) (lf 9298167914032467279916) (lf 16711950549) (lf 16711950549)) (node (lf 2007157) (lf 666610812995141646) (lf 2007157) (lf 2007157))) (node (node (lf 95119098552483) (lf 878287699444989976) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341855) (lf 1144037459110920259) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862871) (lf 11812134960) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727329366109) (lf 990882084149346340) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11342651525) (lf 3318163) (lf 11342651525) (lf 11342651525)) (node (lf 61026184060967) (lf 1035914785042776094) (lf 61026184060967) (lf 61026184060967)) (node (lf 745549) (lf 7822320292945868685340) (lf 745549) (lf 745549)) (node (lf 128108608643239) (lf 9529802766) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5838725143) (lf 3391803) (lf 5838725143) (lf 5838725143)) (node (lf 466983) (lf 1035935128356700206) (lf 466983) (lf 466983)) (node (lf 5839167571) (lf 9371783751342576058408) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 114361021104176) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87421577519247) (lf 3457383) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860077) (lf 1008916277022687304) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376104027) (lf 8265006131814288850990) (lf 6376104027) (lf 6376104027)) (node (lf 16980549845) (lf 1044931880103051278) (lf 16980549845) (lf 16980549845))) (node (node (lf 1368103) (lf 1008889888743620632) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 1144050654123114616) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338129) (lf 1900663) (lf 6510338129) (lf 6510338129)) (node (lf 141304224653533) (lf 846773490995822634) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1171471) (lf 3227925) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 878307491728326696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695883) (lf 9150611967044938924060) (lf 1695883) (lf 1695883)) (node (lf 136904835899593) (lf 103364025614356) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12416393365) (lf 3260741) (lf 12416393365) (lf 12416393365)) (node (lf 2023615) (lf 1008905281906409524) (lf 2023615) (lf 2023615)) (node (lf 14832804051) (lf 9150368781461153497132) (lf 14832804051) (lf 14832804051)) (node (lf 15906513073) (lf 120959433146436) (lf 15906513073) (lf 15906513073))) (node (node (lf 6509813789) (lf 3391859) (lf 6509813789) (lf 6509813789)) (node (lf 103916399665325) (lf 1008922874092453972) (lf 103916399665325) (lf 103916399665325)) (node (lf 16846119067) (lf 9150593972437638709312) (lf 16846119067) (lf 16846119067)) (node (lf 13872528070710259515448) (lf 7231862348601457147924) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10920724719606218145828) (lf 878296495806578716) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1614019) (lf 8264852999531353325596) (lf 1614019) (lf 1614019)) (node (lf 6913040483) (lf 882803943187972116) (lf 6913040483) (lf 6913040483)) (node (lf 69827243663455) (lf 8781532981377116962864) (lf 69827243663455) (lf 69827243663455)))))) (node (node (node (node (node (lf 548871) (lf 141304358985951) (lf 8707800048277673082928) (lf 548871)) (node (lf 97318121824421) (lf 837755301926486044) (lf 97318121824421) (lf 97318121824421)) (node (lf 55531042054213) (lf 6346436651858344083484) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 806241101328810020) (lf 15504007331) (lf 15504007331))) (node (node (lf 927828394254614662) (lf 3408153) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288719405) (lf 963877533915988008) (lf 3288719405) (lf 3288719405)) (node (lf 1925259) (lf 9372080982320913285148) (lf 1925259) (lf 1925259)) (node (lf 9150634525732254580904) (lf 122055723565076) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 32437673615379) (lf 3162443) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515577) (lf 1035935128759353396) (lf 1515577) (lf 1515577)) (node (lf 14832803989) (lf 8264952087519248678956) (lf 14832803989) (lf 14832803989)) (node (lf 1153052362330144976) (lf 140750642741316) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 794655) (lf 3252619) (lf 794655) (lf 794655)) (node (lf 139100906021021) (lf 1035944475614822484) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556749) (lf 9372081002112122585152) (lf 68725718556749) (lf 68725718556749)) (node (lf 16712114361) (lf 7231970434992514236436) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1597579) (lf 70926889590881) (lf 9445732872617296904260) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 1116978478823964700) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 98531217821735768226848834) (lf 7822194192156302082076) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108474425509) (lf 1112511165563125808) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 7748434236364146507923) (lf 3506473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 878304193461829676) (lf 12953460909) (lf 12953460909)) (node (lf 5436465223) (lf 9371846796239801221150) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590572) (lf 140747824168986) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1286173) (lf 3359063) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 1026927929907249210) (lf 12953526425) (lf 12953526425)) (node (lf 15101255893) (lf 7896161321232462676012) (lf 15101255893) (lf 15101255893)) (node (lf 2007219) (lf 130856648556636) (lf 2007219) (lf 2007219))) (node (node (lf 15235063971) (lf 3359103) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808193998979228) (lf 1144031966183538774) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9298154428528259072156) (lf 12013649934) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816699) (lf 8191147086930162090010) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764852231) (lf 141304224751809) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884133) (lf 878307491057238046) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012103) (lf 8264952078723155656732) (lf 15638012103) (lf 15638012103)) (node (lf 8707908163813707907236) (lf 1112511167039520838) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 117110136316053) (lf 3424565) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568007182266614972436) (lf 878300895061114926) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 13893165199) (lf 9150359772062875484200) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538450182222) (lf 13288128554) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 120956816408724) (lf 3277151) (lf 120956816408724) (lf 120956816408724)) (node (lf 1126003273486450842) (lf 1026927930309902400) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711950537) (lf 9371972904725949218860) (lf 16711950537) (lf 16711950537)) (node (lf 8389566565) (lf 9445426598155821203470) (lf 8389566565) (lf 8389566565))) (node (node (lf 125905692598437) (lf 878296495538143256) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325103) (lf 1117018065000661092) (lf 12819325103) (lf 12819325103)) (node (lf 140202699514015) (lf 13289021510) (lf 140202699514015) (lf 140202699514015)) (node (lf 114852675792889672121417788) (lf 8117450188125295378468) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 109961364422788) (lf 3514795) (lf 109961364422788) (lf 109961364422788)) (node (lf 91276186993368266130636814) (lf 1135014319085289502) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 876611) (lf 8412670146501176623132) (lf 876611) (lf 876611)) (node (lf 9076843046387410583718) (lf 114358739402766) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14429659287) (lf 3277117) (lf 14429659287) (lf 14429659287)) (node (lf 319511) (lf 1144009972192886830) (lf 319511) (lf 319511)) (node (lf 14698569875) (lf 9371846801737359360040) (lf 14698569875) (lf 14698569875)) (node (lf 17248936169) (lf 130853695766576) (lf 17248936169) (lf 17248936169))) (node (node (lf 122606218043535) (lf 3260781) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 1035937878545055816) (lf 68723839311917) (lf 68723839311917)) (node (lf 8255168603) (lf 9298113871936450363438) (lf 8255168603) (lf 8255168603)) (node (lf 9298276040562678857908) (lf 8117450176030667472910) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 11745435815) (lf 1116976279800709144) (lf 11745435815) (lf 11745435815)) (node (lf 869299194305118384) (lf 6641602569237720039448) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8657838161) (lf 16577839214) (lf 8657838161) (lf 8657838161)) (node (lf 139104664395965) (lf 127555965780010) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140203773386943) (lf 7305793462074738245692) (lf 77978150488493595035746308)) (node (lf 101716705222821) (lf 900805696709787676) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115941660810297348) (lf 7895963154052764991516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930162520101) (lf 98418102239274) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 401423) (lf 3244315) (lf 401423) (lf 401423)) (node (lf 35737416605737) (lf 1026927928699289640) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241787981) (lf 7822194193255813709854) (lf 6241787981) (lf 6241787981)) (node (lf 7449960547) (lf 140747421515796) (lf 7449960547) (lf 7449960547))) (node (node (lf 85232590957989897477251082) (lf 3342667) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639541) (lf 1135014320561684532) (lf 8120639541) (lf 8120639541)) (node (lf 9003002017000365523092) (lf 9371783753541599313964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153052362061512880) (lf 15570878534) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 6509797401) (lf 3449251) (lf 6509797401) (lf 6509797401)) (node (lf 106115557073053) (lf 1135023667417153620) (lf 106115557073053) (lf 106115557073053)) (node (lf 105181121531399715726917660) (lf 9371972920119112007752) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2056315) (lf 8117450179329202356244) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 14167680482238421270592) (lf 1044949476047454278) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1144000076588236828) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 9297933718055750565916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134706081112293) (lf 1071955129416925232) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 46732801155093) (lf 3244331) (lf 46732801155093) (lf 46732801155093)) (node (lf 483379) (lf 954870334929666092) (lf 483379) (lf 483379)) (node (lf 6375989319) (lf 9150593953745941037086) (lf 6375989319) (lf 6375989319)) (node (lf 15906726117) (lf 107763145932836) (lf 15906726117) (lf 15906726117))) (node (node (lf 33537051025429) (lf 3490135) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622809) (lf 1135014320964337722) (lf 16711622809) (lf 16711622809)) (node (lf 15101255881) (lf 9371900847131911159852) (lf 15101255881) (lf 15101255881)) (node (lf 2023603) (lf 130856782774366) (lf 2023603) (lf 2023603))) (node (node (lf 29140078370853) (lf 3506559) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 1035951066443415619) (lf 4362592287) (lf 4362592287)) (node (lf 53332690001951) (lf 16577151002) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 8191201130125690634266) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1368199) (lf 17249018081) (lf 1368199) (lf 1368199)) (node (lf 129754989985965) (lf 954870333990141982) (lf 129754989985965) (lf 129754989985965)) (node (lf 15638012101) (lf 8412553052910864777244) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 135805257105502) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309074) (lf 3359031) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 900827139535339566) (lf 134702859460757) (lf 134702859460757)) (node (lf 1712209) (lf 7895990182247599030312) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 1900586) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080595991) (lf 3309923) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026797) (lf 1116999922857476160) (lf 35738222026797) (lf 35738222026797)) (node (lf 1117015867253227720) (lf 6862999539014284247086) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 7852564533) (lf 882783596853936142) (lf 7852564533) (lf 7852564533))) (node (node (lf 125906229436549) (lf 878304192119652376) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 1144039662764933220) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 13959618640) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768189) (lf 1044943976207532068) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 109962438312068) (lf 3211535) (lf 109962438312068) (lf 109962438312068)) (node (lf 105015240155279) (lf 783718703467708456) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679555) (lf 8265105201110486532124) (lf 1679555) (lf 1679555)) (node (lf 128108608659625) (lf 129751902421006) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14429708439) (lf 3408193) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 878307492533633076) (lf 1515687) (lf 1515687)) (node (lf 51132995510293) (lf 9371954888128416448552) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248936113) (lf 120958896275516) (lf 17248936113) (lf 17248936113))) (node (node (lf 999903581552459926) (lf 3211631) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570810909) (lf 1135017070347386952) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832853203) (lf 9150620984139798331438) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 1044956069359222798) (lf 974935) (lf 974935))) (node (node (lf 15503515811) (lf 1143997877564981272) (lf 15503515811) (lf 15503515811)) (node (lf 1153027620231119024) (lf 6198817663272125448220) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821471) (lf 98415820488718) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513900345000124) (lf 1071964470836232234) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1335429) (lf 9445881518900173848766) (lf 8117459212916736180292) (lf 1335429)) (node (lf 15637749925) (lf 963856091493089308) (lf 15637749925) (lf 15637749925)) (node (lf 7822338331541218279556) (lf 9150341751067296202780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 64328208785445) (lf 15570722858) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1204243) (lf 3244321) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681343016) (lf 1116999921246863400) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7315628109) (lf 9150359766565317345310) (lf 7315628109) (lf 7315628109)) (node (lf 15906726115) (lf 103364428267546) (lf 15906726115) (lf 15906726115))) (node (node (lf 120407194837147) (lf 3293521) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825541145) (lf 878307492936286266) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856248672326) (lf 8412580083304722071596) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 958547) (lf 122059750096976) (lf 958547) (lf 958547))) (node (node (lf 532505) (lf 3187075) (lf 532505) (lf 532505)) (node (lf 139100905971885) (lf 1008923977362178134) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890928797) (lf 8412724220483030745172) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833435) (lf 8117504222524730900500) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1220741) (lf 141304359002337) (lf 8781641085360360095824) (lf 1220741)) (node (lf 59926403964965) (lf 878296495940796446) (lf 59926403964965) (lf 59926403964965)) (node (lf 1477224663142154308) (lf 7822203199355556839452) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 134705812644005) (lf 127555966754876) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 83418980840616371656237074) (lf 3359023) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1466531) (lf 1026927928967725100) (lf 1466531) (lf 1466531)) (node (lf 6375989263) (lf 9298185920734395400222) (lf 6375989263) (lf 6375989263)) (node (lf 16980484325) (lf 122056797306916) (lf 16980484325) (lf 16980484325))) (node (node (lf 6241361941) (lf 3178845) (lf 6241361941) (lf 6241361941)) (node (lf 67623924883483) (lf 900827140743299136) (lf 67623924883483) (lf 67623924883483)) (node (lf 14430052505) (lf 9371909854331165917228) (lf 14430052505) (lf 14430052505)) (node (lf 1859795) (lf 17181769856) (lf 1859795) (lf 1859795))) (node (node (lf 55528894275589) (lf 107215269134347) (lf 55528894275589) (lf 55528894275589)) (node (lf 8523341883) (lf 1135030260728823904) (lf 8523341883) (lf 8523341883)) (node (lf 105784551419033653416149022) (lf 2023466) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492573) (lf 792723697592254500) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13355835527) (lf 3162371) (lf 13355835527) (lf 13355835527)) (node (lf 34637904994347) (lf 1008913529518686238) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712329) (lf 9150449837458353291292) (lf 1712329) (lf 1712329)) (node (lf 13208400242012121219110) (lf 81373390077966) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1237015) (lf 3506487) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 1008913530592428078) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 9371729708147047514152) (lf 15101206733) (lf 15101206733)) (node (lf 17114718415) (lf 103365904662576) (lf 17114718415) (lf 17114718415))) (node (node (lf 6375596055) (lf 3539301) (lf 6375596055) (lf 6375596055)) (node (lf 33539064504349) (lf 1144021520621748288) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117015867253129368) (lf 7084387489496965791790) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114389) (lf 7674638246268285353998) (lf 16712114389) (lf 16712114389))) (node (node (lf 8412526037914533249156) (lf 954870333587488792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8657575997) (lf 1144040762276560998) (lf 8657575997) (lf 8657575997)) (node (lf 70925010329693) (lf 16577708126) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719085) (lf 1044956070835617828) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 352267) (lf 3326223) (lf 352267) (lf 352267)) (node (lf 1071961176731410598) (lf 837761898996252712) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695939) (lf 9150593952646429409308) (lf 1695939) (lf 1695939)) (node (lf 16712016101) (lf 90169885884436) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268893333) (lf 3178821) (lf 10268893333) (lf 10268893333)) (node (lf 1466535) (lf 954870335466537012) (lf 1466535) (lf 1466535)) (node (lf 12544308438262509879316) (lf 7822203208151649861676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 15906709681) (lf 140750105870396) (lf 15906709681) (lf 15906709681))) (node (node (lf 2080612377) (lf 3342703) (lf 2080612377) (lf 2080612377)) (node (lf 106115557187757) (lf 1144024269602144328) (lf 106115557187757) (lf 106115557187757)) (node (lf 16846151899) (lf 9371846811632964010042) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 8117261028144852451348) (lf 2023639) (lf 2023639))) (node (node (lf 8486285992611741450374) (lf 756690508633669660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 7379409283991684235292) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 127555362471950) (lf 17248821457) (lf 17248821457)) (node (lf 2089087) (lf 7674728336952530599984) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335431) (lf 70927023841345) (lf 1044949475913236548) (lf 1335431)) (node (lf 8560118009301034123428) (lf 1026906486276390940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 6641602571436743295004) (lf 1630279) (lf 1630279)) (node (lf 13134604253569890156580) (lf 891811144321777712) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5570256915) (lf 3375401) (lf 5570256915) (lf 5570256915)) (node (lf 11879702697) (lf 1144021519011135528) (lf 11879702697) (lf 11879702697)) (node (lf 14832738501) (lf 9297942726354516951070) (lf 14832738501) (lf 14832738501)) (node (lf 68726792478821) (lf 120956614574106) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 8043492070650799079562) (lf 3424597) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 963877535123947578) (lf 12416622761) (lf 12416622761)) (node (lf 14967038163) (lf 8265042159511796252716) (lf 14967038163) (lf 14967038163)) (node (lf 2023669) (lf 140751448047696) (lf 2023669) (lf 2023669))) (node (node (lf 10625756967207314882584) (lf 3416479) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 9298023808194401697964) (lf 1117010368419266646) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976811344076) (lf 9298276029010826690656) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599003) (lf 1062977065341255700) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221666949) (lf 17249067233) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723173) (lf 878300893987373086) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512069) (lf 8486285986010308657180) (lf 13490512069) (lf 13490512069)) (node (lf 130307497435301) (lf 127556503625796) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 99516071190675) (lf 3211569) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661720085) (lf 1135001673426501676) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040730831) (lf 7084324435803647606824) (lf 16040730831) (lf 16040730831)) (node (lf 139104127590605) (lf 140748495257636) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 121506572230805) (lf 3293533) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001394393243) (lf 963877535526600768) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101239449) (lf 9371954890327439704108) (lf 15101239449) (lf 15101239449)) (node (lf 8389599349) (lf 1044916486940033038) (lf 8389599349) (lf 8389599349))) (node (node (lf 99517145063587) (lf 711652313336627224) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575611) (lf 1144037463741677664) (lf 12953575611) (lf 12953575611)) (node (lf 123710025162911) (lf 16577331248) (lf 123710025162911) (lf 123710025162911)) (node (lf 68726792364093) (lf 7231916400593078714404) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13490135173) (lf 3326211) (lf 13490135173) (lf 13490135173)) (node (lf 61026184060943) (lf 1035935127282958366) (lf 61026184060943) (lf 61026184060943)) (node (lf 876621) (lf 8265042150715703230492) (lf 876621) (lf 876621)) (node (lf 131407277777095) (lf 96766553096206) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 84023517438318590189256710) (lf 3440955) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 466967) (lf 1116988374428614702) (lf 466967) (lf 466967)) (node (lf 6107603027) (lf 8265006128515753967656) (lf 6107603027) (lf 6107603027)) (node (lf 16040960233) (lf 120958090969136) (lf 16040960233) (lf 16040960233))) (node (node (lf 122606218076311) (lf 3539303) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860061) (lf 1008916274136809539) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869907) (lf 8412580084404233699374) (lf 6241869907) (lf 6241869907)) (node (lf 16980549813) (lf 7231970431693979353102) (lf 16980549813) (lf 16980549813))) (node (node (lf 3154452519) (lf 1008913529116033048) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744829) (lf 1144050657881211000) (lf 141300197744829) (lf 141300197744829)) (node (lf 8657838175) (lf 2023656) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653501) (lf 882802288551657514) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 3154370575) (lf 3277077) (lf 3154370575) (lf 3154370575)) (node (lf 1071961176664227982) (lf 900827139132686376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794243) (lf 9298185919634883772444) (lf 1794243) (lf 1794243)) (node (lf 136904835899561) (lf 107762072190996) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1253525) (lf 3293509) (lf 1253525) (lf 1253525)) (node (lf 1368215) (lf 1008913530995081268) (lf 1368215) (lf 1368215)) (node (lf 14295916741) (lf 9297942734051098345516) (lf 14295916741) (lf 14295916741)) (node (lf 17248886993) (lf 122058944790596) (lf 17248886993) (lf 17248886993))) (node (node (lf 253977) (lf 3424627) (lf 253977) (lf 253977)) (node (lf 103916399665309) (lf 1008922877850550356) (lf 103916399665309) (lf 103916399665309)) (node (lf 1810525) (lf 9298167925027583557696) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583224) (lf 8117306064141126238228) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1333091880732508196) (lf 783712106397941788) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1630403) (lf 8412426952121298173980) (lf 1630403) (lf 1630403)) (node (lf 7181475939) (lf 1112496870032703508) (lf 7181475939) (lf 7181475939)) (node (lf 115457138711704186634747998) (lf 7674737344151785357360) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))))) (node (node (node (node (node (lf 286739) (lf 141304358756543) (lf 8191345257408394657840) (lf 286739)) (node (lf 11342766245) (lf 878304192388087836) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115943860034904130) (lf 6420223628153316507676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8634112179769926238370) (lf 882803944261713956) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 927837190347636870) (lf 3490073) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737416622121) (lf 1008898684836642856) (lf 35737416622121) (lf 35737416622121)) (node (lf 8634058124478226382986) (lf 6346436652957855711262) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1925227) (lf 15570468884) (lf 1925227) (lf 1925227))) (node (node (lf 50031738740763) (lf 3195211) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543157) (lf 1116991672963498036) (lf 4362543157) (lf 4362543157)) (node (lf 16443416773) (lf 7822257251347178405932) (lf 16443416773) (lf 16443416773)) (node (lf 1153052362330144944) (lf 114362497499206) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 6510092319) (lf 3375481) (lf 6510092319) (lf 6510092319)) (node (lf 106115557138605) (lf 1117009265149542484) (lf 106115557138605) (lf 106115557138605)) (node (lf 68725718556701) (lf 9371900862525073948744) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018089) (lf 8117414150532183326740) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1335443) (lf 70926889590849) (lf 1062977068562481220) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 1116999920441557020) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 98531217785703672605851654) (lf 8264916049926136627228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497681093) (lf 127555362750512) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1220629) (lf 3522857) (lf 1220629) (lf 1220629)) (node (lf 12953460905) (lf 864785695783780396) (lf 12953460905) (lf 12953460905)) (node (lf 6376005711) (lf 8265096195010743402526) (lf 6376005711) (lf 6376005711)) (node (lf 13429720636300764741676) (lf 11006197796) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1946378261) (lf 3408215) (lf 1946378261) (lf 1946378261)) (node (lf 16711688377) (lf 1116994971498381370) (lf 16711688377) (lf 16711688377)) (node (lf 14430150857) (lf 8265096202707324796972) (lf 14430150857) (lf 14430150857)) (node (lf 2056439) (lf 140752253354076) (lf 2056439) (lf 2056439))) (node (node (lf 1017911383462019235) (lf 3383707) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1564735) (lf 1026943869671735392) (lf 1564735) (lf 1564735)) (node (lf 9298167940976408625308) (lf 16577052686) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16846250171) (lf 1044931880908357658) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764917767) (lf 17249050849) (lf 4764917767) (lf 4764917767)) (node (lf 103365905588388) (lf 900806796221415454) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027399365) (lf 7379535384781250838556) (lf 14027399365) (lf 14027399365)) (node (lf 9003056068993060733092) (lf 135805256908870) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 117110136348821) (lf 3473717) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447589) (lf 878304193596047406) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040845519) (lf 9297933724652820332584) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 13959299114) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 120958896808090) (lf 3293535) (lf 120958896808090) (lf 120958896808090)) (node (lf 1126004372998078618) (lf 1035933476740448320) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101141145) (lf 9298276000423524368428) (lf 15101141145) (lf 15101141145)) (node (lf 8389566549) (lf 6493992582353198022670) (lf 8389566549) (lf 8389566549))) (node (node (lf 125906229469349) (lf 878297595049787416) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325087) (lf 1135032459752079460) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194702) (lf 16577511494) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852565098911132447113276) (lf 1044942876695887908) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 109962438164612) (lf 3547567) (lf 109962438164612) (lf 109962438164612)) (node (lf 91277957943850287122169894) (lf 1144001176099864606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 876635) (lf 9150539909450900865052) (lf 876635) (lf 876635)) (node (lf 9076870068535266164902) (lf 120955809267726) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671546515) (lf 3326269) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123072213014) (lf 1144021519413788718) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8043744303020015894674) (lf 8265096200508301541416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040927441) (lf 140749300564016) (lf 16040927441) (lf 16040927441))) (node (node (lf 122608365592719) (lf 3309933) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311901) (lf 1117002668079775816) (lf 68723839311901) (lf 68723839311901)) (node (lf 6376087579) (lf 9298167915131978907694) (lf 6376087579) (lf 6376087579)) (node (lf 991351) (lf 1044942875219492878) (lf 991351) (lf 991351))) (node (node (lf 11342766215) (lf 1116999920173121560) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545776) (lf 9150359763266782461976) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321437) (lf 17181335680) (lf 15101321437) (lf 15101321437)) (node (lf 139104127525053) (lf 891820483057057834) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1106053) (lf 9445881521099734106334) (lf 8117450201319434911804) (lf 1106053)) (node (lf 11879653541) (lf 900827138327379996) (lf 11879653541) (lf 11879653541)) (node (lf 97926681115943859833552900) (lf 8264898035527627112476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 55531981545509) (lf 107764152565802) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 663567) (lf 3277083) (lf 663567) (lf 663567)) (node (lf 3288703017) (lf 1035920282600914984) (lf 3288703017) (lf 3288703017)) (node (lf 7315529805) (lf 7895981169550786134046) (lf 7315529805) (lf 7315529805)) (node (lf 8255299691) (lf 90170288537626) (lf 8255299691) (lf 8255299691))) (node (node (lf 85232590957988797898440714) (lf 3178833) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543145) (lf 1144013270727770164) (lf 4362543145) (lf 4362543145)) (node (lf 1761367) (lf 7379562415175108132908) (lf 1761367) (lf 1761367)) (node (lf 1153051262549885104) (lf 129755660517446) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 532509) (lf 3473785) (lf 532509) (lf 532509)) (node (lf 139101174472877) (lf 1144030862913814612) (lf 139101174472877) (lf 139101174472877)) (node (lf 105181121517887267174711324) (lf 9371981927318366765128) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8523849851) (lf 1044942875622146068) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483200005) (lf 14167680482238152835136) (lf 8781587036667273412678) (lf 2483200005)) (node (lf 33538393350187) (lf 1144021518205829148) (lf 33538393350187) (lf 33538393350187)) (node (lf 8486466157489704943750) (lf 9371720694350722990108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132933) (lf 882808885621522483) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 46732801187861) (lf 3260715) (lf 46732801187861) (lf 46732801187861)) (node (lf 417811) (lf 1008900883859898412) (lf 417811) (lf 417811)) (node (lf 7449731143) (lf 9298167906335885885470) (lf 7449731143) (lf 7449731143)) (node (lf 16980484331) (lf 108862657576996) (lf 16980484331) (lf 16980484331))) (node (node (lf 51129237069845) (lf 3539287) (lf 51129237069845) (lf 51129237069845)) (node (lf 1531963) (lf 1144016569262653498) (lf 1531963) (lf 1531963)) (node (lf 16711950551) (lf 8265105209906579554348) (lf 16711950551) (lf 16711950551)) (node (lf 2056419) (lf 140752387571806) (lf 2056419) (lf 2056419))) (node (node (lf 55528357437477) (lf 3539327) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 1035951072684589152) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701855) (lf 12013830180) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889607277) (lf 8117450182627737239578) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1630343) (lf 17249018049) (lf 1630343) (lf 1630343)) (node (lf 129754989961380) (lf 963857191004717086) (lf 129754989961380) (lf 129754989961380)) (node (lf 1646789) (lf 9150422815860589019164) (lf 1646789) (lf 1646789)) (node (lf 61029808365639) (lf 129757942800492) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7822230218758660702340) (lf 3408183) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 954870335063883822) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 8264925063722461151272) (lf 6510223433) (lf 6510223433)) (node (lf 17114718439) (lf 15838576682) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080595983) (lf 3375461) (lf 2080595983) (lf 2080595983)) (node (lf 35738222026781) (lf 1135012668542779456) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008923978503880856) (lf 7084360467899201519662) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 7852433461) (lf 127552878624782) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641602578041397330052) (lf 864774700667502616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 1117019160754192486) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918370892693662) (lf 16577593424) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180253) (lf 8117504231320823922724) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1138699) (lf 3244303) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 878297596123529256) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794253) (lf 9371909845535072895004) (lf 1794253) (lf 1794253)) (node (lf 16712016103) (lf 130851414065166) (lf 16712016103) (lf 16712016103))) (node (node (lf 1253401) (lf 3440961) (lf 1253401) (lf 1253401)) (node (lf 1515671) (lf 900818890849321012) (lf 1515671) (lf 1515671)) (node (lf 64327135043605) (lf 9298275998224501112872) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040730801) (lf 122058407919676) (lf 16040730801) (lf 16040730801))) (node (node (lf 999903581552459918) (lf 3260783) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 95509714830349899919622172) (lf 1144024264971190283) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16846135515) (lf 9298194936729743179822) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 1044957168870866958) (lf 2040055) (lf 2040055))) (node (node (lf 11745419399) (lf 1144021517937393688) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620096901296) (lf 6346391615862070296604) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345490641) (lf 792711603165724686) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513899808129212) (lf 127556636950570) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1597573) (lf 2105473) (lf 1044943978355015748) (lf 1597573)) (node (lf 12416589993) (lf 963877533110681628) (lf 12416589993) (lf 12416589993)) (node (lf 8412634141899923931268) (lf 9297915703657241051164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604257418382426180) (lf 130853897093162) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1543675923) (lf 3326241) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 1134999474403246120) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432133) (lf 9297933719155262193694) (lf 14027432133) (lf 14027432133)) (node (lf 16846266603) (lf 107762474844186) (lf 16846266603) (lf 16846266603))) (node (node (lf 102815008776339) (lf 3342673) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639529) (lf 900827140340645946) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856248672278) (lf 9150449846254446313516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007699) (lf 15570960464) (lf 1007699) (lf 1007699))) (node (node (lf 794649) (lf 3219847) (lf 794649) (lf 794649)) (node (lf 139100905971869) (lf 1026938372113596502) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103322218701) (lf 9298185950421209350228) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523833403) (lf 8191345242015231868948) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1351813) (lf 141304359002305) (lf 8781650092559614853200) (lf 1351813)) (node (lf 59927477723179) (lf 783713205909569566) (lf 59927477723179) (lf 59927477723179)) (node (lf 180325276262470) (lf 7895990175650529263644) (lf 180325276262470) (lf 180325276262470)) (node (lf 128108474179749) (lf 1112497972765573188) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 83418980840614172431630340) (lf 3440943) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466515) (lf 1035935128222482476) (lf 1466515) (lf 1466515)) (node (lf 7449731087) (lf 9371972897029367824414) (lf 7449731087) (lf 7449731087)) (node (lf 15906676909) (lf 15570599972) (lf 15906676909) (lf 15906676909))) (node (node (lf 6241624093) (lf 3195229) (lf 6241624093) (lf 6241624093)) (node (lf 94905178124558541550665770) (lf 954868683447631936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711868569) (lf 8412724198492798189612) (lf 16711868569) (lf 16711868569)) (node (lf 1859763) (lf 130857722298476) (lf 1859763) (lf 1859763))) (node (node (lf 88255274378863047984037892) (lf 125353654517827) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 1135030264486920288) (lf 4228243487) (lf 4228243487)) (node (lf 105785658228184424664121374) (lf 11811577904) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 846766893926006820) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13356032135) (lf 3227907) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349391) (lf 1026907585788018718) (lf 26941189349391) (lf 26941189349391)) (node (lf 15638077641) (lf 9298023790048298139676) (lf 15638077641) (lf 15638077641)) (node (lf 13208400238163494748198) (lf 84671925010446) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 2080579607) (lf 3522871) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 1026916381881040942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 7084360464600666636328) (lf 15101206729) (lf 15101206729)) (node (lf 17114718383) (lf 107763951239216) (lf 17114718383) (lf 17114718383))) (node (node (lf 6375596047) (lf 3359079) (lf 6375596047) (lf 6375596047)) (node (lf 68723570860085) (lf 954873085252239432) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867118911640) (lf 9150422825756193669166) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114357) (lf 8117360104038119899150) (lf 16712114357) (lf 16712114357))) (node (node (lf 8412526040113556504708) (lf 963853892469833752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8657575985) (lf 1135043454868357240) (lf 8657575985) (lf 8657575985)) (node (lf 6510338141) (lf 1900595) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719069) (lf 1044957170347261988) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1171595) (lf 3178773) (lf 1171595) (lf 1171595)) (node (lf 1071953480082833550) (lf 878304193193394216) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1794255) (lf 9298167905236374257692) (lf 1794255) (lf 1794255)) (node (lf 15638241481) (lf 9932455956) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268893333) (lf 3195205) (lf 10268893333) (lf 10268893333)) (node (lf 1564839) (lf 963869285632622644) (lf 1564839) (lf 1564839)) (node (lf 12544308434414017740820) (lf 8264925065921484406828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248919761) (lf 108864805060676) (lf 17248919761) (lf 17248919761))) (node (node (lf 253981) (lf 3482023) (lf 253981) (lf 253981)) (node (lf 106115557187741) (lf 963886877818667092) (lf 106115557187741) (lf 106115557187741)) (node (lf 14967070875) (lf 9371846814931498893376) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 1044919785877618708) (lf 2039929) (lf 2039929))) (node (node (lf 1384489) (lf 878294296783290396) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 7822131141761518780444) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 1062947927880466446) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023824991) (lf 8117450194722365145136) (lf 70927023824991) (lf 70927023824991))))) (node (node (node (node (lf 1597575) (lf 70927023808609) (lf 1044956072983101508) (lf 1597575)) (node (lf 32438747504683) (lf 1026927927893983260) (lf 32438747504683) (lf 32438747504683)) (node (lf 56630151028807) (lf 6862963500321660567580) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134604257418382180388) (lf 1112497971423395888) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 10403094675) (lf 3408169) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 878297596391964716) (lf 12953460911) (lf 12953460911)) (node (lf 15906480325) (lf 8265006123018195828766) (lf 15906480325) (lf 15906480325)) (node (lf 68726792429645) (lf 15570518042) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 8043618172539944263818) (lf 3473749) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 1008908580441292858) (lf 12416622745) (lf 12416622745)) (node (lf 14967038151) (lf 9150485875051465343020) (lf 14967038151) (lf 14967038151)) (node (lf 2056437) (lf 122060555403356) (lf 2056437) (lf 2056437))) (node (node (lf 1335331) (lf 3441021) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697948) (lf 1135024763170685014) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8265136760400524181660) (lf 9372063005305799114848) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980598971) (lf 1071984264596013076) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221798021) (lf 17249067201) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 837756401438113822) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399367) (lf 9150368772665060474908) (lf 14027399367) (lf 14027399367)) (node (lf 134705543946405) (lf 135805256892484) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 99516339658901) (lf 3326257) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 1135014320024813612) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448463) (lf 7822194198753371848744) (lf 14027448463) (lf 14027448463)) (node (lf 9298226494919463764140) (lf 11811553322) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 121508719730843) (lf 3342685) (lf 121508719730843) (lf 121508719730843)) (node (lf 855787295844221082) (lf 1008911878976176192) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711852233) (lf 8486529189186280128556) (lf 16711852233) (lf 16711852233)) (node (lf 8121131109) (lf 6493947546356924235790) (lf 8121131109) (lf 8121131109))) (node (node (lf 99517413499043) (lf 878288798956634136) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 1035953267949748324) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862815) (lf 12617932860) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419804) (lf 7305703376888051138596) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13490266245) (lf 3416479) (lf 13490266245) (lf 13490266245)) (node (lf 61026049810471) (lf 1116979578335592478) (lf 61026049810471) (lf 61026049810471)) (node (lf 745551) (lf 9298059818845317169180) (lf 745551) (lf 745551)) (node (lf 128108608413863) (lf 103363622961166) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10268893331) (lf 3473723) (lf 10268893331) (lf 10268893331)) (node (lf 417831) (lf 1116999921649516590) (lf 417831) (lf 417831)) (node (lf 14430150867) (lf 9150449844055423057960) (lf 14430150867) (lf 14430150867)) (node (lf 17248936173) (lf 122057602613296) (lf 17248936173) (lf 17248936173))) (node (node (lf 105014032031887) (lf 3178861) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977645) (lf 1008916280780783688) (lf 35738221977645) (lf 35738221977645)) (node (lf 8255152219) (lf 9298023799943902789678) (lf 8255152219) (lf 8255152219)) (node (lf 16443547861) (lf 8191201123528620867598) (lf 16443547861) (lf 16443547861))) (node (node (lf 6912548903) (lf 1026904287253135384) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 1144052853146370172) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010313297) (lf 15839158380) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224522429) (lf 999895880608120874) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 81605370723245044522893318) (lf 3326229) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 954855489308098600) (lf 1450033) (lf 1450033)) (node (lf 1925315) (lf 9371972895929856196636) (lf 1925315) (lf 1925315)) (node (lf 16712016073) (lf 108861583835156) (lf 16712016073) (lf 16712016073))) (node (node (lf 1515673) (lf 3162439) (lf 1515673) (lf 1515673)) (node (lf 2023591) (lf 1026919680415924276) (lf 2023591) (lf 2023591)) (node (lf 14295916693) (lf 9371729710346070769708) (lf 14295916693) (lf 14295916693)) (node (lf 17248886961) (lf 15570862148) (lf 17248886961) (lf 17248886961))) (node (node (lf 4362330137) (lf 3473779) (lf 4362330137) (lf 4362330137)) (node (lf 139100906021045) (lf 1026937272601968724) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057749) (lf 9371954901322555981888) (lf 68725987057749) (lf 68725987057749)) (node (lf 1693423836756623416) (lf 1044925283435839508) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1333096278779019300) (lf 878297595318222876) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1728707) (lf 9150296715071022415900) (lf 1728707) (lf 1728707)) (node (lf 106993846205060452603936802) (lf 806241100657721370) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 115457138711704186634747966) (lf 8707755012281399296048) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))))
set_option maxRecDepth 524288 in
private def p34391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x208c8358b0e92572a3c57d8af30a1e0094010848309ce1dbc242802315fe2a842a589c901b224ac3c582e905d60c9c5758a8310462c3c3cc873910221b3c303492b8eda1dbc38f875115062c2c40d8b0f0786204440986c10d9e16a4581904f03be40f4495895b92ee256a550ca8f15fe0094239801108362bec579876f0906153c577832d080a1e2c3a88b0b0b3a15fc80f4a8f8ede1d5c190878a94e3006400890c900460ae400882790ede2bdc3c5875303aa1d543a8873b0e4a1c7c4e083090556275c3b68079151e3dfc5388b8b16fe206c0d88b8f07860d1c4088b190d821b3c1ab8b830582077c86988ca94e309e44e089d70ede2bdc3c5873b0ea61d443aa8023057200440ea8f7f151e11cc241859d004a106c38f83090a1e00845388bc710362f2c1e18813219e033c4ef8b7715422dae15283ec94e311cc241859d0a1e1dbc0d88fc714e2152c5b5881b16e20f0c86e4a7183620c2415c80210022033c5bb8a7113d12dde155876d01b202b41628f7d118217544348b769eff11cc012801108360ae40108b7b174e06c47e38b5b0a96033c4ed80ad1efd2a3e01284730022106c18482ab20362a3c5bd8ba7176a06c41b182c11186217c4428fc716b6152c85a80d9015a03ca547d01b004a11cc008841b10522a3c5e381b1033242d42a58b6b1f8f10147e350b7933a221280dc47309061674012801108360ae40108b37167e2d0c5a781b10afe3f142028b330a96033c85a80ad1ef925e643489790e352dde492904e910742644414af793ae143c2418af70a7e1514196832705de0bac4e083090ede11ec03c807720362ddc85a89db104627b4835c7992196204a5bbc2eb06122ddc06c82ab0eda01e426d874f015a03cc441888510d2217c49288c31236413c16184f506920d2c2ea864b163d406e3b68b37167e273c26d874f015a03640798883110a21a442f89251236413c2ea84f49fab180433246678d9e199a5cfc99d11852e4e3d2881296ef0bbc175807900ee05fc0b48a4a94eb21a446682e693af1dbc13c8019002229d43c5832d218e09e43b78a750f160cb41938b770a66275a5bbc2790ede29d43c58af7865a406a450c98d11412a4e4d38956951f2e2c4148b3695072c2c4148aea94eb0064008875714ea2a0c57b4a758022006453a8a838a6614dc0344a7f8046006440888130dae1b3c29090c494eb008c3ab80110ea607543aa8751138209e4241847316ee2e5c5cf81b121c62e4c2ce8a718afe3f524ebcb3b13ae06645c949c184f22a4c3b790e3150e29c453c90b70ea21e2c1968199138129c68718a870ede01e40118019064e1e2c38f87250e761d4c3a887550eae2a2c54b8a7f14e2206c1558a9b0786204c40883470b521b5c3678a75151e07d43c9876b0bf60c0c06a85211506136c835904ea1c7152485050e18ea21e2a86fc3c30f3243768678812a1b7006400890d98a8e019a86bc391028d43563998302a1a740f4433895ca1a32e4c5d5842116b5433e241847b00f201dc0128023003200442e4908102d143363b082d6a147006400890a2a19705a42e450c98a92431e2a28068a18b07d418150c382563a0a7c9c4211f25221e4328886a183170c0b950bf9762120c23d8b4b210a20a43b88bd70f32203c40883cf0b9142f615987710f4a1ce280dc019002201a27b1c077168e2d0c59d8f63166d3f9e17987389ec71084202901b1ec6098c7f34aa1954206bc0d68afe95432acc0d88aa0a1772d0c0d78aa6a1730ac416942d785620b5a85bca9714f220a454350b593b627a441489cea167006400890b181fa01a2857cea9215b3afc855c2351dc542a61d8821f214f1e4c19bc2ad066d429622c806684f3116413c50a388b201a2850c0190022018a84fc1af03f542761008957134e227284dc54900d142664d38924a12f1e644084279803209e284ac019086209e6008806684ef09dc17b8278a12342440595093834607d2848c8fb10fb25c443e508f8ae204723f9c2b306821c9c18142d185620b423f7c7f30e3e1fba846c2b30f3e0d1266bc313061a335a325c2b3067d19163ad87f08c0b1dcc0f686050cc50fbe32287210c950fae1f782eb07d5422e3af8640a113344c4108d3c908321041e18812a10f147c21448f992c622de4c288f88a371db428d426984d20b9c45b898d11a110ae1fe842aa10b2f6c5d88823169522e64bb88b8a10707a4333508181c2037c2e48483005941fe03b8086a0fb01dc042808700ce019407683cb0652412a111c075044541ee4ca88a8a0f325c449d507787e6184c20548b187e6124c30980330815216e42d88b0a0eb1a4c243489b9292226a455c9971155415e82b88aaa0e715dc24350718d220964111506f803a0054836c21900cd41ae38d892720d326744bd48ff932a23fa833c01d002a019a832c68b0d4d418e17388c120c3269c466505f841e019a82ec21500cd41361e78799209921ae4ca886aa0b7265444450599116415e4cb886c9133261444c5055897e021a829c57f0e8e1f0a828c3a9055a087c1a68336a09f136c28b504d8ee216fc41a8812a0971dcc0f48302a0930f243d283428db31dc436c904783e219a2822c1e90cc5410e18382ab03660d7c1604d998ed61db46cc504187520eac6ab503f860e0d2c1ec503d8bf6195281dc291051633ea3bcc7670ef1) (ReplayFast.packedGroup 6 0x6440686cf0bee135c370842b0fd21c8c3ad85230aa52336173877d119a43ce4d38986a1e31b3c1e6827c9faf0c5c3b38fd6a1df25dc45150ed80ee0a6480d50eb87da0bb413950e981562f3a873c07900ee16fc0b550e580f2438e15987a5068d227e764812b1d2107e6461885f113e07e286fc31b07cd4376152824d0046004415286b703aa091a5dccbdf177241ac1c790d38d761fba5a9cb5310562ee2867c8ef131726344c550cb86be29c285dc16f04f208ac03c882b14f242ec5758a7106920d4c8468b12a1770c5c3cc87710ece120c23d82b10eba1fa434d86b521762d0c39f877d1312217c4a886190bf217ec39c8b470d9e204440790c7879e14742e44bdf97be2ee440c8bb497bf209440f8bdea18b286440f8a2ca18708ac0118011145a2f7c1ac87ef0d6a074c5e581af1d55430640f82a5158142fe01180111056099c553875d0eb21f840ea824e96170e441cc8b0aa16b060452150b3910e264216cc2b105b142561a98a70a0d7207c4108b3ea0371b5c13b4aef80f20acc5774fef8f321faa7ebc2010efa3f1e4518977131d38ce158831b05a9099e71982669eef1aec1264e33903e20ac5a98aa70f32384e35d87ea97af1ad43f5436986d20d4c5024b7787160e54585caa710562aba57bc349090611cc2d18279071a063454b838915ed2a5e5438825152d2bde5388add95f620945854a71862e1d9c1558743035a27063be82c112572e7c4c4427984ce2ed44138b3e84cf20944158b4e831b2abc4128abc82df01e4011801104f227044958a71160e0aac18482670afa05bc0c68add17622bdc282859b0a02050c5eb83490e9220a45a5838d06ee2ae40e78b27035a1e4c16088c510c2267c3e3869b0d420fbc5e14af797622794241847300f2008400880cf0b3a050c1c88af695bb279403c80770bce05ac0be8a5e831b05bc03c818d04ce2b744958a71160e2f5c3a489c106120aac13c848308e6008c008834916ee2ae40e781ad05822304464886910ca24944908e131762167440d88290a562f6c5a583c3219e17747eb4e138afa01e403b85f10bce14f42a3853102d62e1c5b38b9b14be1db426d80db0a3213c42198fd096ef05bc1c0838d12562b745eb826714e2270413c8473004a00445a5839d10522ec42f8853d0a8e2e1c5b3841516ee1adc1f7823f0e1d2b76495826702de01e403b859917622b741c88b4b210a061c52f8e0181c20f3c0b44add80f205bc0c6c0fd028505be4958a2504ce01e403b816f15ba2ec40c6817b0326279452f8b4b01c22c0e1e0816895bb00640088b0282df2894241847300f201dc2cf85e702d605dc52f416b82d60be40b74267925629c4583807904ce2b740a28a25179e02a44f2853d176201e42f18e32979f01e47004add95ba42ca5c1c77121bd2b760538267138224ac5388b0706120aac03c80210022150429389e501922e6c0a380d906922b741c88bd70e920b0c442c88511852b762a089e50a722bdc5d84267938224ac5388f77160e0c245c3874f1706029c155807900420044068814706920b0c4608869116a3f1c5eb839116960e6455c828d070a2c9c1d480cf0a6a151c85f86c1210a3fbc5e781df0dae2b7410f8266970701e40a28a25015e384c5c14fef80f2008400880cf01a2151c29a8147072242fc36790849f8f2c1c5c3874f055601e401080111f8e05140a380a7019e0d242a3853505862ec45cd88c90afe136c432892109e93f1e5c38b070042004451280d1015e161c5c14f7784f224ac5388b87160e42cc03c8145144a02bc8618f769eff1d6435a864117171cbc3f44b77960e008c0088bc303aa06c47e34aa1879e2a82538c92b00f22e2c5128f7f028a3dfc4958b8b144a42545b38a7100f2050c5bb83970712151c2f38bd71696279440e8bdb1fde05fc52f4fef80f201dc1e7816e910b217c44280f29eff24ac5c58a25017e4282478c86711e12e2e5388021002204945c58f7d81fa032a5c5c125125642545b38a71170e120c23980771716167c2f8854713ca02ac7bace81011e3952719c1271d392e0e03c8b829c2701e47094b8b925642545b38a71170e01e45c58e138b022ec42a389e5015638068618e72971701e40c88bb10a8e27940558b83a1863dd25bbc48308e601e40a28143072e167258cc5f10b3929c600c801114e22c0e29e853900d12bbe1de833e94e324ac5d88a71173614ac4f28aef15ef06645a54aef925629c45cd852b13ca2ec45418bd710362f6c1e18aa10302297a550c07900ee03b48604a8386361d8c158802300222a82538c92b17620ac4241847b00f2143c53882fb0e4e1dc41a385c717b64214593881b0b562f5c7098e0107160cc47194a7192562ec43b182b104f2008c0088a7106362a0c5ed881b17ae2a861c582d305aa14143f786b50d76074a541d0a107860c6c2878763056211ec0128019018a150486782d516ce10a440a838706e61b3c36b8ab9164e2f3c56e821f08423fba538c50f17621d8c158847b004a00645a59085217e20a436786d717ae2f3c2178add14e22a0c4f280c50a820b545b3839506fe108455c8b27043e3fba541c199176129c65d8831f13af06644f2492b80320044495853f1393150c034492b84f22a3c53889d70a1e1dbc4e0848308f601e403b90e315f624ac3a9878b05d60bbc1938aeb1506)) (q (ReplayFast.packedGroup 6 0x394465839101a2279413c8b2693cb0ca41e1820b0605232e0b78683114613fc3ad85570eba06343f2807911962b02133c26713831d9c18689c089ff0094242802302de19e43398607114613fc1788323063a189457289e489ff05bc45184ff05f61dc43128ad3854e0fb227fc16f114606345698af70c4a0e445938391054e11cc33c8011004a1a0c20b801908f619cc21584850046181c451848300420fb417982f90782173458f8a9b04f213fc0684a9b890611cc54d4b27a18a289258fc7390a461f4c2aa854d01fa143257bcad3004a1214011816f0cf219cc30389e50dd22b941e183ec93cb1e6440889e51fcd2b9603b816f05a61e640128485004619e433986070d06228c0c686e90dba1fa4572859b09f642f41cd821504952b962418473004600442a6859f15420e6457281d715ee2a9c5648285215d2bde415903b215e2ae2569c025090a008c0b786790ce6181c451818d090611cc158838b072e18943cc873913ca1b743f48a9b89f6167a4f2c799090611ec88590c710210b4e1e686d703ca09f20c6c16f031a0b4c431c681151d0b4e0b7818d05620c743ae82d303860b5403c908d00ee218c3cc88c315361fb4282855115422abc107901b13c92abe5938b1310562c7a4f2caaf15a6279452f817f16952b4e415818514852abe59f8aaf15a60a441a6821f1fb506360b7818d11471dbc195875111452b96008802303ae0094239841b00ee2bec5288ba7155e2b4c5bd8b5b080a06cc03e8f4894f31d645eb418d82de063443188c314f22b062418473004200442cf80d104f22864504882b144929e603c80210022050c538c0fd019d230e19183c3054e0f9a431c16f06d218965a99084831b01e40c6859b028d06363ad8079211a05bc0118011031a218c3cc87eb11862c9c5838a2506aa1ad435d8bc30c4a2ae2461c7711185218e0b78863210a28863b788c38656228a431c16f0646218c3b788a38d021e2a431c323090611ec03c8bb1164e2c1c5128bdb06aa0a9c1f383c114be17342d781031f5906363ad816f031a0da615383ea831b0634133cafb10562baa0c6cb530f321fac03c908d004600441338b1f167e0d2c35a86bb03ae2e9c0c68aae84cf01e48468023002220ac133822b06d21ad45a1862583ae06360d98eaa82df01e40b78767214228840c688631056228c5a98a790f320c5c312908d16262a6c57587430efa262442f88c315ca282456083550eb629c41334ae58e8620ac03c908d16260ab453c83170286051c05390bf035a0b12560cb3715d6120c2398021002228242cf80d106aa16040578f869537120c23982b10eba0c7c16a87ed017e2a0e062859e8c4b06340b78a2111462d4c3cc877110c620ac53c90a1090611ec2398025004600640088a8315d60ac43ae831f072e2ddc1ca90bb0b3e13ec282852b0a821ce416b8b3b08522ccc0e986250c022d1c2108f0c95070d2418b8b530ece0aac3a18a710efa2a9c4c490ed0d76217c56488c303ba0b040d4824b12af09fc7eb48a382de218c40f818d0f5a2884850848308e601e44ab8a9b114643ec541838b017e42341f5859f165e430c86048a3903e2a6c4518b0f06920e3c5604a878ece1d04827877d14ff43cc4924957864a0f0c4ab839107d1255e192848308e61dc45c183c30f3214ac550881107da29fc2cf86e30fd1228e03c908d103e008c008832507d60fa41e183bf15362c3c59790c115ca43741a981ad043e073c7db4863831a28840b7886312ae28840b790a1031a2a1c43188a3064a120c239802300220ac43ae90fb15060e2c05f83eb05a6167c57b8baba1ee074a4abca8715f6255c57790dd163e4254557495786920e3c5388aae91470c941e183e906920e3c1c58aaf14e22bea431c16f14422a1c18b818d21421d9c5a98b3f0ee21e645e7906b12ae1df44c78863114607ec5d58afb219606c45578ba70d761d643f58399031e28625d5c1a9090611cc158875d063e2f7c16980bf018a2ddc2cf81af0fd21ad45d34957862e1d9c389873b0e7e1d043a18ba716f62bec35a852b0a820ac418f80c517be1fa40d484fb03f61ce444e860110d22eac86889570cad41861739061113941ae143828d15a643b45574bdf8eba0b5a5e7c07703b6077c0ee8bab21e22b4a5a9d06b16a52ee629a84d895ef08ac8608bb8952f04e474e418da1422bdc0b78a21031a2a5c07e827895bb11cc01280110a5614d420a4a97943220945144279a1fe2f3a0c6caf702de288413c8a9700f2051c1a48389071a2b74538818c94ff1dc4241847b0e3e1c944098a7f0b912bde0b78a2104f22f7c1e190a1064a2bdc1f450e587924392887c2ab00f2230c48d82c309ea0d242be8146919703f40a2486790ce232a886c2ab0585442e3b88799101d44261428ac8a20f2e3c4108b36a20b26744c450db933a246a510d0db2141145626d87670a2a10845108773220627c406d904f0b5216cc51687990d9e203a881c07900ee05ac07085bf02d228b41e088211411145603c80770a32145406d85a902d627c2880c1dd1fad43fe03c90fca16742cc0794ac194e22b0286bc59921ad43f609381351d3943ee158838b06361d7416a50d780f2435a87cc0790042004406580cf072e051a874c079028a20844f6818b14592bce57990e9140143de35a87eea1eb0be43cc877108f6) (ReplayFast.packedGroup 6 0x17442968a0c93af179c03c89ed0a8e43e40a289d693db2ccc5b38a47104241345b849d78bce43e44eb8279141227c482690e881ef06340b7848508f601e403b80f70be2179c2cc816b124a26e651d8a09030627c2492c323054e0fb41f583c3077e1f9c387870b0ce61b6a161c2a3049503de55c801108e60094218841502de228c0c6851501ee2e1c5e18405124a2d2c161818f14490b0e5c3874b00f2051c0a28349072e43e4583853105560b0a492c8a321ae0a9c512885f804200441f582790716034207bc16f1572004423980250862105428a818d004203dc18c8313061a217c86b82a707d60e2c06882791401217e0088473004a10c420a847b0032273c59b853108522cec5a184051dfe19cc5a384211ded145633c8f7e81ef2ae40c6816f0042004407b85310a2a217c86b8323054e032c87d807900ee0fb41f5827915e60f041df83bd071e284405689f113fa28144fc821f1ee2053c79d485f831a03dc2988775157205bc451807921f209e40a28a0910be43a2434c67315ed14560c680f70a621dd455c816f114614544e7882113da217e3cc85bb102643d488545158042004486b80cb04f226e207bc431157205bc451818d090611ec01080110aa60ca407b885f0a2a174452582a707da0fac1df83bd07160e3c0688279142a28b44f889fd140a27e42d9821f050a3f7a28ac43108f6006401284290042120c27380110ee21fd43cc8afb163e261c553886901a2249413c8a110a2a2852553c485004a008c158875d16b61fa2525ca3b141220845164a3b82ee063c521486180f20dfc846485f82de063455c88a30862154c23d8019004a10a40088473082a121403c807700424134070816b02d2440c2f583c1079609e488380d1031e1d745648b0b15ba1b6c7b140f782de063455c88a30862154c03c807721ae051c0a28349072e0e641c280a701ee217c51d904d02d2441c1d383cb0e8221845d184db149521864108aa715d62c4c564910d0f2e087c462833710c22372525c74100f205140538147072e2c7c5938b0e90bf292c0c180db00f205140538147072e1d9c59b8aeb0e82136c887885f124e262482785b3163d292e0c18b3a9477293c03c8145014e051c1cb8a43149628ec410874109b62c7c593d105221d2c2e3b9867303d23f545858b42963f1d9c58f87990efa1cec39f87410fd21ad45bf4b1f8ece2e3c3a0877c9617101477f4afb8ee219cc36790829573063429c853d003200440324aa7954e208455c4af783d2199256ec6b50cf21fa438787050e4e1e6414e8add0db518961df862495bb07a47ea46218c421ce2560c0db09b61462557c92b22192a6e3b78a9a93af01e42f390f913ad2a6e19590e093af09e44eb48658ee216ec40982f90a450b0e5c380791736136c16188c910ca248427884f7026a029c4ebc14514490b0e183807920860b0c55c80af144a0e640a3462583ca0a6c13944ff8ede19f43c542678ede43820c6c18d04ce0e2c1c7816f054e0c8c27f80230022189435a81d711970874333c2f707d91896133816f054e13fc387855588f611cc134c45509b1099e46584ff02de228c0c6848508f611cc01280230032004431287710f3243942aa82f305ee0be41e789d70cce2b74406826707362b0435d82a304962c9c3ad87e9038a10ac20b8a9b0c0e2c7a133cadd0d8205bc0c688cb09fe228c31290e5155e155417b83cf13ae199c17582ad0f320d241cc8b0b04ce1d6435a87e90b3609a45a98af70a9909a61a488a30c4a439455782ad1616099c3ac87990d6a1fa42cd807705a611cc012801104fe09a4030820f082a0fba56ec16f031a232c27f88a30c4a43945578555079e275c1568349090611ec239910b0b922b741cd8b0b04ce1ad43828bb915f6273c85a8b3e95bb1aec15187068ccf1dc4241847b0d9e199c885851f8a3e17224ebc39713ae2b7459f817b14852b76415817914a115560b788a30c4a1dc43cc88131022120c23d85550b92147459782a315b92cbe011802508e6120c242816f031a13fc45186250f321dc440886cf102611ec2aa85c90a3a2cbc5a986bb07321c3c560852709b12cbe3cc877105621d745978b5b8e721ad43034b5382de228c31286cf0d82439455782ad00ee0b4c46584ff031a0d2423d847307362c2c13386b50e1e2ee41348afb22112b760b788a30c4a1b3c36090e5155e0ab403b82d3119613fc0c68349090a120c2398025004609fc3718b2f073609a45858add04ce083c1f74b2f8f321dc4158875d072e1ce43f486070b3e14040e383ee84d32bec5a38ac903c209a257dc82b1543276c0bf8a5084d30ab43b38aeb1592273c521830d00fa0ec406b826884cf2a844158b4304ce2baa550cafb174e099e3a181b304cd15560b788a30c4a1e643b8881121ca13fc0c6807900ee2a840b482ef05fa03842aa85510eb62c9c57b86e30fd214142cd839b041e0b5a57bc16f09fe2c9c465818d0046004410e84550e1e1f9c35a81d7072e0b2413c89d7943220ac50448cb82de228c03c80771762232c3128b4b15ee297c1e7816901c2275a593c6bb054611543874af782de228c5d888cb030e2d2a572c4fb0e7127963ac86b50fd1232e0b788a3031a0c8c1538391144a2ec41f683c102f6297a27fc16f1146063401080110d0613fc38e87250eb61f943ae85570a9a))) (q (q (ReplayFast.packedGroup 6 0x19a63b986688cc31dcc3304fa58e9a410a7cec7732089198e3b98662885b0ff4216442987fa10a2303c4010c0d104e1fd841288370fec20d441987f6106220bc3fb082d069e15a81a6810b01dc0424a4f80ee4152291c7750a45021e26580868e5b1cb45274a63897e298a451c843114503de40b80f682df205c0b74d998ece36624b8c96f128b25c44a24bcf8ade2f3a7c3c46b08ee167a7bfc26b21253dc6135830292e725244b946338c4618cc39c4f638ff21b2259dc039093a0fec2808b3a9e9300ec0e94f3f809601341814f3b8d121b22036c8f90d4d01ae035800f00d909c63de858c83b30b9c38d9069119d07460ec801503a1021e03b805304e2021a5edc31b064a03225ebc15b06052f3e2b68738963f2c7c25684af206d2ee622c8064976b086c1814bb190b6224246bc2e711e6235a445c99711152e8e01b821503b12e6e1fd849708292cbe03b857702c22cba5c9ce9502563bb25c7c3ff090d2e1e1fd803f082d2e0e80787b520252dee1188ec096ef0acc8244b6796822d5440f8b4c927724ec4b888fa965f2cbc08e4b5b8f46204a595cf9d09da409a454cb2b11512d4e024803500c50d0e15983c706852d3e09481371d392d2e2f1858c968f0acc1a14b3f8a0a16721a0c2b3068122fe47488be92f725ec38d4b3b889e105259bc0e1079605a2538c4e914e12cce00e81d2965f006c042450b87f611442854879932e21e243dc98510f522264448b2b932a23d2494c98d12512c9e024907e912f23a444b408980ee022258fcb13205e12cc8154b138952129c818491ba16e246a587c029090d2c0e3cf834095c3121c56ec4010e712af6198836e95730c941f248e386de22a44ca88e294db17542c64a15a0f6257a230c037039d117e230845f142923964b888e494cf22a44ca88ba926f265c49b4a6380ee01240424a5f88de11ac528c7750ee2171a527c2f50e6e198a525c2b903a9223e4b8888e948f00e40344a43809e10f42154a3f8a12032a51bc6a91467173c49e4a29856e0ad401649679292259c354450b807a127428584149423077c81e45cf9292259a2e5c5cf08ee172a36ac47909021722365c6d50d96121a506c77107922e4a409c771102528161c1879f0fd527f601c844f083127c615880bf063e0b524f4c079067f0acc19f490d921a11a24edc8f712210cfe1e3833e939f0f0c1f349b980ee18922aac54900c906362aa818d139e276c4f489b914c62b2455c8aa693d327a40c6839113fa0faa4f4c9db139e06344f489fd142229440c889f093fb21240c649e993b61554241847314be28a24edc9cf031a15544ed89b914c6293c2f78a1093b7273c0c6884b14220fac57d838f06f228dc75f8a33043e28fa4e7c9db02ee273a4edca4b031a15544f489db15ba2bea4f4cac913d20e4441b83ea93d306145da49db831a155486b8ae1149e3afc2f783eb071a0ddc55e821f1655273e0c685551452061475f8a1910960fac57d838f06f227f44fc821f140926e62aa807900ee05ac4dc49a5a1e626920c6c9db090601e403b89e902d6063423d8a0d0b8e11cc59f8a4f032e136429a89ce93b701e403b89e902d6120c0c6847b141a171c2398a4f1772276a4b0c99712c128365278a6d13d127b603c8077141927a62aa89e91dce291c7738555030603dc53149e9831a120c23d8a670b9a292c4f48a429373292c531418d8aaa01e403b89b9106620f45a78bb5030e06347008a6293733b9c50490e513da439c58183d5137215540c18ebf14c628dc51f821f14660e6476a4b039dce155452349ed9dce15544f68a4781ee2d3a2aaca4f148e1552579c1ad1f692a8603c8077078203b40b4485f90be2a8459f485f95e6217c4e74af3833242d2564c48300f211ec03b85cd0b8e14845814aa7878620fc1f64a5f8b46297a523ca471592292a523caa715e6291c5218afb146e0fac5278ebf161e0fb41de8a3f043e28cc1c689f10be2297a587c01100322c2e1928b078646018a57dc077077e43aa579caa7148e293c2f78a4b10a2290a52fc07914be3a4a19cc2ad02060ce2575c2ad06712b762f78a4e959317ac5274ab980f201dc17782eb02d1284603c80771421291e5238aa7949e29b603c80770bd605aa523ca6703061eb45234a678bea293a52fc12b1db9296e4d389a4949f01dc72e808f1db5292e03c807714963e940a78f58949701e403b815102ae3cfa523cee7103a26f45334a3b8ede0cac3c54a2d8ace05640854a2585f20fb250ac099021523de4cb88f694230f041f682ef02d128361e5827305fa05a24dec9bd02de3b9c4de8a0905160a4c5364a0980ee406a500c76b207926f603b82d3004a006423d89ed21ce26f42a385310a9210a457d818314c6293c51b8a4714b6297c1458421104e40024f6c079004a008c008801908f601dc4f4816b0b860f3c0b4908113b706540cd89da93d3060c0cd8a50937b060c0ca89bc93af03f403248c5931a2312492c0ad221923664d388d890bf061c4de418d976a06644f440f781ee2ae40c6816f124a17c42f584d713ae2ccc86b82a710be28324ebc07900ee05ac0c18a46924b03dc55c816f114606344928a0113ae27b42a381831665280603c807702d617dc2cc89b893db01e42f389d721f2052c0a289b8924b1214241847b21ae0c8c15383ed124a0f0c1e085f710be) (ReplayFast.packedGroup 6 0x453e3a1877ca29b1e5c575514b8e8e161c3e1514987120fa283ec05520f9451e3c787fea28b1d1c18883631249450e02784290a6201928a0c833079a1b5c7db513f8d9e2052365c6cb102144f624b8fd4a2770e5c4f846b98eba27c21a1c1130685165e35c85970fdd29b62ad8a6c8bbf177c26851298be644a289cc95f0d511b5636a85c7079e204289bd0ef118d44d61e3894aa26713ec898c503210544be04a80cea25b15c4090512b8ad6171a894c7db0b3906de0d081b6a24f13242e4504f8132413a83bc033115241da892c01b00d1448e2bb8170949718245255077892641da283c507090d44463b09110a243415408745b5a10216d288fc0fd17712d1e3cf8b46a23b03f45a9511b9ee205960b2808491a71a2c11886a70b9e234a88cc4c90109445e0198613081d445634588d0a22711640355111839642e2317c4510c5d4426248910908112636262804f1319130602783fd08861302887c49109da18b4884c93b2091441e3da85e30b214416186877aa2070bf413a50ff8b6a43e6498893488830ff422084c0a1ef026408550f58f4a0f24408462d806218b2879c94d0f8118e643f890c8c4f189c31c8738a1e341e423450ed92e621ca875c32f024110ee21d8414a1d318dc0ea50e78c261a4a86bc0491ee2266c86b50e18bce167286ed05b0215435e07d8b52976b082c5da4ae181fe03e418147cf8ad612842f3859f0b46140c27d87cf21062b82868c5610216175c82d9000a18f12cc468498d8852263421550c584da020a7b8c0851ee241fa861c0ff05a9270602489c09ee30f2c7b850c1806e012482f50498bae412285fc25320fd188e09e809f0241141e09087a70681105e20a84170c46141a85dc1c1005942de175816c821705442b3810aa16b17cc2ce42238d22088a5ebc15f17ad247e4a9891e8a2f136c28b84f521b6249a858c3c90f4a0d02855c0fb1e7d428600e81d4a12f29d444e8200a12b00d485849a7827a269a849c09901653df604f80350a0a3df2273c51d09cd1a4e34486a6898f1a4c03c84c6a11f079413a465d898619722c4c5d50b11421e43d888c8c5f127c3178fd4a08b00dc8225085837a00b2137c4cb04dd420e34b86950e712c7e34881a1163d420646a8942947f00f451f5071893e41c27a4c02703a5034e7a482d4819b034c00980cc8af315e439c4b8f8fc21f3c5e78b8f0e7118b6248862ca0fb131483f50438072410a839c44f00c941c631e8fd48c5b13b420446218c5a1882835c6010cc541a61368302a0af1bd43235055911e11a2827c567121a224c085450789fa141c39c50498ab6162a80dc0390a12406a3f6c75b0fd9411e24f803f0c7a113c20b502fa05e40fa822c21500c523e601888f8a08710f4027806490b3173c42c503f813204bc085503d8132042a81dc07f20ae088a81bc75f0a1940c624a87b50d5540be4448ac0a057068411144c7898e41ca80dc44f0829404e2958428801b0034486500f8ab62cbe5978222a00324d42c54fe79e7e018a47cc6a711f22b02597c8b312192c7e13182229627156c4864b03834600b24d7c8e1135d18ae315863f0e712b06276840e945b416c2b0810b00122342508c5610132043a4e0c037041e018a4d9c09f023909be137907e934f027c065499d8d120974364465d8cba10aa4cdc209042e0c0a4cbc4c500aa02124cac49d1fa92636024907c930b1d0c4e049838eda2b024c0c073145925fe3b58a1092fb08b485544c18982421a113c075044d195e3b586568cb31dac32c46538ed6194a32ac76b0ca910261f98408845301d4114422580ea08924bdc07520e110361f9840c881f0fcc207440787e6101a205c3f30815145e3b6851692ef1db4827477f8ece1dfa3bdc7670ef51df63b3877c8a331db428c48018ed220023fec7690ff9200e3b488028fff1da43ff410980e60422087c073021d0436039810c884b0fd4212442787ea109a085c07302150b0615582c0858b0aac162407f80e201fa4b5c3a9207d252e1598b0291e723cc58f491d89922cba479c4a51625238647988e0914f23cc4534909931a2422440c98d110123a64c6891c801b23a400648e791d2239a459c8e91165224e474889290ff23a443f487591d221d246ac99711a924164a58904925b252c4964921929624824a9c97712a5240e4bb890292a326744bd494d933a266a4a4c99d12a1236e4ce88da916b269c45a45ff929217fa4a0c949136503764c280dc90af261442b48d1932a234242ac99510a924ce4ca896a926326544a0471b93061c6a485c9810e3524264be871a920f25fc38d45ff929a17fa2b4c9330ad12416498856888d3242423448d5920e11a2469c90b08d12346482846885cf235417348cf91a60b9a440c8d105cd217646782e681bb220406e400d90ba003242cc8590019215e42b800c90ab21540064fdb80f201dc0b54fd58072105a4fec3fb13f92bde3b98af690d31dcc4344fb78ee2425a27fc32b09fd230e41f88c290831dc44204fb580f2423a66bc31719ad047e03c811e823701e408d412180f20482091c079024510be1fe842e810701dc041408b80ee022a407c771101d0d1e1598346868b0acc1a248118ee2204208ec0790239139e1ff84e68f171dbc3c5441587f6105240ac7711029029615b80a485ab0ac416a46658ee619927d6c773208d)) (q (ReplayFast.packedGroup 6 0x2bbc5e5881d1685010603c80771da60104773806f06920afc56b82571e8a0cc49268b22857f4634559804100de0d241238023002201dc4e78b23057e2d0c31283bf21be075215fc34906a23ddc5e3406f80ee39c403780411dce3b4c12b8ad715f627b45a1817982f2295a037cef500823b9c769918d156628741c98399241e2bfc5e38b43060e1d2419a825715ae01bc16081a904961a6c504406f87022c8c1d488c111b20afc037433580ee39c215fc14f24b101068c68ab3008208fc77a918d1566010411f807924b60afc59192292426192c1a289e9178e2d0c175871f14ae0d9c16a8a1d017e05fc4ef42bf9da60cc415f40419da64634559807900820d2419a8b43248a2bfc90b885916460d44198834f178e287435c90a31f65216603c9214866b463455980411da601e419a8b2306623a92020d18d156601041528b42866b0dd4577404180820ea41d7924e80834634559804115fe063c50e83931de90afe03c8ea4808301e40208ea480df0e041cc8b2324662f1a020c27f060e0f64476894d11de262c46282ab1da6463455989b700de01dc77a8e711bd23af412180411e720afc50e838107322c8c5e383350e921f0c8868495013200bc42c42bf824a0afc8869105015e02a45e18b7f0a86277a15fc2b9002200843a1874f057e2f0c5bf8e8d24bb150c064525b8046004457f81d5248a0a845a1523b91b223028c6d18d1da5433e3a190cea31b463491d925b1dce1bec03b8e71011e3c7292dc22d1d7948ee115848508e6463435f80230022075c0e988611646087c56b89b9053a2d0c1488ee6a31b463475e8f39045608c491d8ee6a31b08d479c4a0980ee09dc50486c117960ebc3c79147231a1f0292cc9ed14ad49161a59244a4af07740fd52558e924432929c3990b32494603c8147143a0d3c5c9524f964643945e5524d95de273c5a1828b15ad492e3a182c0a4930c6c923c75d217149161b18b2324522f1a921c02300222acc0eb922b215d490657f8ab3043e0d4c760523f817e050a91ec18314ad2cde03c8077166d216634581a110b21a9a91dc023002248e610781d2939f01e44e752379da648d679c82351d7948ce3c98aeaa4630f3440a522f903a48b63c78800a4570a14148828f15ae2d0c4dc8a8aa19f433c882522980f20e0c846522782e6295a912c94d13112a8603c807702d6120c23d8aa1109620dc2e352238fbe168a13ec2fd04f948863cb8800a43f0c743b081c705ad010e3cb85af100101060208043110148761e083e890bf3f6c42f521b86420b5290cc3210eae42e290bc1c30546091a90ac64b068a0bac38f90b89c671d8c0638e32a4270dcc57749cf878a192a41dc3271076273a8bbc3cb22ed03ae03380eb1769416629b89d093af00d44eb498182b2260482c84b0a3db158419891ed1762454a908c3290605483e1c683eaa41b06844bd520b8fca1ce2904c56b097617a42e6520788fe1b6a8a9c69122a5481618f82d0a40701ac07f8f70a403013c03345a7891a169a8ffc4c51ee147f607c8f70a3f719dc1f751f988fe00b28fbc0fd00d52cce3ab89f0801f003c59951f5803a181421551f3916625d28f8c4b9087e013c21551ef8c021982232c049149d118e231800908ca47b4198889110b6089a8f6c3310262043a8f5c31d05a147a616481ce8cbb015432e51cb8d22472a8f3c63b0c521ce28f2c0390831478e18682c48bbf12a4245862d13b6177a8f0c2ad0766235a8efc1df23bb17ec32b4b0f80f215ec19e8b0e970f125c5c351b98bd646e2138c1370bae156c24a8270932b11344ca51db88a23f528ecc4a109021abc2d2516b897217c48b551d78bd213628eac8fd0b9e1a8a8e9d063228944a623784d88e2b15ac27cc4a1225113ce27c871509e5474606d8976a39f15fc3a384f8a39b1e3c3fe51cb8ff21b128e4c9930ef9471e0fd91c59f8e1df28e1c4db09e947061e191bc83b317ec0ec51bf80aa131421451bd864a0fa28ddc77d12922622587cb0f0241428600790a0a37312ec26c51b792560b128dac14f021146ce24e8039083546c624e8412a35f12fc04251ad8fce1f9432040cd828203328d5c7410ef546a62c9875b0fd1469e2df91a5879e20520f4c1e900cd18ae315803f0835468e249848b1e31234e03a88d2a33716b428b46ab818a466a06fc0e301be00b2352c6a508ba1aaa8d0cdb91b9602446d2519f9df20244730519d8eea1dbc2a8519b8ec60b5a8ccce5501223a028cbcee31cda024478c519581ce00b28c9ceb70c263cc28c8cbcf0fae140c2d0518f9e2e122c77f518d929a26a28c5c503179d46262d5897689630114258807ea30f1d0c882518591b226628c1c03b0191460634484a911a145fe0b08a62a2fb23dc316517b8ac216328bcc04f0851169e2ad84a711a916862d0846f0b4d03ae07580e100c90d0e3cf8342a2ef019403381e515c145d683c8590a26b048489a811ca2e712fc26c51718ff216da8b7c039087a26328b6c4b30d223d8a81fc561207d45ae21f84d8927f239c49f5169912624fa8b3c45500d545963458226a2c717c426c516180ca019c070899aa2bf132c593515d809209ba442c8850589456e0ef81fea2b3073c0e98675151d455e39f87788f3b15dc08f479b8f361e74243515587721ffa8a9c25904494546222804f0cb920d63cc88350fd1) (q (ReplayFast.packedGroup 6 0x17548b84b61806a447a5a7c7610c812d0e01b92388cdb18043368f9c967f110c84a4b37807647a2591c49f20352c0e21e8fd495ff112c89e4afb893217c48b94add8476439a56bc4a10fce2acc0b68ac98ad64382559c571027e16924edc9db09a12a8609a910e951712648b54a57806e417a50ec0350092447a504c3cb04e927b601b905c93d318c40e949df8072114483649cf897210a24dec98b11b926e621988b0936f11dc04249af913222b2495c0bd005923be2ad858c8883015422048eb87fe2b72430c12721ed217e09390928893112431b8b8690b30fd42ad84ad11a11ffe2df881288271824209443b807210ea3e6c55b218d1e260248a6322ee11923bfc3b50f2e0cdc4d787fe8d73492c49591868a4301cc1988691224111ee04f811a80af0ff402b8b028773191c24f864286d314842e44365902a28341e183a0868b1e4c3e142dd8e9a443200cc74500310afe5a78b9284fb16b48e84193815e16048e141798ec60314861406f8e7e010618b877a80470dac0d982c080331a843c9835b0f81004603c8019102e01045e3801106924234591802315660d341a9835916862bfc50e884500de38cc35c8bc313562dfc4ef898b02e70c648d5402380220d240208bc70032205c0118b43108a2f0c03789ab131605bc5459217230e2bfa0b7c3170efd01be03c8041178e00441a4908d02de2c8a011c07900822f1c0088349211a2c8c1a7834b143a2bfc35c89df004606645d3402380f201045e3801106924234591834f24a62872008c041178e006440b8193168601bc0088bcb21ca20c45918bc300460c4c477898b0efd004600c8041178e01bc3e68193168601e40088b23070a0d1c50e83c702f100460c98b43075e0064037881700f201dc011879711d6236452d914d24421ffc2d486c100222b5c0a88a57079609f40b940118f2e006440b819316860ebc037802311d6236419b88ef131600440208bc7043e2acc42182a3072a2f0c57f8cd70e861dea008c01900de064c5a1881700ee004459183a9004623ac46c8a5b057e2f2c3cb83370ffe1b0413b8ad704c6096472e42bf80de064c5a180111646008c477898b068901be0208bc7057e064c5a18f77156601bc76a82bf83262d0c13f82dd057d0d160208bc70032205c1a242dd91d6296c477898b00f201045e3908d16460ea400c881724a217cc5d382dd17960d164188bc306261dfa19ac50505a90b7600c8817244216a42d78fdb14ad064e0208bc7003201dc4258837174e2f2c0c98b23076a0b740b78aa1159226a452b88db0b5e45340a78f5e85bb00640208bc707c60e3c3ee838b2485064e03c8379211901be16e8ba7050601bc56b402385ba2e9c19a8041178e064c0378a1d15ae0e641418ab2802301045e3801900f2008c008922910c242343cf83471566075c3ee83c5215e0a0c56b433580822f1c00c881712d60b7457f8ba7072e064c50e42bf80f201045e3908d1646006440b83a907b20c3c1898a8b11462f0a0b7c041178e006440b884b106e2a845d38bcb14ae010e1da80428083010400c816f107e2d0a0b7c2dd174e05bc0cc89de82df0b745d3804100f201dc0c38e0114ad01be0cc818713be2cdc52b404182de2b5c0208b430f5a006419a88530f121e1c15f8307061e2bfc54581e5053a01bc0c642bf866a2e9c0b78ad700822d0c15f827f030e496219ac04116860b761a2801882df01045a1801902de0cd416e83458bda3f6c91e433586ca0cd455942dd803201043d68853174e2d0c5e5878f102e0d1416e831113be150c29b8b7f172e414c8c4909913310d160208b4305160afa19ac34906c6485c57f42bf803201043d68853174e2f2c5a183af102e0afc5bf834507b2061c19a4345979601045a183af0f1e006440b88eb11da296c4a6922f20a616bc19ac34906a2295c4f48b22857f120c23d85290a860afa0b7c041090611ec0b7873d0e8e2f0c5bf85290a8614ec15fc5c710bd05be5458335143a01045a18287061e05bc5e18bcb075e1eb400c881700f201dc15f834907b223ac52d922f0b5221340b58ba70b5e295a19ac04116860a1c187816f17862f2c1d7878f0032205c1b383d911da25343e18583109a2e9a15fc48308e601e40a381430be62cfa0b7cbcb00822d0c1d787ad0032205c03c87770ef6214c4c985f311e20f641a48367028e2872020c16f00822b5a0b7cbcb0f1e006440b807900ee26e41df8a8b109e0a7c5e1827704e61cf418b86c105fa1dec4c38a5b0ffe1ff41dd85a9244d01065e583b90f1e006440b807900ee21444278ba717861cf40208a8b062e1dec4c38a5b100216a42d785ab14ae2e5c1e080ed02e5010600c884f1786205c153818d0082455407bc9ab13161de2037c21d038648ac559404180ee096412e8e5a80331214008801908f6008403b804102de03dc5e3806f1796207440c881b16862f0c5d386250646218c34085490a8a14ec2978ad715fe1e2c4ef8b6116fe033c5cb84290e4202b44348bbf0db61b0c7c9406f808205bc037832307860fb4020816f054e01be872806f008203dc5e3816f1686209c5e189bd10c60a8c1ce406f808203dc5e3816f00ee01bc59182bf17960cd45a1882717860b4c4de886315ae0a8c9204335857e2f2c02088c302dd0afe02080f7178e05bc40e8369168501be07b8bc721ca) (ReplayFast.packedGroup 6 0x4802572c50315c9015602a842896971ed45a5528b8ae204fc2d15289806a1e228c1c2c9230523be2eb88eea50f03f48225285877a0de44a5518d895a4632347c04913d91596347856511a14a0e2b88122a5031d6432440cd81fa033293fc0ff21c949f607e85050aad026e04d809924a549ee18d8302a05f158481751ed80aa1314215907d03e247b293cc4b3231949de0248082a2d349cc8b4903ea4eb18b449d92738ac213b4097858aa4e3094c82e526f8eea1dc42e5526d84b21a440d08b2ea22b01d488a526b906e3eda934c17905aa1d742d0526783ca0872932c3bf07cd498e34484af11a1498634484af11a9497e42883eaa4b717cc2d1525987862052066c5050199494e482890aa2eb18b4276813522ea23ea928c51d0e71493e0a8924d8ace16da925d1e1125d181e0d28606a18f01d4863523980e648e2924c3d70ff220b2922c6890d5148f64ad898e84ab25444ac897e81e303c412a8edaa0ef2b84031411185fa0bdc0d1811091a7234c47e505da0ee42fa289c0970a250956078905d1d6248f412a88b111fa124c30988d31d8d417601b80f100923c5c22c905ca487116478b52418726075291ec0f11e3148e62b08fdaa2070be4881504f80e6413a915c3c1071a0f92914c9db116114862b3852088c70d8c23151d98c2641928afc2ed04e944f6050802ca15b0ac415a81d4a00f151c2a0859c8fcb178480342d183860c741c982d08a27018c570821385620ad439287370c820752078d0ad0fc9037617b816c812f084c1038302808f025c02380f10a260372856c2550126476475480330c2644f47728689215a01b289ec8b111fa216c89e915ea12b116484a51e3842a00dc85251d9a3b2085401b80492149450e0708302a27b094c75f90bf8d1608d481550658d1201b2203c4e9080d40f625385db09a140c61e282749c3f170c4294a37804e073a066c2c9019910be262842e84ab09546e787750ee610c4024842d0866024c70f48d38b9e234a473c4c902c244f409148d38462419232fc127207909569158f171db63c648d1825511fa173c91c8eb10cbe3c643458ec68fcb024c771425584aa372c0498db88cbb24f42e790308bf3239c4b443a3a162173212ad1e32456095491c8eb11e323b6c8d18ec70992012485f83a28ac713240249142874708ec345922884ab10c48f1865d24563c1c78a84ad04aa468c78c8e9b009227b475886131e2a159c76d83f311a63b1a12ad22b1e2a478c32e8f071e3248e47588e011d623b6c78c91a31d8e092c12a8eeb03421a2c11d86130066197c51b895f12c63c4c83d8899044e06e419782bd0c463a0212ac4ad06920684345823b0c2600cc0808dc91b9a0fcc469865f0ab2158c2b2855b12be258c789907b113204fc8158227037209541978aeb05721d3c09083a311ba028c3e987e5121217e439c5239809210c44f6500190b2156c2eb813509da4002917c0a1024548a6914865ea45710cc32e80931db1484e12c8231242548a650a902aa2a708bc094833122a62ec4086522780e648862b3905510c128de13887bd146d217646d885ca42f04d490b5183813e04ec8c1521789da412290ac571023d16d62ad85d70b69462e2f9918aa31b01cc8c652138446285456e51138aee444a32ec65d23c5197e309823b0d4d1976262843100aa10ac32f865d23db265c504907c822305b4088802ca3d33c5c2198f0ca3c73c5c8ecc0931dc1462e2d1918b0b41188e2b88622a1bf01dc0248037145142ee0e690ba9e93004c7a441658292444c0a3405180a20592849c0531ee110be3b9877500aa10ba825c4a123b21afa5a9c05f00d526363168889207d03ee02f907d04da09ac4cb84c507fa012403b803521262d4c51480fb21ae43943b9842e80bf41f41368997098a45740248219042e263402f842b08521cb4076904a931b085c10c907d04da09ac4cb84c507fa4574024807714522634872842f0ee6181486f42238342088a8e5c14b0b71465630281d3041a412a8c6c56711a1431e2ad8691218d0b1e10682c6a303270407f911aa2d7085c88dc4c90092446a086c56702a20432836c049006a41b28a7c4a91d154536042815b1ee14526264914382c2021289ec01b010944ee1098062a243027c09d803b059203422bcc57b0af1447e23784810d7d445e00b802b039d0b1e16381d0a227027c091510f88d611e435f51058ec242e287bc71f0e5e191a872c77501da0c0a1d2c39d02260e92870c31b24393d8e2598f62a1bf012403b899b00be4652868c0fd1381428e10c9112a12703d45a9488585920742226c30b1109105e2268416a05f00c481748f9892a23e2516c07314590d96885836483271d3c0c9508d845e47b282fc4b323953f6e24791809f67110c8a14f9d8256434235cc45720d9118e18686b880471d14011400b8016118a7c9c73f0ef93df618d914895bb124c56e45ff87f217fa560c0311581261615589849eef0f048de4f5f861a492a7a2c3af245d3a961da92209c671d0c8f14597908e165a700c493222d37a6186914e99af0ed48a644e78ae6139a508c12f142101b6249806d08152f2e2648167079a022a5e3c3891c652f0e1c592488d570c7c3554bbf8eba44ea27fc75309fd2e9e348822681a7034c0e84b97809e10fc52b4b93827a3df25c3c7e715652dfe10a806a8bab))))) (q (q (q (ReplayFast.packedGroup 6 0x100c8c784bf0dea3c5c37a915d1e66020412984bf098a1bd48f484c909461be4121d2d9122a25cc7948ecd22da3cd2040c4bf098a1bd426480470456457415486f907a222a41218917097e131437a91e90992457475d8081105d245e25f84c50dea13248ae80490106011c11586f911520aa41e8824307823adc4e080372562020407091951efe2b846da8dc71b52374c6ea80750d224002454c403231d090e8f482431e2d20b623385b6848700cc25192d91222245447b894108163ccc7948f350c12176c3fc910f0f5a20b2023c6fb008d03ee0248dd90485011e02380fb259e2c9a394cb2704da36d46d990d681f7011c88e829d22ba011c07d803511ae287486880fd223a012404189170412085c26484750e5222a4799472980ee28a404f8bd7005a1ca40d348a988b622a248bc4c90a0a269c7998403231e22a61f98e9f1e523b3478b8f0d0d22463445448d781f610c483691e8808f1bec02384310092457448b8b2704d609b446b92db08561bd49614917808e131446bc6f523d1216678d84331e21197e75884331d5d148674084331cfd117676384331d89011e37d804708ba43044e08037041e090437a92b10a8e15042908ddd2301148642c8f210bc2349c2768e8688bb011c22d804908ba39d47588eb304c217842649275010a0584747445d808e01248ae8521164e0214129826b04da052c22e805102c2197c74588d71e49197e22d83f30cbe235c73b8e7300ea06843488561165e453c74048d78c5a263447e885b1d21197e6e88dd313362b8403584591e41117622d83f3105e2164254845c8bbf2a847904521808e13242ef885888bb197c290845d0446216c48a903c90b33a0478a8aa11e25177e8ae8047099220bc262845b0bbe39dc73f8e831d0a01d434888591153243c81e45dfa2ba011c264882f08b622a478f85df0df23cba454c3f308ba01d434888a90dea3c82454d29b0c59225e25484b31e2920be7458f2515423cb232fce771d063a1403a81a10d22403a290cecb1e3e1a4481588a90c5911765508ec888b7122c2488f1284c339d47598aa11d69011e0248047138200dc10782410dea4ac407c80ff0102090e6ee8f70810343044e085410a8e090410784a108ee3e1c8038bbf0d6a0742023c04708061bd48c74047808e1bd475b4047848601248ae8047164e021412981610dea3b347998f170446216c48a903d1e51011e121840300921bd478b804704d609b40408013056e028422d806304bf3774570404789921314024915d0106057c0ad8ecd1d0e128c03a814b00660fcc37c92d9122224544878913122e22ac47b8941112e102c20486150c1e13a42758f291e1a375c7998ddb1e6a2b5c2ed8565008e088c3fc8ef10e36098412f813307aa235c0ce8319105d0206040826d1f6a4b3409f894b068243dc14c910e88b737646ee899a84870fcc8ae80770a422c9c135826d04863a3c75d8e751d6236c46d78ea709521a442458ae1244e3ad402887cf13364b72121c049010a052c59382530486116c22e848b1d363a04763865f17632ec48154243964e09b41358049010a01dc9108051048636d46d9899b15c21f3c96ec06b136e050a121cb2704a6012404292210dea15ac028803304da128403b92dd04862b5c274829d081226dc47e8aab10b6121c343902aa5bb15ac2f38a51028637643e7522184da094c8ae816d01c2428c74f92db11e6488476652db88862d4a94fc4a9094e3cb2910c1a107e601cc794929f1e6514861f9915d094613242908e8f1d7639d47588eb51d4e01cc348848b2441148637a8403231e457426486f51d3e00cc23c84a30a42090c37c92bd0c12102c47a88b720b6244c96c8e8110c23c5296cc4d1207a179479752d79e522184743452189460fcc7948e871d9a3ccc7788099024e148296ad20500d54b4e0948ef09d233a441118ea2a5a311549444afb88aa2bea94fc691253d4b3e14e911c936f0124264808500a21be48ae8077094215ac4db85e715ae018c29380170b8e121c34b8810936f1f9c250804901f215048038ad7136d4b3623b8081024546568f79194a597093c15486ff24394b260d88984a58f03840b652c38ee64b0a962c7e7251543ae8758ba6a5871cb4570520b8fa6482a960cc210336309a94ac76f0ee61c743949294a57f0de409050d58e4e435234cc7210d312cfe0278b3ea247448c090528d8726033a2c7c58f039d08360e88f492519081610682050605273e0cf8854887f013c21f89ce821f043c00382268a3f12042d244b98bd612e428f45918f72164295ec7e709421afa8b8c4b70ace05648b847b18fce412a1b7c7b106660dba862cae117ae4312855c03500ce42ac03552bb843247de22c91f6a5730f1c0b852b784d609b457052b5827626ca959c45921814ac615882b5039d4abe5708b52a55b11548fb52ab88aa295a954c455237149ee158927aa54f08fc09f8f491f694a963db83d506e126be2cd87f0836f184c85f89af036d4a8e159839ca5431edc922529f8ace2cba163c23f058d4a760ef91c7862e471a2ecc5d909a13f663098fd8a5371f3447a52998f6a491294bca8f03a94a5632486848b1f1d84861446988d241e42c7442d809e10b2949c6890d454a463098eb6a51f135c382528d86fe0482442c23f11093f362198fcca40315e40914445888a) (ReplayFast.packedGroup 6 0xc02a804902b60984264805104be27040318db11b5e266a130c261041e109475a426180c6097e6ec825e82b7000c2134111808e468c07d80030d1201541f9804900ee41fc0418475099228a40ad8da91d0a39d481e90c11382243c73b90c724f23a0c739815f0a8e150457081111f0d056e0248077008e468c07d800320fe11d451484c90106015421385b102be056c130820f1b62266a130c4751452019c03185470a8203fc28982610bbe375478f83030bc204d4276811118c5144e03380630a82151c23a84031f0e28a475b8ddd0222144a2d8c4a90d120fcc22ecf29244e3a7a213c0490432429200ac3d51afd000e02a8015006e36c46d78e750006094c13684251d6a1324028911b133603fc03584591d6d1096344903d122a25cc7b18eb70dfe3af2001cdaf1b6212a434483f3009241fc83e808309923abc75a9227207a3a3c48a890f02be056c4b988ff13363adc22c806b15c207d432686c5084e10942d880031fb503ee02391a300aa3c6475c8ddf1d1237844e092b7006e270486084a9008e37846ef83f3009201dc83f808308ea13247958ecf1542151c2a080ff0d223c8c7c3922702222f5c75040818992014202ad15d0102378c6f280471e6e0154232870104a609ac1368ed120ba2b843f34055a2ba02046f18f1b01f610c442c84c5132e41f402a8b5304d609b493f40fba2ba02040238f37116222dc48980fb1e650f869388ed081f745740238f370926378c6f2821908b201ac07f911b207a3cb2040c0470102124c24883e12345020604084650e02094c22e852101f61f9e218806b03ee3b340dbc033046a06da07dca6301c212fc07f80fa8a43011c798445d810211941298701008e269a1f0cafb1e45020604082191e2e020410c821707c2132402880fa87c3020402f821923d2011c45440818352011c20183e1086201ac07f8081099213043f38b2723d210cc135826d252a252a040c3e1086201ac07f80f90092019c009804707e602046e78dcb1e2a3a0478c8ec71ee212cc344807508ee131491391e91e0e3a6c8008f13256e08d40d086890c2606a4023804901064b2c09f8121065e459483d895f0d4d02061f0843100d603fc07c808123d2131407d408187c210cc218806b01fe03e40d4804708064a544a0861308ba094c135826d010208d485f8a150d2511761f0843100d603e407f8433080606a4023929512821a24309915d253e0124033801307e641fc83e808308ee148422e8f0b2596068411a92270d2623e474c895f1e1204fc83d90ea9283011c0248ddf23fe3c3a1f0c04707c213240288b2704a609ac1368941134f3cc44c6d05d1d9925060d4840308b24a5403580ff15c2020482e8dde87c3011c1f08f191d8e184c019823520c90f8602383e111531f3c79843e18352011c2018459252a01ac83780f901fe0f82417c03323b10f8602380490f9e377c7b884c507c23a223e7c0330c261a24458806d116e08d4489903d1d950f868ae929f008e0fcc6ef8f2b1d9e3c3c2ed80750d22489c75083e104d641a21f0c3f30092020c5eb81f50c9a13444888915121e23544b988ff0d8a16c421242439b5a36ac18140819b6a36cc181404781022c9c14e911d01022c9c136826b0486011c21890c10df6197c6d88daf255d011e37d824307c2011c10782171b6236bc88d40478092020404283e102c2090c0a580470eea1dc46d48db11b5a43044e0898d0a8e44ac6e9404781022c9c135826d0486011c11588a9009202141f08161029601dc8c08ae11cea3a3c035898d1d6626dc3e743e184860204593826d00920214417820f042e3ac46d88daf229a122c1f0482f84860204593826d04d6011c11588a9105e250424589a6905f090c0408b2704da09ac8ae8ebb1bca20ba4a0c081164e09b412186f5008e08ac454826b04a61be44a089a79d62373c4174941a2ba4a7c96c891512e6250457089c11d6d25066da8dd522da37aa454cdaf085f00dc95843e187e645740b680e1138239d475d8eb11d6a3a9c747929f0d22489a121c0810dea090c028842f07c2085c07d442f8df613048f443e18df60f8424580490102090c0288b2704da011c22d8dcf1b9610bc4db920287c31bec1f047e79b8e371488d43e180920204042824302c201440a5804711523a046e78dcb085e3a6c4c68f711e260f843f348a980920204042824302c2052c593915d053e22a47458ea3131a1f9c79248a981022c9c14f86f512821f9e0248081010a090c0b0805103522c9c136826b008e08ac03b85e70ad6294445489b70fce2b5c03586ab25462b82454c5e70ad6294445487cf82861f3a4a0c4a9128222dc48984d10bc23c824a0c03308123a1c2768f208487090c24589409297372c57042438486250637a86fb1e2d10be76382331dd5090e0408b27053a133437a8081164e09b4135825322ba1be4121843123d201ac2178dd915c1090e94f82431e65245e44589430b6d22a66d982331b7d020604084bf122e44741048217009201dc23a80351452235c26484a322ba1be414e808311523c5c0a592d9121e24c46ee8f331e523cd42ed8bd70ff2493474f4917943a020604086f5097e22a2040c4bf0dea3c5c0408209042e12fc26286f523d2132425180490df20a7496c80831222222c6ec8ddd25ae2f5c74f482f95c22702040c6f5097e)) (q (ReplayFast.packedGroup 6 0x41d2073ca0d079e05ac0b88b5b01ce04827edc59907221fba7e8c743230e43cc4c44fb18c26407a6becfb1202132866508d7d030632ba650c19b030a32827d8cfb106623faa397c71f0e5e19227e6c0e10b7e05b27c3c1b11d6d141e3258341013e15ec2834f7f893e10ea7b8c44723712c7e11a8b1e9e23115456b4f0f8a062b22785c06b00ce01345704dab83ba0a0484f4d3583ba0a241004d2f863a491a3e4c1e51b551f163e287110f910cd61908334999b0f040b84839907236fa648cc951a9216cc6984aaf8e862abc8c34c89999e32242d68ccc991f323c6978c910b6634f2647cd35191e16ac64c4d358b5a16bc69a4eab9de63aac11a8ec09def013c21e80392086019c295866d08593b1601c843d009e01a2751d29120213a6624891689a072084681466386ae198a212c49508493a5624892729d23123c3494e8b892249d273bc491205d267625b899c9c8308b490649c1864e270215ac03f05690b163a782c492830ed44a04ad789322b5a0dcc26103711a3e22b868e9583124456041e983e607a2283c0790a0d2cbe03a8b2e9c731e842434a47807218dc10a841903a205e45234e178a6217426f2c44313ad378e1fa92629bb72c0c8f2846b2025375e10a844492e311645bf403d807a25c26e8d2b91f69371e01c90729b8b49040e94dbf8dae0f344084b8b8eb22e2c3244db18026006c0334dad879609ea6d5c3cb21c9340e40c881f1af92f5e14d832324c92e8e14e926692e3111c2848b9a8d8b124490b45b98b7225c43624b538fb6496a59bc1650f392c9e027842b0cda019a42cd14902c22164029903101112b5e25d91d6956705842e64a29845a49b250ac0d723c247224e0c84f0cea1e2a231c82708c526de160913703fd0b1618580ad058909563b585fb04a9038e07080e30109269e7768e7b025e3a524cbc99719860a14667499785120a3c67b498da0fe0f2c042494b9e4204d474349418f2e0cda271c03703a60c7404b8f3f227903a627180e90149245e2f99222821f224c459810e921f22bc71c48ff88ea41fa47cc2631c1923ce00180f084c301dc13048d791ae096412e8dec91cf016c02c802c91af37e412b8e16916309143188ba2915f024c457808f1b4922be0018db8808f00bc02348a9857a08cc68142b5856a0ac4874442f841e10ba42cc57711cd098602482608cc71d241a2426b84d63ab2301c6030cc51f3e09a8efa82b7124c0ad44078c12101a01dc03b047e084416487ce8fcf11dc2d247cf81a2009c59b4729863e49a236ac1610115197e23c85e70a3a1b522fcc57702c2449a2efc637132916c625092c48b4f05444308567122d0f8609982bd047a1edc1f045218026139a289c57702c2047222ec4fb1565109e24a9298884b1ed494943e1a54a17e4352426da0aa40fa135c23d1dd1014618b81fa80070144860844f0005085e84192bc8007000c02890c108b23bfa109d2b10482084a028c21700a201244ef8ddc844f113c7ea421780a2000c6e14051800601248ae807700a2085c1308e40842f012411381b904be01448ae8e8b044e014410b826b091a457459d8f24842f089c0288217007201248ae844f1e5a45ac0334217844e00e4028804922ba09b42278b3b1d46019c0328f250132085c07c8f9d1ee213a4235841484db089c01c8049089e019c032821704124312135d15d1e35089e8ae80031e06014602880770092089c130c3fb007228a2113c0031b8101460288049044e097e22789d6844f000c0288a1d1dfd056e2478ef880bf11543c4405182b606e402f805100061bec813415b844e01440ad825f04c2123459d8f2084c345bc78683f51d0e012483f84c9010612a401c844f22c2057c766869108b9097e024826b04da00e4227825e80bf056c02f81b98072112c3c4405fa2ba01440ad81b900be085c88d88f304121a240248227091e3a1c78683f508ba2f5c14e808284bf2b84032422780a23c5a0dcc0390092113c03340fb81f63ab20adc00300a23bfa058caa303622ad202ac02f02660af4058405180a201244ef80031d5a015407dc2351d850156028804913be1c040018ef9091e12a47568e7d0d12086422c806720de01ac00980ff01f2446c7b88efd08ee13142ed8ef707ea489c74b80550dfe3c143fc80fb115e216c4558945122a25b481e8f3b0d8a094c21091cb010503ee001804913be446c77e821901f6020c5eb8ec303ea01d40d082270c9a0cbc82f812112da04fc2d38efa81f7094c07d40558092277c00187011df201442478ead1cfa3ba409982bd00a903ee1118ec280ab1bfc78292a10bf24a92028c04913be000c37a8f00808f0af40dc400380064344001915d00a237946f1804708624a2446b4047a2ba01440248ebb008e3cdc1f0907f09923cb45278f1b116222dc489849320790146001804900aa014421889d680a3000c024803500a21ae42328253131a3ada02ac003009200d402886b90a41014602a8f1700aa03ec75b800311ae20bc11a815b09920144394415b8006235c02391a30f9d03ee2908055943a000e02a80fb0006457479992b322ba015407d80031d7504467e68fd081f710c486080fb0e023ada07dc431218236bc6d8865f20fa4adc5a940038006012495580030e02015475b400380aa000c75892432181000e088826d04d6094c02391a301f6) (q (ReplayFast.packedGroup 6 0x6f623d923f010645bc1e0916d223a02f402b87f3125606f492f8179229e1d2c7b585a1195e2dec2bf8edc96f731446428c01185a269410f8c811fbe14dc2e541bd80ae45b4041847b247e02f488e892b1ed60a140de49a5903e26920dec7f302f2015c041847b247e02f488e916d1256453c3a5916f07820e9c5f781bd1ede2dec92f8c2696f730b461788190b5e32e2495c1791daa24ac5bd8c2d184a30bc60f8c1b18561e4c40c8ef5213e26648298f6c96f72dec868925f1fc92dee76a8b7b1de543463788ef09fcb3b5477a8285188630fc40f8c389257213c1f541bda4320c7c3ab82d513f227ec60d8289180a06f402c892a8fe711ec91f808322da447405e80570fe63b5486887571382313461d8c29043e0a047f286811821434676a8179063e434461d82851851434688281c720062dec77986311de1400e6168c25185e307c60d8c2b180a1d1c40c909f130e01023f9c47b247e020c02b91270fe53dbe6278c8106b630aa7b6c851184d3dae6188c4106b6306a7b0c7410e8e320265ccc2d185e30ac07b922c99530c5c0ee81fe9947328c65c8ca9080a1a847804dab862e36aa7adc28108893cf618b91aa9b3703f487d4d97904a206c6414c0198ee30042d78c849b2b31ac630840518fd32be625916518ed308e5ff807d187d11ee8b783c1017a015c0bc847b08e2120408f8bbf07d642d4875447ba2de0f048b680bd00ae05e423d846b08de047c09189f1017e006c1f58761240a022c0a484f9093209347a482150f7b1ef404680931ed518ae77580931da911ee05e847b07d618ac2f990ea8f7b3d6c04790028c572efc0bc90eb0ae2167223dd16f07820bec8b680bd00ae05e418f82b108f6046c08f920505aa43ec009801b014611dc2bd85710c561d840458c2324be13644f6806703861afc3de49a58ef226947524c23a2da015c8b783c1023e11dc08d801b01161e74041911d017a14d461183eb10a21bdc3788bf9022e3dba611c05722de0f0405e831f08f60b543b08061049a308a3ded197218a045c79e8f610f7a3db2041c0bd24be020a3f3c46b0fcd329e65385810b06365a653cd950b0e366a041c0fd0105269e0bb8191194e161c6574083817a45bc1e0916d00ae0c7c16a81790eae1c8c0928729240a269c08d879d0036020c8ca85230a9a1154868918d026a4662868d0d11e25465600d844313da252a8c6ced5027239e2673cce70b0e33aa8c0c46b08de17328b7c31f017a0f928b6c0bd063e0efc1f2516b8e42069a8b4c3c102d907be1df81ef24f545961ad8c26a2bb32046168c41035e1112880c81f190943ce63a8c772127206463c504b93fe07744fb40bd817a31b622a845918bf045c623c0031cd5269e0928729134d308e23d811b1e9248125fdc1a303a52a5e236847d0b3d269e54b89a6888b07748e3441983ba014418b82cf8e82471205ec31f017a3b0215fcc6d1d8d09ae61280c398561d0488040bd817a3bc439d875d0eae1d842228bfb01860a9405f817908320b3c153829f04fe015c37f86f51eee11ec15f8c22817b1c7439d875d0eae1d842228bfb01860a9405f817908320b3c05e82a7053e015c18f82b104d643cc93d8c4708f60484849912a988f1cec3ae87570ec211145fd82cf00ae02fc0bc80c308320a9414f82a7057e09ae13f8c4722ba440413586f51dfd2fee15382a517f511163b082a7054a11145fdcbfb240911163b0817923621d5c3ae87210e760a9c14f82a504fe015c06180bf059e188c82585a110a246f417b8c2318be1ba434284450cd1308e611910104d64574755451f88e2147a8aec7f3080a453a135c26b1e0144066158c1b220230128a7cc2518920d6c634514d8b66474289ed1931dfd308e6238eab184518164cd90aa89872ff403e8c3a885b10b421484c30c09317e9698e9e98bb31745c18ef298bb1ee43db902098b7316c62f857f18b9424e23b9092988f317c623835b184544ae1e09106a24f1d8418f8ec0a2470fec35a8640a23b1dc41e1927a86b3087c1ac511b877e1dcc0f8927aa20f26cc0b450f3878211ec15f4ec181fa0b521acc3591d8143ae05f8148a1af3be486ac08f1cc142e678c8fc7811e39b2637c1492506050a636c08f1cb52fee0078a56952f2a5c73981311d052a5e0968a9695df312c627881f18a526ce891811a8fe731f4626835b18511bb61ad8eaa80af0c7c1de805721ae42e2283c5870b062df2102ce6b022f023c78b4057877a0c7c15883410e4e3cfc5fd8aef063e0ef41a090d507ca26cc283864b022e1c7c16a80c300ae0ac43938205237a1fcc0fa82a50dfe1bb48f780d2980701447e3877897f70c7c1de829f07c926ce86b89f08a0f0c7c1de83410c961c7c16a89b308ee11f4237850697f32fe45fd8c6d0b6631e25fdc5af0b5a31ba5fccbfb17f216ac60150e980a646ba86bc71f0681434676e80911ccd43168cf8ed68f7b1ef409c84ed18d143066138c2d0afe3092215c5350856148a3f9c1a30fe524ae061892a83c7079c0f1509f8f2e236452d894104b24552836c45920d941f624a9106a0eb1b5c13a5073886246e2836cbb51e1541a624d92a8a0cb132c024808700ca019c4c680e32421417e0478e5ea0bb070c69741e383c600b282ac7a1101d40f610a91f6a05f0fcc24890c6a027079413d500f8ec6075a803c0770996) (ReplayFast.packedGroup 6 0x27f422a84590006435c0de8057070e464c5fd8ddd24f531de605805908aa000c5774c7398e6359c2c08d6498e7161c2c18d629817015c1c383891816151c02c81bd071601844fe845508b231dc2428c7298ef0a3c1358c738f7a03c480f4c0b88b23b8205ecca7017909ae8608c0b04d634ea605c5870b06349a242cc73090a160c2bf8c0a98e733a46758581182d30d64cb8f2718e6209461a4c73998a0a2467d4c35998e0a2467e48e79e4608ec759472384623a9a242cce7181d09ae2c08d2a83c712148fc40a5890611f4016405981fa02942b8856b22d211f461a805707160e2402c853d09c61f9c2a48c730a8e078c342911b01120c7c02b838700b2151c61a854907160e2429e84e3014a11f463985f303c617c42b8856b22d21a1488d8c6b05ae1cec2b788410a6246cc0de88e703b60bdc1f6827f0e4609aa473d11b0ee60e1c1c4837307160d2493d83db1905078e18f805b042a078c473916b05ad029602c805707120dcc18f80a5023e17cc2f38c7e814b01642f380a482d30f0463b81688e470afc85c82351d621a1e0478e58814b015c1c580590a7a0e242d28499186a0e1c8d981bd06e645a42a385490a6217cc052827f07b6000c10c8685053e1dcc89f8c630d0e49ec39d81db04d60afc91a8723192a05dc651cc4f043e30fa64acca319651c8e7eb87231032334c10f8cd88e47336c10f8cd484d709ac3918c911fae332440c8cc6992305dc64a47238e4634a468f8c911a82101481247238ef23f5c4c38c87197e332466090992299029602c85f322d2015c1c583890a7a1f9c18f80a507da069e02483bf0115029624c805900ae0e1c8b4846d186a0e2c1c4853d09c646cc0de837306920c7c07e85470a9217cc63183ed05ae0bdc1e183bf0e461c8405281a711ce320e8629197057e320c11890ae9907320c8018cb919f233cc2028cf499730a24657c177190d320e73c8e93024e09aa63fc3c1199a31de00183ec98e715c42b680a48d0f0c7c07e85470d0d30d602b80590a7a0e2c1c487e7063e17cc2f88c3507da0f041df80890f7930d602c85f118bd1ec68f48efe89c711cc24185a480b3015c1c4838b0b421aac1c3803700b2081e1038bfa80b3015c1c4838b0b421aac062838709f61504271848308fa15c4052805918d5138e02b838907161684062854109f61404295911d0d5606f41c383730562168c235847308da12642e387b10242047c01383c102e22d0c27180f117ff386c0498e3a8f63015c1c380a518d6180e236847300b300dc02c908483cf31cc74f41bd85620c7c02b838b07120e1c0f3911d223e443c0de88510a7a1ec43018bff07822b8407e854713561c74153868798d60b5a301c6fb063e015c1c58387037a26ac1e0910f077e02241c48373223e047c2a481e7223a2bfc370849b0de61afc343860323e231dc16485f1255230d40398f211dfe3c347438f290922400263bc349063e1aac10e87b11d6e30d46398ee11d9a08b48014c7382563c8261acf41011a3e9a0dec0fd063e015c0f3838b070e30d41e0910f077e02241ed8c4d037a1b743de4c6b806e26960078066837b015c1c58387221e0c7c1b9838903ce44746268c3507820efc04483db07ba1c3422c862f218a318c35582d70eae1ec450f82bf134e06f44d28c5b2182087c2028c4898c7085400789ec989b126c1344c35a4f630d41f686f7186f36f40498dce986b1bec0018da7011e373a5ffce170bed079e0f386fb17eb1bd462f4aef9e26023c73341e783ce015c1c38aef0d56068c01b81d295df0c7c17b8aef0dee0fb2577c057070e0e243d882f7063e0bfc1588f3f07162bbc4d581e717fe42ac033803717e9300683f87bc97ff015c577838b070e0e243d882f7063e26ac0f3805d17f603f45facbf51dba024c7894bf592962fd25fbc1351cf92fd68608eb71dc208b47664b7b88da11fc35f4a1f943e3b72577c31f05ee1bc41f64a1f811a399a4d5c85107d9079e0f3805707160e1c88781e520fe082c15382f7063e0fb437b87bc817b31f4632857f18e1015e18f80bd00ae0bdc1f2492b8202335a19cc3b306711fce2d783bb245911ee1ae8344837b2fc461883b31255004650f8011005905566338c81187e308c60a857f05123d5a041c475240d015e6cd847b247e020c8b783c1223a015c0bc831f037a44443f989ab02aa26966268bfd18fe319463d8c710b5e3d844d2415593561fcc23d923f010645bc1e0911d00ae05e43df815515de2dec6cb909318e92fbe631882518cd05560bc808308f648fc4d581550f7f1cfc3a58c6682ab05e402b80bd223a45bc1d383c1010611ec91f81bd0fe645b418f9111125626ac5f783eb02aa070c10e86f104a105560bc81550f7e06145ff8779134a261c6288a5b24591efe6418c6b18a632143bc857f0f2626244a687bf0d3609320aacc0117f214d461a81dd17ea16bc6418c530ece1de418b82ad130e055453a4bf582f22fdc5ff8bf50afe1de4202898f1312254c86d91cf09e2029c38c92050352187261acc190b5e2fb25f7c31f18c631d463b8c790e961de44c3898f14b643bc8a386c318e62fbc60783171a692fbe0e1867304392dee6428c0118ee269464049ab863e1d5c760492b986a2fc46188c43188230ec61c874b0b5e206c91689a5135630fc494827d0a6e30da3f9c0bd24bd)))) (q (q (ReplayFast.packedGroup 6 0x15c1c4837307160d2414287231902313c60a83b1043e42a40ee88df1172099403d8c232256004c00d90d88e47030c02b838b071202f429e87230c063302391c7bf00ae0e2c1c480bd0a7a180c06183730032214414287610692305c604872318321e4c10f88e110321dfc4d18ee70d821b0c3e08c130d3619ac300906b03e64a3c52b86428f7f015c1c58389017a14f430180c3063e0dcc4288285069244744ab81db1972305c6048bed0762087c854807d11be22e413246039ec21cf4634416982d2305c40c8c1882d305a46288c69190a087c7b08c3b10b905a639e881918a621744de90a88187015c1c4838702d2301429e8c25017a214418f816f18360a24061447b954e3b9c40c8c2e82df0efc14f83ec82d3214429e80bd00ae0e1c1c5831f02d2331c6a38d2b0e8205bc1e083ed04fe0a7c7eb81dd19f905be02b838b070e02f46a3853d1a560dcc68582ad0e821d9c18b8c97076614c4699885d01b6261c5438a750b66076c88e8d4a82d302f402b838702de11ec66281690a6234c20b4c0bd00ae0e1c18f885106e634243018d490b0e00641a48c9107820fb413f829f19f607743df816919ad1efe3a388dd114223a48e180a71349180e4ab8c9088f705bc3a38057070e0dcc18f847b1976180c686911d112a2a9a301c057069220643c787be88f705bc3a3858710a2015c1c3837306920c7c3c9847b11ce332440c89a72296266446c8a5b0c05239e4ab8cae88f71e4c3a38057069211ec19c88dd1316217618b877c88f71e4c3a3858710a2015c1c38349063e239c5fb847b10ba267a23dc3c107da0c5c46e88e11142268c23d8819053e34d467f4bf790ba32624cfc34919320f041f6829f19fe0ec45758169820205a242ec79310321efe4cf914a82df14f405e8057070e0dcc1a48cbf1a52341c18b879310ba34b440c8bf70f7e05bc46e485d8a7a015c1b983871a0e0ab405e8d290ece21441a4831f223a14c44ab81db1a4a32341d9833901b621725fbc53d00ae0dcc1c38d07017a34a439e847b133f267c0b7c98b02dd269e65d8c95190d269686681a903f9255e2df8c7e91cf214418f83c3223a0fb444ac1db12ad210600c87cf81fa487a3dfc12b19ad1de64c387788e4730643918c068f3b087c1d883368e47087c4a0460399ae3a9408085a922d115ee6158c25185a307c602874119aa01021dcc64707721052104ceb31dba08b476442078786204a05ec0bd003106f63e78e7c818b225474e81271d0502f63b089c080b33a5c77d812f1cf9006600c86ab00ae0e1c02c8037041e15044d2405d9dce1ed4771405980ae0e1c00c86ab00ba03143b18059037a14f42a08c0b18d602f493d83dd18ce1ef406287630d562bfc286870709c212f430184d8817b1cac61b8aff0a19017601b8206803303f402e805900ae0e1c00c89fd017a3bec10486130e463c82104c7bf134e015c1c4831f00b202f474189fd1df60174641837307162fdc473857b02ee31ec63e88511e4e20646ca911d154e082414f8c108af732cc5fe8cb5024e3a7408f879d10a215ec4208f27103232da5fbc18503222ff2473cc7102ee32aa3dfc9a700ae0e1c02c80bd1ba601740de82b107821efc76e8c7711cd269e02c805707120e1c05e89fd003201744d38c2917ee064469b4bf780ae0e241c3805900ba006418f89fd017a269c614817719260f043df89aa934f3bec3098cd90e47318c75940bd80ba0c7c02b8389070e27f400c838b017a09ac39187b5185a34846958d43080a2fda391c9fd0e460f8c7828ce71d191c8e4d583dd18ce130e773808d1ce102f618f801900ba015c1c4838b09860f043df87230d4226ac05e472380ba0c7c26187bf0782320c02b838913fa0e2c62d8c650a9a1dd439147bf80ae0e241b9831f1892000c009912a8987017418f8c8300ae0e244fe801907161efc4d3827f098631941df8285188205dc64e4c6584fe26aa261c6a10f6a26ac1df83dd18ce39c474681350985269e18f805700ba00644fe8c830f7e269c3da8c6507ba31ce1ed8ee698cb015c18f805d037a26ac1c383e3194e48da4d3c389070e0e2c62d8ca705ae1c741ed89a698b73b5c73c84ed026a31a24d3d27b03b60e241c3837307160ac46538c4913360b5c009873b023622546408fd7182d225609a812b1ce51efe1c4838706e60e2c158854d017a1dd43508723112a0f6c6538c491336004c242811b035e3a3c09587be912b3b5c4d38c5a8e470a3c14284850e460efc0f2927a8e4731cc620419da15e08ec391401980ba01640de8057070e0e241b9838b07a203bc15c89fd19063c8c7808e8919d200c4276813518ca02ec00c887b0ba6225449c819d0d8a3a540a58f2b0f3a3a82674cf231e023a24673c4ed026a309266dc8510e1d33667908e871dfe252c2768c2499ab48941a24c3b930e23644a04c11982231ec63e8c3b0e7a33060ee8cb985023f5a62dcc5b080a0062633c3c1077e49da624c38705620f6c65382d70e3a266c7854bef93121df23dfc7bf054e0a7c8ae8484803331a46248c6717de00649129156994f083c6354719931e26244a990db0c3a1c642784c958f260ce48c2847a99070c7c3ab80fd05ae1dbc02b83870562302c6358a8f07ba025a63bc09718d5302e18f80fd18c60b5a02ec05707160e242a38c77017a302c02e83db00c2) (ReplayFast.packedGroup 6 0x3adc3798e0a8447084c0618ddf047608c47014213818608ac01b92b1042a37620e0c0c3031a1bec0e08ddf046a36ca0e0c0c3045610bc6d740c38446000c121822301861cdc399872505e60ba40c687010df61c0c39688110f16084c217864315fe393c72981c11a7e35146a086c3104233e414f8d148427063411187010df6393c1098243044606343808df504c63852109c22305460a9414c818d01861c0439682f30e661c0c40886fb056606a401b823f0426125c22584150e4a1ccc3f582e90f1638d4239847a85671cdc392864315fe070417487250f1635746b48d6b1042394a121c0c3048622bc725424384461c040618e508447030c0c682f304460bd412142798ff21774658424384ea1192111c0c307b6030c1ee8e2d090a38ac3448df1096e09e4179818d0e66389c37e8811056638748f8864d0cd61b1c121896d04463812159cee71c561a2415a8e1909260acc4af86a70c12184c1218e0485670fd4344807105660adc435893324c612c47b185590296388c09192091bfe158471042b59dce38ac3448497056a3814111896d1ec64aa471142239156088c706448587ba06343798e268907338c66f881919c111ee399872505660ac46a78d5506ae0d546af89af186511ce15982b108f60c3c2418d531ab235c46b7834b0e8611ca241c30f05660ac42418d6d1aae35440ef83510e9226da241c2b30562209c2318ef506a2353223dcccb19a2118c669447383be26da020c8a7132601021eec08d1b490f6e46b8e2d11f237c213ccdd90186063433c86810dfa1bcc10a82f515fe07dc179827b1b5e36e41798733102209e41ed8df71be6484c6f643db84ba37046f38ddf15ba184c4b48d6b1ad222fc410829484f302346fc426b8d7620645a84243806e42b20f1ca67052907362c187c283834a4471e40c3818637620c6c8af1b95046e22a916281871b9c36e86e9234202f647982611b8102de2e183cf01da204c398852280af0edc06b8a74809b26f43be4019818602f400c8057070e0e241b9838b02360f8c3e782c9038e01340e080b708e6120c0c6891704f227d414789f88383071c16488170ec20d24014846d08fa245c23d8121018a078c5098a271456281c4fb8f611e7a15fc66a40b780ae0e2c1c480190186046c1f187cf059201340e081cd005a025430480ef05720f6c2188541089e11542d08243016e4312121c05707120e2c061831f0f9e0b2400c81cd009a0f6c2a085a10a6a046c1ee834906e60e1c05e83e323c6071c40b82b109c617e4121826b090a3c82271c5410a6a16844a585a1102e09ac2428c0f181a3c7c2d5883f183109ae2d0826b1dba0a3c2bd426b84d60a3c77043db80321f3c02681cd038e019a142ced704623b0a026c31f00ae1f3c1648019039a071c08d83dd07c6030c1c3838906e60e2c158801b009a012479f911d225626cc3ba926f04862fe47268e250dca09ec3014155811e397208dc155063e015c3e782c91082030c00c838707120dcc1c586d10efe0bec1e083c3077e0f6c271801b023603142d0852b0b961f9c64782851d26049c73c4285850a0a3c64447e79cd21efe0468ede89c7073430480ef0572019c2188541089e11542d084e3037a05a404a80b68eff0c7c368805707121f3c0aa82c90032073442080c30c120dcc1c580ef05720ac41f682431366006c04a8db1255610c42a0844f0b4206f405bc45b1eea00c420588fb10fa02dc2768aee848703142d0854100ce3c2c026824282ab0c7c02b87cf0032073442080c3070e0e241b982b102aa14ac2a086d100ce36c4895804d223a172c5fc877f07b63754785477f87da0efc76f86038c0630141428c068c070a241478c1a88f70ffc1fd846d0b4614320f1ca1b143242ea0b4c1cd03821d8415890bb03c602943004155863e1f3c00c81cd1082030c05e82b102aa0efc1f68c6d0a9a1dd47854155863e1b4402b87cf003207340d48841018602f41c3838906e60e2c1a482b10c061154033854d1b6201343ba912b223a1efc0aa899718ea309c0b48c3882ab16840aa88cb08f60a140b4c1691dcd11ee2d0826b185a30d423d46d18006319c1f64603870e0e241b9838b057e1b4430188df11720f041f6827f0efe2384602889518591dfe1c4838b1882301c3bf87e691c3087c62888951811237e6138c4b043e30e245cc6d10c06168445c88cb043e09ac6028c2d186a2252465c18517e122e60c28bf2912b07743f3c82518051f3e00c831f01fa43323e0c21f057d1b466518c2a897b05bc55387070e1e12f436d46018f5623aa061c0190f9e030a28fc2a70cf2232a061c0fd018507a682b864881870c7c428816f018614f400c805707120dcc1c582b1219a07a40e685470c02147c3f385e70be231fc6d880671f6a013488e86db0da21c8e38686310e151b461ed87bf0487090c0938da88c03031439185771b6204820f4c0190cd6180418f90cd0a6207342a381e920d61994368917889c7138c13c47bf87b63c2a391cc7f1b62046a061c851063e05bc061805707121c8c603805707160e24620837318621e4c05e8c3f0e7a21441a4831f10ba261c4c488d9129a1efc13f83ed074e0f0c19b8c43046220643e047bf80ae0e2405e8c3f0716310439e88511fae1dfe1c583891882076c0ef911d187a310c3b9881918e649ea391c0c3017a)) (q (ReplayFast.packedGroup 6 0x61e2a48d8b039232940e881871aed07463aa8d870eae35cc0e48ca50ea2364c3c087830a92362c2bf85371b121cec19b919b015e318413e892711b62e7c49685ad0b961db415587531b1a07446b083b7083a008c1738d2303ba0f74672441d86120aec6728eef07ba10720e4c7810f0a1d4c6c687571ae61d546c387511b261cec0e484a31aee0f047bb83ed069212b41848bf8895b008c4d28d230fce3182251c5491811072629b8d8909b61d446c987810f0615246c5857f0f0a1d4c6c687571ae61cec392876f118223245cf886711b2248447689a3032613c463081c915c2076c2518d6103a226cc6bb8ce5060e0d8c5f644a383921e143c087571ae61d446c984a3095a0c1c6bb41c98f021e0c3ab8d730ea2364c1e083c71aee35d40e48662895b03843c287810f061d4c6c687571ae61d446c987250ede128c6bb836303922ff43e28fd9050e025c67244a39eee1f9c1a4841d86ee3014691433f8f0607446b087571ae60aac3a98d8d1b261d1c1938be9015a0c2c88688c11192219c84c892113460cfc65283c1068614bc6c5857f09ea1f1c3508b6b1a450d0e5f4874709d22dbc5b98d890a9e1db426d80d912ee14648e185d30bfa12b42ad85b70b0a420219fd0990eae35cc185878305561c8456e81811b1e362c2978d890eda260c02b841d03b6199219bc0d701b62fa429b8d8883a32a3c1df83270c061d4c0e88ce5052f0a6c1f641d19b1a0efc6b981f703623adc0e8829707d90726196854904ce362c4148d9281bf302c19b80df1b2606fe1cc81c881bf06fc6b9833701be36446bb83431aea0e0419f8c068687209c8c3899311e226244a6898711b2118c1898aaf0e8608ac1d48793214e25ac7e8868b03060a2c5d88642839316640e441bf866e0e4c06f8c0b1b2235dc18981bf1b261cf4413877b132623c41a18ce5122a02fc0ca8be886870c4c1c981bf1b26209c1498ed517fa0a646b0433798c2063c6bb41bf8d76211c3d6822b0ba60c4c5ba8b710eba0e5450287eb0b2e1a947798d750f1a1e6c39f83a90946134c775848f09a224444b086a90d16013419b40df981635dc6c8834901be364c0df8c61069e0d846ba8d730f3e1d744238e12837f36446bb80df1b260d240df8bbf1ae60d2c6ba8343180f060c65241c9908e434a0dfcd911aee037c6c98be9037e35d41a58d73180e01aa06fc3490626209c1b3836306a231846b98d7501be2fa40dfc34902fe0cfc65240df85622dd45b8831f017e232c8888915035207240df8d8d19ca037c037898f21de456c6548d8f1ac20f145084c0b9aee30260cd8d8a85eb044c1e382f4980f0e5482e4c05a15235d248ac1c323d51a963f585971de61e6c35284a309a6173c7758915091e1342150c32305420f925fec3ab07b12fe61538ce497ef0a0492b4bf38eda0b9c496851a8d9738e43654bf1861649525a3cb471cf92fb63a68b9b836226da5a3c1271d2d2b763b581e100ad195691e865494cf035c8f04a1986360e1c1f34a118ee607c418149f9826a04dc73d49f5812625a60018ee0917f127c20a48bd8756077418790968aaf155c2a7878324a116462f18590917703848b44713a0423ec47e2461f845a3b0a30dc61b0e26187a339c08d1dad0a567fc82571fd506de77f81f70cf21a0410d86730dce1bf40db425384ae09747f641b7849647c44be81b71d5e3ab475e8ea71d723aec754849307ae1a2c2578259052a22f445d89611266109c9228f3b1ec63acc3d6899f10363ad42f3816f19ed06de0db8ecf1da23b0c7698ebf15ba184c1eb89691a7e345445f8aa7052a1b0c6a241b793f227d47728ed7036e094c13184651cb927d64fa825304ae09642328e6e93eb1a2c0db902b13ea3c124fccee31e6e3ce4720825913eb0f5c0f1497d833a3b3c4be8eb8937b00e45cd4999933e266223bc477225126ce0f285c2842f091410b49af8c6626524d6cd9f1b42209c6bf49a785de0bac0b849a5815e443235ec8250afe198a359c6b30d7a121a4cfc99f1a32206468b499f904220746a349999a96346c4138d48932f4a34065498b802e007c033495791d209145bd490d861a2aba47cc47f08fa1eac5aa88eb10321d5c5a648e98fa21f8c47545898ab61ed42c448e78eba0b52470c5dd22e1237e0f086c31401235e39f8fd6919702fc902442b81ca10aa45cc1dd0f230a1c0fd45fd8e8a1e442fe871a912b0a6483f48898aee0472441c1630245104e274841290831e4c19c47e7871a0fa23e7ca1111122b023e1c98d04e91dfe4c6816c8e6f00dc6eb472d809e379238bc04f0886295a388d17701090db62c1836d015e0ad2368c741229a29fc3bd46438f262bac81f83448c070c9c3c545f98e82136c4a845c38796450a2d3c74906c60b02069c3210eae034c90c45a189b602b427b457b8aea171a27ac7110e2e13d22acc38921c1138e2d983bb229a48b4242c92d135911ee3ab921a867f044c19f44738eae0c8416b442f817e0e243ab90c287b706cc1ed43dd8542483a1edc74b058a18744a988c681e70364079438581b2136c0568519110603ca17ac385168d0ad63a3910d1192219c49089a309ea1c5c3e142b3895612a4737424380ea1a44257890c84471a2425b890c842708440e841c18ff2169a061c1c11b72030c11188af042608b470a86f31c21084e11188af0426) (q (ReplayFast.packedGroup 6 0x2f444138b488c7b108480b4623966a2da44138b6c898711f423685430985186610c85d3802e007c85244c38a9216721adcafd10462c4202fc4c700be0fec782835b002e007c95586b90df60fbc91b91931569017e00b84c71bd6379c02f84c28b930c8c0e845c5811a3b9a1adc4c7002e007c1ad8e71011a3b9c22a82a300cd0d6e6f58de706b5164674a857b90be060481f4527802e007c03240e788fa039a28ec47d08ea385c2e644e79446108450b44c788be3c7225cc75d03a9119e00f84751129117e0478e710006024c773445d8ec60b621adc01700bd0d361ad834d06a22afa1adcaa906b62d421a9c45d15520d4c576445d869a0d2c551435d94162c541ae8b50881b429c91d8bf086cb036418c90b30ef508a61778a24825f3c4c577809300063b72084ce9b1d0204bc78940e7805204741c08122812b18c40738f290c7a3bfc30486231d0e02547908ac111f641e436240958c6237746ec86090c7a18ec31486230b22025447584a1179e042479986e3200e1b843de41098c7a16443148631235a377431d8dd9179e12840738f290c12188c04a8e870966042474f8ae50b3a13e42e981c11e69042631e85910c5218c48d684a11bba3764304863b0c46025422e91e681cf18c46ee8dd90c1218f431d86290c46164404a91e706ca3a7c30c80e709ce3c82073c63106ca3a7c2c88ddd0c1218f431d86290c46025430c8dd911d604241148ecd1d0e3bfc56088f510d610340738e6a881b058422f42299d9a0cbc7438eff02962224092813f1e4213b456088fb20f2103423382291cd6117e531872484533bfc56088fb10fa23f442d84ed006201f411480070f611036248858b0bc6178479a86f71e2d042631881091d3e0d963188ddd1bb2182431e863b0c52188c2c8809523ce15cc7438eff06ca052c0a78e6b099214742e485d30bce3c84560893b1d290d963188ddd1bb2182431e863b0c52188c2c8809523ce3a1c77f8e771e4212848d684fb159104263188ecd1bba3764304863d0c7618a43118591012a479c2b988eb1d0e3bfc30c8121240204fc0a581611e4239ac56088f510d6039e0738f33081a131a073ce6b04c612c4786808d022e2e5c7704095848a3bfc74380311bba376439886970fa204240738f210a1a13b456088fb10fa41e43628f290aea1eac402880910163cd41b28e9f1296178c22f9201245e004c013809501720ae404b81ce88bf01e40b085c5234e39ac5be8487081b126c08b43658bc63a52073c1090fa21a5c1228e871bba37642508bcf0f56103479486631d3e16c409f883d242a2c3c1b284cb01cd10363fa84a11d9a1f4477f8e8700621e244048f330d2210348c78f17081e12a447e89730d92098c4fa8e6a881b3b343488eff1d0e1f442508789006217a437d85a30b623b840928e9f04b2117c839840c88bf23f447a897320b61b2422f84af029612e478641098fa23a1c77f832f0f4a0cf474f87cf1e4212843318f290f122b242f38109097615ec29391b88213049c04c8eff0062463c20788f511f6416c43e81090f6305f4059478989d22b22331c4a11dfe00c46ee8dd910c2223445b866309d21f148c78f170816024c3d887171dc1198e430888b1286223445b8eff006237746ec840f081a463c21886e10dee00dc3c48f331e6a238473545918c62164478b89f50cc516463188ef10c463a1c099863d1dfe18243f68f21092213b456088fb20f216443f347ed8c621bec770808d15f639aa3f3c6f71e691f165e78b188f0b023c73546238c62188c6ee8dd925a21c964fa8f168c4718c407e8e6b0cc6115431146a5811a3b82331c6310409190e78b89f50409188e0468ee1041e01aa30cc2b70146479a2ecc4a70bb1180e2489174867f0cfc09b81331d0517f642286028b9715d48f344e795ca139a2d6cffb0b2f094c7b4454d8ede15322c2c0cf132e4862120c647048219022a7c039089e3c2a28cc32913650b7e16f8a0089ef1e643a888310fd50b8e2d58a5b213248b41719188839b1cf43c781cc89eb166c3f644d3815a2fc2256c323054e2a9a251c8190f1e452a217ce79026a3b7220ecae3104e2b7a1eec827104233c21a1c8331f6d0cfe4fc8eec866f15dc2648ab2856b03841e785bf02da283431185f6834f0f040d342978e821df20bfc4db01e6246c27b417b82fe07240bd41d1877e0a5a0c9c6a10c31061e3a481ad058244dc5fb417b80d615246c581871ae610bc00c8c6101c205ec6524187909e0ad40e88ce50612061c2a48d8b064e150c1f485371b0e0d246c4874f221a23244908193238631842bf83911b250ad60e88ce5061215246c583bf07820ef46b08ca51aea07742a18537066e361c6c4827d0eda492a0c3c54302fe15246c58d87015e31840c38845072214dc3018f77237a0fac6c48ca5077e0ef410c876d066e09f46b08d7519ca24bc0ee830923c1061e6c98187061233940e8c17f0393213c510418782fe061c4e08d8c830f361c0bf8187109e180a0c3c1870d0233920c3c74f030e077c3378d8e830f06c44db834906d60d5c6918d75077a0a9455c417f8eae35cc3aa8d870ea2364c3c08785030e05fc6bb833f06920d5c6ba83bd07d105fe3ab8d73030e2fa418587551b0e02b415587531b1a1d446c9817f06c6451446088c910ce426449083430a5e362c2bf88290569) (ReplayFast.packedGroup 6 0xff406186dd0d763eb44cb8a95178a2aec5e88bdd0d0617ec4118b6917662684474889508422e74298852513ce2e241ed8b09042a34ba4d0c3fb07fa1dd471b84211739265e1898821179a2f5439f85fb2376185a332c6b50651078e194828303c607c402f8a7b0d0245045a6869b08020ff45aa881f0d6a1a0c4348b41168a2cd45a4873f0bf6185c4a7894915262624332491b86323e4a332c73f0efa0b6c18c91dd13a210842988b3c86bf108459e43298506078c0f8869b00be10041fe835f07ce1a0436e86790d0621a4311866306522d341358b4516a216b491887450bf6209452285a90c2e2d044a785bb21322cf421080db0a350ca602f81f106be1a041f386650652230e5ee881d17b1199630c828306be07c436e8664912b0fec1fe8ff307a640321afc28303c607c434d805f08020ff453d8a990fda265c41486d915122a4436e867f0cea469c9188a7d151a28c42d485bb0e8a17ec54286170842036c4a790990a350a0e0f181f10c32017c1fd801f08ea0a0c53d8a6f06be2a644cb882915121b748d3883086bf017c30c81f103c60a0c53d88950ede0fec015801701861aec35a915911d229ac06985c906be29ca44aca6f14f60fec00f84750fda2a54415882115122a7482686dd1063022c129426b969a09ac5aa4329904e208435d8be08507078c0f8805f06520a0c56588310d022012418c05f10622b9c3b880c311d120c6410868115bd0a0e19481e303e2186402f8831112a1a0414148958c320fec00f84750ee22254474808b1c32383c12b8df2850710041fd83fd05062d5406186dd10d223a45a486c31c85225636e883a85070fec44a882101861aec4748283157522561fd80c30d7623a456182838506386a41dc3cf1f6d20c60f181f10c32017c1fd801f08ea1b743408253011616b43e38bd9105620845db91a717c11f1e02f8ab3104e20748d38bdc8b5b017c5a88b4d103220945aa91a71681094e2d687c704a6098c7ee47c79e9a09647a845979fee3fa412b8f6486530ca402f861903e2078c2cb45c99fe23f8c1168fc28b2f0fec12388310d020f9c5548abb1a5e208456190b1154a0d4c7744329842a07c214ac3d507ae3fc20f1c61907d607c414a832907ce0fec1228ead005207c414a832907ce0dd423e838d024208ac30c83fb07fa078c7f98fdd1f4606842e486dd1ff6165c3928f508b2f12bc348804504c640ec563810313fd078e1fd8ec303e20a5419483e704560f441fd86dd1e06390412c81e287cf19e45bd4329852a0c8c0f8861907f60ca41f380c30de62ffc474432985e60bec474861907d50a560f8861908020fec015801707fa0a5419480c30dba1aec35a8a6b151a074c5e18a7303663ef470488e907ce0bdc334859686530a5430c82f105d223a41f5429583e2186402f840107fa2a6436e8295152a20644128a9d15120f0c40891a70f4a28c453b82ad154e0bb41828325063619a44e18a73152237a44c38add04ea29ba14ac1f10c321b7454c869b08fe11b41fd866f0cea0c9c54886bf151a17ec3a2861712a6268414a83e724ca20ec2cb8a6f153a1b0c7fd429586920e341ba89f714ee1e4c3e385830b0e2a2429d8a8083e318641fd8ff91c7a38fc02f88c303e223a435d901113ea0f4c55441f1918607c45bd829509fe1f9a14ac05f0c320fec7fc829512362dec182840107fe1fb418e8329155e28145a68aed15521cf440c882506d62d545a09011073a283485e85bb0ebe2cf444a8b38940b209c1488aba92372d441488abe83e3230c14a81f10d36017c35b891b06560c743318a0517b22f2458687430bf62892577c82516812ace413882917652abe4f3882713a1281602f88c303e20a5435b891b0656198c18e869b140a2d142fd8aed169a1d24512c617144725244c48de8940b18641fd8ff907ae017a48dc295060a07c430c83fb1ff21a6c02f8a910fda29ec54c8a8d151e0cb41e988290bf61d1453989c31512185c29d89551502219c49248c3852a005c00f8b0a852b07c430c83fb1ff238f471f805f052a23a480883d30d7627d45358aa9156e246c5eb88c320522a7c3618ac293eb0fec71e8e3f11d2404430c8ff911ff08bc7f54725803e23fa14ac3fb052a1c94370901d0c32024c7fc47258c321c341fd90290e4a18641fd8ff91c7a38fc02f847f08fa0ffc1eb89f507d60fb417b83bd043a27e63d591e712ad27d602f83fb16aa2d4440d87f9168217ac811472587f640a430c8ff900be199425683d7159609647f54665879a423a2cbca9107f6007c23a83bf07860f045378a9d0106022c3618596852b07c430c83fb1ff2017c00f847507ae29ec1f68aa702de0f040418a6f01161c920f8c40107fa2bdc33281f114de0fec30c801f08ea0a5483f8f668cc31b3c33049c188020ff45ea8af7153926ce20083fd16922bdc53d49a388020ff45e08af71519265e54c881d153924be3b8879911d5169e18385a692372f5c46180828db711fc23a84ad064605bc36d491596022e044f08b9906162252476c0ad1ef52256056817e90633ba476b880b84723ab2404cb6916da20645ba4805883a2b2a3f6c6b915311f9e20083fb0056005c8ac87530c8d186630c87d187f63bfa3e7c54b00c51f160158017151e1e2627f81ce8e4b40a47f582631ecd198e3318bd28d7329ec4138a948cc7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ee1cd80fb0b1a05fc2268393243111360bf8b0d089a1614510463d815a10847c5458587f6005c0148755171a18f44f58585015a1e0c7c7463d88020fec1fe87830a9614dc57b8b6d174218f45e9444d961a034c33e8bc90e9a0fec54c81b11f8a113402f85490bc62eda226c3fb07fe27ac35485290eaa14345d080a701b21132354c9eb07f6005c0148b8d0b0a23b233ec40107f619f20bfc0d308020fec0bf85a18ea619d432042c5a1362eda0bfc1a90056005c5e4817f161a07543a686a9176e14ec5c6854913d60b1446489210a5e16845d046a980be10041fd83fd10462f843408a2110d20a8c38f875517a620e457186a90a9614dc5b6863d17411aa65c68b0d07f6005c01489eb019e02b41458f8082ff0e4c0e1847b16662a6405380c713d60c3c5c6874b02fe06645db417f93d614bc0bf8ba08b1b00ac00b858d0d52075c43181d28d5319d43e2467d8ea619222c6c0fb157e034c44a40fb8736034c1fd802b002e1fbc3a887e90f3e0e5c1cc858d0cfa075c07d86a9129e2ad2354c397073200ac00b87510cfa075c1fd86a9129e2a8a354c397073200ac00b87510cfa075c1a483fb060e1d3441a8895154a228c53580b11f8a3ee416084950d16230435488d912ca335c83c917a912b0fec4a7483587f63c0233ec40107f61904324867d222d03ee3a880d30fd21e641cd87ef07322b0c01583fb002e03ea2c6c75101a61fa401587ef07321e6402f83fb002e208c56180fb9e02228c8ac80fa87371c94069805f141622544e18a27073620a44118a2b145e1d443cc87e88737270c513889501a6017c1fd83fd14360e6c5018a8f0a8a14bc507858d14563c0433787b509ce40522c6c39b1406270c5138a1b0a9200a400b853b019611ec2398a8f01a60fec015839513f6202c10891588737286c4e18a27112a1c9450580d308fe11b41fd801707fe11d401482b9060e28944dd80c9146228ac3f78751069214343f4883514262c3c3cf8a2f0e9e02b4492839b140e3e447c68f73118208ac24a856111b216344a0893d0d16259a518c2b91386289c44a87251416034c02f840107f60ffc3d6881d18ba28bc1cf8f01217a1ed43aa8f8d015a284a512c9c30a92289a4e1c7251416017c413882b104228ac50d8a2f209a060c4f948958e4a282c02f847d08020fec1ff801f08ea00a45128895144e20ac4108a1b145e1dc48a0904d0f32030c04589ff023a27cc90588eb16ee1d745038a030696270a44ac72514162894069805f08020ffc3b788951436208c517890f8186482c27b48958e4a282c51287510ede10041fd801707fe00a42c985490196284c4dd85f1121e482c475847b0f3e280c44a8a06944b017c23e846d0b4628ac2d288270a76289a502cdfb241527a629d80ca938701f47ae44b98056005c3ac84b8929f03ec78048ff8422445a47cc017003e018a09ec13b027a0fa490e83bd02c91c963e88017003e1c940b78325177120c626b872f0d091c9600f847520fe034c3e888f904520fac0148725241e0dd489583fb218a1b9c1298a3902ee27fa392c3fb10621c9247cc01f08ea0a7c380907f04d5210615283ea90630fec405c2851e011c9654f82530dce431234dca2b144e209450d46618f6a407a30cc5bf1419185e1fd8b468bd30fec5a385c9802e00a4064853d01a10dee20083fd0cc10c5654c8bc91f0e2c32069c3fb1dfe034c379826b84d6270a069c6dd01a6186439283bf22be05ba16dc2db062a2ef440c8bb6862b207c4128be085b72f645ee881b176509ae1fd919e83c71d6c28640d381a6078c16d8b4d062e1d9c02f85c904d61f4430c869b0d761adc36e8b51168a16b4412873d148a2d041bd86d31b7e48c45a487a50b76077c2fd8b15167a185c156831486f70fec00f847510622b2a16dc7d105b617241a481e301a61a6c02f83fd0ede030c35d86b70cfe19bc5a88b45166a2d240ef85fb0bd21d1430b8aed129e0dec1c988f91526236458a8a0b23be2104210861b948a02dc59e45e986121d245cd45c99386078c069828f15510b6e4e181e301a607dc30c83fb05b62aa42f4861b1016172230dc02b002e27a22f4c1e313860b6c55483fb11fe404216dc61905b6091a18ac3b312a6036c46742db83c6270c06982db05122b2a16dc1a90d36078c16d81cb168a186c4a78a930d762d44069861900be0fec3698b4912fe1b0418a9011151e1c343dc8b4d04d6407c41292310bd22d0218ac1e305b6072c5a280d303521a6c30d894f15262d248ef89491312255445386bb16a21d1418a89f790ba2d3218ac67f166a10848ad8b3d062a4162369c40107fa1b4c7d642db81a607dc015801705b61adc0ea42db8c32091a101c1031f5507f610182db03f902c605881ad035e2c024fac4210a5e2cf24e1c3fb0c323b5a4d0c6770cea188a0f1c3fb0c32078c76b499787b62f844118bb687b720a440e8bbc86530f248714283905220ac5ec41f195662f644158bb683c70a4c069c61900be07c4141832903c60f6c069853b0d02268454440d381a6265c3408a8081a71dbc01582b111d2486431886810d76034a4cbc6810ede0fec00b802914e6268454485491386033c056899707a63e024d0c82322822a724cbc3fb1f0a37ec4744895869619960568f8487b70ca414191410cca078c194828303e2186434d805f0802) (ReplayFast.packedGroup 6 0x34c1fd8017003e47ec03340e78e4a034c02f840107f6039c07d86490e5e0fbc33e87590ec22d345a88aed103219e41868de916aa29ec4c78dbf21de34d456540fb81ce00342be839b0e4a034c02f840107fe2d1406180fb16a216642cd8b4116721d2c0828a7b11462d3440f8b550ee2482c1c08aed1bd21c640d98aa905460942082c725168a03ec5a880d307f63c0406180e7001a0e6c20083ff020e0e64082920b01623822083c7250736003407d8b510b362ce43a585991682039c2be838115da06c412781071699093e1fd80e70e4a03ec5a8839b001a16645a0838115da06c47e180d30ea21fac3cf8b15049e0d4a1c0c72501a6017c3ae92190fd62d343cc811b903e2d5207dc0d307f63c04073800d07361c9402f83fd0e8a1edc3d786a11552046c5a68767103220945aa8b410b2a2ce41c08a7b0d520c5c56581dd01f63f0c717860d03622bb446589d10efa261c4c480570bf2186a1c0c0e701a60b0a08dc72501a60fec78086a11552017c3db80e7001a0e6c2368475070229ec34082a302361c3a1c0c0fb07f63f0c90c81b115d903ee1fd8f01144a3ab2073c39b0056039c00b80fb1b8a0d243928b45001a034c23e846d07f63c040828aed03ae1d341cc823f036a2d3415ac8b914421c3c3aa8b18820b0e5c1c98b510d422aa207dc72501ce2d140d4800d0afa0e6c069805f07f603ec5a887451e021edc3508aa9020a2d344128b410b2a2ce40da81c314f61c6442e41b5968a06a4200802b002e0ff457681d51ebe21a44638b4912a606ae2fd861c820b03ec073800d08fa11b40158017020a16743aa833514420752082c3fb07fa017c39280fb16a2034c78087b7201a00341cd80170052165459c8105151e152457689d1019e1992082c66f0cfe2d244fa8b3481f7039c006857d07361c942cc859b16822ce43928b45035200ac00b80fb020a2d3454d9296820b1d2c39280d3020a017a083c7191bd103ee3928b450e9606a4069805f01f62d34082c81f16aa1c643cc8de90fd61d7457640fb968a1d2c0d4802b002e228c33781d5169211ec2fd80a70c3a247c27940e7801a0e6c39280d300be10041fd80e701f616643ac87eb168219043cc8b55103e19d45a640fb8e4a2d44069805f08020fec1ff83fd1e021edc3d9900d1c6203ec31a89a10cf219d43358a7b169a2d2440c8825062e077c2108b5516822cf485e80b70a62288c58a40fb96a20fec78087b72021039e0d4839b0e4a034c20083fb0692039c1cc8393038a2d445768a7b0e920c241608b9f131203ec320875313ed03ee45c89f681cf0e6c006813f0e4a034c02f840107f62aa40738b5101f60b2c0e3864114f6202c13f81a907f63c0445c866b0f662d3494e8b4881f72d4402f802b002e0e740e784ff169a20641948b5481cf10041fd91ad072e23fc405400d87361c9406983fb0056005c07d800d16a21fbc1cb839901ce16140e740e78e4a00345a880d30fde0e6444a8aa8801b1c94069805f07f6198400683ef168a1c4c3da9026801b0fec02f80d30cc20ad462e8725001a19f45a2868114f606c40d78a0e801b0fec02f80d30cc20ad41418c5d0e4a26d420083f107fa2d3440c8f0116aa1ed443288690d0619e45a48b35168a108420f84230d421a7434f8b3d155202dc1c9838101ce29145768b151f5e06d40d58105020e0032432c72500be2d344128b4110322d5406983fb0f5a3c0435c8a25168a268433588651691289635081b1141f2aa41c98aec90cb10c439280d307f60ffc1fe864d08421a1459e872f10c9198602f80d305060fec62e87ad0e4a1004015801707fe0ff45078b4d0ece206439e882516aa2d0433082151b8a1ae44d086350cd60c5c85e8b49162a077c2108b3d016e14c4511ca45142a2742330c05f01a60fec3308f00941f017c06983fb1e021ed462e901f117300ac00b86750d02371207dc0fb07f6017c0698f010f6a3bea15acfc90f6a3f12141c3fb07fa40643da9014836f005c00f90c881f70e6c06983fb0056005c07d81b70fde0e5c1cc8283056a161628a81d6856b034c3f7839900be0fec4a78abb105620845588ac3209a060c51a4283836e0e6c06987ef073200ac1cb834901f6017c1fd8017039e2e2c141802b002e073c44a428395762a8c535831310421d0c0588ac3058245044638a9f21de22e20dbc0fb07361c9402f847d00520a0c5ec8bb710422f840db89c3141e288c11f8585028e052485889eb0246469c37782b494472a641fd82931dad283e0d48bd908020ff40e181c510d22c345e486630e8617ec511861c9387034c1fd8abf1072083c4054967879a1b5c476c29d211d20e655f81a900be2f644108be10ee20c4c3b3872501860a0c5db80d308020fec015801707fe2a640e981cf051a1d8432088eb217a19ac3c68b2d0cc60ab41d4834d03be07ec44e88d914ea2bac3ce8805029a1b5c41ad1a714c906de06983fb036e20c64a78abe836f017c5ec882117c20a0c5db801f08ea1e0c15181b7079a1b5c0f291a7010a09ea0dbc05f0f062f644108be105062edc20e82a301a60fec2c6828b1ea2023c0db8ff48f07017c5ec882117c20a0c5db858513d616340c18a65079e03842df81708d530fec14c86d30dae36fc38588310e0d163600f8475010a41fc36b91a68b0b03bc47c444d8726232c0bfc19513d5)) (q (ReplayFast.packedGroup 6 0xfc43b88799068f030c57242cb85960d0e1fd81bd00190b2e006812500be11f423683fb0b3e0b2c1a183d51f090d0e092847d07f600a415a904d023a2ddc1a1820315d202bc58d4203869e080a1a1ca3d015e2932165c40107fe071415a877106b50ad65c880af1621071620083fb07fe37f450240fb801a0494392805f08020fec00b83ff00522d3407d81c50b262e241428b0901a20d840578dfd1bf60b2a142c05f001a1c945a680fb0b262e24069840107f60ffc158828d16520d3c14282b513ce02ac6fe82cba4163e1215ac75d056210041fd83ff2186370c905428d8eba1e7c1bf87ea850b0fec594834f1dd206de1fd81b6838b017c0068725169a03ec09280d307f60ffc3f781c50eb614342e481b7872a0b240db41c581a61fbc006812508fe11b41fd84751e0206ac3cf8b0f020e0e5455d8059050a00ec4a74107824a005c01480d1020d06ae5c480d30fde003409283fb0056005c01487e913ca1d745e28b0901a202bc083838303ae2aec0a6c1b31ef5041e1fd812508fa00a4090805881f7049423e846d07f6005c01483f117661dc43cc80c311d61d6c3ae859f01a22e24584858101cf02bc7c6400d8e4a034c02f840107f60ffc1cd800d01ce03ec083814d038a06ac2cc83f10ee21e64061920b11d612e41088294835706a41fd802b002e07c4780859503561fb40ea830f0cd6198c0ef828d104e2e345868741238e0f4c4c2428d96122e245ec87470f6e26da0d5c40107fa19e44348663035625544a4886713120a3458485a717b10a364138de9161906ae0d58827171a2f242fd87410c3906ae5e28bd90e8a06aa0e2c14d020e03ec0d480e7001a0e6c39280d300be10041fd828d0c821c7c3ac8f01056a2c245ec88c3060e1edc3d785a706f636fc46088c70cc6107446c90ef05961fb40e28abb0f3a2ca485883c9027e0d1a165c1e10f210ad606983fb00be041c392828d080219043ac80e70e3e1cec07d81a9104e20844e18be1038a36fc3f6842308390a360a680fb01ce017c1fd802b002e07540eb82a307ae3fe2127c40107f62d3a0a6c7d1049e017c07380fb07f600ac00b814d0ec20b2c0e982950e02119c135424f81a60fec02f810707360034073824f1e0203ec0e381c31386209c5e286a11575053606983fb00be041c392839b001a039c1278f0101f606a420083ff0fda0c3c15a81cb0cd620e433188270f6e1ebc3b581df11862aec85e828d165207ec15683a9113a236453a905115d620140a686d70f8e298215ac02b002e37144f8801f2089041e07d80d30056005c15a82c3020e0752161c40107f61682083c39b01f6041c00f8a8f1666411215ac10701f6039c02f83fb10c613cc1614107820e0e6c07d80d308020fec01580171b8a1d4c45c8640820f03ec08382c3047e0e04006839b01a611f423682b4858700ac00b878903ad041e1c0800d01f6007c54784c3208903ee006839b01f6041c90c814108e5041e07d80e7001a0e6c069805f07f6041c413824f089a20c2127c05f0b320e5c161410781f6039c006839b01a6017c12781070b320b0e3ae8fef07e1093e1fd8393036f253c55d410780be034c39280e701f60e6c46588f907f63c045ec81f7020e1a8427b40fb8e4a034c02f83fb01f606dc1278f0106862f6458486a115760fec16186b903623ab21a1c1b701f61824127839b001a017c07381f10b2a1d9439280d308020ffc4138821161a2f8485e8b2d06960d0c1ce82c30f050d0e1fd8fc3036206cc54c84f3157d093e02f80e7036e0e6c006859907e21dc407d840107f60ffc061920b068620ac58484f1036206cc12784f7957613ce151829489e30fec1ea8fc28687030c02f83f10ee21e64475873b22822bf45d98ad506862a240d88423850e11121a1d14115aa030c3b8879911d61cec06983fb1e02017c20083fd10d22ebc0f0842306861bbc3738ea307a63fe21a1d14115aa11f41fd801f00520d0c885883b07922f2c0918b211afa1c04129442388020ff44348baf060e1df44c3898915262e7c5008fa50d822ac4151870a87e30fc45de882117650fc6415882317b9093e544882b152906de073800d0736034c02f81b70b321d44127838109ee2884544882315390e063b7800d08020ffc1adc0c32415093e0db8751073600342cc80fb0c12039c069805f07f6093c3998e070fd60e64058424f8ea21dbc20083fb07fe482c47584f70f3e0d6c0d88fc306962c844118b30836f03ec30480e700be06dc58683070e9a093c54c8315036219bc5e981df0bf618744aa8867114e0b041e981fa849f093c00641b781f6039c02f8829070206dc1f88afc836f07dc0db441f83ee262a1f8c1b10b4e231c87783d703f90e0607d874501ce017c414800d0afa0e6c06983fb1e021ebc1278a7315120aac2ca852f15022a143b684db09e22464491897910ce18342d3424f88fa11b451087550b3a1514082c5490a4d03ee073800d07361c94069805f08020fec00b802907fa041407d81070cfa2f245808a8d10522ea443485950a8a14bc5e0854917022d8c5cc89e1019e18f2083c3fb0fda041c5e488271789041e33c83ee820b10041fd8599020a4a045d4882b1789041620083ff0ede19f45d48823121e2f3207dc0e7001a0e6c02f80fb17922c0441388290e922f145d485950a5e152448a40fb83ee) (ReplayFast.packedGroup 6 0x6f4006881d031603ec02f80e700b21c942a481aa837b003409280fb00b205340da811b0e4a034c02f83fb16a22bb478087b51f1a02a405789d10a862ce20d5c99716aa2d4440d8b4080b3016407d876f08020ffc1ad80fb0ea20534006812501a611f41fd80290fd61e7c0908e7d1dd204b474b405981f61d440a6800d024a034c23f846d07f611d43f787e9161e01620a6c11b01f6003409280170052071208dc0fb001a049439280d300be11f41fd802902360a34090814d0fde0e5402c83810592253c0d58aa910462ac20d5c017005215244f4414d823603ec3ab82b10ede0034092847d08da100400b83ff0052482c23d8335019615242cf411b81f6039c006812500be11f4236814d037a0f6c0d5811a837b017c073814d01f6218c547867f002e007c5f088230589046e06983fb00be039c0a68f0108fe11f407d876f05621d5c47587ab001a0d9c1ed8b83067a046a0a6c0fb0ede0ac43ab88eb01ce0034092872501a6017c23f847d08da0fec23a8b5516a2206c5a0811b0a763c0458785a50f6e2e0a073c0fb001a049439280d300be11f4236840107f60ffc01483fd037a05345a880e70eae2a3c85e8121162a046c5a085a30b060a0c7d781030cfe19bc5228b35169202dc1af40e781f6003409280170052039c0e2d25d01a1039e39281bd029a2bb45a880fb001a0494069805f08020fec1ff81b518ba0e7c85e87551672161c07341bd81f61d440dbc0c3125d053607d800d024a11f42368017005205340db85430b4a03441a141b7801a049407d814d002e00a40648343036b11f423685a3035714ec2d2418b831627aa0a6c0fb001a049423e8401002e0ffc00f80290eae2a3c85e81210236218c337867f00d20034092847d08da168c07d80d300be0fec1fe85430a6e05345d08b8d16da2edc5e984210b0240520a6c82905062e545af8421175d046e07d800d024a005c01485490a76032c30b40fb801a063c07d41078eba24ba07dc10700520034092847d029a048407d872501a6017c20083fb07fa2d3458a8767055a046c5a88f0106f61cf43d787b5104a198c5a0826b148a16b41e780b70b7e1b0436b8b3d1026201438f81e10c822d142fd8a01202e408c4ac851112a1046e3928b4d020e030c497875d03c5041e014800d024a11f40a681210e4a017c1fd8107169a2d5440c8b51035606d408d8058836b1c9408381ab15da2d3402f8b5510322d44129800d024a005c014859301a20d520d5c05f0e4a041c5a68b5510322d441cd839c820f017c392825300520034092847d029a048407d80d307f6007c1e4810710422cc406181ab036a080c53485e70be21c3c382826f02d506d620083fb07fe38fc90541ab8356046c16541ab80520034092847d029a04841fd839b00b1041e02f83c90e4a094c014800d024a11f40a6812101a60fec594834f018606ac0da8107036e0162083c12507f60ffc083875b0b9214320dac00d024a10041fd801707fe00a4142859324162c240688b89015e37f20d5c00d024a034c1fd801700521fbc1428593161203445c480af1f09053600681250e4a034c02f83fb002e00a40de8253029a0f243cf828d235203441658b89161202bc1b081ab038a3e120a6c05f0e4a06f4129800d024a034c1fd801700522d345aa881916a21e7c14691a915da034459c874306aa02bc3f789e506920e0c0da8b45029a2aa2129c3f116cd06f6392805f08020ffc85e8253037a07c45a68aef16a106f6006812501a611f423683fb002e00a4146875b01a2167c0de4253801a0494211832881f70034092872500be03ec1298b4d16a220644128b551682108c194800d024a1c94129805f01f62d445a68825168220645aa842301a60fec78087b508fa11b41358a450b5a1ba436b8acb059a0a542d242cd87f6007c23a907f0b2d0a5600681250e4a03ec1298b5100be2d3440c8b5501a60fec78087b5104a2d04211826b148a16b43678b4907fa02dc59e8539052a188c2108282852b141430b426b962a049423e846d07f6040c7d785a502ea14f44e84253801a049402f80fb03e20f2421185e9001a049402f80fb03e20f24211872501a6185c166829507420b2422691a704a60a6435483cd03ca1c2c531827a84a711341fd801f08ea107404582530e0209aa226c6e904950a56006812500be03ec0f883c908460fec22691a70dd20a52226c3fb089a209c594820314c111361fd8b2d04062992166c40107fe2ddc16690bc884711f401481210c3204721e4c8c3104e20845f040fb801a0494069847d07f600a407d81e3051a04841cd8b46873b00a4006812508fa034c14681210c2d0e6e069828d001a1c9402f8029024a11f409083fb07360e741ca82c9129e2aa21cec3fb073a04a474b439d87f63ba21cdc2b10eba24bc1fd882116620d3c774838185621d7449783fb072a0b244a78ac283c7003409280170052078c0688505023700340928017005203443ad872501a6017c3f485c90f320fc408d8b4083c7003439280d307f60ffc1658aed061a1d0c1aa87ef069237a44c48b9f134a078c59c435580be1c9400680c307f60d545aa881f1682164c59c80af1cf90d563cc8771024a11f4236840107f60ffc014920b11d61d6c59c859f015e41347c2811d06aa2ddc58a42cb80be10041fd83ff10420b2c3ad850d0b26))) (q (q (ReplayFast.packedGroup 6 0x6a40d683ef0d6e2afa06bcb0d061a1d0c3be8989173e2a6475b91c71c66445c13f80d683f7034c5a887f5018611fc23e83ff06460a9c10e84bd07da0fac17d83bd13f107c617682f715a60bdc176802b003e07d414f89aa836b008c5ec8b0d0e8610041fe88690da62a6457181dd05123f5a0d5c02317b21d0c42e8989173e263c87781df061a034c5a8915b1fae06b413f8abf01ae44341a483ea81af034c5a880af241e28aa011c7f500be11f4236801708ea00a401180d70a96151433f853f13d614cc5db8a8f171a16745d085c7161a033c2d580ad0bc63e5a06bc1e300462f240068017003e2db420280d7171a1a044e4402383c6030c0d587f500be206c0118ba90a7607c42a481e31602151400b801f036a1a0403441b58a762e044f0830b16c614bc5cc81b5134610841c2402380be206c0f181ab064e1fd423f847d08da0fec00b84750052008c2a585450cfe14fc4ee8533151e2df42ce8b950b8e2bf406780ad1f363e643fc85b30a0e1ed45958f9f14aa286c35f86e32455008e02f881b0356005c00f8023020a2df42a187550393072403441b5802e007c0fb806880471e3c02f881b018606ac19387f50ed20034274840516be008c337868116ca29f40f88af1036a14bc5ac41b583620c240ef805f103600342028b5f0e8a1e3c26d81b510ce229c16081fb069209fc92f41f18ede11fc23e8017005215243ab88eb0f560ef41b98f7d019611ea0dac5fb0ed2257438d88df05560ab45668af1162e0a7c1b992648047003420284e90e8a078c061876f00be0fec00b80290a922a3c29789d315e2033c5ac82ab015a136c01189230e36470c307860b0f722cac75b89571f11008e185800d080a219c01184d315560d2442041ab8fea034c006805f035614ec59c819983c615145a284051669034e006805f07a2034c3fa881d03560f242a2853b03c62db45c684051791034e0698be100be06641e88bd9062606d45e4873f03e2071454989870ef907c60698be100be06640f883d117b20c4c0da8bc904de188c2968ba109ae1cfc3b391a721ea299459683ad055a036c466805f08020ff40ed81d90cd21fb4331868303c21c3414e880484df2f64006805f080a2e347c9898713262a4c84c81c5234e299487a8b2d04de14945d0426f8ece036c8f0825580be10041fe81db0cd2198c0f08421100a146c2d49230838b1b0436b86cf100a198c0f08a00836b017c1e8819901a62f840f88bd9062606d40e2898a840719ac1bd41d983be077433186d31009071602f840107fa21a433181c503c2259c40241c597b2017c311840107fa21a433181d9040607145c642038e821df44c38a93213214c45d084210cb2260c360883483b32f643b389eb038a2e3414b89930aa60ff42dd80b7141a29945338b2c838b19e420083fb07fe1d7c84590bd0c8e1adc59681a9038e0d344c28b0c836b034c0cc805f03e205fe2a3817e8333078c0698bc9001a06645db854516da101429d8b8c8333034c5e4800d036a19fc5b68405171a150c0cc41b581a6035c5b6854b033306644f5411b961a2f240158017153207547c340d7951e2f24006802b002e10145c687551442075418a40d380be10041fe8829031e046c06b81b51436265c36c8dbf03c62ebc38f87a5175228845908a8904060d4418781df0cfe2d7c0698bed15fa0c8406382d511720b5a0dac0d70236003429d81e30a8a1b4c135852f079a1b5c6df91a7102a1c7c3c687a50b52152451081c5036a0eb412a8a81170a27545bc81d9163509562028a8d178227845cc8b2503b30c3c0ef80d908420ab45f941c594fa2d5c5b189d316b22c5c5b2830f03be1d1c06c876d09b60ab41d481d881af046c00680d7038a14ec13782550a8a078c1354255801a14bc30c91a701ce1e342a4854503c61b041418a7d16ae2d8c5ac8b170d9e1d1c26d82ad04aa2d92141c6cf050a101456c8a8d178227845cc828316490a165678a81170a27545bc8b1b05070a1c3b580d9050509be00684ff0a8a09ac073871f144109ae5ba8bcd080a2e420e2c05f1052003420083fd132e2b5405b83ab172a1db40e284ff10c61a0451d886917522bf43aa8baf05560c1c5be81e1080a2d7c2a589dd01b2474a0e2ca8904060c3c0ee82870cde19d433f8baf17522d7c210909d23b9035e08d805f1052071456a8a5504d62a2406b820384de2ea40f1c1e30405035e143805f132e10041ff866f0cfe2ebc5af876b01a6150c3aa89dd217a035c5908283855a22f2137c609151200ac00b8a8f03aa3e1c57e426b8756017c414800d08020ff427f88630d0228ec4348ba915fa1d545d782ab060e2df43b581e1080a2d7c2a589dd228a035c831420389fe19d43f341c5823615140e241e38d6e0b0a0e2c01f002e062c033800d09fe14ec0dec183036b29642028a4c8317060c524417188020ff45b2886914f9046e08d805f104e060c530411b80be0f240f883d1104e0ff41e787c70c3216fc05b913f0dae2ca45ce86631b32201482082ad06a2078408d89e70622036444088dd246604040a6c58d02d5046e02f81f1079216fc1e780e10b1a05c207dc3cf1f99039e1e787fe81a700345be8675080a2ea202cc7630a19003602f83fb01a61c94006812501f6039c08d814d00b206d40d58f0103162f843da8f8d0a760ad20c5c05f00b2) (ReplayFast.packedGroup 6 0x274459c8815227e249436b866311822b74402404d80be034c0118b5500b22bb43a48b4d061a20945a080bf141a2c541ab879301ae031c2d680fb0dae040440283b1009a2baa063c0d701a62d3402f802316aa01645768749061a20945a080bf141a2c541ab80c70c460034522853d167210145a282030cc610844c18a7f0ef9035e02f80d300462d5402c8aed0e922d341868825168202fc5068b1506ae149c063c4d70a5a17dc59e857d0a8e14e44e88b39015a24948e18921119102fe069805f169a20945a0805915da0c343a482ab00462d542d485bb0b7e2cf452280db018e2c541ab80bf13a2035c311814d12ee039a0a6c0d3169a0c344938b9f124a039e29c8b3881af034c5a682ab061a031c58a80d7125a26446f440d781a62d3406d876700462d5428d8421169228543678254818f036c0698b4d0ece017c0118b5508020ffc3d290bd21ea36fc36086cf100a198c1db81e1119e0b9c4ad892d140225dc5a2875f167102fe069802316aa017c5a68825168216ec59e85bf148a036c2d4805915da0c3429e8a871671016601180d316aa1dc402f840107fe0ac406b8b4d0e7a20945a08059141602fc47590bd0f1a2c541ae80c7167a039c2d485bf148a0ce406d817511ba2744494853d12ee2ce2073c0d300462d5406b8b4d0e7a017c4128b4100b2108c073814d1489039e06980d7169a1cf402f8825168201640bb8a0a818f008c0698b5501ae2d3439e805f104a2d0402c8a0b07fa02dc2988a4502ea274205fc0d301ae2d3439e805f104a2d0402c8a0b00462d54006847d08da1c7c3b1876101ce2ce42d28b45148a161c202862309ae14b42fb8b3d0b52151c06d85170156274202cc0d3169a017c0118b5500b22ce405f86230a5a2cf4063871f0ec2039c5a28a4501b6151c4e88319052e2a1c4c385a91526071440740c7969a188c2968b3d0ece0ac43b8840107fe23ac85e878d162a0ab406389a10d0619c45a287ed0cc617ec18b85f917dd031e1ff8401217a2c541568771056223ac3c6852d167a2d343b3837b0cc6151c4e88319018e2d142fd82970bf22622063c31907f643dc0d481c70fda076416781fe817f034c02c8b39169a017c0118b55001a100400b8431080a02fc5a28761077206a40e581c715521fb47ad81d91596471c1e686d704fe20542f5872280b30fec1ff80c70b2a016205fc0d3169a017c158802316aa1dc4006840107fe10145a282030ec219e433188eb217a1fb458a831710ba263c87781b513a202fc18f82d70352456a0dac05f0cf21fb40ec80d3169a0c5c3b383fb142a07fc52281a90b5a1b7439740d781a62a3c33f8b350862034c00b801f0152218c03440a983c62d140068543167210142a58b348117005c00f82a700c5015e081807d1cad008e069805f0fea008c16d80d710322d340da805f10322c24054808b00ad02a63a4827f054a0a7c1538abb15be2a541b581dd061206b40fc82c081170ef4584802b002e00a41f583ed06ea0ddc19183251576289c54a81cf13ce03240d680a91ce9015e02f881916121e3c3b4847d0802007c23a802907fa2ca41da81fb07d609bc1c68a270242015c54a832310d21b6c0b783ed17a22b7c1e086c314c2022c0818fa11f52095c7a1405784520d5c3a482ab06120a0c56f81dd00ae0fb41e08a6106722374462888102ea269406d89e7171214ac5ce405785560bac19289e7015249544608057050229d2141c30906ae0aac1df86d302de2f4419281df13ce02a492a88c111b229d419c828181b229845ce85bd02d909be02f8819165207ec1148b0906ae0ed43a482ab0f1e1da41ff83fd15760a0456f83bf0da605bc5e882ed060a0c8c192826f04ea2a544f388c10d82077c52d880314ea16a406c852317390a0602f881915762ca40fd8b0906ae0ed43a4878f08fa100401483fd2152087c46e88db118a26a413783ed07822984091828110d21b6c5e886c3100605447d0428195762c240158017152a073c1408af284df0c1419182c1035a2a520fdcb090056005c152829f054e2aec0e78adf152a06b410f8ea6836b008c069805f01ae20645a687f501860b6c015801702d22ca40da83891efa0fac0f882a5054e1d8455d8b7b03a61bb20dac31b02de05a402f881916522b7c23e8029144e04840da83871576087c00f847520fe0afc2f8889e836b289c1f582a506b22aea0b4c31b077a0dcc1f440d780be008c3fa82db02d2135c0698b5101ae0c6c00f847502de2b8c0da83891efa15641f583bd01160a9459687c1157d06d60fd805f00461fd40698b5101ae0c6c0b782db02d2135c0da847d08da007c23a80290b4a17dc29685d1078248741b9907f220d07ee02f80230fea034c5a880d706360b6c0b485470186005c17c830104520a9c7f34169836a2e340698b5101ae0c6c02f80230fea030c16d800d08020fec012801f005220242028bc90ec207c47be81fb003226ac1f4830103d20dcc0b441fb802e007c01480cb243e01a20dac7f500be008c0da82da83e311fc23e82fb077a180206bc02300be1fd416d80d7171a06d629c81ab802e007c08dc53d00c9035e58681b517a6035c08d81ab1531046e02f80230fea003433c86831792101440440d7836a034c5a8805f00461fd416d80d703e207ea06bc1b517a62c340118bd907f62a6408d81df01ae)) (q (ReplayFast.packedGroup 6 0xb4c13d83cb16aa16cc52240e58eea034c340840107fa21a4061801707fe007c23a8bb9041609542154091842a034c37886fd0d021a0c20083fd10d2030c028801707fe007c120820716922cd41218bb9041602442108b3d0eea0394291825595c214c4403885281233d2c0488fca84830fec00b801f08ea03c4042898d1c1203aa103c207042a034c37286f10dfa205c340868300a209045b482430516093e13b8ade84870fec1fe8fc11f7e10cc7de42418d020774189877b131e254c23186790d0610041fe8869002e007c1018277158a2b6c56c8acd0bf618742028acf0d560192103c21501a61b9437886fd102e19e4340840107fa21a40288bd317b22f242fd83130e7e1dec4c789530c3a03c4101827715c5080e1458fc1011e3d1a0f4c7c320fd014602882a701a61bfc02882a701a61c0c14e8475003e07a2069c0d3009a2d420ffc04d00462f820fcc99306a223c41ec41f5a052083c94841e9a0fe08120f3c017003e1f3c03341dd88020fec39d87450e7a19245e241d194820d5c51e41af802e035600f90d911f101be0708ccc80a3005c00f90a500a201343818c5e80a303542e98eb70ba603540378bc900a22f643b78a9908fe11f4236840107fe11d40d781b1157e2c34158875724322a3c39c8393122e2c3c0f38a2a81ab01bc0288bd90056005c0ea81d3215a0c843ab823f01aa1e1c0698b5103a20fa206ac05117b200ac037801703aa2a3c426884f176e022e0cd8b5080df01445ec840107f61d4c037808b0482190437c87c4811701bc0288bd9003e19ec4f6406f80a22f643a9840107f6005c00f86470cf6019a028ca9900de01440458ae303ba205c13f840107f61be437f864107de1cec0d48c028117014403783fb0056005c37c82990dfe093c0e783ee80a3034c5a8829f01a62d440118be107861dc40378a99062e1d9c13f840107f600ac00f8ae30116077487a8811165a1c7c15683b103d20a9410181a9222e07d493d80d520c20142037ca9904fe2f240378ae303e3077446b406f953201bc0ef86d317a501be5e48a9903e2205c037898f21de0c5c13f820083e3034c14f8b5081cf15b407341d9879a41d20e8c3c303e1072e40d82e283931d048e141c7892a16220e2c3190ef906d61fa82428333013c216418790361fca0bdc74110b905d64258fda82d3125c7b8414d8ea217f2088c44b137904161e1926a809b1eb4026409b855e026a07dc0751451039e398865e81b7114452340d7846e0dba063c4b30ac902fe24a8b4a816f0fd4930408b809a034c5a8802317c2030c1e187710056007c14f82a70d9e07d400b801f20ed013602f802b003e013405b808b05b61dc41e184ad0186035c192816f017e1b3c0fa8ae0817f013402f80b701160b6c3b880d7064a2a9c06180c702de0f0c8de8349017e12b420083fb21ea204438f80db104a2a245908ab115aa087c85482bf11ba1bec38088a10c8236ac5d440db80be02dc045804d05b6035c1928aa702de0f0c8de80bf08fa11b40148abb15be2ca40fd821f07121a6c2d18121113d035e026805f016e022c06b82da819f25f455840bf809a017c05b808b05b60f0c23e846d002e00a4152920f14322a9c1f5869b0b460c941ba80c902420312045c0bf0a8e013401180cf01b627bc04583eb01ce0ddc07d40e78046013406780db13de02fc26b808b020a0fac1a4800d16620ecc0ba8a2f07122c4408883bf02de039c17680f104e5044656189ef15ce087c2068539015a2e42082d20f01f705d451740cf809a005c00f80cf017e135c05b804d00462f744f78a6901160f041f583ed06920c8c18d8a9d162203ec66d8677130a06c45e640fb8046039c0c48a2e81cf008c02683ed06462a7417883eb018611fc23e846d0056005c1ff8f7d1622483c1bb8ac3039e1eac0d686bf0c423ada06dc04d01af005c00f80cf895a018a063c01f08ea0c948fe40bf816e0134011800d08fe10041fe80c313160c8c15384ad10d207441f68bdd17aa2b9c1e083bd03e21d9c39e81e114d22cc4063826b0ec62c441868a15017d031e15383230a3e19e431d84bc817f14f44f740b7816e151405f40b181622a3453981b314d502fe08280b7809a008c02f847d08da005c23a8029016e02fc15c80c7177a05ec2a5853f13de14cc2ce8b91019e02b42e3857f0bba3e5a063c017003e12b40338017003e1f3a05fc0b7009a0c9c0f18023001a00ac00b80db01ae02fc553841f054a19fc5bd81d3151e464c58040bf80462c4406380be81b712b44318b1081af29cc53e80c78cfe2a3a05bc04d002e007c21880b7017e12b403340bf83c6030c3b7804d0046003423f847d04d62c443aa81690c0102de218804d064e05bc0f18023001a02dc274840504d62b641e18aa7095a0fa41528a8d069202fc55a40b788620134193816f03c6008c00680b70a8609ac56783c3154e12b41f482a515020d2455680bf8612061a05bc04d004602dc15c843103c6030c193876f001a1004015801707fa1c7c3aa826b07862a9c256820710220a9437781d51502155c0588110816f10c40268017003e0722026c0d3009a02dc5a080a9032e274205bc04d01a6016629d8b3903320032026c0d300b22bb43a482ab00462d5402f83ff07fa2d34412830d168202fc5068b1506ae013459e80b70a4614c4522852505f2) (q (ReplayFast.packedGroup 6 0x14e40758173167903ae3c7804d102e10041fe8869075e06540c189e313ce26fc189873d0ef6261c52d80eb228e271c36081e5141105ce3c7804d102e07dc4d98b4d13a22ce439e817306ca06244c3898f014e02b45058a5b12a62bb4075831d05a2487c5658ba315522d140d485fb0325070e0ce806101ee05aa0cec01100a2067471480931c910676061801100a2005c00f8475030f1ef40b8c71120fd03de07b8017003e014403280c308ea05c43128085186e14620b8c01f00a2004423a8c0081ef0144191804d109e21440088061003e11d407b898d018641fc04287c9174606a42a8818702e20144191804d109e21440088061003e11d407b898d018641fc04287c9174606a42a881870122079440b873d032e27642d58779009a205c52d8ea5239a27343609030830f013440b8bb313ba1cf418c877b13122e7c0c483e514360d245e382c115f903de1fd801107fa01840268851109e0c8c048878f102e100443480c300a203dc5d78bb313ba1cf418c877b130e2a4c52d80eb15aa07941df827b0d821b7c8a382e10776280452a8ba90f92422c2a840f787fa0184200886901ee065c4f140f780c20244061805101ee0184026884f02e3065c4f340f78646065c39e804d102e03dc3c7804d102e061c4df80eb138e082c3e486c113b216ac3fe40eb8d864552048c091002201443de409180a2024423a801f20fe030c00b8c370e2102460288011012211d400f907f03ca0764075416b82d606540cb8b4082d727440cd89dc81d701845aa80e5832a27ba048c475003e41fc042804d018607dc1fe832310a220fc3e48bbd13822e940488b7500c2037e0cb89ee8123133c210902c80230244072804d107e214437286f100220ef43418323033a19e420083fd10d2014406f901301d60dd41de83e481bf039402686f100a2037a072c091002219e4340840107fa21a40288bd317b22f240b888170dca20fc5f09157130e2a4c46f8ae303ca40c2008c0e501220c8c33c868108020ff443480c302e2205c428883f03ba00445e98bd917922cb45db9157130e2a4c52d88df1d4a010c57185ab14ca1f245d0401182e2024442886f101ca0c8c0ce805100220f941e0862b0492070c0e8816b06ae061457e416b830a2c82008c6810cf202440728851107e0774378881700a211f4236802906920e1c1c685a30242080c008816b16522ba40fc8a06802300ac00b801f00522f1458081f90021080e5d98afd143607e687e890c82d71a040b581cd8322289a0b5c3b50f1e455c4c3898914b625344008187039a16a44f980df02d5077640b8be117ba2cc45e68bbd0e7a455c4c4894d03ba0a841a4838d068a160c51741dd87820614534417181220c8c0288170833b01440ce40e581220c8c02880e5033b1bf40b8c04d00462a9c5f040e5812201441f380df0c4a19e4341840107fa21a4072870b10a220fc075c3fb003e43148cb89ed033a2aac55a8ab715862a7c55886130d86133c7e940e5812210041fe88690dca1b6a06fc01f08ea41fc4c6908f0dca1b9c078800c812319e4028801f08ea034c37e86f10dca0854048897d156a2aa406f81e50f8609da06fc3fb003e11d483f8a9f218a465c30982028123034c3728051003e11d4048907f131a423a048c0df012203ac10a80d30dca205c340805107fe0ff414580e5060e0c4c1888b0917b22b7c4f386ab03ca0b4c13d820b0a3a2e245ee82f914c2148c2718b9c81cb037c04880eb0516034c372868100a2093c06f809101d60a2c06986e5102e19e4028817117922b8c39f81e505a609ec1e2820b0ef62f841d38b2d14ca261c072879714b62e842d9880082e3014410a809101d6037c145817101a61b9437888170d0210041fe886903ba1dec4c7890303f2081c1058adb15a210840498436841707946d641f981a6205c10a86810de207743bd898714b6014404880eb01be0a2c37281f904160b4c0c18a38841709dc57341f981be0244075828b01a61b940288f4504ee28e42d980e515a105c606986e50d0609dc56640df812203ac10a80d30de21bf440b86790d021a0c0fb805107f607e40b88b6d16d22d8c3b581dd062617ec3bd89870336060c0ca8b5f1492274c41e853d0416081c06f8b57011e2d643c784db1bde25e2105cff50c2640120fcc0d30dfa01441fe81f91ea6023c7fe41f9812203ac10a80d30dca1bc437e88170d0210041fe886900a20fec10581f917a62f440ee83130ef6264c478824104ee2b6a120cbd106262f4c069881700fa2ff452e834906ce0d8c0ca820709ce2c1446589e283f3108406986790d0207e412082070336060c0ca8a550a6226fa120c817173a2e845cc873d06261dec4c38a9311be2e940cd883d172907e606986e5102e1a0402880e5173a2e84568873d0626079413d83c50ef60e9c0fc8b1c81d7034c37886790d0610041fe886900a22d145a48b3501d6090421080e5167909061fd83fd1fe6184c7ff420b9ea210cc7aa420781a60ffc1fe820a81d71a0c59a840107fa21a45a480d30de21bf434080c300a20ffc00f8475040e03c4042898d01d6108459e820b81da148c2f68e1e81d70fec00b801f07fa38dc07542078cf22d1420083fd10d22d242fd8683166a1a045a680d30dca205c02880e5167a10848ab898715264264329865704b6076c1728acb0a36) (ReplayFast.packedGroup 6 0x2c4061804100220e440308017003e2df42cd80c10fde0354068cb0707d102c64248010808300441c880d101a6010405883ea8083034c008839100c2010437d86ef1092041408940418082034c0688011016320dc06f40418022030c05880d501a20e4402083e881ab0e4423f847d08da1004012847505f60ef41e08b8f02c902c606980110722018406a80b107be0f0c089c7ef0b362e4206ac0d1008102c606980d100220e44030801f08ea0fa441b88f917220a6c3ad80b120fe03d2069c0110722034c2cd81471092035207ad2bb040903563ad80b1178e0e4423e805f07d613d409e881f0f3e0c9c0fd8b2881a70184068819713a90346008839100c22efc0608af501a22e440698f7701a9034641b91c08183030406840e190922102069c817108a2e248c3898714b6034c06ac1851499034e17a8b1b1d4a16a42d580ed16f103463ad80b08197228c0f340b187f60ffc2cd850c80c301840fb8017003e02c400880cb177e018a065c011016243ec27480170052032c07a80188163035403084e9002211f400b802902262a5c06880d30162031495f833e8163212400684ed03ee00ac00b8a03015a26ec192816f13fe05fc0fb802b002e0de41c78a07039e02c44fd821f1f75034e0088849002e13a4014811301a2035454b846d00c211d40c380d309b2064c1a48379071e038433f814c81a7004442480d31ee9061e0c3833e832707dc008802b002e1fbc86986fb039e02c44fd828f1ef1061e0fb802b002e0e3c0e780b11ce905fe86981cf01623aca089c011109205fc00883910052044c1928f7707d20ef46374113822601820bfc017005229c206ac01700c207dc06a40e180c200440588113064a07dc00f84750052280c50389fb144e05bc1558309051e1d9c7af907f13fe412c46080e10762087c53a88b513e6054c132411383ee23e2058c1f70056005c0e7840107f602c43ac80f78d6a1922048c1f703cd0186048840107fa21a403088170db600440308091054e0c8c40b811301ee0bec1f641138cf21ad438340f780c2024440b801102260e2c07b4113854e205c1f540f7854e030c00680110056005c1c788e903ae1c1c4be8683156a10145554091802210041ff8091153a1dc43cc8105018603dc39c8a930ea21d744c38a951bd229ca07bc6c10f321dc420083ff01864504367873914de2a443ac81e114022a32048c01100c202440d78a8881c30f04070910681a7030c0068011003e11d483f829f07d630dc47480f08123205c006881f152a078c0a68a8d0cfe101453e408b97522ecc57e873f03390186008884900bd01461f28ab900830c8c47c4011802e007c008806700c6024440b80610a8e15042a580f90a6a01045428a89152a2a040bf80eb1511010600885d3002e007c03380630a9615042a380610122205c028885306f601045c48b39170a1cf404540418022174c00b801f00c6019c2a3854b01220144429837b0a8211f423690b508aa018440b874701ee034c2bf819b16920104049903281ef01440088017003e018c033854b0a8e01f65d9819b169901460088017003e018c033853501f203fc2a5854700c2024440b8051107e006407b818700fa11f423a85c7062e1dec4c3898911b22534089819315f2072c588411388fa11d42e38b95177a138c52a83c111760f94080834919ae128c59081131435064e1b686bd03262c7450b83bd06ee2ae20c9d09904fa072c5348b31145e044c45d41878022005c00f806300ce151c23e84750a6a024441f85c701f2006407f854b0a8211b485a8061102e01445be8b7917122e4457a85ab230e261c52d922d1d4a0e9c58d83e506ee3c7c2838a1282ff20fc00c8a9d14e6072c4c3918681d7066c53d40d38022174c00b801f00c6019c2a3854b0122214c1bd8817175e2d04045c293008101f60088017003e018c033854708fa11d429a85c70a961504048846d216a01845d98b9d0afe064c78f4041862e077c020820080c3004400b801f00c6019c2a38bb701162edc0088a990122205c00b801f00c6014441f884f064a2f845ec806100fa0f941a480d301c200645869187130e262452d8b9f1d4a3d7c59681ad06ea2afa069cbb7030a299203ecbb7012220fc5f0806100222a64028847d003e11d41df898d07822b8c2e68a65051201f47ac40918022005c00f806300a2034c0ff8325154d01862d485af0b5629940768ba0809b2ecc2228ad4804703c476b4011809a0044030804d004606545a84023895a01340488ba10022030c20083ff17c2008c40b80eb16a20ebc0bf8bd90ede151429f854b0f022edc5c689eb0e7216ac06c878d12ee1214400417f96a22f84011877702fe214a075c04d17c2008c0088851176e065c030c06113d50246008804d0a6a14b44f58197176d00460268b6d08020ff44348bd30022030c028846d002e007c23a809109b22edc26780eb08422e843ba818681d70ff48164091809a2db420083fd10d22f4c00880c300a2005c00f8475012201942988ba108421ef47238170812310041fe88690bea17ac01180d30db649645f0404d809a02442fa80ea83872d040c18a54833b0c348db918681db0ffc1fe80ed0a45064e5ee85ab176505ce18c8311169903de3a4873d161103ae048846d08ea09a2048c011033a018407b8091009a01440e1884d0a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x29ec18b86711692030c008892f16aa017c29c852d0a8e1df459c8b3d13a2261c06c8a93150e1fe44bf4051809a00a4020802500b22d34006801107f60ffc59a805114f619e45a284051672164c28685250a7a029c59e89d101b205cc859891a80a300a40268051169201040128059169a00441fd83ff03ee0c5c342808b0352456c45288a7110e264c0bd8b390b261434292853d014e2cf407989d080a300a4020802500b22d3420083fd0da621a43358acb14f62d1414481f0809b00a40618011125e2d540218b45009a00a4020802500b22d3439f876700be005c00f8539167214b42a38b3d13a2018c26d80d902e607140fb8a87130e26cc3fc87f7152617ec16f8978809b00a40218b4500820034012801107f60ffc00f8b35080a2ce42c989d70a19010e0088401224501060088847004b00a40088041004a017c4218b4d00520104012805f01622bb43a1830d002201843e587d7168211f420083ff08ea0ff406188330e722d543ba877314a22cf40288b491c8a03043bd8421130e2cd452d854100862a5c0548b14804b0094014804100c2004420083ff102e015c00680c3241601341298b4d0f3224bc8a08a790eb61d745658b4516722bb42028b3500fa020c53d81b10831020e0208029102e0044061804d04a624bc200806100ae0ffc905879914f22d143ae8aed169a45045658b4107fa21a45a481e11bd2261c5498a010d8220ec048407d968a2d3420083fd04fe0a2453d88690d062d2438385fb03c21b0432a8de8809b205c01480410022228c03e402580c200a4008847f08da100401284750fb6017c02b80c3171d010606483d5019200a402b8061002211fc23684010056005c1ff802508ea01042cd816b07ae066c0c18bbf01862bf452a920b171e0bd476a8b21009a2a24151808315621d640eb8eaa81930184008840107fe017c3eb87cb01861ce4064859b0083063c02040c980c22a5c02f80b1002211f423a877506020bec3b7877114a2066c57e8b7d177a2e545d98307230e1b444c38a5511b20bd4590816d069624aa060c02902d502c600880610f961f5c3ef840107fe0ac439c82f111ce02c4282919c816311f42368bbf1505010e3cb83b50fea010c40080cf148902a617a8091830a2912030c061002202a405880910eb21d443ae80c90182017a064c1f70052004440b825322820aa4869834903362d345a292c915d9024605880c300c2004449780c10052017c04882528183000c37f8703040902c60548061005202c4075808381860044497802908020fec1fe82a3053a228c43482530106017c37c86ff0c82083c0608ab5153e2adc56186c303ea40e2060c08307f6253c8c98bcd17822b643618f328163018401480110056005c3ac87510eba02c45a68b4514f62bb41518aa903ae06cc4c28eb706921bfc37a87ee8163066c054c06104fe00a4008802b002e007c23a8b41015205ac0c78a1b05ea2efc0608b2115fa013454482a3053a228c558907f15aa02c410f8759057e2ea40eb870103663ada026c029168209fc00881f7009a079c058c02916822ecc05890cf12d501365be874f0eb21d445d481b1176609fc865804d05322ac2054c0290385022e20083fb01ed0186014801101160184061892f0196094a03ec017003e02a4031406180be0184008884300f9018604580c900c2017a067c5a901da0142064c777016101860088061005205ac0608bbf102e03240cd8b3915da06143a0830d230e29144c482f5173e2c540678149014e067488681a9048e0d4a067c02900220d241cc87dd1ebe2aa40d4897c81930044014816b177e2d0457e8183230e29544c4899305ea2e7c4788b2112d60d2c1488f5f156206a41cc86bb04a1022e030802900221cec3ac87510eba01f406488170fb21f540a480a7019e066c5d48afd011606a40d982511561033e5a28aed033a06a40d98251155101f6014807c819300443a8802900be094c3ae875900c200ac00b80c916820f541eb8ed507321f8c0eb80ce8193004400f84750bc6450483f8a1e80c300a40308b41031e286a058c029002206dc12940618052066c0c88a0a80af1dbc3b8825280a32cf42d58b548083066c50d402980520344008884907d500a602883c1077a007c23a898d05e60bec068801700820184008840107f60ffc014838b071e482c02b875b0a1a03f4064405181a20104008847d08020ffc014805106f20e3c09080b107da0bc417480d501a6482c06289fa80af00a423e81211426293458d8aad00ae040c5678e930c4a0a3c540405181a2014206ac01700522f6a069c38f07160bc419188e9222e25f2068c01101a2212c1f188370082018423e84750052035450d8b7d031205dc4ee80d314a903560c880610082284c06883e30022212c41b847d08ea00a40cb8185137627cc069c52b0b8e44d445d40d18082004406180d30eb624bc06880d5032228ba06ac0d1054e017c40f81e701a201040e640d1808200a423e8011054a0a7c942812101aa030c20083ff14362ac456a80d11641034e06180d281ab030c020801107f600ac00b83ff054a0a9c06985930eb614342e4838b17562f0a069c041005211f400882a5053e4a14090806108020ffc5098b1b155a2b3c068c359043e36d4905889e8083004400b801f072202c4061804102ea03548de80d08083) (ReplayFast.packedGroup 6 0x3bc02341d783be0864001905f015e1a1c309823d039220bc74884310866258c035887b113203bc02391f71cfd02be86a80698126023c26681d7115e02bc01c8e5d089e01a2103c37d0245077e001878483af000c05786e90f0902be59d80ae8343077c21d410381b6040a057c0af012606844b440e581ca3b7a0d0c4cd00060984024803908a2019c060846b0cf2476a072c5631d2502be05784cd025d02be057808f0c5e39aa057c1550392075c072808f099a42e47348e63040a0fd4047848d08a20864837806b1cb602bc8638e5912be08d4213820a81cb075c26690b9057e023c26682051cc6369c457803908a208644ef906f01ca36c4035804b015e396411a81a1040e082e37f8e70840f0fd46d3842712be41ec91c8ba71cae41b4197888283af10f401c904304062c9c77b81d68407013c21e8dda801708bc0054171a20605c2100d0ed1e7500ce019910883ff40bc49a86c482e71a440b941fb8a02127420b8521135d037617e80dc8303132442c417384c63d8a08fc3410f4e05ca08ec53d1889028611b8e5a812f047c08e833b0142025a0b6c09900621584095816d158239dc0c0909083f303f48c141f58aee2cda0f9c2151e9106f63fc81bc83e31c3c0a6870c83db12ac2538e6883cf123c252843313b626e20f1c49323aa2b02074c42923ea03a204bc0971e91002e3488259001642320f0c8750961077e77b8b0280b317cc02c41dd8c26234c70040f181e204e20eccb3f0cda290a0ccc04f09c2137c0cc802c83af11ac21d41d39f9e0af47ca41d1892a3c4a0e7cfd5039b11ac060cc37018101a661b9064809b1aac026806880ab40dc807850c808f011c02a41cb8fe2191431f841a82cb127c5818ef71efd040e0b286270205072604780ec838b023c73441c3a0aa203c3d1808a837f000c77241bd84b21a4472091f30d91004e08e811f06fe004a083c45b020e3be20b9c1730c9601e404541b7902a203c175871f0f15015e248805681cb15d40724041827e0102096c56f025906c62508b5281c30e3c07041af806216420d6c071044506ae69e8d13103a34ea0cec5730b95064e2ed87e4832300dc1f28ab92275004e0098a3681d303a4016418b98b2315c40c8c54830f0f3c00f417fa1e6365c8808c8082f726b46818d9d103a35ea09cc13902ab024c0aa4175826a05b20b9c7a9068105c63bf8084827304e4732416d892205b204fc035013d05be0478e6282db2b0449d805682d708e41198ebe829b053436e8f16829b053404986dd1dc10536001814c82cb00e422784fd117d053636e8204828f0c940354141811e04e60468eda816b04e41e987b914da24fc05a409f80f2027c016413da10e40fa09dc4590f0e17cc93e4025804a19a2098d083011504b63e590b4825312845c3403b828200ea089c2452579043e1318ec8820f122c2468efa81b71a5c06d41058256158405f4103893e089a07bcedd16763b5a079ce6716763982076c0031cdd03ae7928b3b1e05039e04c812d0171039623785730c66476a06fc4e50149036e2ba808a80a304c402840d989921b52067c4c9019d0356317824d01b5034622c8f0a8077084401d40cf8bce15ac52884a10116128406886f1019d034e2b584c9011503463f08f0e819f039c84140cb81fa027c09d8a3e81933d3c0018fe0818301240b84047800e011a05dc013224902d611c82bd0f720dc2058c129157902be2288219007218dc0e991e503aa08fc0bc400d801a1aca056c00d0d9502ae00690068153003486f4091801a1e6a045c00d090d00b6006802c8107150c342407d841e00dc8f192bb214600742c7800e80c722dc48985d880c30124943405fa3d64b5201dc885080e00ea02cd18b23221f2c572859e80af13b42c5400b8ac2002c0038b2e80a31a442b08331021e06d2026c763063a0b5a021c43f23e22bfc088866d0a563b12020d12d06fe4a2a015c0bb000202d2014c50f087d009600681ed03e600b200fc00d16b638e440940178eea1532008c30917d90036014804100be0094008800d002e151429c8042802f009400b801f0aaa0034014804100be0094008802b00872e244108b91209a060c526402b83560092006c4e900520104006805f004a00ac026854900860144135882116d210145e24051805600440128029209a062c0128011209a13a4020800d0056010c0de8028808700443ac8043003e27b4045404d8a4e00ae01480250a8a151c01583110626279a015c029002200ac0268759032a2782026c0290082017c008840107f601344108bc50d6a19dc320404d81860044497804d0cee2f32026c0c3002224bc0218bcc80571d2c01480250022013401580af015a26ec4f381bf0efa27144c48b9f1f4900ae02680a70c120094008802b002e014458489e70eba02ac51381bf072e239c16c831d03a50146014804100be208402881950051014606180111396041c4f7404d8052030c008804d00a2015c497875d032a272a02bc04100be00a441080e480a30144014404d80520134028c19513cd01363a580290082017c3be8989173e0f5416e4029808200340128029002201645a6804d0e761d6c3ac875d16722d145768405061a2cd426b852d0a8e1df459e89d11312036405690db150e07242d4857d0bed01360148041004a01645a6804d00a219dc5a2873f0d06)) (q (ReplayFast.packedGroup 6 0x17c436844f03b224dc5ae8069012604d448088ef0f7625e20c9c0a700fa156c0d98193014e01f40d9868900e212543e6893504e204a405788b30432012c362806901fa460c0508b1f00ad0866053807d03661a2403884950f9a24d4138812902ae175c057855b041600e422780cb00d204d42c584e913fa10542358b27040709b402f404f80fa055c25b820b07e60fd4002804b00be01fc01c844f009e1b0c0328067175a19b410140b783661a2424a80a700fa175c0ab855b0076063425b80710b6e26744a18047016e235402f83f314a62eec027844300960f3c01c916082e706cc053807d098e055c25b825d128e25cc0b980a0827b098c05040e7827a039a015c0ef005506ce10580f082fb184c560413991c60892053c17d0096029c07280f58c5e190a053c07b0272130402f83f502fa012c07a80a7041603c425b803b031a15f424a8689043e02bc2bb81b30432113c2a78db1024608cc44442198432190a0d9c16302ba266c2a7417d84f621b40a081b300ae03d427681350982190c0be887b127209ca0bec4ed026a05f447d907904e71bfc263907d0dea03920bec05f008a04d410580f1096e0284131807f02fa09ca13dc1b300ae03d401884ed092204d443c88f7081210c426091e904e603bc5bf4273842a00dc2768031092210242189067005506ce0a080f509da124410580f10c86428c07786f501ca06cc137c6ff098d03d607a806884db028c050426ba576045a134c4c100bd099631688fb10fa23d482d803109da15ec7454201896e080403f41e188a62b5a0e5c577256a072a0ecd01b08d614240ec89fc826343e412e40a384c607840da4021856e008405185790261094e95684550be2141493e84771146094a12ec55b0ba9096e24d91b884af15742af8906805713b45608a4b005507062ee81c084ab08fc23d425389321672127c0af00ae017c050856107ea12bc07d41f38c6207ca124c68b222a44e2121c23b0cba41f2120c3f309222c4a07ac07b01ea04e211ec15d06d102fe49a80be84670cec0a4420b84161bbc37386a4844f023476e420b84160502111c099024e46d210fc0710ac2053c136420b8dd2190a102c08d1cf107b60468ea883cf0234771407980f215c404541df811a3b920ebc2310141074e519907c807f024401f402980523b62095c12b015d00662be801901c9074624a8692839715dc1d19112836704d434487b520fa24f449c85cf10f6109c35181b30055072622b8b7e838b1bf4773403f807e072a0bac5dd249102ae0ba80aa837f1b840a641af89da06ba0d6c0910fd1064e24a81ac82eb126c0a6416f84ba098c75f4019803207420b6c01903a5042600c81088253006477540f780323722078c0191e3503b600c8dcc81cb006478c40af80323a6a050c0191d8d024e00c8434811f006421c407d80323c52036c0191f2901a600c8e8080c7006481a405f80323c1a02bc0191d61012e00c8ef8808f006476d403b8032373a011ce650033024c00c8023099a05340df804b0047024c266803b08b222bc023807d000613140368023008e01f40018edd09823b7c2ad80691dae0fcc2668193020e10bc73c8057126a431c75f4047804600ec034807d0092000c76b8edd1db217842198b611cf22a8474580e48047024c03e80030046011c76c4023811e01f40018edf0092008c24583f300761164254801908662d848f18e791d5200c475f8691244e3a4c02f85b1025217cc2748ee700c6102202fc2471daa017c454408f8076006445784cd029a01f403b80ce80fb00ec04780190dea3972036c0350181012e04784cd003205347374047888613340018019029a47b201dc09312d21e12011c57d015e000c07b40198032133401188f31f8d0066266802311e604e4266802311e6028400c816f008e023c076808f0096176c0f687370d82398c219806d007640f44888e6722fa3952025c08f0bb603b402587371cc5012e3608e5f091e10cc036807d122208ac4b092a10415011e0b780a1099a008c4798019008e023c72c804b01db1ba4076404b8c26176c10c81ed07e6123c34481e701e2398c218804f212a39549138e57009605b47334047899a008c47980a1011e396472f8613047a05d407691511cc626e447e88fb2576428c44d887d008d05d611e8e9112c64aec851887b1132011e0238e5482df0064266802311e60712025c13f0432428c6d880f91ba244b2011c04b004505b62ad81748143028426688f30f0903c624792288143024c03480a11ff10066266801901e2024c0348ed682ab13b40b640a1800601a40478f668033000c00c84cd009604bc26085e102de10cc10292bb0dfe3dd422f87b50c0501b6001848f0566134200cc0230032023c3748c4680330064011c069099a055404980228033006403680030566130401dc003015e08fc107848f099a05bc21987850dfe117c2f284d1122223dc01d8f750062102c22c860918d501b60e48003099a077c03692bb1ee901b62608003015e00c434484cd0d0e05bc309843300da08d415f404b800602ba00cc4c103ae072400c903d03bd00663448003015e077c0b7820f006e000c45784cd0866417c0478f751b4e00c4050806d0c12087c2f391e312e2116478586ff0096428407f816308be006447387b71941087e0a185e723c625c439490a0808f) (q (ReplayFast.packedGroup 6 0x17407681290f6e4a4c4b18965116e239420784dd01420f5402187b702661a2425b8015000a098c11b80b101ae1b1c03f8139254a15a4328815305764782020c0a7017e012c03480310086056c05b806f00be028c2748041025202e420788fd0b9e032c26387b72525032e37f80b6817301a401880430c161844137812900d2005403e805d01da02841ea80430f6e04cc1fa8689096e00540028263046e4a84124813912be258c199886b10f6026c3d8807e808313a405b804f0422029c05f804b00d200c4037805f07ea005403e805d018601ec038823f0dfe131c003860904260ae40658041015e026405c8877139e2d0a020cf490ad6179c105813f0242010410690f508d6171c294817e819708fc10982111e920b1c00a807d0ad6179c01d8125024e02bc953812100820f1c0ae833d08e20c0c572865b0c0d001e05380b70dfe131c027823f042202fc02580690062010c0ad806f00be0fd407680a300e2103c47e88f50b9e21ac6f192930f5e1ecc00380cb0142098c0bb84b0800f010c3448015000a001c04d864f0bfd032e47d887d11ea005403e805d00e2215405c819f05721182027c0a700ae029c02740bf816e029c00a807d0076030c03d80430a16140424e85df132a07ec0348ac900ae18243e987cb02520f8426340b7814e045a037c06f014f005405387011e51029e788807a814701ec10580151e5a3c44078407b800a3b740028045825e1c047904015811a005400280451dba4aec7904045808a005425a80430416001403880f1025e1a245c98b3b015e012c0ad856707e623544a188e1098e04ec321404584a6005600a81570086082c07880a3098e1fe403d805f008a04f4100404f809e0282051c015011a011c37f864280f70054037c0a1011a011c027871700ad013e021820b01e2098c002812f217e08d483d895f1676012c0ad90e6802b005410581df002a05bc037808d1db2055c2588ee1009e0712037c0151516001411340158086082c00280151e4a1a2425a87031e4e055c2ee87f900de3c248f8843f0c9a143c2dc406f802a0014021820b1e4a1c0c79387f902ae01140878200802b1c0c05185f1093212d42d4820b000a01ec59d8701016e03ac78287f902ae07042ee8e97014e01bc4d391a51dd2487400a40b78be21c0424c820b1e663cd4021868909260fcc25a922702ae16a4105807b0ff2177474f806f014e269c90e91a51afe0f5477840a78bba16a413c9259221606dc64f8ca1104e32b2037c5dd0ff2055c2d4820b00f604fc945910b04f231e40c4818f17d601bc6bf40a3840a01a43808e868127326c0c28d5a80bb01141344043808603945fa81408087010c0468ee30e023cc2027c871128a21cc4b984b70ff217740ab882d1ec5010e37d808d0de63b82015c7350e4218a410b4029835a024434c401d8aea1e840454005800a007438186a5000a1bf400ec01d009e082c00280290056010c7818f011e0a3bf425b85e30ff2156c0ab85b7128e25cc4ce87011dad010e0158029000a013c224870103ce001408884e915fe1824105803d00ba010c0ef405d9e5e3a1475a8edf026a090a021c4b7000a125c22a81570b8a029c498825c805700a400e8005009e082c7988f331dfe3ca401e80430ab602da014c01d000a00a40b48efe80530014380801d017e19ca00ec20b003a077c015801d005201743df80fd23ee085400285eb009e082c03d824b04ee05bc4be8cf7032e2f8a02ec01d00521efc00e804f03ce007410280050056007402e8ac111fa173c21286fd0b89017600e861303da001401586fd0c16184c30886890bd602340158215026a13b425b801d09220fcc027820b00e201ec6dd8db71dce01742f1846904ae09dc0b790ef03fa333a015c6a5003b082c00287011e6612dc06180050e0600a41f98455009e15f40388f311bba3cd479486890f6a12ec2f580a308ee3a7c11e80931d0e252c27681e320fa464c49c803714ae083c43d88b7003a00ac03540938c0a058c0e5402989220fcc027820b000a01c425a855b02ae00a438180930e023cc479a868921020972014c20b0052077a05fc169000902de24a857d00e23c344a58f351bc602fa053c93512be109420981c6814712542b090f10209013e105804f01461efc002845504b60012051c0a7009e028c0468ed70c5e3b82051c04f0053023424883f30ab612dc00280711d7e1a440ab80a3005216d2053c04f03bd024e3808f32809f1bec002c57d0366029c03e804f0202001402f809300d2042404c813d1301024e2be809300322c8c0834093809e001402f80a700fa05642ad826d036500160d980a700fa013c0ac872d00d212dc04980e50d120064080857d0212413c002903f111e21c409e807e81270284049872d00d1024e0d98691014e01f40278159096e082c038903f112609040b2804a809f013c07281730de2190a027c0a700fa175c0ab855b036612dc03884950d1202dc049896d12de25d446a894510ea013c2db40b7814e01f40d9868900e2125405b87cd126a09c4094808d008e032c02586c504d601a2065c0a700fa06cc2eb8157015e156c01c844f019601a409a858b09d210542358fb3040502de10583f307ea012c02f8039034211ac7d94093814e01f40d980b70ff612542eb80f701da082c0c983f307ea0fe41fb804f0096) (ReplayFast.packedGroup 6 0xec054803f009e13a40058129004a006c06684fb0a06085c25080690082420c304809900620134207807d21ba23d2012c0af007e03c402784e9004604ac2b08025088613048df807d0a1e12cc82481510bae43fa012c025207a190a012c03f0afa002c09480230066012c4798245015e00dc03b8049009e01a402a815504ca009c0d28609086200948f44033815e008c001803f006e02a402784e91676113c2849047003601a400c80991f3a00cc03e403f8046000c0a684cb11e602f40258039089e0302019c4c90181002e0198023009e002c01f8057006e008c054804900be01442189071009627b401d84310942053401180770092013c8f484c5033203a4898807880a301b4028804b004601241a4800301aa190a028c04f0076008c05480a12266017c02784e900d200c40a680f10942014401180490692013403e807112f6067c32180370c6208540ea8179208901c60a680f104b21a4420188ad115622dc4b68409231e1bc47b184c680c3008c027803f91e61404025400b8066015c01f804f0a1200fc011800300c23b84011804b11e6053400580a0807f00cc02b806d00460d240648149007e012c479814d0086006a01fc0230092000c027834901aa411c1268c370e1200dc05480770092000c1a484cb20ca26342088191007e047c6108c2d06a2307a036c0230006011c11780a0809b01dc06940338066013402fc505009d0136026813300d101360198349009a017c0a1404d80460d240d48003048e008c0018083069206a4027845d017e3072019c1a90692008c027800300663b7400d8239029a23cc025850908ba05b403681330292094460e40338066008c02480708067013c2748023009200cc034856322320af401780af0296039a019c0c90046012402781a9069204bc03e85d7006601a40a482bd016a012c01c844f1b8e013408e40b5825e008c001804711e6116c05a86430de2131a019c04f09d2008c024825f143a1cb402591e90065032609b812e80bf017c0998b9300d1017e01180031726017c05fc2bd00d1020e11c804680bf06a41a4816b048e013c28182d9183a16546828197030a066c5f28c8b1a02057c55c40438046012c02f8069008601f40ff80a08087158c0214025804a0854041904480bf017c02540438096010c02fc02311e605340784043815e012c02185d702a23a64034404380d2012c01880230d82010c2748049000612441f9804700fa190c260805f095e02841278691208a03bc03985610c72217a02ac02d09c20152002c00501e502ee00280c88173001472a40b7800a399a058c0051cad029e0028e6e81470014735409f800a39c204dc0051cb9025e0028e5a811b0014730407f800a39b203dc0051cd101d60028e58809f013c0118043029a23cc025407193ae116432140438142008c00180470086013c011818d009600ec07888f3094201c402b807509f21c5409684810ae215b403e80af23ce454c089812880eb008c001807100ae01248f181f080e3013c02580f10c86008c479818d008601dc06786f100fa01be26384b30379010e02780230092041c00d804300a208b402580f107e6190c038806f229201f2038c1a9015e093c2b08441112e03ea028c0230006011a021c0230006011c00d804f001604a40788043009e008c0c6804b0076015c4799121048a01a40ff807d02c215dc3218095116207cc1038096808703c4348804f001604a400d810700ea012c02b80af07e604ac2b0804300fa130402f84af036a234443f8893126a06bc321903d00d1010e01b804f00961a4403a84b303fe09040348893059203f4897810a801703c400d81070086014403e84b3001602ba028c22f0036041c260805f00a202ba021c3490036008c0018107009201c403e84c902c203642bb81f5078a40c4858811f211e07ac19b85d10086027c29681490176144a038c22f009601be259855b04b21a44011804907e607fc597819f013e01a2031c5630045017602381d701c9013e01182610072000c22781cd0829011609a8068808711bc2358e1723010106057812700d1008e00280228037018c003c007002b011476e4007825e001c79086f31e45001e0978f21000a399c6e9868f03723acc76492131df50016046800500f6011c00a8edf03c23b82002c0b72576029c05b826f016e013c10880a7017e012c03480310086056c037805f07ea005403e805d01ee03b40518689096e0014038800712be23d400d886d10e621bc44588d512e6116401b80a104c61b1c364864d0c9e1e5402086090c221a1404d8857033e2d0c12a81d48083010c0188689002a001403892930d4e103c3d984eb0136242c42b89050442088a00dc0b7009e0844053807b002a01f42b585e70186028c050801500fa017401d84b704c601fc0a5814f0306478c01b80af0036034409183bd078a024a003c0430146010405b804f0422029c03480bf02b6012c037805f00f6005403e85e700ba00ec07b80ed096e01c443589331bc6001c30486110142098c03f80b90306061427590a323c6358c6bc80f903de4282003c043014e01bc02f80bf02b6028c0388de3126621ac034804b002a01f402e80f701da02c400384ef09ba04f405cc0430d1212dc00a80050d8e1b2403f864f0f2a053c92940b1808601c46f1893310d601a4018801500fa)))) (q (q (ReplayFast.packedGroup 6 0x2144a5404f809a030c3b78681065602bc0374027902e1a0c26b801b1a26207c40d8d171536346200dc81d1046208469d88a31a71004600084550022208c40e800100d6205c00d8543065a152469d8cc31a3a349c13382930cea01fc2028d36803700ec410882300a2205c68f899f198a34e414984d500fe022429e89e51a5210146a0401180760004028806b01261fd40618817197a01240468067012200d401b8011133e345c40f908909aa022407f89e514222f7c68a86851f0e3402008c03b000201440248069011a1fd40618039102e013c23981db1a021524689808b1036126c00d80270fde1cbc1a480111a29002600980510012203404f86d70b8201b201dc03b00c21284041800080874b1c021806500d600dc5d14071813a01c203dc0c300a202448728068803b027400e405d80ba01ec6f080c3014101ee058823100f6030c02e80a1815e0282058c05d014236cc6da80af80a201240468455006e029403440838be200fa01ec02f007a1b3404140ad806e085422b8066810b012401a8069010a0296033851900c900a623c802880130024052404f8ede013a055c61f00fd0196024806480cf0124033401f803e294200ec32300e1002600e800881534694918806c80ff01fc04cc039000100fe22a808a807b014404c8032801700fc01e4005807e002c002400980120012019c03f03d20012017c02f00090076019801c805300cc014405d807e0172053c0330359029601981c2814700fc217400d80660032050c03f12f9027e01980ac813b069c002409b807e082204cc0ab0009025e8748004812b00fc773409381c60012048c98d000902362328004811745cc002408980660242043c0870009021683f8004810700fc383405380a60012040c03f201101fe01f8ed680fb00fc805407b807e36f203cc033011501de01f8f8280eb00fc13a4073807e3a4a038c03f07d901be01f821c80930124002402d806600b2036c089000901a6042800480c7293c002405f807e3b7a02cc03f1dc9015e01f8e7880ab00fc7704051897e001201cc44b007100660198018801f001401f800e809f0cb42e1400f97f6003c0f4404d800a014c0f28a4e809700fc1768666802700cc002818700260222023c17b008e209440f882b1b09011e02388231052368a023cd811036360a022c03f049500e600280390092125c088811b22e5010e17790b6808304640524023896612440988a6c8007001400180050086247402081690bd6030c04084c900924aa40118455131a297c06280450dfa2ed403580ff07da25f412592c0808b001401183ef227a25f41258c28808705148bf8004808300142f580c30092298c23292a9006e115452f9176807f000c002403d8302001201dcafb000900ce03b800480571254015403189660972017c077097e022a015c4ed03b9009e3a887e8804712fc62640099022059c004401f899212ec011401b835634644118d4a80270f3400f400b897e05c45274009879a0222002c0230036008c013809b013e028c009807f001202dc00580a7005602e409a80050046112404684ed006208c404b402b8046001407e81c90145009e37e80a2804b24c44d840198eb606b2009c0230de6028a004c0a30046126422991b900f6008c37380a70be200240fb870101361bf404f83d70bba1fe40098d7f2462469414480928027029c03d809f0ff217740118499000a0fac1148ccd24b232c40a880b10ae24a2c09f80e1002500260028023042a17c43738701014e026c37e809f07ae002403d85dd0ff2337492c8cec80133c4401140058046001400d809a800b00940538023003202340028447092e3f543048075004e01fc24a823b00121a4a013c019011a18bc051402580460064046803d0172001409a8447092e3f54304811109d201d437586ef013e026c12181bf00fd0066011801900371c0405140198046028c379809b00ea01fc00580a72426025a005c0a30dce008a004c95f20f6390404b40018002018c03e8009009603d40128057009e01f4004804b0a1200fc59d801b008a113c01c818d0046000c02380f109d2039400c823b209224f42e781d10c12073a004c03f01e212cc01280570046000c0238001001604a41f988f30012006c22d855b01f60282004c571027e06c403780a08003009401f80230006013c000801b0a0a0024078804700ae02bc034807d10c20284448885b1c81002601f80010036008c59d804b11e6128402780770992179c026856b01b61a5452883468003009401f8023000603c401d8047031a000403e84c1049e008c264857d00ee1224083810300310006057802500ae008c095857d009e13a40248001020e1424034809910c200bc446887b016603bc6e340018bae054401f80f1096601cc012805701da03dc02784e9001641247ce8935127200040048099013a416c49890c7145a22dc0638069021a493c34685091282012c46e840f0c2a2422012c023015200fc001804f001604a401d8025005600cc00d813f09f6140c10b84a1004d00ce0159047001604a401281f9008500ae0118003006e02a4479804b089e00ac0e7403183a6109a015c02311e6012c01f80030c6e1c22013c02b00b218c40f84025804600ec054804f001604a4019804b11e6009422d84fb0a06025410b4025804600cc02588f3015e) (ReplayFast.packedGroup 5 0xe0008051000a017424d81bf0092023404888ed0006459c2a4803e800700ec000800500160174379800d013600e400d8013037e000c04080bb00fa07fc03b400380020014001808d00ba012440b81bf00a200cc025809111da126c00483d7051e120a006c001000a41a402e400b806e002c002822b0002014402e81bf001e0134008400b806e0004028800500ba06fc005800100a2001402e849b0c5218ec02982ff034600b40108001012e0bfc24d80c300a203740ce86ad00f1000e002822b00020144001805d002a014c17f8087009a00740d1800d001d007601b8002801b014424d8089018600dc8f380df00190056000800500ba0144008c1bf0017012401940038076002c002809b0002017401c801b0f5a00440df80031d7500460058005045a00ec00580050136000401c801b00ba1eb40df80031da1002e002805d00021b840054003800201440248069029600440018015026a3a140ba8025006100560008051009201a40a5800500463ad411d8f2b0de63ca2001c03b0005002e01d87ad0002014403f8059002a012400885e300d2028c02b814b00463a6402f800b00e5006e0558eac80270044000400980a20022002c001000a004622a8026800b004400080c300a2205c00d80190092023422a80690122004c00e8005015e02b401b82ff0ede019c0328047037600a426a803c803b01c400e81468053012402d8041258d001601d88170002004400c801300a20124048806908aa023400d804509361bcc0df803f000a01d447686b1009601ac03c8549022a252c0c58055005220740174013818601443b88013015e126c022401b902e000400880c30d76006c0578044805f0a4c60c402985260f74677401b80761c7439387e8803300ec0018000802300040288817003200ec00080510092205c008806308aa009c00186d701510046008801b185e063c68d401b8002115400d802781fa00d4032401b80760004028804900d205240a28115004e00ec00088170022006c69e804900c6135401786af0d9a00a2013c0c313320e943b780af08e5006e0cd8d1a802300440008051102e00660388325003a459a008c001102e0044013804f133e010c410801b0032030c0288049011a01a40308ddd0a310186027819517cd006601d84d5007214540278d411a3e013406180510de600640538d290e3a101403f828b19f6012410d806900f6170c2a94043807600440008039102e013c4cf8515004e1fd40288d0f1a2e207c68a908909aa010c3798019014e34443ae84051a0237a44c78903011d010e26a804d0bd600ec0618051009202340348091007a010c08a8c211bba)) (q (ReplayFast.packedGroup 3 0x2e024800a80031bdc000400980120002002c0050001010e06180a48083030c0578000807f0234000403b88aa0002003c03b000d00f623b80008007000c04a40398dfa0002019d1b9000100c624d8000805f1bac000402d80063ce2014c09907dd009e01d8f24804b00ec0018f268047000c746402180063b4a00ec0031d79002e00580688037026477e401781323bfa00ac09900063c12008c0031bd5003e2f78000801b17d4000400b80a20002004c03b018600e42fa8455015e1c74395850d002d001601d80031e4e37ac7468051009201a404680c31e5e1b145508939086222dc05280371e6a3af4379817d1e71) (q (ReplayFast.packedGroup 2 0x116479440018002001c7658f2b0036017c0028037006a3ad40158e84800f000c0038039002d001e00180130012000c000804500ba001400680390052464c2eb8d36800b000c003802f004d00060008003802a00ec0098003006200cc00240038026004400a8003005a007401080250056008a008c0110081) (ReplayFast.packedGroup 1 0x2000c01a80188007000401d8003007e002c0078043007a007a000c007001600fc6ea80010086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34391 : (runProg 6 (evenMask 217) (s34391,get4 s34391 0) p34391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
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
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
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
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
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
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h52 h68 h70 h80 h85 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34391 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3234,Z7659,(R u1 Z5 1)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4138,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5071,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2516 121),Z6276,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z346,Z3425,Z346,Z346⟩,⟨Z1202,Z4280,Z1202,Z1202⟩,⟨(R u101 Z1901 101),Z5190,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2691 120),(R (R Z6909 u6 6) u70 70),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z618,Z3652,Z618,Z618⟩,⟨(R u91 Z1392 91),Z4448,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2154 108),Z5432,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u120 Z2904 120),(R (R Z6998 u6 6) u70 70),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u16 Z784 16),Z3840,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1534,Z4600,Z1534,Z1534⟩,⟨Z2342,Z5750,Z2342,Z2342⟩,⟨(R u108 Z3090 108),Z7228,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3271,Z7756,(R u65 Z28 65)⟩,⟨Z1047,Z4170,Z1047,Z1047⟩,⟨Z1773,Z5091,Z1773,Z1773⟩,⟨Z2568,Z6470,Z2568,Z2568⟩⟩,⟨⟨(R u65 Z443 65),Z3510,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1238,Z4318,Z1238,Z1238⟩,⟨(R u101 Z1939 101),Z5266,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2771,(R (R Z6929 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨Z669,Z3713,Z669,Z669⟩,⟨(R u91 Z1424 91),Z4488,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2203 108),Z5471,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2932 121),(R (R (R Z7023 u6 6) u52 52) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z836 1),Z3877,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1550,Z4644,Z1550,Z1550⟩,⟨Z2378,Z5852,Z2378,Z2378⟩,⟨(R u121 Z3142 121),(R Z7330 u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3300,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1134,Z4208,Z1134,Z1134⟩,⟨(R u108 Z1852 108),Z5113,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2588,Z6562,Z2588,Z2588⟩⟩,⟨⟨Z498,Z3563,Z498,Z498⟩,⟨Z1329,Z4366,Z1329,Z1329⟩,⟨(R u101 Z1995 101),Z5319,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2806,(R (R (R Z6960 u6 6) u70 70) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z716,Z3750,Z716,Z716⟩,⟨(R Z1495 u85 85),Z4528,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2264 108),Z5496,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2949 57),(R Z7064 u52 52),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z918,Z4058,Z918,Z918⟩,⟨(R u91 Z1585 91),Z4676,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2424,(R (R Z6062 u6 6) u70 70),Z2424,Z2424⟩,⟨Z3180,Z7504,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3333,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1163,Z4244,Z1163,Z1163⟩,⟨(R u37 Z1881 37),Z5156,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2641,(R (R Z6891 u6 6) u70 70),Z2641,Z2641⟩⟩,⟨⟨(R u91 Z544 91),Z3596,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1371 27),Z4414,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u121 Z2100 121),Z5371,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2888 120),(R (R (R Z6978 u6 6) u52 52) u70 70),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z765,Z3811,Z765,Z765⟩,⟨Z1512,Z4566,Z1512,Z1512⟩,⟨(R u37 Z2285 37),Z5550,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2981 121),(R Z7124 u52 52),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z954 27),Z4100,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,Z4732,Z1643,Z1643⟩,⟨(R u16 Z2450 16),(R (R Z6092 u6 6) u70 70),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3201,(R (R Z7574 u52 52) u85 85),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3251,(R Z7678 u52 52),(R u1 Z16 1)⟩,⟨(R u68 Z1021 68),Z4146,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1734,Z5076,Z1734,Z1734⟩,⟨Z2541,Z6364,Z2541,Z2541⟩⟩,⟨⟨(R Z350 u72 72),Z3441,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u8 Z1207 8),Z4288,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1905,Z5194,Z1905,Z1905⟩,⟨(R u37 Z2703 37),(R (R Z6914 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z639,Z3666,Z639,Z639⟩,⟨(R u27 Z1396 27),Z4460,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2158 108),Z5451,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u120 Z2908 120),(R (R Z7003 u6 6) u70 70),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z3859,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1538,Z4612,Z1538,Z1538⟩,⟨Z2350,Z5767,Z2350,Z2350⟩,⟨(R u108 Z3097 108),(R Z7244 u52 52),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3280,(R Z7764 u52 52),(R u65 Z32 65)⟩,⟨Z1068,Z4182,Z1068,Z1068⟩,⟨Z1813,Z5096,Z1813,Z1813⟩,⟨Z2574,(R Z6480 u52 52),Z2574,Z2574⟩⟩,⟨⟨Z471,Z3517,Z471,Z471⟩,⟨(R Z1248 u72 72),Z4328,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1961 37),Z5282,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2777 u56 56),(R (R Z6947 u6 6) u70 70),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u16 Z674 16),Z3719,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1428 91),Z4504,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2252 108),Z5478,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2936 121),(R (R (R Z7027 u6 6) u52 52) u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z883,Z3882,Z883,Z883⟩,⟨(R u27 Z1554 27),Z4652,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2382,(R (R Z6036 u6 6) u70 70),Z2382,Z2382⟩,⟨(R u121 Z3150 121),Z7341,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u120 Z3305 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1143 u85 85),Z4216,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1856,Z5129,Z1856,Z1856⟩,⟨Z2592,(R Z6616 u52 52),Z2592,Z2592⟩⟩,⟨⟨Z506,Z3569,Z506,Z506⟩,⟨Z1350,Z4378,Z1350,Z1350⟩,⟨(R u101 Z1999 101),Z5326,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2830 u56 56),(R (R (R Z6965 u6 6) u70 70) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z3756,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1500,Z4536,Z1500,Z1500⟩,⟨(R u108 Z2268 108),Z5507,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2953 57),Z7085,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z926,Z4070,Z926,Z926⟩,⟨(R u91 Z1592 91),Z4688,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2430,(R (R Z6069 u6 6) u70 70),Z2430,Z2430⟩,⟨Z3184,Z7528,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3341,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1173,Z4252,Z1173,Z1173⟩,⟨(R u37 Z1888 37),Z5163,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2646,(R (R Z6896 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u91 Z554 91),Z3613,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),Z4424,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2117,Z5388,Z2117,Z2117⟩,⟨(R u120 Z2892 120),(R (R Z6982 u6 6) u70 70),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z771 u80 80),Z3817,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1517,Z4580,Z1517,Z1517⟩,⟨Z2299,Z5574,Z2299,Z2299⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7135,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z971 91),Z4114,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1655 u80 80),Z5020,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2463,(R (R Z6099 u6 6) u70 70),Z2463,Z2463⟩,⟨Z3205,(R Z7591 u85 85),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3259,(R Z7693 u52 52),(R u65 Z20 65)⟩,⟨Z1028,Z4154,Z1028,Z1028⟩,⟨Z1749,Z5082,Z1749,Z1749⟩,⟨Z2558,(R Z6418 u85 85),Z2558,Z2558⟩⟩,⟨⟨(R u8 Z363 8),Z3447,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1215 8),Z4296,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1910 37),Z5215,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u37 Z2716 37),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z645,Z3690,Z645,Z645⟩,⟨(R u27 Z1400 27),Z4468,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2181,Z5455,Z2181,Z2181⟩,⟨(R u57 Z2915 57),(R (R Z7007 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z3863,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1542,Z4620,Z1542,Z1542⟩,⟨Z2355,Z5787,Z2355,Z2355⟩,⟨(R u57 Z3110 57),Z7254,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3291,Z7789,(R u1 Z44 1)⟩,⟨Z1099,Z4192,Z1099,Z1099⟩,⟨Z1818,Z5103,Z1818,Z1818⟩,⟨Z2580,Z6495,Z2580,Z2580⟩⟩,⟨⟨Z480,Z3524,Z480,Z480⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4344,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1971 37),Z5297,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2783 120),(R (R Z6951 u6 6) u70 70),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z681,Z3739,Z681,Z681⟩,⟨Z1455,Z4512,Z1455,Z1455⟩,⟨(R u108 Z2256 108),Z5485,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2940 121),(R (R (R Z7031 u6 6) u52 52) u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z898,Z3887,Z898,Z898⟩,⟨(R u27 Z1564 27),Z4662,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2394,(R (R Z6048 u6 6) u70 70),Z2394,Z2394⟩,⟨Z3167,(R Z7358 u52 52),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u120 Z3310 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u70 70),Z4226,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u68 Z1860 68),Z5136,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2613,(R Z6694 u52 52),Z2613,Z2613⟩⟩,⟨⟨Z510,Z3575,Z510,Z510⟩,⟨Z1354,Z4392,Z1354,Z1354⟩,⟨(R Z2032 u56 56),Z5337,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u120 Z2838 120),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨(R u16 Z728 16),Z3776,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1504,Z4548,Z1504,Z1504⟩,⟨(R u108 Z2272 108),Z5518,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2973 121),Z7108,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z931,Z4080,Z931,Z931⟩,⟨Z1606,Z4700,Z1606,Z1606⟩,⟨Z2434,(R (R Z6078 u6 6) u70 70),Z2434,Z2434⟩,⟨Z3193,(R Z7542 u52 52),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3386,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1193,Z4262,Z1193,Z1193⟩,⟨(R u101 Z1892 101),Z5172,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2679 120),(R (R Z6900 u6 6) u70 70),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u16 Z566 16),Z3619,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1382 91),Z4432,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2138 u44 44),Z5417,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u120 Z2896 120),(R (R (R Z6988 u6 6) u52 52) u70 70),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z775 u80 80),Z3823,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1526,Z4586,Z1526,Z1526⟩,⟨(R u101 Z2311 101),Z5584,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7175 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4122,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1659,Z5059,Z1659,Z1659⟩,⟨(R u108 Z2472 108),Z6122,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3209,Z7633,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3265,Z7738,(R u65 Z24 65)⟩,⟨(R u68 Z1034 68),Z4162,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1762,Z5087,Z1762,Z1762⟩,⟨(R Z2563 u52 52),Z6454,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3491,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 Z1231 120),Z4308,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z1933 101),Z5221,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2748 u85 85),(R (R Z6923 u6 6) u70 70),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z657,Z3707,Z657,Z657⟩,⟨(R u27 Z1404 27),Z4478,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2194 u44 44),Z5462,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2926 57),(R (R Z7013 u6 6) u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 Z796 16),Z3873,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1546,Z4628,Z1546,Z1546⟩,⟨Z2371,Z5829,Z2371,Z2371⟩,⟨(R u121 Z3132 121),(R Z7279 u52 52),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u120 Z3295 120),(R Z7849 u52 52),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1106,Z4200,Z1106,Z1106⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z5108,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨Z2584,Z6538,Z2584,Z2584⟩⟩,⟨⟨Z484,Z3540,Z484,Z484⟩,⟨Z1307,Z4358,Z1307,Z1307⟩,⟨(R u101 Z1985 101),Z5310,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 Z2793 120),(R (R Z6956 u6 6) u70 70),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z690,Z3745,Z690,Z690⟩,⟨Z1470,Z4520,Z1470,Z1470⟩,⟨(R u108 Z2260 108),Z5491,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2945 121),(R (R Z7035 u6 6) u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z908,Z4050,Z908,Z908⟩,⟨(R u27 Z1571 27),Z4670,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2407,(R (R Z6054 u6 6) u70 70),Z2407,Z2407⟩,⟨Z3174,(R Z7491 u85 85),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3325,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1152,Z4232,Z1152,Z1152⟩,⟨(R u108 (R u68 Z1864 68) 108),Z5147,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R Z2619 u52 52),(R (R Z6887 u6 6) u70 70),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3589,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1358,Z4400,Z1358,Z1358⟩,⟨(R Z2059 u72 72),Z5361,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2850,(R (R Z6973 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,⟨Z1508,Z4560,Z1508,Z1508⟩,⟨Z2276,Z5530,Z2276,Z2276⟩,⟨(R u121 Z2977 121),Z7113,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z935,Z4092,Z935,Z935⟩,⟨Z1628,Z4724,Z1628,Z1628⟩,⟨Z2443,(R (R (R Z6086 u6 6) u52 52) u70 70),Z2443,Z2443⟩,⟨Z3197,(R Z7563 u52 52),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3413,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1198 u85 85),Z4270,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1896 101),Z5177,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2686 120),(R (R Z6905 u6 6) u70 70),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3635,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1388 91),Z4440,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2143 u44 44),Z5425,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u120 Z2900 120),(R (R Z6993 u6 6) u70 70),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u16 Z780 16),Z3833,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1530,Z4592,Z1530,Z1530⟩,⟨(R u101 Z2320 101),Z5718,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7203,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z1010 u4 4),Z4130,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5065,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2488,Z6162,Z2488,Z2488⟩,⟨Z3219,(R Z7648 u52 52),Z3219,Z3219⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3237,(R Z7663 u52 52),(R u1 Z8 1)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4140,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1712,Z5072,Z1712,Z1712⟩,⟨(R u121 Z2525 121),(R Z6350 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z347 u72 72),Z3432,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1203,Z4282,Z1203,Z1203⟩,⟨(R u101 Z1902 101),Z5191,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2692 120),(R (R Z6911 u6 6) u70 70),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z621,Z3656,Z621,Z621⟩,⟨(R u91 Z1393 91),Z4450,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2155 108),Z5433,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u120 Z2905 120),(R (R Z6999 u6 6) u70 70),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3841,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1535,Z4602,Z1535,Z1535⟩,⟨Z2345,Z5751,Z2345,Z2345⟩,⟨(R u108 Z3092 108),(R Z7234 u52 52),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3274,(R Z7759 u52 52),(R u65 Z29 65)⟩,⟨Z1065,Z4172,Z1065,Z1065⟩,⟨Z1775,Z5092,Z1775,Z1775⟩,⟨Z2570,Z6474,Z2570,Z2570⟩⟩,⟨⟨(R u65 Z450 65),Z3512,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u120 Z1240 120),Z4320,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1958,Z5274,Z1958,Z1958⟩,⟨(R Z2774 u56 56),(R (R Z6930 u6 6) u70 70),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z670,Z3715,Z670,Z670⟩,⟨(R u91 Z1425 91),Z4490,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2222,Z5472,Z2222,Z2222⟩,⟨(R u121 Z2933 121),(R (R Z7024 u6 6) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z859 65),Z3879,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1551,Z4646,Z1551,Z1551⟩,⟨Z2379,Z5872,Z2379,Z2379⟩,⟨(R u121 Z3143 121),Z7333,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u120 Z3301 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,Z4210,Z1136,Z1136⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5114,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2589,Z6564,Z2589,Z2589⟩⟩,⟨⟨Z499,Z3564,Z499,Z499⟩,⟨Z1330,Z4368,Z1330,Z1330⟩,⟨(R u101 Z1996 101),Z5320,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2824,(R (R (R Z6961 u6 6) u70 70) u85 85),Z2824,Z2824⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z3752,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1496,Z4530,Z1496,Z1496⟩,⟨(R u108 Z2265 108),Z5497,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2950 57),Z7066,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z920,Z4060,Z920,Z920⟩,⟨(R u91 Z1586 91),Z4682,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2427,(R (R Z6064 u6 6) u70 70),Z2427,Z2427⟩,⟨Z3181,Z7512,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3335,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨Z1164,Z4246,Z1164,Z1164⟩,⟨(R u37 Z1882 37),Z5158,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2642,(R (R Z6892 u6 6) u70 70),Z2642,Z2642⟩⟩,⟨⟨(R u91 Z546 91),Z3598,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1372 27),Z4416,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2106 121),Z5372,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2889 120),(R (R Z6979 u6 6) u70 70),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z766,Z3813,Z766,Z766⟩,⟨Z1513,Z4568,Z1513,Z1513⟩,⟨(R u37 Z2287 37),Z5552,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2982 121),Z7128,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z964 91),Z4104,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1647,Z4952,Z1647,Z1647⟩,⟨(R u16 Z2451 16),(R (R Z6094 u6 6) u70 70),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3202,(R Z7578 u85 85),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3253,(R Z7683 u52 52),(R u1 Z17 1)⟩,⟨(R u68 Z1025 68),Z4148,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1735,Z5079,Z1735,Z1735⟩,⟨Z2547,Z6370,Z2547,Z2547⟩⟩,⟨⟨Z352,Z3443,Z352,Z352⟩,⟨(R u8 Z1209 8),Z4290,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z1906 37),Z5209,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u37 Z2710 37),(R (R Z6915 u6 6) u70 70),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z640,Z3668,Z640,Z640⟩,⟨(R u27 Z1397 27),Z4462,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2161,Z5452,Z2161,Z2161⟩,⟨(R u120 Z2909 120),(R (R Z7004 u6 6) u70 70),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u16 Z789 16),Z3860,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1539,Z4614,Z1539,Z1539⟩,⟨Z2351,Z5773,Z2351,Z2351⟩,⟨Z3100,Z7248,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3283,Z7771,(R u65 Z33 65)⟩,⟨Z1095,Z4184,Z1095,Z1095⟩,⟨Z1814,Z5099,Z1814,Z1814⟩,⟨Z2577,Z6482,Z2577,Z2577⟩⟩,⟨⟨Z472,Z3519,Z472,Z472⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4332,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1962 37),Z5292,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2779 u56 56),(R (R Z6948 u6 6) u70 70),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u16 Z675 16),Z3721,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1429 91),Z4506,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2253 108),Z5479,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2937 121),(R (R Z7028 u6 6) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z892,Z3883,Z892,Z892⟩,⟨(R u27 Z1558 27),Z4654,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2388,(R (R Z6038 u6 6) u70 70),Z2388,Z2388⟩,⟨Z3155,Z7343,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3306,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4218,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u68 Z1857 68),Z5131,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2593,Z6622,Z2593,Z2593⟩⟩,⟨⟨Z507,Z3570,Z507,Z507⟩,⟨Z1351,Z4380,Z1351,Z1351⟩,⟨(R u101 Z2000 101),Z5327,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2834 120),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z724,Z3763,Z724,Z724⟩,⟨Z1501,Z4542,Z1501,Z1501⟩,⟨(R u108 Z2269 108),Z5508,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2954 57),Z7086,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z927,Z4072,Z927,Z927⟩,⟨(R u91 Z1596 91),Z4690,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2431,(R (R Z6070 u6 6) u70 70),Z2431,Z2431⟩,⟨Z3187,Z7531,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3382,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨Z1180,Z4256,Z1180,Z1180⟩,⟨(R u101 Z1889 101),Z5164,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2674 120),(R (R (R Z6897 u6 6) u52 52) u70 70),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3614,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),Z4426,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2126,Z5401,Z2126,Z2126⟩,⟨(R u120 Z2893 120),(R (R Z6984 u6 6) u70 70),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z772 u80 80),Z3818,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1518,Z4582,Z1518,Z1518⟩,⟨(R u101 Z2304 101),Z5576,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7148 u52 52),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z973 91),Z4116,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1656 u80 80),Z5041,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2466 108),(R (R Z6100 u6 6) u70 70),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3206,(R (R Z7593 u52 52) u85 85),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3260,Z7696,(R u65 Z21 65)⟩,⟨(R u68 Z1029 68),Z4156,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1759,Z5083,Z1759,Z1759⟩,⟨Z2560,(R Z6432 u85 85),Z2560,Z2560⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3449,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u8 Z1218 8),Z4302,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1911 37),Z5216,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 Z2729 101),(R (R Z6920 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z647,Z3691,Z647,Z647⟩,⟨(R u27 Z1401 27),Z4470,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2188,Z5457,Z2188,Z2188⟩,⟨(R u57 Z2916 57),(R (R Z7010 u6 6) u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z793 16),Z3864,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1543,Z4622,Z1543,Z1543⟩,⟨Z2367,Z5788,Z2367,Z2367⟩,⟨(R u57 Z3112 57),Z7263,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z3292 120),(R Z7804 u52 52),(R u1 Z45 1)⟩,⟨Z1100,Z4194,Z1100,Z1100⟩,⟨Z1819,Z5104,Z1819,Z1819⟩,⟨Z2581,Z6516,Z2581,Z2581⟩⟩,⟨⟨Z481,Z3525,Z481,Z481⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4346,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1972 37),Z5300,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2784,(R (R Z6953 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z683 16),Z3741,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1456,Z4514,Z1456,Z1456⟩,⟨(R u108 Z2257 108),Z5486,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2941 121),(R (R (R Z7032 u6 6) u52 52) u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z901,Z3891,Z901,Z901⟩,⟨(R u27 Z1565 27),Z4664,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2401,(R (R (R Z6050 u6 6) u70 70) u85 85),Z2401,Z2401⟩,⟨Z3169,(R Z7394 u52 52),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3313,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z4227,Z1148,Z1148⟩,⟨(R u108 Z1861 108),Z5137,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2615 u52 52),(R Z6698 u52 52),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z511,Z3577,Z511,Z511⟩,⟨Z1355,Z4394,Z1355,Z1355⟩,⟨(R u120 Z2045 120),Z5338,(R u120 Z2045 120),(R u120 Z2045 120)⟩,⟨(R u120 Z2839 120),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u16 Z729 16),Z3780,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1505,Z4550,Z1505,Z1505⟩,⟨(R u108 Z2273 108),Z5519,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2974 121),Z7109,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z932,Z4084,Z932,Z932⟩,⟨Z1621,Z4704,Z1621,Z1621⟩,⟨Z2435,(R (R Z6080 u6 6) u70 70),Z2435,Z2435⟩,⟨Z3194,Z7544,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3388,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1195 u85 85),Z4264,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1893 101),Z5173,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2680 120),(R (R Z6901 u6 6) u70 70),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3620,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1383 91),Z4434,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2139 u44 44),Z5421,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u120 Z2897 120),(R (R Z6989 u6 6) u70 70),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z776,Z3824,Z776,Z776⟩,⟨Z1527,Z4587,Z1527,Z1527⟩,⟨(R u101 Z2313 101),Z5616,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7178,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z982 91),Z4124,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5061,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2473 108),Z6130,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3210,Z7643,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3267,Z7739,(R u65 Z25 65)⟩,⟨(R u68 Z1035 68),Z4164,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1763,Z5088,Z1763,Z1763⟩,⟨(R Z2564 u52 52),Z6456,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3495,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1232,Z4310,Z1232,Z1232⟩,⟨(R u101 Z1934 101),Z5224,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2753,(R (R Z6924 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨Z665,Z3708,Z665,Z665⟩,⟨(R u91 Z1421 91),Z4480,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2195 u44 44),Z5463,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2929 57),(R (R Z7014 u6 6) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3874,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1547,Z4638,Z1547,Z1547⟩,⟨Z2374,Z5841,Z2374,Z2374⟩,⟨(R u121 Z3136 121),(R Z7283 u52 52),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3297,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z4202,Z1108,Z1108⟩,⟨(R u108 Z1846 108),Z5109,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2585,Z6540,Z2585,Z2585⟩⟩,⟨⟨Z485,Z3545,Z485,Z485⟩,⟨Z1319,Z4360,Z1319,Z1319⟩,⟨(R u101 Z1986 101),Z5315,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 Z2794 120),(R (R Z6957 u6 6) u70 70),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z703,Z3746,Z703,Z703⟩,⟨Z1476,Z4522,Z1476,Z1476⟩,⟨(R u108 Z2261 108),Z5492,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2946,(R Z7040 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z910,Z4052,Z910,Z910⟩,⟨(R u27 Z1572 27),Z4671,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2414,(R (R Z6055 u6 6) u70 70),Z2414,Z2414⟩,⟨Z3175,(R Z7495 u85 85),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3326,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1155,Z4234,Z1155,Z1155⟩,⟨(R u37 Z1875 37),Z5148,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2624,(R (R (R Z6888 u6 6) u70 70) u85 85),Z2624,Z2624⟩⟩,⟨⟨(R u27 Z531 27),Z3591,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1364 27),Z4404,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u57 Z2067 57),Z5362,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2858,(R (R Z6974 u6 6) u70 70),Z2858,Z2858⟩⟩,⟨⟨Z761,Z3789,Z761,Z761⟩,⟨Z1509,Z4562,Z1509,Z1509⟩,⟨(R u37 Z2278 37),Z5535,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2978 121),(R Z7114 u52 52),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z936,Z4094,Z936,Z936⟩,⟨Z1634,Z4726,Z1634,Z1634⟩,⟨(R u16 Z2444 16),(R (R (R Z6087 u6 6) u52 52) u70 70),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3198,(R Z7567 u85 85),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z300,Z3415,Z300,Z300⟩,⟨Z1199,Z4272,Z1199,Z1199⟩,⟨(R u101 Z1897 101),Z5180,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2687,(R (R Z6906 u6 6) u70 70),Z2687,Z2687⟩⟩,⟨⟨(R u68 Z605 68),Z3637,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1389 91),Z4442,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2144 108),Z5428,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u120 Z2901 120),(R (R Z6995 u6 6) u70 70),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u16 Z781 16),Z3835,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1531,Z4594,Z1531,Z1531⟩,⟨(R u101 Z2322 101),Z5735,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3074 u52 52),Z7205,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z1011 u52 52),Z4132,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5066,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2490 57),Z6194,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3225,Z7650,Z3225,Z3225⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3240,Z7664,(R u1 Z11 1)⟩,⟨Z1016,Z4142,Z1016,Z1016⟩,⟨Z1726,Z5073,Z1726,Z1726⟩,⟨(R u121 Z2529 121),Z6354,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z348 u72 72),Z3433,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1204 8),Z4284,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1903 101),Z5192,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2697,(R (R Z6912 u6 6) u70 70),Z2697,Z2697⟩⟩,⟨⟨Z630,Z3661,Z630,Z630⟩,⟨Z1394,Z4452,Z1394,Z1394⟩,⟨(R u108 Z2156 108),Z5436,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u120 Z2906 120),(R (R Z7000 u6 6) u70 70),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3854,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1536,Z4604,Z1536,Z1536⟩,⟨Z2346,Z5752,Z2346,Z2346⟩,⟨(R u108 Z3094 108),Z7238,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3276,Z7762,(R u65 Z30 65)⟩,⟨Z1066,Z4178,Z1066,Z1066⟩,⟨Z1786,Z5093,Z1786,Z1786⟩,⟨Z2571,Z6476,Z2571,Z2571⟩⟩,⟨⟨Z455,Z3514,Z455,Z455⟩,⟨(R u120 Z1242 120),Z4324,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u37 Z1959 37),Z5276,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2775 u56 56),(R (R Z6931 u6 6) u70 70),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z671,Z3716,Z671,Z671⟩,⟨(R u91 Z1426 91),Z4492,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2250 108),Z5473,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2934 121),(R (R Z7025 u6 6) u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z866 65),Z3880,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1552,Z4648,Z1552,Z1552⟩,⟨Z2380,(R (R Z6030 u6 6) u70 70),Z2380,Z2380⟩,⟨(R u121 Z3144 121),Z7338,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3303,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1139,Z4212,Z1139,Z1139⟩,⟨(R u68 Z1854 68),Z5120,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2590,Z6584,Z2590,Z2590⟩⟩,⟨⟨Z501,Z3566,Z501,Z501⟩,⟨Z1331,Z4372,Z1331,Z1331⟩,⟨(R u101 Z1997 101),Z5324,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2827 u56 56),(R (R (R Z6962 u6 6) u70 70) u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z3754,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R Z1498 u85 85),Z4532,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2266 108),Z5498,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2951 57),Z7067,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z922,Z4064,Z922,Z922⟩,⟨(R u91 Z1590 91),Z4684,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2428,(R (R Z6066 u6 6) u70 70),Z2428,Z2428⟩,⟨Z3182,Z7525,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3337,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1169,Z4248,Z1169,Z1169⟩,⟨(R u37 Z1883 37),Z5159,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2644,(R (R Z6893 u6 6) u70 70),Z2644,Z2644⟩⟩,⟨⟨(R u91 Z548 91),Z3602,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1374 27),Z4418,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u121 Z2109 121),Z5381,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2890 120),(R (R Z6980 u6 6) u70 70),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z768,Z3814,Z768,Z768⟩,⟨Z1515,Z4572,Z1515,Z1515⟩,⟨(R u37 Z2290 37),Z5557,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2998,Z7131,Z2998,Z2998⟩⟩,⟨⟨(R u91 Z967 91),Z4110,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1653 u80 80),Z4953,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u16 Z2455 16),(R (R Z6096 u6 6) u70 70),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3203,(R (R Z7584 u52 52) u85 85),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3257,Z7688,(R u1 Z18 1)⟩,⟨Z1026,Z4150,Z1026,Z1026⟩,⟨Z1736,Z5080,Z1736,Z1736⟩,⟨Z2548,(R Z6402 u85 85),Z2548,Z2548⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3445,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1212,Z4292,Z1212,Z1212⟩,⟨(R u37 Z1907 37),Z5213,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u37 Z2712 37),(R (R Z6916 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z642,Z3670,Z642,Z642⟩,⟨(R u27 Z1398 27),Z4464,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2168,Z5453,Z2168,Z2168⟩,⟨(R u120 Z2910 120),(R (R (R Z7005 u6 6) u52 52) u70 70),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u16 Z790 16),Z3861,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1540,Z4616,Z1540,Z1540⟩,⟨Z2353,Z5778,Z2353,Z2353⟩,⟨Z3105,Z7251,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3288 u56 56),(R Z7772 u52 52),(R u65 Z34 65)⟩,⟨Z1096,Z4186,Z1096,Z1096⟩,⟨Z1815,Z5100,Z1815,Z1815⟩,⟨Z2578,Z6486,Z2578,Z2578⟩⟩,⟨⟨Z475,Z3521,Z475,Z475⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4336,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1969 37),Z5295,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2780 120),(R (R Z6949 u6 6) u70 70),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z677,Z3722,Z677,Z677⟩,⟨(R u91 Z1430 91),Z4508,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2254 108),Z5480,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2938 121),(R (R Z7029 u6 6) u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z894,Z3885,Z894,Z894⟩,⟨(R u27 Z1559 27),Z4655,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2389,(R (R Z6040 u6 6) u70 70),Z2389,Z2389⟩,⟨Z3158,Z7348,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u120 Z3307 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4220,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u108 Z1858 108),Z5132,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2594,(R Z6676 u52 52),Z2594,Z2594⟩⟩,⟨⟨Z508,Z3572,Z508,Z508⟩,⟨Z1352,Z4384,Z1352,Z1352⟩,⟨Z2011,Z5332,Z2011,Z2011⟩,⟨(R u120 Z2836 120),(R (R (R (R Z6967 u6 6) u52 52) u70 70) u85 85),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u16 Z725 16),Z3773,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1502,Z4544,Z1502,Z1502⟩,⟨(R u108 Z2270 108),Z5509,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2955 57),(R Z7097 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z929,Z4076,Z929,Z929⟩,⟨(R u91 Z1597 91),Z4692,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2432,(R (R Z6071 u6 6) u70 70),Z2432,Z2432⟩,⟨Z3188,(R Z7535 u52 52),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3384,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨Z1182,Z4258,Z1182,Z1182⟩,⟨(R u101 Z1890 101),Z5165,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2677,(R (R Z6898 u6 6) u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u91 Z557 91),Z3615,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),Z4428,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2135,Z5402,Z2135,Z2135⟩,⟨(R u120 Z2894 120),(R (R Z6986 u6 6) u70 70),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z773 u80 80),Z3820,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1519,Z4584,Z1519,Z1519⟩,⟨(R u101 Z2307 101),Z5578,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7159 u52 52),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z977 91),Z4118,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1657 u80 80),Z5057,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u108 Z2467 108),(R Z6118 u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3207,(R Z7595 u85 85),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3262,Z7735,(R u65 Z22 65)⟩,⟨(R u68 Z1031 68),Z4158,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1760,Z5085,Z1760,Z1760⟩,⟨Z2561,(R (R Z6434 u52 52) u85 85),Z2561,Z2561⟩⟩,⟨⟨Z406,Z3471,Z406,Z406⟩,⟨(R Z1223 u56 56),Z4304,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z1913 37),Z5219,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2732 101),(R (R Z6921 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z648,Z3694,Z648,Z648⟩,⟨(R u27 Z1402 27),Z4472,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2191 u44 44),Z5458,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2917 57),(R (R Z7011 u6 6) u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z3866,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1544,Z4624,Z1544,Z1544⟩,⟨Z2368,Z5796,Z2368,Z2368⟩,⟨(R u57 Z3117 57),Z7266,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3293,Z7806,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1102,Z4196,Z1102,Z1102⟩,⟨(R (R Z1839 u44 44) u52 52),Z5106,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2582,(R Z6518 u52 52),Z2582,Z2582⟩⟩,⟨⟨Z482,Z3536,Z482,Z482⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4348,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1973 37),Z5301,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2790 120),(R (R Z6954 u6 6) u70 70),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u16 Z684 16),Z3742,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1467,Z4516,Z1467,Z1467⟩,⟨(R u108 Z2258 108),Z5487,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2942 121),(R (R (R Z7033 u6 6) u52 52) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z903,Z3930,Z903,Z903⟩,⟨(R u27 Z1566 27),Z4666,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2404,(R (R (R Z6052 u6 6) u70 70) u85 85),Z2404,Z2404⟩,⟨Z3172,(R Z7489 u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3317,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1150,Z4228,Z1150,Z1150⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5145,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R Z2616 u52 52),(R (R Z6884 u6 6) u70 70),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z512,Z3578,Z512,Z512⟩,⟨Z1356,Z4396,Z1356,Z1356⟩,⟨(R u120 Z2051 120),Z5339,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R u120 Z2840 120),(R (R Z6971 u6 6) u70 70),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u16 Z731 16),Z3783,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1506,Z4552,Z1506,Z1506⟩,⟨(R u108 Z2274 108),Z5521,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2975 121),Z7110,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z933,Z4088,Z933,Z933⟩,⟨(R u16 Z1622 16),Z4708,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2438,(R (R Z6084 u6 6) u70 70),Z2438,Z2438⟩,⟨Z3195,(R Z7553 u52 52),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3390,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1196 u85 85),Z4266,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1894 101),Z5175,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2684 120),(R (R Z6903 u6 6) u70 70),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u68 Z593 68),Z3632,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1384 91),Z4436,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2140 u44 44),Z5422,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u120 Z2898 120),(R (R Z6991 u6 6) u70 70),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u16 Z778 16),Z3825,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1528,Z4588,Z1528,Z1528⟩,⟨(R u101 Z2316 101),Z5671,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7182,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z985,Z4126,Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5063,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2478 108),(R Z6154 u52 52),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3211,Z7644,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3268,(R Z7744 u52 52),(R u65 Z26 65)⟩,⟨Z1037,Z4166,Z1037,Z1037⟩,⟨Z1765,Z5089,Z1765,Z1765⟩,⟨(R Z2565 u52 52),Z6458,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u1 Z424 1),Z3508,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u120 Z1234 120),Z4312,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z1936 101),Z5233,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2758,(R (R Z6926 u6 6) u70 70),Z2758,Z2758⟩⟩,⟨⟨Z666,Z3710,Z666,Z666⟩,⟨(R u91 Z1422 91),Z4484,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2197 108),Z5466,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2930 121),(R (R Z7015 u6 6) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z800 16),Z3875,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1548,Z4640,Z1548,Z1548⟩,⟨Z2376,Z5850,Z2376,Z2376⟩,⟨(R u121 Z3137 121),(R Z7287 u52 52),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u120 Z3298 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,Z4204,Z1113,Z1113⟩,⟨(R u68 Z1848 68),Z5110,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2586,(R Z6554 u52 52),Z2586,Z2586⟩⟩,⟨⟨Z488,Z3546,Z488,Z488⟩,⟨Z1324,Z4362,Z1324,Z1324⟩,⟨(R u101 Z1987 101),Z5316,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2796,(R (R Z6958 u6 6) u70 70),Z2796,Z2796⟩⟩,⟨⟨Z704,Z3747,Z704,Z704⟩,⟨Z1483,Z4524,Z1483,Z1483⟩,⟨(R u108 Z2262 108),Z5493,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2947 57),(R Z7049 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z911,Z4054,Z911,Z911⟩,⟨(R u91 Z1580 91),Z4672,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2415,(R (R Z6056 u6 6) u70 70),Z2415,Z2415⟩,⟨Z3178,Z7502,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3327,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1158,Z4236,Z1158,Z1158⟩,⟨(R u37 Z1876 37),Z5150,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2626,(R (R Z6889 u6 6) u70 70),Z2626,Z2626⟩⟩,⟨⟨Z534,Z3593,Z534,Z534⟩,⟨(R u27 Z1365 27),Z4410,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u57 Z2070 57),Z5366,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2886 120),(R (R Z6976 u6 6) u70 70),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z763,Z3792,Z763,Z763⟩,⟨Z1510,Z4563,Z1510,Z1510⟩,⟨(R u37 Z2281 37),Z5536,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2979 121),Z7118,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z941 27),Z4096,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1636,Z4728,Z1636,Z1636⟩,⟨(R u16 Z2445 16),(R (R (R Z6088 u6 6) u52 52) u70 70),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3199,(R Z7568 u85 85),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3417,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1200 u85 85),Z4276,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1898 101),Z5181,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2688,(R (R Z6907 u6 6) u70 70),Z2688,Z2688⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3639,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1390 91),Z4444,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2145 108),Z5429,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u120 Z2902 120),(R (R Z6996 u6 6) u70 70),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3837,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1532,Z4596,Z1532,Z1532⟩,⟨Z2329,Z5736,Z2329,Z2329⟩,⟨(R (R Z3076 u44 44) u52 52),Z7209,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z4134,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5067,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2493 57),Z6196,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3232,Z7652,Z3232,Z3232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3247,Z7673,(R u1 Z15 1)⟩,⟨(R u68 Z1018 68),Z4144,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1733,Z5074,Z1733,Z1733⟩,⟨Z2537,Z6362,Z2537,Z2537⟩⟩,⟨⟨(R Z349 u72 72),Z3437,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1206,Z4286,Z1206,Z1206⟩,⟨(R u101 Z1904 101),Z5193,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2700,(R (R (R Z6913 u6 6) u52 52) u70 70),Z2700,Z2700⟩⟩,⟨⟨Z634,Z3663,Z634,Z634⟩,⟨(R u27 Z1395 27),Z4458,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2157 108),Z5445,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u120 Z2907 120),(R (R Z7001 u6 6) u70 70),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u16 Z787 16),Z3858,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1537,Z4610,Z1537,Z1537⟩,⟨Z2348,Z5760,Z2348,Z2348⟩,⟨(R u108 Z3095 108),Z7242,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3277,(R Z7763 u52 52),(R u65 Z31 65)⟩,⟨Z1067,Z4180,Z1067,Z1067⟩,⟨Z1788,Z5095,Z1788,Z1788⟩,⟨Z2573,(R Z6478 u52 52),Z2573,Z2573⟩⟩,⟨⟨Z459,Z3515,Z459,Z459⟩,⟨(R u120 Z1245 120),Z4326,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u37 Z1960 37),Z5278,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2776 u56 56),(R (R (R Z6946 u6 6) u70 70) u85 85),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u16 Z672 16),Z3718,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1427 91),Z4502,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2251 108),Z5474,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2935 121),(R (R Z7026 u6 6) u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z878 u85 85),Z3881,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1553,Z4650,Z1553,Z1553⟩,⟨Z2381,(R (R Z6032 u6 6) u70 70),Z2381,Z2381⟩,⟨(R u121 Z3149 121),(R Z7339 u52 52),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u120 Z3304 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4214,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u108 Z1855 108),Z5128,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2591,(R Z6588 u52 52),Z2591,Z2591⟩⟩,⟨⟨Z504,Z3568,Z504,Z504⟩,⟨Z1344,Z4376,Z1344,Z1344⟩,⟨(R u101 Z1998 101),Z5325,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2829 u56 56),(R (R (R Z6963 u6 6) u70 70) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z3755,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R Z1499 u85 85),Z4534,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2267 108),Z5506,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2952 57),Z7083,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z924,Z4068,Z924,Z924⟩,⟨(R u91 Z1591 91),Z4686,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2429,(R (R Z6068 u6 6) u70 70),Z2429,Z2429⟩,⟨Z3183,(R Z7527 u52 52),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3339,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1170,Z4250,Z1170,Z1170⟩,⟨(R u37 Z1885 37),Z5162,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2645,(R (R Z6895 u6 6) u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u91 Z550 91),Z3604,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1377 27),Z4420,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2112,Z5383,Z2112,Z2112⟩,⟨(R u120 Z2891 120),(R (R Z6981 u6 6) u70 70),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z770,Z3816,Z770,Z770⟩,⟨Z1516,Z4578,Z1516,Z1516⟩,⟨(R u37 Z2291 37),Z5570,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7133 u52 52),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z970 91),Z4112,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1654,Z4963,Z1654,Z1654⟩,⟨(R u108 Z2462 108),(R (R Z6098 u6 6) u70 70),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3204,(R Z7588 u85 85),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3258,Z7691,(R u65 Z19 65)⟩,⟨(R u68 Z1027 68),Z4152,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1737,Z5081,Z1737,Z1737⟩,⟨Z2551,(R Z6410 u85 85),Z2551,Z2551⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3446,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1213 8),Z4294,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1908 37),Z5214,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u37 Z2714 37),(R (R Z6918 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z643,Z3689,Z643,Z643⟩,⟨(R u27 Z1399 27),Z4466,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2170,Z5454,Z2170,Z2170⟩,⟨(R u120 Z2911 120),(R (R Z7006 u6 6) u70 70),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z3862,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1541,Z4618,Z1541,Z1541⟩,⟨Z2354,Z5782,Z2354,Z2354⟩,⟨(R u57 Z3106 57),(R Z7253 u52 52),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3289 u56 56),Z7774,(R u1 Z43 1)⟩,⟨Z1097,Z4188,Z1097,Z1097⟩,⟨Z1817,Z5101,Z1817,Z1817⟩,⟨Z2579,Z6493,Z2579,Z2579⟩⟩,⟨⟨Z478,Z3522,Z478,Z478⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4342,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1970 37),Z5296,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2781 120),(R (R Z6950 u6 6) u70 70),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z678,Z3724,Z678,Z678⟩,⟨Z1447,Z4510,Z1447,Z1447⟩,⟨(R u108 Z2255 108),Z5481,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2939 121),(R (R Z7030 u6 6) u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z896,Z3886,Z896,Z896⟩,⟨(R u27 Z1560 27),Z4656,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2392,(R (R Z6046 u6 6) u70 70),Z2392,Z2392⟩,⟨Z3160,Z7356,Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u120 Z3308 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4222,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5135,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2606,(R Z6690 u52 52),Z2606,Z2606⟩⟩,⟨⟨Z509,Z3574,Z509,Z509⟩,⟨Z1353,Z4388,Z1353,Z1353⟩,⟨(R u8 Z2029 8),Z5333,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u120 Z2837 120),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u16 Z726 16),Z3775,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1503,Z4546,Z1503,Z1503⟩,⟨(R u108 Z2271 108),Z5510,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2956 57),(R (R Z7103 u52 52) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z930,Z4078,Z930,Z930⟩,⟨(R u91 Z1598 91),Z4698,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2433,(R (R Z6072 u6 6) u70 70),Z2433,Z2433⟩,⟨Z3192,Z7540,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z194,Z3385,Z194,Z194⟩,⟨Z1184,Z4260,Z1184,Z1184⟩,⟨(R u101 Z1891 101),Z5171,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2678 120),(R (R Z6899 u6 6) u70 70),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z565,Z3616,Z565,Z565⟩,⟨(R u91 Z1381 91),Z4430,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2137,Z5415,Z2137,Z2137⟩,⟨(R u120 Z2895 120),(R (R Z6987 u6 6) u70 70),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z774 u80 80),Z3822,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1524,Z4585,Z1524,Z1524⟩,⟨(R u101 Z2310 101),Z5579,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7163 u52 52),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z979 91),Z4120,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1658 u80 80),Z5058,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2469,Z6121,Z2469,Z2469⟩,⟨Z3208,(R (R Z7601 u52 52) u85 85),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3264,(R Z7737 u52 52),(R u65 Z23 65)⟩,⟨(R u68 Z1032 68),Z4160,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1761,Z5086,Z1761,Z1761⟩,⟨(R Z2562 u52 52),(R Z6442 u85 85),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3475,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1229,Z4306,Z1229,Z1229⟩,⟨(R u101 Z1932 101),Z5220,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u101 Z2734 101),(R (R Z6922 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z656,Z3696,Z656,Z656⟩,⟨(R u27 Z1403 27),Z4476,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2193 u44 44),Z5461,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2924 57),(R (R (R Z7012 u6 6) u52 52) u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3868,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1545,Z4626,Z1545,Z1545⟩,⟨Z2369,Z5805,Z2369,Z2369⟩,⟨(R u57 Z3118 57),Z7278,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3294,Z7810,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1104,Z4198,Z1104,Z1104⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),Z5107,(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨Z2583,Z6536,Z2583,Z2583⟩⟩,⟨⟨Z483,Z3539,Z483,Z483⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4352,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z1974 37),Z5302,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2792 120),(R (R (R Z6955 u6 6) u52 52) u70 70),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u16 Z687 16),Z3743,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1469,Z4518,Z1469,Z1469⟩,⟨(R u108 Z2259 108),Z5488,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2943 121),(R (R Z7034 u6 6) u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z906,Z3951,Z906,Z906⟩,⟨(R u27 Z1570 27),Z4668,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2406,(R (R Z6053 u6 6) u70 70),Z2406,Z2406⟩,⟨Z3173,(R Z7490 u85 85),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3321,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1151,Z4230,Z1151,Z1151⟩,⟨(R u68 Z1863 68),Z5146,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2618 u52 52),(R (R Z6885 u6 6) u70 70),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3579,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1357,Z4398,Z1357,Z1357⟩,⟨(R u120 Z2054 120),Z5341,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2841 120),(R (R Z6972 u6 6) u70 70),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u16 Z733 16),Z3784,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1507,Z4556,Z1507,Z1507⟩,⟨(R u108 Z2275 108),Z5529,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2976 121),Z7112,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z934,Z4090,Z934,Z934⟩,⟨(R u16 Z1626 16),Z4722,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u16 Z2439 16),(R (R (R Z6085 u6 6) u52 52) u70 70),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3196,(R Z7557 u52 52),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3412,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1197 u85 85),Z4268,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1895 101),Z5176,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2685 120),(R (R (R Z6904 u6 6) u70 70) u85 85),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3633,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1387 91),Z4438,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2141 u44 44),Z5424,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u120 Z2899 120),(R (R Z6992 u6 6) u70 70),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z3830,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1529,Z4590,Z1529,Z1529⟩,⟨(R u101 Z2317 101),Z5716,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,(R Z7184 u52 52),Z3052,Z3052⟩⟩,⟨⟨Z989,Z4128,Z989,Z989⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5064,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2485 u80 80),Z6158,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3214,Z7646,Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3270,(R Z7755 u52 52),(R u65 Z27 65)⟩,⟨Z1044,Z4168,Z1044,Z1044⟩,⟨Z1771,Z5090,Z1771,Z1771⟩,⟨(R Z2567 u52 52),Z6460,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3509,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 Z1236 120),Z4316,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 Z1937 101),Z5261,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2770,(R (R (R Z6928 u6 6) u52 52) u70 70),Z2770,Z2770⟩⟩,⟨⟨Z668,Z3712,Z668,Z668⟩,⟨(R u91 Z1423 91),Z4486,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2201 108),Z5470,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2931 121),(R (R Z7022 u6 6) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z830,Z3876,Z830,Z830⟩,⟨Z1549,Z4642,Z1549,Z1549⟩,⟨Z2377,Z5851,Z2377,Z2377⟩,⟨(R u121 Z3138 121),(R Z7288 u52 52),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z3299 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1132,Z4206,Z1132,Z1132⟩,⟨(R u68 Z1851 68),Z5112,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2587,(R Z6556 u52 52),Z2587,Z2587⟩⟩,⟨⟨Z497,Z3551,Z497,Z497⟩,⟨Z1327,Z4364,Z1327,Z1327⟩,⟨(R u101 Z1988 101),Z5318,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2804,(R (R (R Z6959 u6 6) u70 70) u85 85),Z2804,Z2804⟩⟩,⟨⟨Z707,Z3749,Z707,Z707⟩,⟨(R Z1494 u85 85),Z4526,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2263 108),Z5494,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2948 57),Z7056,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z914,Z4056,Z914,Z914⟩,⟨(R u91 Z1584 91),Z4674,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2418,(R (R Z6058 u6 6) u70 70),Z2418,Z2418⟩,⟨Z3179,Z7503,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3331,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1161,Z4242,Z1161,Z1161⟩,⟨(R u37 Z1879 37),Z5155,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2630,(R (R Z6890 u6 6) u70 70),Z2630,Z2630⟩⟩,⟨⟨(R u91 Z541 91),Z3594,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1368 27),Z4412,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u121 Z2093 121),Z5370,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2887 120),(R (R Z6977 u6 6) u70 70),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z764,Z3810,Z764,Z764⟩,⟨Z1511,Z4564,Z1511,Z1511⟩,⟨(R u37 Z2284 37),Z5540,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2980 121),Z7123,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4098,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,Z4730,Z1641,Z1641⟩,⟨Z2449,(R (R Z6090 u6 6) u70 70),Z2449,Z2449⟩,⟨Z3200,(R Z7573 u85 85),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z326,Z3420,Z326,Z326⟩,⟨Z1201,Z4278,Z1201,Z1201⟩,⟨(R u101 Z1899 101),Z5182,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2690 120),(R (R Z6908 u6 6) u70 70),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3642,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1391 91),Z4446,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2147 108),Z5430,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u120 Z2903 120),(R (R (R Z6997 u6 6) u52 52) u70 70),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u16 Z783 16),Z3839,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1533,Z4598,Z1533,Z1533⟩,⟨Z2341,Z5737,Z2341,Z2341⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7211 u52 52),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4136,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5070,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2511,Z6246,Z2511,Z2511⟩,⟨Z3233,Z7657,Z3233,Z3233⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34391 ok34391)
