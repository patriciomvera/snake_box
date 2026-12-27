import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s33736 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116061638510497148659695712) (lf 155653) (lf 155653)) (node (lf 15772115119) (lf 131948912074796) (lf 15772115119) (lf 15772115119)) (node (lf 99740291233317385855844362) (lf 9372026958916594040896) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 136905372803301) (lf 129753110380576) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 270351) (lf 3440927) (lf 270351) (lf 270351)) (node (lf 483379) (lf 1117009268907638868) (lf 483379) (lf 483379)) (node (lf 1108007568553951430) (lf 1112485875721568288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203907735783) (lf 13288128580) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805797013) (lf 3408215) (lf 10805797013) (lf 10805797013)) (node (lf 16845873339) (lf 9150593950447406153752) (lf 16845873339) (lf 16845873339)) (node (lf 69825498701855) (lf 792710504794947596) (lf 69825498701855) (lf 69825498701855)) (lf 8389599349)) (node (node (lf 123705863954585) (lf 3383707) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557105825) (lf 9298275998224501112872) (lf 106115557105825) (lf 106115557105825)) (node (lf 107598678058756990325784612) (lf 87970862596116) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 114852675792889672658419772))) (node (node (node (lf 1597587) (lf 141304224555201) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 878307492533633076) (lf 1433647) (lf 1433647)) (node (lf 7315628109) (lf 8855464086054305038408) (lf 7315628109) (lf 7315628109)) (node (lf 1925227) (lf 990882084149559332) (lf 1925227) (lf 1925227))) (node (node (lf 10182981044251920580612) (lf 3473717) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 1144037463741677664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 12617932860) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129856946225) (lf 1062977062656868420) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12684796045) (lf 3375457) (lf 12684796045) (lf 12684796045)) (node (lf 106115557187765) (lf 837761893560320040) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 130851279847436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 16980549813)) (node (node (lf 29140078370853) (lf 1026927927625547800) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 1026930672914726956) (lf 680003) (lf 680003)) (node (lf 61029942616163) (lf 999880487445495828) (lf 61029942616163) (lf 61029942616163)) (lf 141304224522429))) (node (node (node (lf 90169886736517) (lf 3514795) (lf 90169886736517) (lf 90169886736517)) (node (lf 16040452239) (lf 1026927929907249210) (lf 16040452239) (lf 16040452239)) (node (lf 16040845519) (lf 9150621006130030886998) (lf 16040845519) (lf 16040845519)) (node (lf 68727060930661) (lf 891809487940780080) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671562903) (lf 3309885) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 1144052856904466556) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 1112519963132674118) (lf 14832853203) (lf 14832853203)) (node (lf 141303419347177) (lf 15570108504) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88521357615247) (lf 3244397) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341807) (lf 7084387486198430908456) (lf 4228341807) (lf 4228341807)) (node (lf 12987084341976450662432) (lf 738668410120208398) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 113643749955258445950943288)) (node (node (lf 1026919682161262724) (lf 1080971123556745246) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023060679) (lf 1135032458745249836) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 96767358402586) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 115457138711704186634616894))) (node (node (node (lf 122891) (lf 3178773) (lf 122891) (lf 122891)) (node (lf 7583703085) (lf 954873085252239432) (lf 7583703085) (lf 7583703085)) (node (lf 102762974708232082422267924) (lf 1112479277309526028) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1135039063399416036) (lf 1062946276331159600) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 828750302635278484) (lf 3227975) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526453) (lf 8264952076524132401176) (lf 12953526453) (lf 12953526453)) (node (lf 12839492372788973043788) (lf 1112519964609069148) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 111830139851395718072385586) (lf 130857722298476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8191210140627843072142) (lf 3252619) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 9371846801737359360040) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 9530179598) (lf 15772459235) (lf 15772459235)) (lf 16980599003)) (node (node (lf 7046766629) (lf 1026927928699289640) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 9371954894725486215220) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 792721499911225376) (lf 66528037642313) (lf 66528037642313)) (lf 70927023808625)))) (node (node (node (node (lf 286739) (lf 141304359002337) (lf 286739) (lf 286739)) (node (lf 15704998050) (lf 139651063988268) (lf 15704998050) (lf 15704998050)) (node (lf 1925325) (lf 8412670170690432434248) (lf 1925325) (lf 1925325)) (node (lf 136904835899561) (lf 1062937480238137376) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 401421) (lf 3309861) (lf 401421) (lf 401421)) (node (lf 1466515) (lf 1026938375871692886) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 1112511164489383968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 131407411994799) (lf 1062958370958917700) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094669) (lf 3211609) (lf 10403094669) (lf 10403094669)) (node (lf 1548349) (lf 6862945487022662680606) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424395685918) (lf 103363488743436) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 8389566565)) (node (node (lf 15101075617) (lf 3539327) (lf 15101075617) (lf 15101075617)) (node (lf 141300197695665) (lf 864790088797028396) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497681061) (lf 8707601874500905631764) (lf 130307497681061) (lf 130307497681061)) (lf 114852675792886373586534460))) (node (node (node (lf 172037) (lf 141303419248833) (lf 172037) (lf 172037)) (node (lf 11142328850567594819598) (lf 1008913530995081268) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832738445) (lf 9371981927318366765128) (lf 14832738445) (lf 14832738445)) (node (lf 15906726115) (lf 11006574628) (lf 15906726115) (lf 15906726115))) (node (node (lf 10182981059645284720644) (lf 3408183) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 466967) (lf 1135032463510175844) (lf 466967) (lf 466967)) (node (lf 66526426865689) (lf 135802974158916) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926084186217) (lf 120959567364166) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 846764701211852940) (lf 3539297) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 139100906021045) (lf 1026913080728453160) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 81373390077966) (lf 1843297) (lf 1843297)) (lf 9298276040562678857908)) (node (node (lf 88255274414894044227608610) (lf 1135014318682636312) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042054213) (lf 1144024264971190316) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 122055723565076) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 139104127525053))) (node (node (node (lf 4764852231) (lf 3211529) (lf 4764852231) (lf 4764852231)) (node (lf 1450033) (lf 1135014320964337722) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 9372026976508780085344) (lf 14430150867) (lf 14430150867)) (node (lf 68726792429613) (lf 1044931877553078320) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429708439) (lf 3440961) (lf 14429708439) (lf 14429708439)) (node (lf 2023575) (lf 6641584554839210524696) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 14899634270) (lf 16846151899) (lf 16846151899)) (node (lf 1153054011731837160) (lf 122060555403356) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 122606352326799) (lf 3211631) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341871) (lf 9150422822457658785832) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490593) (lf 96766553096206) (lf 141302345490593) (lf 141302345490593)) (lf 1153058410315284712)) (node (node (lf 6912548903) (lf 107213658357800) (lf 6912548903) (lf 6912548903)) (node (lf 8486466154191170060422) (lf 9150422825756193669166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498697) (lf 10335485978) (lf 57731273498697) (lf 57731273498697)) (lf 141304358756543))) (node (node (node (lf 13691363460) (lf 3293461) (lf 13691363460) (lf 13691363460)) (node (lf 7583834161) (lf 1035937878545055816) (lf 7583834161) (lf 7583834161)) (node (lf 134155184283858) (lf 9396215820) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135039063399366860) (lf 103359999148092) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 101165808427158) (lf 3162443) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953526441) (lf 7896107267041817853976) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 81373255860236) (lf 139103322218709) (lf 139103322218709)) (lf 2007251)) (node (node (lf 53328528793625) (lf 3449251) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862469153) (lf 9150539916047970631720) (lf 70922862469153) (lf 70922862469153)) (node (lf 8634112179769926238370) (lf 129751902421006) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 17114816699)) (node (node (lf 128104447402149) (lf 1135014319756378152) (lf 128104447402149) (lf 128104447402149)) (node (lf 15570903238) (lf 9371846811632964010042) (lf 15570903238) (lf 15570903238)) (node (lf 108807751456828358694338600) (lf 8707655924293503942688) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 70927023743041)))) (node (node (node (node (lf 1106053) (lf 141304358904033) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 954870335063883822) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794243) (lf 8265105225299742343240) (lf 1794243) (lf 1794243)) (node (lf 132506789159081) (lf 792723700276658212) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 1135024766928781398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603545) (lf 12013830180) (lf 48934106603545) (lf 48934106603545)) (node (lf 9372026984762366017710) (lf 15570108484) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14832328845) (lf 3277149) (lf 14832328845) (lf 14832328845)) (node (lf 33539064504365) (lf 1008893184392396830) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862863) (lf 1044912086343778316) (lf 140202833862863) (lf 140202833862863)) (lf 7852564533)) (node (node (lf 11208532131) (lf 107212584615960) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 1135006070465789996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134706081079461) (lf 792714904183635988) (lf 134706081079461) (lf 134706081079461)) (lf 139105067180253))) (node (node (node (lf 2483134469) (lf 9482770506746634698944) (lf 2483134469) (lf 2483134469)) (node (lf 16040468655) (lf 1116999922052169780) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 9372062992111659581512) (lf 7449731143) (lf 7449731143)) (node (lf 1958123) (lf 129753378816036) (lf 1958123) (lf 1958123))) (node (node (lf 14295441557) (lf 3522871) (lf 14295441557) (lf 14295441557)) (node (lf 1564857) (lf 1135033563021803622) (lf 1564857) (lf 1564857)) (node (lf 66526426767385) (lf 2023492) (lf 66526426767385) (lf 66526426767385)) (node (lf 13577380161132323209264) (lf 130855172161606) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 990895282853150860) (lf 3457381) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 16980123837) (lf 6862999535715749363752) (lf 16980123837) (lf 16980123837)) (node (lf 70925010329689) (lf 84671925010446) (lf 70925010329689) (lf 70925010329689)) (lf 974935)) (node (node (lf 88255274414894044227608580) (lf 878300893987373086) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926681079912863791333380) (lf 1135023662652096556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 140747421515796) (lf 131407277777063) (lf 131407277777063)) (lf 9445872513899808129212))) (node (node (node (lf 13355901063) (lf 3178765) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 963877535526600768) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 110016824881924623630434348) (lf 11811881008) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 2214797333) (lf 3178821) (lf 2214797333) (lf 2214797333)) (node (lf 3825639465) (lf 7822176175558769311768) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 15839158380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153054011731804336) (lf 140752253354076) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 105014032031887) (lf 3375473) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 7822284270745919422504) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564941984) (lf 8560136005003482988558) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1153058410315186360)) (node (node (lf 11745419427) (lf 864783491727163403) (lf 11745419427) (lf 11745419427)) (node (lf 57729259987013) (lf 7084387492795500675124) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 129752707727386) (lf 66527500755017) (lf 66527500755017)) (lf 9445881521099733975230))) (node (node (node (lf 95668115988614) (lf 3424537) (lf 95668115988614) (lf 95668115988614)) (node (lf 132504104607913) (lf 1144024264971190283) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098999269653364884) (lf 12013649934) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826572574823) (lf 108864268189756) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10404369013426501148682) (lf 3293515) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16711622825) (lf 9150485864056349065240) (lf 16711622825) (lf 16711622825)) (node (lf 14832804045) (lf 7305631306099873546252) (lf 14832804045) (lf 14832804045)) (lf 2056419)) (node (node (lf 4362346521) (lf 3187075) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288176160) (lf 9150593959243499175976) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 59930430971941) (lf 999877188910776334) (lf 59930430971941) (lf 59930430971941)) (lf 70926889607277)) (node (node (lf 128105521160357) (lf 107214866432044) (lf 128105521160357) (lf 128105521160357)) (node (lf 745549) (lf 8412616123096857378880) (lf 745549) (lf 745549)) (node (lf 128108608659657) (lf 87966836359200) (lf 128108608659657) (lf 128108608659657)) (lf 70926889590849)))) (node (node (node (node (lf 1204359) (lf 141304224751841) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 1116999921649516590) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 8412724213885960978504) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 103365099356196) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161240211) (lf 3457327) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 1080987068958376032) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882121) (lf 12013928496) (lf 66526426882121) (lf 66526426882121)) (node (lf 9372022478413690945710) (lf 120952453791812) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14832378005) (lf 3211615) (lf 14832378005) (lf 14832378005)) (node (lf 68723839311925) (lf 8412616104405159706654) (lf 68723839311925) (lf 68723839311925)) (node (lf 122609976598687) (lf 120955675049996) (lf 122609976598687) (lf 122609976598687)) (lf 16712114389)) (node (node (lf 1351717) (lf 900827138058944536) (lf 1351717) (lf 1351717)) (node (lf 9445602263833815416992) (lf 900825483422728236) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099005867797004452) (lf 891794094777991188) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304224719069))) (node (node (node (lf 4630814725) (lf 3227907) (lf 4630814725) (lf 4630814725)) (node (lf 131404458762415) (lf 900827140340645946) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731087) (lf 9150593983432754987092) (lf 7449731087) (lf 7449731087)) (node (lf 62129722712165) (lf 1071946878650351652) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1237015) (lf 3506491) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 1135039060579942512) (lf 1564851) (lf 1564851)) (node (lf 6376087635) (lf 129754385449028) (lf 6376087635) (lf 6376087635)) (node (lf 132507192107185) (lf 1071965570348023878) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 52229017165839) (lf 3457383) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592315) (lf 8412526037910170271784) (lf 4362592315) (lf 4362592315)) (node (lf 53332555800609) (lf 720654011610693646) (lf 53332555800609) (lf 53332555800609)) (lf 2023639)) (node (node (lf 810740302977712260) (lf 963877533244899358) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 56630687899719) (lf 1144037459110920236) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 87971265249306) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 70927023726687))) (node (node (node (lf 598057) (lf 3326221) (lf 598057) (lf 598057)) (node (lf 7583703087) (lf 1080971125838446656) (lf 7583703087) (lf 7583703087)) (node (lf 51132995510293) (lf 9372081028500401651824) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127639781) (lf 129754184122416) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5973155865) (lf 3293509) (lf 5973155865) (lf 5973155865)) (node (lf 4362543129) (lf 1134990677302935576) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726983244) (lf 17181892736) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 958547) (lf 140752387571806) (lf 958547) (lf 958547))) (node (node (lf 7010483411371519295630) (lf 3539313) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 9371810772940340330536) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 1044913185855406094) (lf 6913040483) (lf 6913040483)) (lf 8389615675)) (node (node (lf 8486285992611741450374) (lf 954855485616971816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 9298023803242437673012) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 6493992592248802672672) (lf 62129454227497) (lf 62129454227497)) (lf 70927023841401))) (node (node (node (lf 927837191354310790) (lf 3195163) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131954281685166) (lf 1008922877850550356) (lf 131954281685166) (lf 131954281685166)) (node (lf 103367511432038939215151126) (lf 12013748250) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438291503) (lf 127555966140476) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12550627475) (lf 3473749) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 9150539907251877609496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701915) (lf 738667309266403340) (lf 69825498701915) (lf 69825498701915)) (lf 1859763)) (node (node (lf 10805829785) (lf 3416479) (lf 10805829785) (lf 10805829785)) (node (lf 106115691323553) (lf 8855464068462118993960) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162274341) (lf 9445777878926756741134) (lf 59930162274341) (lf 59930162274341)) (lf 70926889361469)) (node (node (lf 1044931881915957412) (lf 117660831105068) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 876623) (lf 9298167925027583557696) (lf 876623) (lf 876623)) (node (lf 132506789404841) (lf 10738139168) (lf 132506789404841) (lf 132506789404841)) (lf 70926621089889))))) (node (node (node (node (node (lf 286725) (lf 116061638510497148122693696) (lf 286725) (lf 286725)) (node (lf 12483674274) (lf 131954482479148) (lf 12483674274) (lf 12483674274)) (node (lf 1695949) (lf 9298276011418640646208) (lf 1695949) (lf 1695949)) (node (lf 132506789388489) (lf 130852622024736) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 401423) (lf 3473695) (lf 401423) (lf 401423)) (node (lf 1482931) (lf 1135023667417153620) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951382) (lf 12013797408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507192058031) (lf 108857557303364) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805797005) (lf 3424599) (lf 10805797005) (lf 10805797005)) (node (lf 12819325083) (lf 9298167903037351002136) (lf 12819325083) (lf 12819325083)) (node (lf 69825364418591) (lf 96766418878476) (lf 69825364418591) (lf 69825364418591)) (lf 8121131109)) (node (node (lf 123708011454623) (lf 3408255) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197728433) (lf 9372080988917983051816) (lf 141300197728433) (lf 141300197728433)) (node (lf 107598678076773038304034852) (lf 738671707312914452) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 114852675792889672658288700))) (node (node (node (lf 1597603) (lf 141303956250849) (lf 1597603) (lf 1597603)) (node (lf 61026184060943) (lf 900827139937992756) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241755149) (lf 9150611991234194735176) (lf 6241755149) (lf 6241755149)) (node (lf 7449976939) (lf 1062939679261229092) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645284720658) (lf 3506485) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 9002857884217955877012) (lf 1035953271707844708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 16577429564) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926084202601) (lf 1153049056546455620) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14832279693) (lf 3440993) (lf 14832279693) (lf 14832279693)) (node (lf 12953559227) (lf 864783491727196200) (lf 12953559227) (lf 12953559227)) (node (lf 9371954918371161129118) (lf 140746884644876) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 16443547861)) (node (node (lf 55528357437477) (lf 1035935126880305176) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 1035937872303685676) (lf 1630403) (lf 1630403)) (node (lf 57731273482279) (lf 108861583835156) (lf 57731273482279) (lf 57731273482279)) (lf 139104664527069))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 1035935129162006586) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972559) (lf 9371981940512506298464) (lf 14966972559) (lf 14966972559)) (node (lf 62129722662957) (lf 11811717168) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429659287) (lf 3350935) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 6198817661073102192664) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 1466456) (lf 16846135515) (lf 16846135515)) (node (lf 132507057856689) (lf 15838576728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 122606352326811) (lf 3260781) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341791) (lf 7379535391378320605224) (lf 4228341791) (lf 4228341791)) (node (lf 12987084341976316444704) (lf 8117306060842591354894) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 113643749955258445950812216)) (node (node (lf 1026919682362613892) (lf 1116999920575774750) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489772093634) (lf 1117024657037197356) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 103364428267546) (lf 1908841) (lf 1908841)) (lf 141304358985951))) (node (node (node (lf 221195) (lf 3195157) (lf 221195) (lf 221195)) (node (lf 4362477609) (lf 963880284506996808) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726246480931749908) (lf 98415686483980) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080994218402152652) (lf 8781695110963702595632) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 87971199107220) (lf 3260743) (lf 87971199107220) (lf 87971199107220)) (node (lf 12416622761) (lf 7379562404179991855128) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441812044) (lf 1112519965414375528) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 2023669) (lf 140753461313646) (lf 2023669) (lf 2023669))) (node (node (lf 1318945) (lf 3375481) (lf 1318945) (lf 1318945)) (node (lf 35738221944865) (lf 7896161319033439420456) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789603) (lf 120955809267726) (lf 15369789603) (lf 15369789603)) (lf 16980598971)) (node (node (lf 7046832169) (lf 1035935127954047016) (lf 7046832169) (lf 7046832169)) (node (lf 15570903238) (lf 9372026952319524274228) (lf 15570903238) (lf 15570903238)) (node (lf 66528037642281) (lf 96767761055776) (lf 66528037642281) (lf 66528037642281)) (lf 70927023808609)))) (node (node (node (node (lf 548883) (lf 141304359002305) (lf 548883) (lf 548883)) (node (lf 128655344124066) (lf 878300895061114926) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695939) (lf 8486457146985404858440) (lf 1695939) (lf 1695939)) (node (lf 128108474212521) (lf 6936768495413189017636) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3288604685) (lf 3326245) (lf 3288604685) (lf 3288604685)) (node (lf 1482805) (lf 1035945575126450262) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 98417297096740) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203773485231) (lf 720964) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12684845205) (lf 3178845) (lf 12684845205) (lf 12684845205)) (node (lf 35738222026805) (lf 7084306415907579953182) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862875) (lf 891789696731480076) (lf 140202833862875) (lf 140202833862875)) (lf 8389566549)) (node (node (lf 123708011454617) (lf 3211649) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 954862082686615596) (lf 141300197695649) (lf 141300197695649)) (node (lf 134706081112293) (lf 8781388850795878055956) (lf 134706081112293) (lf 134706081112293)) (lf 141304224768237))) (node (node (node (lf 303109) (lf 9482770506747171700960) (lf 303109) (lf 303109)) (node (lf 11879702695) (lf 1026927929504596020) (lf 11879702695) (lf 11879702695)) (node (lf 15906480269) (lf 9150666034429723279432) (lf 15906480269) (lf 15906480269)) (node (lf 1941739) (lf 120957285662756) (lf 1941739) (lf 1941739))) (node (node (lf 10268876947) (lf 3424567) (lf 10268876947) (lf 10268876947)) (node (lf 516119) (lf 1144039662764933220) (lf 516119) (lf 516119)) (node (lf 66526963769417) (lf 557107) (lf 66526963769417) (lf 66526963769417)) (node (lf 62129722695729) (lf 122059079008326) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 990895282853200020) (lf 3375461) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16980091067) (lf 1116985074618040360) (lf 16980091067) (lf 16980091067)) (node (lf 53332690051161) (lf 8117234003248553295886) (lf 53332690051161) (lf 53332690051161)) (lf 991351)) (node (node (lf 88255274378863047984037892) (lf 1144021517937393688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 1008922871206674476) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 127553281785876) (lf 131407277777123) (lf 131407277777123)) (lf 9445872513900345131228))) (node (node (node (lf 10134610055) (lf 3227913) (lf 10134610055) (lf 10134610055)) (node (lf 26941189365801) (lf 1144021520219095098) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698602707) (lf 9298276029010826690656) (lf 14698602707) (lf 14698602707)) (node (lf 110016824881924623630630988) (lf 1062946276330995760) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14429642887) (lf 3473729) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 6862945483724127797272) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 16577708126) (lf 14967070875) (lf 14967070875)) (node (lf 9445818464107210014896) (lf 127558113624156) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 122608365609119) (lf 3260783) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341855) (lf 9297996775047603634216) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474209) (lf 8191147080333092323342) (lf 141302345474209) (lf 141302345474209)) (lf 9445854497302812360888)) (node (node (lf 6912598055) (lf 878297596123529256) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 8412616113201252728878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 120956614574106) (lf 57731273498665) (lf 57731273498665)) (lf 140204578824383))) (node (node (node (lf 1171471) (lf 3326229) (lf 1171471) (lf 1171471)) (node (lf 106114751783081) (lf 1080973874818842696) (lf 106114751783081) (lf 106114751783081)) (node (lf 120960574963860) (lf 16577036300) (lf 120960574963860) (lf 120960574963860)) (node (lf 1957999) (lf 1044938474622844988) (lf 1957999) (lf 1957999))) (node (node (lf 101165808427156) (lf 3195211) (lf 101165808427156) (lf 101165808427156)) (node (lf 12953526425) (lf 8265042148516679974936) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 84671790792716) (lf 15101305045) (lf 15101305045)) (lf 2007219)) (node (node (lf 4362346527) (lf 3473785) (lf 4362346527) (lf 4362346527)) (node (lf 96716463925156082222497824) (lf 9371900844932887904296) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 130851414065166) (lf 1876069) (lf 1876069)) (lf 16846119099)) (node (node (lf 128104984289447) (lf 1144021519011135528) (lf 128104984289447) (lf 128104984289447)) (node (lf 15570903238) (lf 9371954898024021098554) (lf 15570903238) (lf 15570903238)) (node (lf 108807751488355205353373736) (lf 846764695439769632) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 70927023611969)))) (node (node (node (node (lf 1204357) (lf 141304358904001) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 1008913530592428078) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925315) (lf 8412679177889687191624) (lf 1925315) (lf 1925315)) (node (lf 136904835670185) (lf 8117360116132747804708) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10134659219) (lf 3522857) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 1144031966183538774) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287348809) (lf 16577232932) (lf 53332287348809) (lf 53332287348809)) (node (lf 8855513644349823500462) (lf 15838576708) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14832607387) (lf 3293533) (lf 14832607387) (lf 14832607387)) (node (lf 68723570860085) (lf 1026907583170314270) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 1062926485121695756) (lf 140202833862815) (lf 140202833862815)) (lf 7852433461)) (node (node (lf 1351843) (lf 878297595049787416) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595545760) (lf 864793387331960876) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099008067021611234) (lf 8117360107336654782484) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 139105067180221))) (node (node (node (lf 4630618117) (lf 9482770504547611443392) (lf 4630618117) (lf 4630618117)) (node (lf 97318524477583) (lf 1135014320561684532) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302181903) (lf 9372081006510169096264) (lf 5302181903) (lf 5302181903)) (node (lf 1925347) (lf 130852890460196) (lf 1925347) (lf 1925347))) (node (node (lf 117110136316053) (lf 3359035) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515687) (lf 1144040762276560998) (lf 1515687) (lf 1515687)) (node (lf 103971162662587912732344344) (lf 12013207620) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13577380161132188991536) (lf 140750776959046) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1302559) (lf 3539301) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 7084360464600666636328) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018337) (lf 693632413846421518) (lf 53332690018337) (lf 53332690018337)) (lf 2040055)) (node (node (lf 125905424130211) (lf 878307491057238046) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926681115941660810297348) (lf 1080987063388209196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 990873288056700948) (lf 128108608413863) (lf 128108608413863)) (lf 9335178535360133824700))) (node (node (node (lf 13356032135) (lf 3244301) (lf 13356032135) (lf 13356032135)) (node (lf 3288719401) (lf 1008913531800387648) (lf 3288719401) (lf 3288719401)) (node (lf 51133264076869) (lf 9372026978707803340900) (lf 51133264076869) (lf 51133264076869)) (node (lf 110016824868412175078228012) (lf 120958090969136) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 48930482233365) (lf 3195205) (lf 48930482233365) (lf 48930482233365)) (node (lf 3825639449) (lf 954846689523761176) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 15973376110) (lf 1810525) (lf 1810525)) (node (lf 1153054011597586608) (lf 127558247841886) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 122606218076303) (lf 3441009) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 8265006128515753967656) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564941984) (lf 8781496933888400261134) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2056315)) (node (node (lf 15503515811) (lf 864783491928686632) (lf 15503515811) (lf 15503515811)) (node (lf 4899528773) (lf 9297996781644673400884) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 130852219371546) (lf 66527500754985) (lf 66527500754985)) (lf 9445881518900173848766))) (node (node (node (lf 113260302033030) (lf 3490073) (lf 113260302033030) (lf 113260302033030)) (node (lf 105564995961000) (lf 1144024264971190339) (lf 105564995961000) (lf 105564995961000)) (node (lf 134155184283796) (lf 16577052686) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129856897071) (lf 12617187388) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10404369013426299748362) (lf 3342667) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 16711622809) (lf 9371846792941266337816) (lf 16711622809) (lf 16711622809)) (node (lf 16980353237) (lf 87970325725196) (lf 16980353237) (lf 16980353237)) (lf 2056403)) (node (node (lf 6509830169) (lf 3219847) (lf 6509830169) (lf 6509830169)) (node (lf 96718788228421268019740704) (lf 9298167911833444024360) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731139018789) (lf 8560280120191559106574) (lf 57731139018789) (lf 57731139018789)) (lf 70926889558125)) (node (node (lf 128105521225897) (lf 107215269134380) (lf 128105521225897) (lf 128105521225897)) (node (lf 876621) (lf 9371846814931498893376) (lf 876621) (lf 876621)) (node (lf 128108608659625) (lf 1044923081460056096) (lf 128108608659625) (lf 128108608659625)) (lf 70926889525345)))) (node (node (node (node (lf 1335431) (lf 141304224751809) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 1135014320159031342) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241755205) (lf 9150593976835685220424) (lf 6241755205) (lf 6241755205)) (node (lf 9150634525732254580904) (lf 8707709969688055742500) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220629) (lf 3375413) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 1117015865977405536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 16577331248) (lf 48934106505241) (lf 48934106505241)) (node (lf 1974385) (lf 127550328864836) (lf 1974385) (lf 1974385))) (node (node (lf 12684894349) (lf 3277151) (lf 12684894349) (lf 12684894349)) (node (lf 68723839311917) (lf 9371846796239801221150) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699579551) (lf 122055186694156) (lf 140202699579551) (lf 140202699579551)) (lf 16712114357)) (node (node (lf 24741763391523) (lf 954870333587488792) (lf 24741763391523) (lf 24741763391523)) (node (lf 1597507) (lf 1008911876090232876) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 9932668948) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224719037))) (node (node (node (lf 10000375941) (lf 3260675) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221903) (lf 954870335869190202) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972615) (lf 9298167936022699835476) (lf 14966972615) (lf 14966972615)) (node (lf 68726792478821) (lf 846773491532791856) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 2080579607) (lf 3522875) (lf 2080579607) (lf 2080579607)) (node (lf 1466535) (lf 1144046259834699888) (lf 1466535) (lf 1466535)) (node (lf 8255168603) (lf 135805658841156) (lf 8255168603) (lf 8255168603)) (node (lf 141303419363561) (lf 8560280150977884684358) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 52228882915343) (lf 3539303) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 8486313014205142695976) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313249) (lf 6493992582353198022670) (lf 70925010313249) (lf 70925010313249)) (lf 2039929)) (node (node (lf 1026919682362613922) (lf 1008913529518686238) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 98531217821735768226848834) (lf 1035953265466703916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266394278) (lf 720660608680460314) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 70927023726655))) (node (node (node (lf 4899282969) (lf 3162383) (lf 4899282969) (lf 4899282969)) (node (lf 3288703017) (lf 1116999922857476160) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632900) (lf 9372081032898448162936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104396091621) (lf 130853695766576) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 84628054252200188107210772) (lf 3342661) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120705081) (lf 1143997876691894296) (lf 8120705081) (lf 8120705081)) (node (lf 12839366271999406669900) (lf 135804584968280) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 1007715) (lf 129757942218856) (lf 1007715) (lf 1007715))) (node (node (lf 8191075032088930599054) (lf 3359091) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 8412616109902717845544) (lf 12819226783) (lf 12819226783)) (node (lf 7181475939) (lf 1062927584633323534) (lf 7181475939) (lf 7181475939)) (lf 8523833403)) (node (node (lf 1384489) (lf 954870334661230632) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 9371846808334429126708) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 738678304382681120) (lf 66527500738633) (lf 66527500738633)) (lf 70927023841393))) (node (node (node (lf 122893) (lf 3244315) (lf 122893) (lf 122893)) (node (lf 1080969475564880040) (lf 1026937276360065108) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 103367511405016791359471638) (lf 16577151002) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 110621361578709332567834702) (lf 129754989428796) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14698373275) (lf 3490133) (lf 14698373275) (lf 14698373275)) (node (lf 11585104751532957909018) (lf 8265105198911463276568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 90169349013516) (lf 69825498701911) (lf 69825498701911)) (lf 1728691)) (node (node (lf 12953329823) (lf 3441021) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744817) (lf 9150611973642008690728) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304280644) (lf 9445804900524521013262) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 68727329366077)) (node (node (lf 1044936279962468516) (lf 123158389325868) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 647179) (lf 9371954901322555981888) (lf 647179) (lf 647179)) (node (lf 136904835915977) (lf 120957017227296) (lf 136904835915977) (lf 136904835915977)) (lf 70926621089857))))) (node (node (node (node (node (lf 155655) (lf 141304359002361) (lf 155655) (lf 155655)) (node (lf 15704899746) (lf 136352529055788) (lf 15704899746) (lf 15704899746)) (node (lf 1679555) (lf 9372062987713613070400) (lf 1679555) (lf 1679555)) (node (lf 132506789388457) (lf 140748226822176) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288604687) (lf 3490079) (lf 3288604687) (lf 3288604687)) (node (lf 1532083) (lf 1144030866671910996) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 16577200160) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140203907735727) (lf 990900775847247940) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12684894363) (lf 3490135) (lf 12684894363) (lf 12684894363)) (node (lf 16845856923) (lf 9371954879332323426328) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664186958) (lf 8707655913298387664908) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8121131093)) (node (node (lf 12953329817) (lf 3441023) (lf 12953329817) (lf 12953329817)) (node (lf 141300197728417) (lf 900815587817930796) (lf 141300197728417) (lf 141300197728417)) (node (lf 130307766132963) (lf 90169885884436) (lf 130307766132963) (lf 130307766132963)) (lf 114852675792889672121417788))) (node (node (node (lf 873787397950718084) (lf 141303956250817) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11142112670088899641358) (lf 954870335466537012) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7315496973) (lf 9371972920119112007752) (lf 7315496973) (lf 7315496973)) (node (lf 8255299691) (lf 108862657576996) (lf 8255299691) (lf 8255299691))) (node (node (lf 83418980840614172431630340) (lf 3522869) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516153) (lf 1080989267981631588) (lf 516153) (lf 516153)) (node (lf 66526426865737) (lf 135802303217724) (lf 66526426865737) (lf 66526426865737)) (node (lf 62129856913457) (lf 1153051255569743940) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14832607381) (lf 3490145) (lf 14832607381) (lf 14832607381)) (node (lf 139101174472891) (lf 954855485616783400) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 990868890010189836) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16443547829)) (node (node (lf 55528894308389) (lf 1080971123154092056) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 1080973869248479276) (lf 1728707) (lf 1728707)) (node (lf 61029942616135) (lf 9932832788) (lf 61029942616135) (lf 61029942616135)) (lf 139104664527037))) (node (node (node (lf 122887) (lf 3383707) (lf 122887) (lf 122887)) (node (lf 131404458745999) (lf 1080971125435793466) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714383) (lf 9150666047623862812768) (lf 16040714383) (lf 16040714383)) (node (lf 68727060930605) (lf 96762929381424) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429642899) (lf 3375425) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 711652306961285144) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 2023512) (lf 14832853147) (lf 14832853147)) (node (lf 141303419347121) (lf 15972810840) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521357582479) (lf 3309933) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 8264979106917989695528) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490653) (lf 8560027918612425900046) (lf 141302345490653) (lf 141302345490653)) (lf 113643491687329514818043960)) (node (node (lf 1368103) (lf 1135014319085289502) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1144046255204073516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 10335322138) (lf 62129454243941) (lf 62129454243941)) (lf 141304358887647))) (node (node (node (lf 1155085) (lf 3227925) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 1008916280780783688) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400518164) (lf 9395658764) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135039063399416012) (lf 891816085010546748) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 828750302635278484) (lf 3293511) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416622745) (lf 8265006119719660945432) (lf 12416622745) (lf 12416622745)) (node (lf 16980353243) (lf 78074720927756) (lf 16980353243) (lf 16980353243)) (node (lf 2056437) (lf 1044956066809086040) (lf 2056437) (lf 2056437))) (node (node (lf 2214846489) (lf 3408249) (lf 2214846489) (lf 2214846489)) (node (lf 70922862567473) (lf 8265096200508301541416) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 122055320911886) (lf 15772475619) (lf 15772475619)) (lf 17114816747)) (node (node (lf 89464347826477860678582308) (lf 1080971124227833896) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1646790) (lf 8855301948771138011194) (lf 1646790) (lf 1646790)) (node (lf 66527500509225) (lf 792721501253402656) (lf 66527500509225) (lf 66527500509225)) (lf 70927023808577)))) (node (node (node (node (lf 548899) (lf 141304358969585) (lf 548899) (lf 548899)) (node (lf 33538393350181) (lf 878307492130979886) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794255) (lf 9298113886230101524552) (lf 1794255) (lf 1794255)) (node (lf 136905372803273) (lf 792723698934480932) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 401441) (lf 3375401) (lf 401441) (lf 401441)) (node (lf 33538661720085) (lf 1080981571400237142) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106603593) (lf 135800692441124) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203773452463) (lf 14764703812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14832328853) (lf 3195229) (lf 14832328853) (lf 14832328853)) (node (lf 35738222026797) (lf 9297915704756752678942) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862871) (lf 9395798028) (lf 140202833862871) (lf 140202833862871)) (lf 8389566517)) (node (node (lf 1008911880453079192) (lf 3309953) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197630113) (lf 1008905279020367916) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307766132901) (lf 792714902841458708) (lf 130307766132901) (lf 130307766132901)) (lf 141304224768221))) (node (node (node (lf 565253) (lf 9482770506747171700928) (lf 565253) (lf 565253)) (node (lf 12819243183) (lf 1035935128759353396) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 9298239987019668127816) (lf 1695823) (lf 1695823)) (node (lf 16040943843) (lf 122056797306916) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268876933) (lf 3473719) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123072213014) (lf 1080990367493259366) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332287234073) (lf 1466436) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926084186161) (lf 127556637229126) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 990895282853200012) (lf 3391845) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12953559221) (lf 1134999473395957800) (lf 12953559221) (lf 12953559221)) (node (lf 70925010329693) (lf 8559955861018387841038) (lf 70925010329693) (lf 70925010329693)) (lf 1040503)) (node (node (lf 88255274414891845003001860) (lf 878294296917508126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 1080980466318344236) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108608643271) (lf 129752305074196) (lf 128108608643271) (lf 128108608643271)) (lf 9445872513900345131196))) (node (node (node (lf 11208351879) (lf 3293449) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 900827140743299136) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 9372063005305799114848) (lf 14430134419) (lf 14430134419)) (node (lf 110016824881924623630630956) (lf 1153018270220582960) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1253401) (lf 3522881) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 7084306412609045069848) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 15570722920) (lf 14698569883) (lf 14698569883)) (node (lf 1085498367919587504) (lf 129757136912476) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 87421577519247) (lf 3285391) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 9371783751342576058408) (lf 12953575611) (lf 12953575611)) (node (lf 140752589668572) (lf 8781442890692871716878) (lf 140752589668572) (lf 140752589668572)) (lf 1153058410315284664)) (node (node (lf 11745435815) (lf 878300894658461736) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 9371846805035894243374) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 122056126218266) (lf 66528037642343) (lf 66528037642343)) (lf 9445881521099734106334))) (node (node (node (lf 3154370575) (lf 3375385) (lf 3154370575) (lf 3154370575)) (node (lf 132503030849705) (lf 1117002671837872200) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269653364884) (lf 135799081992204) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856929895) (lf 1062952873400762428) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 8486403077401597247512) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 6493974566855176880140) (lf 15101305037) (lf 15101305037)) (lf 2056439)) (node (node (lf 6509830175) (lf 3506553) (lf 6509830175) (lf 6509830175)) (node (lf 96718788228421268288241712) (lf 8265105207707556298792) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 59930162520101) (lf 140747018862606) (lf 59930162520101) (lf 59930162520101)) (lf 9372081034554964132026)) (node (node (lf 101716705222821) (lf 107214061027372) (lf 101716705222821) (lf 101716705222821)) (node (lf 1900745) (lf 7822320312737077985344) (lf 1900745) (lf 1900745)) (node (lf 132506789404901) (lf 103364830920736) (lf 132506789404901) (lf 132506789404901)) (lf 70926889590897)))) (node (node (node (node (lf 1335429) (lf 141304358772929) (lf 1335429) (lf 1335429)) (node (lf 59927477755949) (lf 1026927929101942830) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 9150548940839411433544) (lf 1925339) (lf 1925339)) (node (lf 9150666052579048063176) (lf 8707655926492527198244) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403094675) (lf 3359023) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 1026943873429831776) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769431) (lf 98418102403120) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372026984762365821102) (lf 15972810820) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805747853) (lf 3342685) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860077) (lf 1116979577059901470) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612375) (lf 108861046964236) (lf 140202699612375) (lf 140202699612375)) (lf 16980582645)) (node (node (lf 1368227) (lf 878300893584719896) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595480224) (lf 1008908577555300396) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003074085041039229092) (lf 846758098370002964) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 139105067049149))) (node (node (node (lf 2483200005) (lf 9482761497348356702400) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221927) (lf 1144021519816441908) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449862223) (lf 8265105231896812109908) (lf 7449862223) (lf 7449862223)) (node (lf 2056427) (lf 140748495257636) (lf 2056427) (lf 2056427))) (node (node (lf 14295670933) (lf 3391803) (lf 14295670933) (lf 14295670933)) (node (lf 1515671) (lf 1117024657037197379) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 16576610372) (lf 6376104027) (lf 6376104027)) (node (lf 132507192107241) (lf 990900775847395398) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18144022454287) (lf 3359079) (lf 18144022454287) (lf 18144022454287)) (node (lf 1135012671898730676) (lf 7379508369780556333096) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 70925010329633) (lf 8781343811501069385742) (lf 70925010329633) (lf 70925010329633)) (lf 2089207)) (node (node (lf 125906229469349) (lf 900827138461597726) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 1117015860944044076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143526599) (lf 8560280123490093989908) (lf 131407143526599) (lf 131407143526599)) (lf 9445872510601273245884))) (node (node (node (lf 335897) (lf 3260685) (lf 335897) (lf 335897)) (node (lf 4362477615) (lf 1026927930309902400) (lf 4362477615) (lf 4362477615)) (node (lf 51133264076821) (lf 9298276037806919712880) (lf 51133264076821) (lf 51133264076821)) (node (lf 110016824881924623227781164) (lf 122057602613296) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5972893717) (lf 3227973) (lf 5972893717) (lf 5972893717)) (node (lf 8120639541) (lf 1008889885857513496) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057755) (lf 16577839214) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007733) (lf 129757271130206) (lf 1007733) (lf 1007733))) (node (node (lf 122606218043535) (lf 3457393) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 9150449844055423057960) (lf 12819325103) (lf 12819325103)) (node (lf 140752589668512) (lf 9530015758) (lf 140752589668512) (lf 140752589668512)) (lf 8523849851)) (node (node (lf 11745419399) (lf 878307491728326696) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745223) (lf 8265006135112823734324) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273269289) (lf 140747824168986) (lf 57731273269289) (lf 57731273269289)) (lf 9408965512754617893054))) (node (node (node (lf 113261375774854) (lf 3522841) (lf 113261375774854) (lf 113261375774854)) (node (lf 1080969475564880040) (lf 1144024269602144328) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1761367) (lf 12013699092) (lf 1761367) (lf 1761367)) (node (lf 69826572574767) (lf 120958896275516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85232590957989897410068490) (lf 3375445) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 7896161310237346398232) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344076) (lf 8781370831999322030092) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2056371)) (node (node (lf 53330676293657) (lf 3375485) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228420168508112928) (lf 9371954888128416448552) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 64328745918533) (lf 8707908115977032499214) (lf 64328745918533) (lf 64328745918533)) (lf 70926889492573)) (node (node (lf 828759099802173604) (lf 109964249595948) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 647235) (lf 8855446067257749012544) (lf 647235) (lf 647235)) (node (lf 136905372803303) (lf 1062937480237973536) (lf 136905372803303) (lf 136905372803303)) (lf 70926889525313)))) (node (node (node (node (lf 1597575) (lf 141304224686305) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 1144021519413788718) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315497029) (lf 9371954905720602493000) (lf 7315497029) (lf 7315497029)) (node (lf 9150666052579047833768) (lf 891802890871013412) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46732801155093) (lf 3391797) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 1135030264486920288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882073) (lf 1112519961656279088) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129856946281) (lf 1044956066809086020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14832377997) (lf 3318163) (lf 14832377997) (lf 14832377997)) (node (lf 68723570810925) (lf 9371954882630858309662) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194702) (lf 127552744914956) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 16980549861)) (node (node (lf 29139809902627) (lf 963877532842246168) (lf 29139809902627) (lf 29139809902627)) (node (lf 565315) (lf 1135012667535654956) (lf 565315) (lf 565315)) (node (lf 1099008067021611172) (lf 81369766592532) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304224653533))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 11745419407) (lf 963877535123947578) (lf 11745419407) (lf 11745419407)) (node (lf 16040714439) (lf 9298185950421209350228) (lf 16040714439) (lf 16040714439)) (node (lf 59930565189677) (lf 103365904662576) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5838675991) (lf 3178813) (lf 5838675991) (lf 5838675991)) (node (lf 1466519) (lf 1135043458626453624) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 13289021510) (lf 6376087579) (lf 6376087579)) (node (lf 132507192074417) (lf 14764703832) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86441664369572614550765582) (lf 3309929) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592287) (lf 9150395800859894513704) (lf 4362592287) (lf 4362592287)) (node (lf 106390194929471084095537184) (lf 738668408778031118) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 70926621024345)) (node (node (lf 1026913085091496068) (lf 1026927928028200990) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98530627489893313900199942) (lf 1080989262411497516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 738675005847797786) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 69827243663455))) (node (node (node (lf 9740205152083657146372) (lf 3211535) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 4362477613) (lf 1135014321366990912) (lf 4362477613) (lf 4362477613)) (node (lf 102762089264516544363790356) (lf 806222408020246540) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104127590605) (lf 140749300564016) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88520954929301) (lf 3162439) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639529) (lf 7379481339386699038744) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861204) (lf 135805524607064) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007699) (lf 130857453863016) (lf 1007699) (lf 1007699))) (node (node (lf 8191210140627843104918) (lf 3391859) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 8486403086197690269736) (lf 17114325167) (lf 17114325167)) (node (lf 6778806307) (lf 108861181181966) (lf 6778806307) (lf 6778806307)) (lf 17114833147)) (node (node (lf 3288670245) (lf 963877533915988008) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 9371900851529957670964) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 90170691190816) (lf 66527500738601) (lf 66527500738601)) (lf 70927023841377))) (node (node (node (lf 2214715405) (lf 3326235) (lf 2214715405) (lf 2214715405)) (node (lf 131954281685160) (lf 1035944475614822484) (lf 131954281685160) (lf 131954281685160)) (node (lf 103367511432038939215052822) (lf 135800021516314) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 110620845065368920025317422) (lf 130854501072956) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073901723) (lf 3539285) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819341499) (lf 9150548914451132366872) (lf 12819341499) (lf 12819341499)) (node (lf 53332690001951) (lf 738667310608580620) (lf 53332690001951) (lf 53332690001951)) (lf 9224480056518695862450)) (node (node (lf 15100813471) (lf 3539325) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744801) (lf 9150620980841263448104) (lf 141300197744801) (lf 141300197744801)) (node (lf 107598678076773038304280612) (lf 84672327663636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 68726792364093)) (node (node (lf 1044936280432255142) (lf 125357412614188) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 876611) (lf 9150666030031676768320) (lf 876611) (lf 876611)) (node (lf 136904835915945) (lf 122056528871456) (lf 136904835915945) (lf 136904835915945)) (lf 70926620958785))))) (node (node (node (node (node (lf 286731) (lf 141304359002353) (lf 286731) (lf 286731)) (node (lf 15704998062) (lf 138551552344108) (lf 15704998062) (lf 15704998062)) (node (lf 1794253) (lf 9372081002112122585152) (lf 1794253) (lf 1794253)) (node (lf 136904835899593) (lf 999887084515426336) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 270349) (lf 3227941) (lf 270349) (lf 270349)) (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 1108007568553853078) (lf 135800424169504) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507191861423) (lf 1044943972181000260) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14832378011) (lf 3539287) (lf 14832378011) (lf 14832378011)) (node (lf 9224227824150620029082) (lf 756691601769955358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664121374) (lf 846753700323491852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8121131061)) (node (node (lf 15100813465) (lf 3473791) (lf 15100813465) (lf 15100813465)) (node (lf 106115288670369) (lf 837768490630152236) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474425509) (lf 738671708655091732) (lf 128108474425509) (lf 128108474425509)) (lf 114852565098911132447113276))) (node (node (node (lf 106501) (lf 141303956119745) (lf 106501) (lf 106501)) (node (lf 91277957943850287122137102) (lf 963877534721294388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906611405) (lf 9150620998433449492552) (lf 15906611405) (lf 15906611405)) (node (lf 16040960235) (lf 8781541981979301953572) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645083369476) (lf 3359031) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 466983) (lf 1117018065000661092) (lf 466983) (lf 466983)) (node (lf 48933972287513) (lf 1112519962461585468) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926084202545) (lf 13288276038) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14832607373) (lf 3514795) (lf 14832607373) (lf 14832607373)) (node (lf 12685107381) (lf 1008898681950535720) (lf 12685107381) (lf 12685107381)) (node (lf 9371950412022486253726) (lf 8781695091172493295628) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 16443416757)) (node (node (lf 55528894341157) (lf 1116999920173121560) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 1117002666804314156) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798886) (lf 120956211920916) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 139104664395965))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 8781505959783715618958) (lf 1116999922454822970) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 9298240000213807661152) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429645) (lf 990888681219326000) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671546503) (lf 3408193) (lf 10671546503) (lf 10671546503)) (node (lf 2023591) (lf 756688303235072024) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 14765416540) (lf 14967070931) (lf 14967070931)) (node (lf 141303419314353) (lf 17180917848) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 105014166282383) (lf 3342701) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 8412553059507934543912) (lf 4228243487) (lf 4228243487)) (node (lf 123710025212065) (lf 8707601871202370748430) (lf 123710025212065) (lf 123710025212065)) (lf 141303956185273)) (node (node (lf 3154452519) (lf 1144021518340046878) (lf 3154452519) (lf 3154452519)) (node (lf 8486430125394151096454) (lf 1144050653250650156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 108861986488346) (lf 66527500755045) (lf 66527500755045)) (lf 141304358887615))) (node (node (node (lf 9887797121270128132100) (lf 3277077) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583703081) (lf 1026930679290298440) (lf 7583703081) (lf 7583703081)) (node (lf 121510330785941) (lf 12013633548) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135037413930598604) (lf 12617023548) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101165338640532) (lf 3342663) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711622837) (lf 7822320290746845429784) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928845) (lf 666609715228344332) (lf 123709890928845) (lf 123709890928845)) (node (lf 2007267) (lf 8781713156148537688168) (lf 2007267) (lf 2007267))) (node (node (lf 35736342749209) (lf 3424633) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862567457) (lf 8486457129393218813992) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504007331) (lf 127552879132686) (lf 15504007331) (lf 15504007331)) (lf 17114816731)) (node (node (lf 97318121824421) (lf 1116999921246863400) (lf 97318121824421) (lf 97318121824421)) (node (lf 15570903238) (lf 9298023806540972556346) (lf 15570903238) (lf 15570903238)) (node (lf 108807456308923179341512744) (lf 8117360113933724549152) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 70927023743073)))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358969537) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 900827139535339566) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925327) (lf 9371900862525073948744) (lf 1925327) (lf 1925327)) (node (lf 136905372803241) (lf 96768029491236) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 1117010368419266646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426882133) (lf 891802890870874148) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372026984762366017742) (lf 14898937924) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12684845197) (lf 3244381) (lf 12684845197) (lf 12684845197)) (node (lf 68723839311931) (lf 954849988058644510) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 990868890010025996) (lf 123710025162911) (lf 123710025162911)) (lf 7852564565)) (node (node (lf 1335331) (lf 878294296514854936) (lf 1335331) (lf 1335331)) (node (lf 7121298999747529801888) (lf 1026919677798285356) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 134705812644005) (lf 96766955749396) (lf 134705812644005) (lf 134705812644005)) (lf 141304224768189))) (node (node (node (lf 1409392645) (lf 9482770506747171569856) (lf 1409392645) (lf 1409392645)) (node (lf 11879702671) (lf 1080971125033140276) (lf 11879702671) (lf 11879702671)) (node (lf 6375989319) (lf 9372026963314640552008) (lf 6375989319) (lf 6375989319)) (node (lf 16846282987) (lf 127554355527716) (lf 16846282987) (lf 16846282987))) (node (node (lf 12147957909) (lf 3506487) (lf 12147957909) (lf 12147957909)) (node (lf 1515699) (lf 1117019164512288870) (lf 1515699) (lf 1515699)) (node (lf 66526963769369) (lf 974916) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926084153393) (lf 129755660517446) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 990895282450497676) (lf 3424613) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 139101174472885) (lf 1144006672784916520) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690051105) (lf 8781316789903305113614) (lf 53332690051105) (lf 53332690051105)) (lf 974951)) (node (node (lf 88255274414894044026257412) (lf 107212987269150) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 1117009263874179116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 130851816718356) (lf 131407277777095) (lf 131407277777095)) (lf 9445872513900345000124))) (node (node (node (lf 13355835527) (lf 3326217) (lf 13355835527) (lf 13355835527)) (node (lf 3288719405) (lf 954870336271843392) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 9372081019704308629600) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110016382146554406048989228) (lf 108863462883376) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5972893719) (lf 3547567) (lf 5972893719) (lf 5972893719)) (node (lf 4362543157) (lf 7379454317788934766616) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 16577790056) (lf 16846119067) (lf 16846119067)) (node (lf 1153054011731837104) (lf 130856648556636) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 122606218076311) (lf 3309935) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575599) (lf 7379562412976084877352) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095008) (lf 103363622961166) (lf 123709958095008) (lf 123709958095008)) (lf 1121531563521933496)) (node (node (lf 15503532199) (lf 878304193193394216) (lf 15503532199) (lf 15503532199)) (node (lf 48933166964805) (lf 9371954891426951331886) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454243881) (lf 127553684439066) (lf 62129454243881) (lf 62129454243881)) (lf 9445881521099734106302))) (node (node (node (lf 81605370723245044522893318) (lf 3408153) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 132504104607919) (lf 1135017070347386952) (lf 132504104607919) (lf 132504104607919)) (node (lf 134154714497172) (lf 1112479277443743758) (lf 134154714497172) (lf 134154714497172)) (node (lf 62129856929839) (lf 1071960072789721148) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10404368998033136959498) (lf 3260747) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416524441) (lf 8855337958876459368472) (lf 12416524441) (lf 12416524441)) (node (lf 16980386013) (lf 6936696424625011425292) (lf 16980386013) (lf 16980386013)) (lf 2023603)) (node (node (lf 53330676293663) (lf 3539321) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288241696) (lf 9150548923247225389096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 59930430971973) (lf 990869989521817614) (lf 59930430971973) (lf 59930430971973)) (lf 2072701)) (node (node (lf 128104984289445) (lf 107214463729708) (lf 128104984289445) (lf 128104984289445)) (node (lf 647245) (lf 8265042170506912530496) (lf 647245) (lf 647245)) (node (lf 136904835916005) (lf 10737975328) (lf 136904835916005) (lf 136904835916005)) (lf 70926889590881)))) (node (node (node (node (lf 1597573) (lf 141304224751857) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 1080971124630487086) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053962173398220994) (lf 9371909869724328706120) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9150666052579048063144) (lf 846766894463025188) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161191059) (lf 3440943) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1035951072684589152) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348761) (lf 135801497747504) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372026984762097385646) (lf 17180917828) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12684894357) (lf 3162463) (lf 12684894357) (lf 12684894357)) (node (lf 35738221977645) (lf 8265006123018195828766) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610245099679) (lf 9395961868) (lf 122610245099679) (lf 122610245099679)) (lf 16712114405)) (node (node (lf 1859747) (lf 878307490654584856) (lf 1859747) (lf 1859747)) (node (lf 9445602264933327044768) (lf 1135009369000722476) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1062977070778040484) (lf 103364025614356) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304224719085))) (node (node (node (lf 4630683653) (lf 3162371) (lf 4630683653) (lf 4630683653)) (node (lf 105015240155279) (lf 878307492936286266) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989263) (lf 9150548947436481200212) (lf 6375989263) (lf 6375989263)) (node (lf 1941613) (lf 1062939679261392932) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 3440955) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023609) (lf 1117024662070427760) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 135805256138820) (lf 6241869851) (lf 6241869851)) (node (lf 141303419363565) (lf 1044943972181147718) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 52229017165851) (lf 3408231) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564735) (lf 8264952085320225423400) (lf 1564735) (lf 1564735)) (node (lf 70925010313305) (lf 87970459942926) (lf 70925010313305) (lf 70925010313305)) (lf 2023655)) (node (node (lf 125905424130181) (lf 954870333990141982) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 1135030259721961516) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 8707854076080038838292) (lf 131407143297191) (lf 131407143297191)) (lf 2089087))) (node (node (node (lf 598041) (lf 3293453) (lf 598041) (lf 598041)) (node (lf 62126769446959) (lf 1035935129564659776) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 9372063014101892137072) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104396091627) (lf 127555160834096) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5972959257) (lf 3260741) (lf 5972959257) (lf 5972959257)) (node (lf 4362543145) (lf 1116976278525018136) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 17181335680) (lf 68725987057749) (lf 68725987057749)) (node (lf 958563) (lf 130856782774366) (lf 958563) (lf 958563))) (node (node (lf 122608365592719) (lf 3482023) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 9298023796645367906344) (lf 12819325087) (lf 12819325087)) (node (lf 140752589652128) (lf 990869989521653774) (lf 140752589652128) (lf 140752589652128)) (lf 8389615723)) (node (node (lf 15503581351) (lf 900827139132686376) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 8855301945472603127860) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642341) (lf 999883785980543002) (lf 66528037642341) (lf 66528037642341)) (lf 2105473))) (node (node (node (lf 113261375897743) (lf 3162395) (lf 113261375897743) (lf 113261375897743)) (node (lf 131953275027624) (lf 963886881576763476) (lf 131953275027624) (lf 131953275027624)) (node (lf 52232775721031) (lf 135799618863124) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438291535) (lf 122058407919676) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12550660251) (lf 3391829) (lf 12550660251) (lf 12550660251)) (node (lf 11585104751533025091634) (lf 8265096191712208519192) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1826911) (lf 6493992581253686394892) (lf 1826911) (lf 1826911)) (lf 1859795)) (node (node (lf 6510092321) (lf 3391869) (lf 6510092321) (lf 6510092321)) (node (lf 106115691421857) (lf 8486529186987256873000) (lf 106115691421857) (lf 106115691421857)) (node (lf 64328745918501) (lf 8781695092272004923406) (lf 64328745918501) (lf 64328745918501)) (lf 70926889492541)) (node (node (lf 8560118009301034123428) (lf 116561319460908) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 745551) (lf 9150593972437638709312) (lf 745551) (lf 745551)) (node (lf 132506789404873) (lf 108862389141536) (lf 132506789404873) (lf 132506789404873)) (lf 70926889394241)))) (node (node (node (node (lf 1335443) (lf 141304224686273) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 878304193998700596) (lf 59927477723149) (lf 59927477723149)) (node (lf 5167947789) (lf 8486529204579442917448) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052578913616040) (lf 11006410788) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10182836929063844724740) (lf 3424565) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 1144037459110920203) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 103362079522876) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926084202605) (lf 1062970465587003460) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14832607393) (lf 3342687) (lf 14832607393) (lf 14832607393)) (node (lf 11658900736126696767532) (lf 810740295393443880) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8265145767599913156766) (lf 129751768203276) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 16980549845)) (node (node (lf 29140078338083) (lf 1008913529116033048) (lf 29140078338083) (lf 29140078338083)) (node (lf 581699) (lf 954873077803057196) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 990873288056537108) (lf 1892455) (lf 1892455)) (lf 141304224653501))) (node (node (node (lf 11074183301) (lf 3326211) (lf 11074183301) (lf 11074183301)) (node (lf 12819226767) (lf 1008913531397734458) (lf 12819226767) (lf 12819226767)) (node (lf 13893165199) (lf 9150593984532266614870) (lf 13893165199) (lf 13893165199)) (node (lf 68726792478765) (lf 8707709976285125509168) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5838725143) (lf 3277117) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 1144050657881211000) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 16577511494) (lf 14967087323) (lf 14967087323)) (node (lf 141303419363505) (lf 14898937944) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88521357615255) (lf 3178861) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523358271) (lf 9297969753449839362088) (lf 8523358271) (lf 8523358271)) (node (lf 12987084341976450695200) (lf 90169483231246) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 113643749955258445950943320)) (node (node (lf 8412526037914533249156) (lf 1035935127282958366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 1117018059967332396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 90170288537626) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 115457138711704186634747966))) (node (node (node (lf 106507) (lf 3326223) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 1144021520621748288) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 1112477078286237708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368016167116) (lf 990888681219489840) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715631349909) (lf 3211591) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639513) (lf 8264925054926368129048) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861196) (lf 135805658841176) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 811091) (lf 140753058660456) (lf 811091) (lf 811091))) (node (node (lf 8191210140627843104910) (lf 3539315) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 9150485872852442087464) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 8117459183229922230286) (lf 15504023779) (lf 15504023779)) (lf 16980599019)) (node (node (lf 57727649128485) (lf 1008913530189774888) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047028805) (lf 9298167918430513791028) (lf 7047028805) (lf 7047028805)) (node (lf 57731139051561) (lf 8707601881097975398432) (lf 57731139051561) (lf 57731139051561)) (lf 70927023841345))) (node (node (node (lf 3288457229) (lf 3359007) (lf 3288457229) (lf 3288457229)) (node (lf 434227) (lf 1080980471888609364) (lf 434227) (lf 434227)) (node (lf 122609976631495) (lf 1112479278651703328) (lf 122609976631495) (lf 122609976631495)) (node (lf 110621361578709332567638062) (lf 140750105870396) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 981886983952621714) (lf 3359063) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107355) (lf 8855446045267516456984) (lf 12685107355) (lf 12685107355)) (node (lf 69825498701903) (lf 8707601870102859120652) (lf 69825498701903) (lf 69825498701903)) (lf 2007157)) (node (node (lf 106113677910169) (lf 3359103) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557171377) (lf 9372026945722454507560) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598382910851810972958756) (lf 720657308803399700) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 114852675792889672658419804)) (node (node (lf 1044936280432255140) (lf 126456924258348) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 876635) (lf 9298239982621621616704) (lf 876635) (lf 876635)) (node (lf 128108608430249) (lf 127554087092256) (lf 128108608430249) (lf 128108608430249)) (lf 70926084087873))))))
set_option maxRecDepth 524288 in
private def p33736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aaa47bc95b11ed413e048809ea09b14dc61d504b81063572824c53709b1411e0cb820aa023152480850459062148c419876120871c543d95041874e1bf281fc631082d40b67389039205a40d281ecb4b06162cfa816c11d205a0fe41fb83ef1d5e3aa43288943129a244427081151b461154753503b8a5a137a81cc08d1bed40de00d901c928b0fec1fb83ef127e25144b8891d10ee215c077800100cd40d60448d149fc70fec1fb8fe2a06725c443b902ba05603c2818c03d205f064c0dc502d842a3aba42cc8c310b140ae17a9029848218c4105801b00e9409e1208074921b25cc48650258c62082c0118416a04712fc2915021897e1f142a28522a03f09043188f74a03b18c4105501b8e721cd428e501985761be42dd5017927a0ec280ac23b00e9404e35f8694a0231f14291478f8f1e1e6c37e500f832606f2806c37d07160b2a805c289050e0092804cf130ca1401e0a4851ea00b4014768852b1db1401629885371d913cbe2138f2ea00705140a382caa00307247744fff923a2512292c2ef01d11486292840d0a413ff606284829f2b1cd41ac8f948fa31cd43e84ffb85e207f27fcc283015e0b9414f4ff7823e045c23648f391e610027fac35307211d36399874c9e931ccc7a4484b92c2212a7dbc7330c1a3d3a3a8c7330ea125fe7db897e9e4b1ccc7924ff385e63c927f8c60f1fd13fbe1a98813072d3fb605880e485f30a0417c4feb930225fa7f4c73305e21d2a7f3c4bd027603ba7f2c2c1072d3f8e04880ee91a725cc4694fe181de3f7e78b88509e93184c7a44fdd81923f6e22484849fb3216446188da919b2334467897c913f25a444f4fd7813a0a42459c981116517e62fc8fd5839e16f2070c2c101c13f4e2c286fc9fa3057c1484f938e660bc47c94fcf8e6a14343e882c109113f3639986090e953f2e35686a71dc13f263998f929f8f1c7432d87aa9f4b1cac16a8fa49f8b1ccc17887150c1e1d2a7e1c35d0d253ea638e8fa89f8318140e04fbf85d20d4c138839091ff1cac3828f0f0e8a22967db88fe9087210c452429184fe0a427dec7350eba1f327ddc97911ed3ee6141832f05c21c8414f4fb79302258a448c95711213ed6464896792d2259a7d9c71d0f5d3d360368f4c9f6321044b642a385060a8a7d7c75d0f593eb6448895712d53eae14182e1053d3ea632d87ac9f4f0b74395827f0e0e06847d2c745051e057e44e896482b7056c160815e9f471c843d74fa190862332438c96910e13e7e04d80da9273255c49c4f9d8e661c5c7cb82b30e953e6e399871b05ce1d2a4adc97910dd2116422895b0dc13e6644e886e9f2f157c2de489d92f222727cac7690fa1229e42288a7055924d64c089349f271c543a5495592ae25527c8cc6700f631c27c7c75d0df93e362d882ca9f1723141b54873846a0b2a420c84110e53e2614287350ed21bf214ec28305390a8614182a086830d047c3c75905ef0a0417b4f5d9eba3e1603d8f838106340a7c0c935130222327bfcd3f1efb01ec67d4f7b930223fa7bcc75d0f9d3dde3158f75832608127b9c3af15af3dc405041d995ae12845694191832207627b8c8d710cf253443347b5889211ba14dc28305351ec63da86e50f613dbe399871716e13da63998f689edb1c7c3d94f6b9a6e021c6724f1996aa2d442508b5296db0cec1b982ad1e3223122cec73316d9165e39b81d30ace16ea1ccc5970dce1672075c45308ae34aa071c0eb056a038a1cac39905620e527b4c2f10e321d3a7b3cbfb18921fec6264f6597fa31543ef8c569ec71c8c2c94f61902a0d4c3e84f5f85d605fc074438987120dec165493d91b2179c41ec83d12793d766a4808919c93d6e2158f59807a01a27abc9411eab258446a4f5385d207f47a8c2bf072111f6398847c9e9f0bb43a8490991a625cc4844f4d844e225e156889712d222aa1e3c3a3078d3d2e3998f4985e21d42239c2e905de0632235c46b0dd211ca7a3c6e50de611a244cc957113107fe0e785be83f307e415981fe96e30bc43a74af99e8e2be457e848b160102ce059846e96df0bcc3a84b6d85e61d3a5b1cb6316de2dc42458b6896c72d8c5b6848f16c92d8e24a84a116c53d1e57a8afb091e2bda57ac49509422bd27a2c1d70abe16ea7a1c7170e913d06064851b06be120c37987d09e7f08c43494f3d873a10742b7802d07613cee20e856f0c9d3ce617083929e6f215479ac94d12213cce1ce841d0af200e41d84f318e3a1bf2797c62b082d3cb601c839d076206bc795c8d9111324744444f29898e1bf2793c4cb082d3c9638a874c9e4708bc03a4f2185de07da78fc97912b923764b888dc9e3b1a843274f1b855a226c78cc981114d02b61af875d0159216e4b8885a9e2f25c443b4f1590f225cc42e4f13928a247442b488790a60aae4b0888685530aa4155836e9e23135c3858782924b249c4924f0f888e11e2056c7350a2620243e840ab815602b40124f0d88821a5a785c737039e0b2a784c3590ed20c1a783c70f0c863bd2782c44500f13c0e1778f018186039a77fc33d02de0dca77ec7350d1a3bee0eb85c09df317142e48c2a9def073c2dd4ef58b8a15642be4ef3859e09fc0d38317051d3bc606184829ddf07cc0f582ca98831cbc3988c4097930ce419d8bc89ddb01441e54eeb859e0c2c1b64ee98ab2169a39fc72b0e7d) (ReplayFast.packedGroup 6 0x253a46ac11d1a120e7c08388d50af241ac70c48d5884a017c1d8906b11aa38644b0821d10a6019a835c22f0326080c7ba840f0c6a0c1c03b50698f7219fa803c443097e151c803419d80ba067404f5067888a08ec3495015888a4052832c07b1a1141561bc823904f54146311867e9f033e040f25045823a3422814c3b11e3f3d5c3274f0983262572427c8c3109d2576318894584620812454c77d09bd1f0e15686e11e3e22a21fcc3f90f86256c34d842d1e1240a42178cbd128a05044ae49458f8625144ad5029928a050434d9028838707c416541bb838600540dd4243809a090c03a5029999210b44aec95d205140861468e2c9f9705341654f098f8641bc81c44c189821bf24aecf0920e5256e4ad842f08623b5a3e1c3f9085a41a40a480770f86419c21882411f951f0e2169069029201cc025804d00ee0fe44ae90550a920fe434d842d20ca10c46698ee119aa40343558edd208a1524806818d0f921f0c165905108e60bcc3d986e70e3a3bec30b495d885a0524810811d12ba4192834c3f920d20234835507585d60b8405b5069885a41a43e283f90d3641ca834d06920e922c615688cf116141a62189068a0eb0fe434d842d20ca1f1483950439062410c419487992e621e2839c2411fc541c6174838ea08f18cc823506d8c3e18742af85c09f973f2c771506b9c021ab470250679d5e1ab475950659d5e1a847585061874a105a1fbc2851e110fd65298a5f0fc6296a1f7c03707ee0fd41f7845909c20ebc488c911129a235a82fc7670fa1415e3be8650a06708fc165502d816e04ba183c28506ae0c1a5b7c73316dd1a2e142830687f70904318820487f340b41fc842d0d1610cc6a7842f1cee052421888bf1cf90fe6816843307f635a410a868b07f20fdc1f7808919ca04746b1877d0ca2250c4a6891109c210cc6b18115205734a422c8d54917b064c10443fb8d1640ac8168431085e10b41fd83f907ee0fbc82b81330292050476b8ed51b9a047445e8ec90efa1944819893ea0af1a2c815902d086210b403b824120ad4156039804b0a921f1482a8521098e121639c8484a0af04741fc83f707de3b8476782150efa19444a1894d1222138408a8daf08aa3b12815c68b205a10bc81581490112346a815d02d128a257245ec2151179257621880891a411a2e345808d1bd921de4ae86e08d1740b421783f907ee0fbc34588771d923b546fe877d042a19444a1894d1222137c29c8ebe90ef21dc812c08d1c013f8e318869490ef023443b4f13803606f243bc2150d1640b42188433085a0fec1fc83f707de37ec69b8e030efa194449f897110ee3c4c0998153205636e27b9c0ff003201ca789d02d085a10cc69b8431117e380a4a2c42d117f090403b4885924e2212345c68b128a15548168f13128a02342188433085a0fe41f78e011c0a34dc70182150eee0d943288943129a22fc18f84bf1ee52516816868b085e1514836468ba05a10c4219842f049210b41fc83ef128a0e54789868b1aca35ac6b48d371ada08541b187770ca224fc4a18971129a21dc45f9025026610cc83884331fc6048c6945025897e148c18f842905ea18c481284170d0a2962345c42f0d1641b27b9c2f50852419a345cf1304920e5421890571dc238041b1868b117b083480f8e308d1710c477084bf085210b41fd83f70d1604cc0a98dd11ee61dbc835831f01e23c5c45e4f73885213d409184511d263dcc6d6468b8a4601dc342868b14b2105a82bc08d20ad3dce0488f72a0af08547898431085a0fe41f78e051c061ddc328893f12e221dc82f84bf0852148c03b80730d164182789c08d011233ca4a2d02d086210cc217842d128a334476a8d691dc2380425f902102ae054c0458d1f0852415c3c6830720cd25168168431086610bc21683f907de08547898651127e25c443b894520ca35946b590210266048c6948fe320e304446985065a0ca41be217906ca0cb0fbc1fc82150ca224fc4b88877011a4192835c2f520cf09048125065886210b4701902120bf04cc0a98db902463f8c6c04945a05a10cc82f894520cd417e217905e928b40b410a83ef07f23c4c3289065085a40840998153011a33cc4a28db8a0cb10c48324fdd81163482789d02d086210cc217842d0ede3c4c2148fdd1e261dbc816842f20d641b60468dfca0d710a4218842d20ae41a60468e029ee700dc1fa83ef01a20f4c7b94fdd98e635946b584bf1fb93c4e789902ca0cb41946904f1388663c4c833cce5011634da789c76f085e3c4c82fcd1b011637f2789c2150862092421683fb07f20fdc1fa83ef1e263484686902120be04cc0a986bb19d634741e8856f1e7624fc4a0897112c221dc46a80ef00020ec2789c21508620924216906520be1aec0458def1e2637fa832c08b1c05417e3e2905ea0c714e426d5061803a105a816d02d1ce1417e418882b05da0e3c0ab82450a46105434a5057a042055482b4863909225cc431505d819a06327afc0c11ebd3c4e1fd83f907de00cc79d8f1300cd416e39c80c9090941664b08864a0a721dc4b888d0920725a44815035832606fa816d02d206a414c08e90389fbb40843e284f51fba1472316c62d082d415e25f85450f8a13d428e8fdb8e723f6a316c62f0c5a1bf282ac1492021414e757877d1d51414680682cb0e8e20d24adceb1086a)) (q (ReplayFast.packedGroup 6 0x370c25e806311aa34240998e7b023a04544b48e751b2e21f42108bb097831dac183463f8c7a420c31f8e7b0842018409988d51a1204544b48d9710fa2ec6733839d0c7623ca4b4c103022a370c6cb88bf812203ba31fc4b7096a370c0a18e768c7b421c85484030c7a22fc6a7463da15210242038e672106134c84388d51a1239ec08181151b86365c25b809108b2425c31e863b2102258417a8e77041222f44b481971c3239fc3d885790eea2f045d887230b3518ee22c8037084221ec78b8f551216422c31d84e08c7b116401b84210c7e18f427089112115425e73d90872106399c854840911aa34240818dc3022a365c8588e3d012212dc0308407073a108484c9097115a21f449f8961214639dc4b48e7ea16300dc04884b7084208c47ba82071c320bd42bc80f3215b414c84550a9a10e42a484390ad002a257484f50af8b5e0f0a856c8d500d23422855c8d1096e22b2854cd4f214f111445f50a58a56136a793c4411e4d3c5678a806ea14710843ba86ad0ca142861028207031e0bd441c887b01e5421e8438d4f11aa342457a8e71073e39ec8228e75084239f43118103022a370c6cb8063096e22b44688e67006e11641e983aea13323546848103022a370c6cb8063006e4262843ce7d210e39ec841842100c2188c46a8d09020604546e18d97096e399c1ce803708b222b4468890b2116190427050879cfa421c84fc0831c7942761c690898d8e2632843ce7b0c46420c46a8d09213a10840308103022a370c6cb84b700520244733839d08b223cc456886b127e242c0508651210e03343ba9089031942767338061005a399c84cc39d1cf6108446a8d09020604546e18d97096e116445688d11216422c32484e0a12f399c1ce88f3096e040c6e150839cea411646a9044a0031bcc24248d580f6353c46a842d2022400446ace7b00f6353c84b88d51cea109484c81330292050473b8dc3096a420c428909ca12f085c84b8e3ca107235473a8e7b084a017c78b908301e2188c17a8e7d04823baa84cce7b11aa39d403d8d4f1302109402f8fa51cfa425c84c909d804e019a84dc22f00ed42663118859045e01c403b804f088639c473b839f096a23ca84bc21d1c3241ae83e906aa12b114c1d75093896e03c2848c02f00cd423e00a8204a11b132c4b4508b88b20ed2844c38d1cfd421e29490868cfb253c33e50839e2e12dc84180eea10f136c22a8e72a10b3c5c25b80f32107002c4565081896e41fe04880f2a0e716941df5029877e406633e9017929e2392808c1491cee10d42178e7d1ce2013c813500180f6353c4bc89809ffb16bc3494fe7897a25ca7f0c0dd01be0b2a7d2c23b088a01da787c40f04093be621f804f00f13bae31882069dd316bc1e34af5887e013c039498d83de09f246ac8d51303022471e48d5849223524bcc42d00ee01cc11d804f1cfa10c47384977873a405a4b9c02f1fc125c63838fa491ff123c47f4969888240424b0c0631fcd257e397900081671c9c0594957895e2bd2498c72f1dd116a639785a88b4f1cbc2d343af873a0eba1d9c39d07650ed61ce83b4875b0e741d643b1873a0ec217dc28105f511e63988478925f1cc478747438e561d0a3a0c72b0e811d16395874488f71cc423d47c18e5a1f023dfc72d0f7d03d603180f481e7018c07940f180c603c21ddc39f07750efe1cf83be925b171c77c40ef80c603ba14ac27f05290a3e13f828e852709fc149406f80c201ba1dec39f0779249e19c8eea80cf017c03348cf888a41ca45dc8cf1175224e467889290eb233c43a483b92d220ea461c969125d20fe461883e9117230c445487d918621f2435c8c310d5217e461885e91d325cc4744905924e241247dc92711f524764ab893090ef25e443b491792f225da478c979125922d64bc88b4912b260444a487f930221fa477c91d1319230648e88c09073258441c48e192c22382456c971115920de4b8883691db25c448b46e192be1b82200c8ef080123ae476840091d323ac20048af91e21002456c8e908010ab645782ac915722b4156483b91560ab2007c83b001d20fe41f800e907320e40074837906e003a7f9c39d07be15bc016841d20513f563998ff29f6f20947db4fcd8e6e3f522fcc7370bf111362268ffc9ef31cd47bc4f9d85e23f322f7c5ef1f393e5e39b8f969f7f204c7df4f618e6a3d827a0c7351e813d0e3998f429e9f1ccc7a74b718e662dc27a2c7371e8907fe39b81fe9e7b0f7c79e43cb87460f2a1e1c3a307853bb61d18eec8f9b1cd43e647d58e6a1f523e7c7350f9d113e1d2844e8e9f1ccc3a7474b8e661d2a3a4c7330e911f4e39a87d2853f0a0c14f45bd8e6e16f277dc7371df5170639b85c08b731cdc2dc4ef38e223bca77bc7371ded16ee39b85ba8b7f1cdc2df43c987460f221e2c3a3078915a61d385689de31ce477844818e721202244c7390911120e39c8482890f1ce42434243888a090a377c6ef20313f1640b8fc49edf18247b74c418e56310283ec22f028201dc2078f7491ab2354822507b87ba39ca46ac8d51ce238f44a6d0791297013c21f8f228cff19fc283894b1237253448d4fe180be02447f08066a0f301ec6a75077887a105a260c4c30981235671e811d1a1201ec46a8d4e90cb258443280a091ab39ec73383d3023a342401388d4a0df08cc165494f923a) (ReplayFast.packedGroup 6 0x916122814700ed44ee3838744a2731d6c17c5137869a1a2a89ac189065a0e4a832c04f20c944ce3aa87bea2631c2c16c83191fad44be403835d0d0a3de2896c7050952036c7d88742a2571c843b1868b05620d547bb829ca2531f7c893c33f06dd449637286e90a1a120c16087d0a2471a043e95121867a0dba88fc48f125d3fe61998ff8983f12843a14b5f813a036a183c0f7060d2d7660f8b5f16ba171c5ad4c1fa23e17742e98c1ea23f309c2e58c22a23b0cf488dc7f105b61d0c7da836ea233189c33251178eba1f4281dc4b52075445625f8441082d444e2d285e69e1b1f1478645e78bce20f447251118ec60822887c193082a13142618f75041208b4345510d86be1f52885c6210ede1992884c8ad127e1942883c8911141223e0f2888f0af942de35e90b6a12f12fc84b488f91e2223a880c04b071143fe2008f3509b1435e33486630ebe435a87dc443029201ca873c0d50141251e1c6827c9117222c4a350c78f3a13d2861c6270d7208ec22282432186198a84bc4430a3d41ee25b88e89e4f024484b462d874618b26f6c43b078d34263188f26915f18c4863467d8cfa22ba216c21120f5067621684031a1206746a7c03b00d110b6684819d085a37b46a7803b1ce243ea83dc6231c3243e2791c03b1cef10ac0344e75805a106c22983dd20c624441d74e73a0de05560aa80729ce308bc03480750812006c1024e678abe1bf271ec4c90c6a105a70ccfff115d0ed601c85790769370e47088ea8c5b10f43164d97883611644a68911210d212e3ba853b09c520e616a8740833b34248808e75022210b46f6907b1a9e365c7338dc3033a011c7388af5026639cc048803721cd06766cb842d1bda41ec0468e3d1a12440487f803d1c3200446a780d11cce00dc1ce819d10f643bc73b84431e4506760488063109641640ce8838a0f741ec73350e7a1ce43d443083f1220b3c5c0775103883a0eba880ce671b2e440483d894ca20310b46f6808d1c7a399c6cb84590836353c068803711ae219c79a80a1210e024473b8dc32137110c0a9909aa1ff342473a842900d143be04890ee86b31da41ac87ce929b00dc4a64d4f885a37b40408d4ea1fb127c24583bca1f7023471e506388a6418a87cc579121116ae2d590789e3b032424349098c463c72259c3af121212ca2cac71d0b2943de21a88aca0df01cc8378074a1eb115c8738f71075d436686c8066a1e721ac48a5033847a40ca878c15502ae0b2a837c35b20dd421e29790869a13342421680871bd943be09b84bd01dd43b6025804d059541ce21890729f9705447e548f9923a23e27c0c1c91f02257a86ec3a321b9439e22b90e6a1d7014c16550e981220282873c0d30141439631186730c9d15a60cb8568a1c70b9407450e1840a08240e68355048d3ba621e8ee8a1bf14b426c50dd8c4e41da860c71b2181436e3b18306a1b33f641d850d78c521bf286ac7250545434e36290d18f3a1992047c01f011e06e414580a4a19f238448750cd8d8a1eba865c477077943262138662a18f090410550c591d2246273fc4311cfd430e7cb86929ffb189c21e86b51ff94306173874ca17f130c262868aa17b18ac10250b79f4a08ec1218147028a400c777838704f5428e1208f76a13f24dc478857ca0f3109c32f90618f461e4426090610df9253620d894ca0cb10fc03a4e7d88b2028273cc457075d2c962229026929b11641d7442da0ca10b44a6842b0206047408a8e751b2e39e47ad8e190c5601a4733801508b20814104822f047e1a2c71e86f30dca1bc43b181dd08e2199c3328b250c0a166273cc94d022a365c08e8e75020610b42158d4f1eb2427a4c0c2e3053d2536684894d085a01ec6a790a3130125366848e67129a2602650c83510661d743ea494d9cfa32844a68e7099470d643b487d4994310b43159065004e107c03388531eaa214446e8ca11946011c1e9843107620efc2b585a51cf21b0c3318403216e41e27e9c58b1fa542ee2af85baa173100c2078662a16f1b0c85b81f303d6400c0398077009608dc16550b784fa09dc1bc817b070e08cc85ac07300960b2a859c449090542b631386b90cc5419683281031b8604546cb809100c6047473a842d085642b470c862b1cce106c22c819f1ce20e8c84f8d4f087e2bd40348417002a2f04104509f9cce0e74216862b0052370c04884b700c60114850909f0c5610ac1168069002a0824822c68b0dca1bc43b190450cc920fe3618598833f00a41e9883f075e067c46b8867014d42c62b58662907f0e7402383d3107e236c1d750ada0ca3d6c21650a58c4e1ad43315065a14a41946a78d09085a38641078e3d215318ac1178207040a006c0cb807100ea05ec0a08307080609e43728763208b1b0c82250a59a1226048328d4f213210b2851cfa50d7208ec0bd8278a13308bc7bb5097897a23cc43e80eea10f12d426d5083896a4292822c5990ccd39fe2b983d11cfd39ee73d83b0a02323744684e7f8762169473dc8d111ba0efa5d8c3550d1503ee07d84cd099e08240cb86fc92f302d414f49698e3e1eba46ac4bf08763cba31fc8dd108d18f685688be885b18f421688d51a9e404431f863c91ab18f421c8e7d11aa342408a8d970206370c8228e751cf6399c84f8631216118fe4bc8af507f238f231ec63d0c7e353c0a48e770282))) (q (q (ReplayFast.packedGroup 6 0xd148f145a98b9616a284ac7072129382e21e8e0a972f107c5cb43b5883a0ed2895c329225544ee16a913aa2730d1489c4245888a0912924c423212142360a1908c92bf172c4af4f1f883a3c7c1d851d7865a475a8fac32f23e9491e31588bca48b20647ea45698c6615a27fcc7211ff13f6e0618fda889b1ce42264f9d8e2e3e72921c40f0cc9475621391d4a4830e0413e5077898a41da91fc3d120e523561d188d4a47b0d3c123523b8c561992181c303059548e622983cf235948de3928592a46b08c417f4fc39f861a3a2afc55f0be63bda8dcc03f2371003e433800ea1f3084487c523385fa08b410152318c560bf4103522f88ae0ed2916c4750a3d48ae2c681bca4530bcc3a652278b4a25da831c4b70836418a33ec4350cf948962299082a19318ac8644975908a25d43c15223882e41061d29040a4431c643a4521f8c621af479f521d873e12d421788aca4371a4c348835f0c5e2f0628987d081fb03f45e050f7896a43da90cc3d920e51a5e0bf918a8d231a5c2078690a25347dc0af8838a19710bc86548cd8eaa233489452178eb21e0a90ac7090eb219043c052138e220a42904c7092411484627e892ea41f1c0c2ee920d85ba1d02905c31d034e0a3a904c6490eb20c543c04d5b85be356a903c66b0f7d477e1a291dea40b05ac89052038e021d0a900c0bd01b547fe0e381e4a3fb1c3414851fb85b61c04187875906de23364668780a3f3183c7a551f78e0e0a3a8fac2e123e71c8414e51f190360bb479251ef895e43ae38390eaa3db19d43f4875b227d47ae3ac82f8a3d30d743e951e78eaa1f028f2d0c11e9606fa443c8c51fd61efa0d7c887035d446e380911aa3c71d6c3e04dd78272375a8f0c2e30e4a06d415051df8eb614043e0474f8e361d3a8eec3510725476e173829e8e9f0b9c3a751d985ce1c6c14e51d78e4e02d47d54e078d8a1e7c3324d718de61f3a69cce071a7204dc6b84e07827604d470351d58f5219928e9c42500cd47467aa88eaa39f0e8c1d291889feb0bb44078ff4923f1c642ce414b8f92052c291485f90be247a736c3650ef2200a689ce6d0426344a8c3d1870e811e9e3d386fca39b013c01251cb88261a628e4c2e50535471e0249072a38b08ec83251c38432019a789c0111e25470600d8597078d46fe21891a8a03310c480c91a8a37b157c2dc486380ba218c04f463f8c7e01728ddc0cd0a5206328dcc299037146de0278ee8a36b16442c486fc8cff01cc03a8133044219fa84ac2d50525423e311900891630a041a188b08b5307242ac85a885ff0bfc1034f0f87ba4252738c22f1ce201a400880151e1e01d2738c22f080610248478e70a36710ac8d8c62b00d20054822c205041208b482251af8a5e12d421088a8a35b107c01983aea357064c17f8208a353011c1df51a79216243c78b8f5501de00041d744d9875e244426c51a580e60634025804d2019468e0648482a3431634330447f82822bd204cc4cb08fe0264227519f82922bd28cec37f04e9431e3cf86608db312fc2a290c688cb12fc797445d88ca1b6422e4b5f85a62d7a497c0bf125d43ae16a874280a30144875519b92de1d128ccc1e51f5b3eb43a25197832607028cac44708bd464e1a9918aa3230d440ae82b50725463e76183dd1d2541de1d190768f8715643e1518d809e10fc1e250af887a42ba8c5c2eb072546260618484a30f23c44b240e185d603841c9518582be0a4a8c1c03f016e007c0df4d75808e20da6adc4a90e0a1d0a6acc5131a8f0d7c3e94d459ab234f46a2856f1a8d35666ac85730af235d26accd5b0ae235626f6c4851bda120a8c0c72b05be02ec41d4fdf8c220faa682c07b1a612e5e20e8d1e9727024401780f31fbe019a5c8cc151a092e1e5c38b9d17220c2c5cb4b87970e2e4c1898b88970f0c3c18c8b86a2ff0f741eb8e80a2fb3a9c8bdc3d31d1545e605f88fe9d0f0f741eb8e868cab0ee475b464d8c9a0fcc32a517798e2020c64c5175805a00ac6454b7983be2de28b9c1df051a06c28b8c2491eb945be35b9118a2db3f640334e3f8eb20d0c4b188b305ed13062c284c0818b03140124e1b850e065c2604e15860e44dc0c64e0b8b6a0f2a61fcd1f1cb201fc6b44c1b843e08747054c15982a38fc10c8e14982b084c1078e1a9823083467f4b019c862bf60418d5495f7020c7274af18106359a575cafb15fa2c04575849515e12c0624e849718352bf657d8c1115d212bc60a4afb960230fc57d84ab15f930fe25884ad187d2c06249849909362c028b5cfeb124145a603f8d5490731c1c41c495392ce254a8b3c415081a30e639b87350d1d30de1ea83d11d1530d602883c695f30f641f08ea692af2be44ab8c35092e124461c4c35986e128c61f49578952255c24e8c34a0271f14809516580920efa8b1cf3509c545863dc8506a2bf0bbc0fd5009884a4024033515d870209e21dec47700920ef2826c7752099456e1368204a2b34204053831309c1455e3be84e0a2ab12dc45f51538c5608228a8c4552105453e48884e0922b21f448a514d875e244426d514b808e0ef28a4c02d07ba39e28a3c1b9037a18047cd51458dca1d32334c7030e7d198633084090cd1450e341914183ae16ea805c75d0a1a3d823b0c1cd0c1207da0e8c02520160744165475f8ebe1d8420b513f86921efa89ec5c71261) (ReplayFast.packedGroup 6 0x4c2c75788eb1c6200e41d788d111ae236c46e8f35109e0904770920b09b63b5487d804303ba49fc24b805c91d704747668af502360fe4986844d822a36b20e1c1491daa04747668ec325fa4bc20a3c3ef172e347c6818d17028e004487c8cfb007e070c674914911a2237487d8af51a364bfc68a41c38292346c25e81331a2e00fc67491490122441446841479a2e340c68f8b9700c60fbc1ce90271a421a840a38af51a2a113468d81c31a32238697884b7261d113668b8063073a12f423b92f311be49fa0e1caf51a2a110c2a3926904424c220a3cd1f1a06409c69086230d424b0467d8d1718d6319c5cb806307de0e740a38149028a346c25e843524fa23ac46888e11cf233a40168f3d076234742b581c325fe34540279035052e113273cc0371cf1409e68b8d1f07de407c67d8f3311a22374120902720ca345493490cb1a354c4620e839d1c1e396c7278f33261f4bd446852cb9c563b3c9658e52a3a310741ce8e551c1e396c21a91d083d310d40f448bf9b1e36a46d78215086a442243ec063083a0e747648ecf097a188c21a88f310fa22fc08a8da6a61b106c25b8063073a25344688f17115a420431082f511794c2e57a8eaf083649a403b8ed5088a04547708dad260e414c4a684fd202249fa984c431200e12fc23a852324fe1edc472894f20a11a36342868d0c2d2456981891522a9474603184bd0c464742259c0d509654c1e4a6891126054c160998af4a60712dc970c45909b54ab612092688a431ce439a8520a54f08543be864ca3a34744799522d90163de2226c3a3087e419457a8147200607440eb844d079507de0e681f6a2970d3c1c843efa55a0fbc953504f821e3702812c0d1051a413a1f7d0251cb2378c1f78e552606394c25a914a87df40946f18e59260a394c1f78d8f0212370425b914b9cea39421f7c443083a4bb44a68dc111a2054c26588dd021e2bd40ce8e4f0efa4b841f78529245a452a982d0251cb24c0e20e8de31ca24c0c0918d8ea60743d40888dc0a5f710741d88f570ca54096812808d25f54c061208204a5f7380420e8dfd1bf24bec6fd8f0f25fb235c79a920aa5f737e470092fd25f54bfe02390caa5fb107401680d508ae452446b886721d204446dc52fb8246360297cc3651c094096046902525f204246dc8df9083a4bec6fd8f0f08a612dc46b8f350242455c0ce52fb811a409409192f99bf210740168d812292115c46b88671bf2360406a80e321d236e40a9811108d62b9c57a83e4a5ef035c0688da481e70bd407952f58c4610c445652f38c4610c447452f188363c3a977c45721d14bb64a68f711cf94bae4148394a5d311dc2408a62a5cf08543be9108a5cb0d4c3e95027888a010c81352e39c26114c70852c988ee4b22970c94d08b2458e8b188d6a5bf0fb41e3518388a2460a96ec4291eb14b6e2d783caa5b3188c32852d7807a403a84fc559213e169a96ac93912d54b4e2078074a5a321dc49b895ea59f21144b152cd888a1cd439b82410c621a62965c6230d424b0287ccf3311b23ffc87c8b251a414b2606984b2a1eb024487a52c788d202da962c8d91ffe1932793c0631e4d4b0e18c9128a58300e42bc82111e3d4afe1418287037d12ce01b845709654af606082caa577064c8dc4093804a024c81952b98c463c7a946c43f251939f601680d1012239f282bc21520ad3dce22181531ee54ade2268024a56b12dc26d51098c461a8488452b387a63aba216cf1721dd07a61ce842c838707a40e152ada562023495652b187ba3942957cfff0ca54ab61ee8df885570f7476240078556001c0d552ab87ba3afa954c7b91801421e22c9086a54f33cc0468d02a4fb018c93e52a58b1e1bf2951c24120c94a861ef83d31d594a7e68e83d11a2941de2149076a53b08dc03b835104f14a6e0dd8fb904f94a660f6829703754a5e28b83ca812b04c404a812ca523107c0199291252b3cdc033415580960552949c08719054a4625b84de9e0b3c1400c80fea51f101c20a8664a0df013c57a814520dd4a3639b8739009e0f2a945c4571fb3019c7ec83aea0a725348299154a5130e040ce5287870e07cc13e52858f521982941c94d1fb24922940c62b0cc5490e2019242a4ff10c48a5527d897a22b293dc3dd07be3b0293cc6c3234149de023923ea4eb12dc25a8dcca4e712f409b80f0a4e318ac117820685ff18ac11782fea4df223444a8226a4db110c0a98072a4d7064c5d8c20917620812934c443029201da933c017004606e2932c4850a4d498e2218078812b025407f52618806103c333525f8e4a0a7292ec6e50de2166285ad0032169496e39c80c9059549660a68eeea4af0b848ee525584ee09e417481faa4a70c941045069886a41a2928c71d0b31493e060906ea49b0304072524b853206ea466c7df119945ce01a917281f7105407d463d806e18f287ac03721e942160319084a3f71fc48fd522f9eb646ca896c2df22594476380911c9cff00e473f463b87fe18ea912c41d245d482e20d9224a2530b54894517f8e12482a0a5c54902950ef621983bc9e1f00b4787517da2fe45f28bdc3d722f53a1e1f08e869837085c60d498d8d86263289ac2e122691d861788760983f1c1460f50f9883a43e2845c037211525c613f89708d2f0d4434b5211891648428fbc2d523ed45962199164a3c7)) (q (ReplayFast.packedGroup 6 0x21ce21a88729aef1dd484e4d539f3606fa6a2c07b1ab934be46b8867015134b634e869f1dbd10062008f3509c1064603d819090e71dd4311841f00be0e7429684b521ee43fc49f83a92615064696581908b5b1bcc3d545878b0e15a62d685688c9b07bc95d41918066107c69781910ade43620c8c64d1a5e35140c88f3b00663c244398edf0d3e3b72439c19d1dbe49f476e464d80f619346978033083e15bc1d888d91ffe43e44398d448c9b01ec697864d032234b4941811f1ae534be03d8d2e9a6b42ac4a64d2f843e067479d8d6d1aa61aa4019841f0ade0ec44688f1711b23ffc10f864d1a8a34bc3ba811f1ac534be78481930c964b141ff86211a6a34bc104809101e5354e0c88d668457079c11582728c9b01ec3264d5189521d12326d2d91a8a3cec019841f022e35442b783b111b23ffc87c8f091aa619346bd4d5183224b6479d8d79022e35446a2930f1e1235da987c777211f00cc847530b8c461a7c32552d9843e4c2a962c6230d3a192a326c6a90eee19326a2c07b1a894ae639a86909a8b064431b8033083e3512945c033083e4a2a93ec6232631492e86081bea30715e49628f32a13b1a7c96c419180f6460c84e8190a30701ec0f78191043e00cc20f8d61033a4aec69480d51cf2115c46b8867262a028282ac5790ca1064603d81909fc3167c220921e83230644019841f24f9194634f92b8832301ec0c882998066107c98b8d60832301ec0f78f3b006635b47f081910d363c7c2b5924b2635064614c8f3b1ada358401981911aba48e432842999fc207bc14c869b26253f8631188739e1235aa328c1191ac506460f79241033a1ddc6398c71261e037406f81ef20aa16bc4398fe100a2064214ccf3b1ada107c14c88d91ffe19443bb930a853300cc8c182992637067498cc77720114c4e0f792412626067298bd28b1a514c4e79d8d6d0eee00cc784930f9ad6423e34f908ea61b1ccc39a88329e7701ec79d4873a0aa21ca84ec21d1a7d3cee84e930d0066107c31b8f3b1a8b35141d888db10b200cc20f8d3f043a019a79dd09d261a0e34019841f1e76087c987856f0762236446888d71ffe3c5c4338f0926261a6c6b5819d0c46192c3b781171a52047c6b1845921020a2c0539315812204146985081866a041417a90811a614c4e9898f09213a4c34019841f261e15bc1d888d9107a3ffc468838d00be0e7413e81db1ad6188c34e90f70c9617ac6b2876f0e76152441a5313a13a4c3479d821f1ac646ae08f819c9e773c249878f3b0c4635aa79dc033083e15bc1d888d91ffe3cec34e8d6a9a6b18843118d53235634d2988c6230d3a3fca987d09d1acd4c361ef8d66a617045c0ce47c788a611646d240538d8e10f42d78053186a1f1c7775309850a4072029c6c700a54bf66b083cf1ab948e6019841f22da48e2958cecf08a63b12774c58f0e4206ea029c43d0b5e3ba430e8c3500a61d1c16587c784721f1c348509d8d8e0e3403d92b1213a4b2e1ee8d60a58315e432952b180ca087413e81ef1efd427603d8033083e427493ed0a71a7d474621e85af243d455e2cf921e878b013c1e2408f8e5a1cbc33d4043a2ae39648ab80431ca1004e009808ea307107c01983b1235a15ac8c150a7a2da3cca021d1570086107c01991d11b1e115c8a4808701aa235c46d8de310ce2164033821f033a028408290a6a3a3455c02191d1043e067404381171bc547468ab8043083e00cc0438de30232394c8d3d16d25e145ae30583eca2af022402151058a8e408a87cc6230d3a3cea865c56f083e00cc34e83d1244d429e0488dc0a06b116425a9156a04f10bc93e4f0f810e37fa47bcfcb1df123ae35086ab1db918962bc856f1c5d12ee31284bb115916fe0eb85be8cfb1c742cd43ef8f8245ac29e414781b623dc8ca4043873a0fbc02183cd028e040c33e918f22fa0aac20e804f087e467c1e390650c46167c11092ab117e070c35092b0917f0f746e4487d9ca20f3c727467d808618f61e6917d009e3ba493d43f9896e18f20e1c063097a19f20a3c04307ba345a021c3ef0086051c1fc81031ba237246e08dd3083a188c350811d0236372c0e1819c87f3051c02183ef172e347c6818d1719d6348431186a1020a06740838d190387415c4a08f551e1d051e02183ef204e040c6e88dc9203e36fc79988d111ba090493490651b9a4bfc6e3404387de051c031839d023a070c20e804315ea21f485392cb096e4c4408d819d07f21df410a91091d8a38cc229914f1e6521f61f7814700862bd40e1841d023a018c1ce811b033a407c43e8e511ca6396c7278453096e1df497a890b09c121f680f83ef028e046c0ce804315ea070c20e811d00c60e741fc821510fa12dc3be91091d8a04541f2845308d62e7a43ec21515ea3af408a83e508d6369c22b8b9e83d3114c4754043838610741f78147023a018c099814910fa010c8e892cb096e046c0ce877d03d2114c8d384e083d310747148ebf03d23b12021c87d07de052409981c3083a051c08e88bf008612dc229811b033a1df48a7841d1e1d010e7648e2b1e66234446e8241164a419402190cb1d5122fe08e8ebd20a604546d2487da03e0fbc0a3811b033a052409981c3083a0474031839d10fa12dc829877d022a22fa475d14f25e1070e1f78147023a39647618ecd0836114c25b81c315ea) (q (ReplayFast.packedGroup 6 0x1e741c9516d99e633a468d8d971a312efe20d8d188a6733cc6748d151a36345c29992c897772eec59485d3177d0eee23b83baa2c3253c33d44b98d8a12e2345c76306561a2a3d3c50f09051e563ca87a6a1ff03fc191827ca19714ec76450c781fe04ba0f3c1ed03ce0b2a840c4b709c134b64a688d71e6a219c22c905301224c0c09991bb01410a6603d82991acd07563dc8c1c83a307440ea82ca9a0b035422b8ae6853334b4682807b053134166108d2d219601ec361841f00ca43dc69f8f6b0432067464983811ac609f44a6845911a2235c78b8f35218e4784840876f09c212dc0828d04a18f1b0c33090c70ede35b427185371ac143de36181ef0b1a4a6c93c50cb80f634b469450b9a2222ec2853c07d1bfd427625484a31769423e6fc92391bf5412677d8616a0771c543d74d2d80f634b46b0501d883e00cc94a8fe38ef240ea79fc1371a6134b6696841f006601947b58119234e358a696c07b1ace34b410c8c2100f634fc01f81ef0b1a403a789c77909c5308603d8c209d7715ac940422d845a48c2696cd2d03393ad63d484270ccd34b603d8065022e3daa649c6c3191f18ac8ea4c21896635a25dec6c321712e9e21c84bd027645825d2c6c325092e8e860874d0e2e06fa11cc3530d2908d611a823897431cdc399861c97330e0c13e4b8585060a1c0dc49778c623cfa11cc239059525d69278072917f3bbc13b485984624072259c08f0066107c2598f3d11b62164043807b1a6e019c79e88d111ba023c10e8ddd1e12252c70192771bed12ce259808f1e1d21ce1188fe28967021c25945a191ba2142259c08f096607bc6ee821d1e6600cc20f916c896722fc784808f096616847018623006608bc439856b1e3e1a6c13b4873917e21cc25948bf8966023c2d08033083e429c6ee45a1811e087410f8ddd0b420672439c22f1eea3c4c96945a1845e3dd40c9840f040601d41398011064206e22bac819218112ee36384b9870609e2259c08f0323019403d8f6a811f0644259906522fa023a0e1c273071a1b22047c1912156023c0c881c3096641949348edd1dae3cf446888dd25b1070e25981c3011e3b8c0ffc38d0d8e09e2047c5a1032212cc8328033011e12ec31181c302c6092425c83e7071a21cc1848ebb04f22e645c281ff0d360cec1b88ba31e3e232433c857512ce2ea44068ba705b61d02439c19120ca41ac1f380330976188c31b841f073218945e583b11e3e234475686730dc723748df45a1832212cc2d081ef2599168625981c3011e16840c8906524d21b8c1c682788dc7070c71a8f3311a23b6475988dd25fe3b1a2d0c62300661a6c3638f1f0af238d225dc6230ade1a7478f44b98c4600cc6968f1f0ade3b7a047c21d011e12cc719819120d63dd479d8193081e079c0f6923304060a1466a90b4811f023c0c884b320ca070c10e821f10e60f9c93486370066107c0c9906b1eea3cec91982030702103c31981db03ce07b41428ca304f242d434d86e30b26333c2b78977179619e4612408f832212cc832926912b6070c10e821f10e60f9c31186370066107c02f839d073238bc2b7869d076238b461088d911a21b247ff894f107a43dc25d88ad071a4b1404784b904e6076c4bb90cb0bd61684647870112e921ce944827904e61b1c0f78e34896708bc0c841c38966070c93d44b3838612cc43981910476419478483e70c6e0e643128ba090e712cc0e1819110e622fc76e86a921fe3fca45fc1c309661f5c31b86c903221a7c4a583e7174921ce3eb86370d9200cc1cc86250ca23b743548bbc89670644855821f033a0e040e187d7032218dc364822f04f109163bb909c846f0b748cc41c3846e070c0c8824510e645f41e691b7055509168be919f255508de11b81ef1e76064211bc1c30eea1f5c0c88033046e12cc45f84450d7a091464986211ae315e497d48bf8eea134c019841f1c6615e479992fb11ae0ffc79a92b120923b12259c775211d08de0e1821d1c521dd4019841f0a6e114c8b19102838708dc1e68191038646dc8be41c3846e0f340c8841f073a12cc955917d055610fc57a9065009e0f1c311869f028208842cf81c3117d12ce8cf917c846f064425981ef046e08ec7d286bd02f609ea11bc4b303de064411b869b1ae108de2598eb5032200cc11b8f1f21ff18841178f74846f12cc0f78191046e35c6920906a846f0644259856b1ae207bc75a90ff07ca08dc966d06b1d770e0413942378fae08dc13781bb0fa62e648608ba90fca2e9a6b8c1ef1e2643ea122c23b24d2091461c8d710d2912ce0c884b3202a006c11d92cd261242da6b8d0b70dea1f42649cc93192242da259ceb503224bcc3eb81910066107c328857921fe35c47168e291c4a14c475d8477020212cc6c252f3a1fe38cc79988d111ba49f476b92d99d624bfc762527d845e49a287fc94b032135c66b88e2aa1f30afc2e04eb583223ad40f78f3b9e7641aa6b8c5471ae13ad60c88eb52157405400d895c9e770e04772c22f04e53ad610e8e331c5606444a58eb50a8e0874714821d020e3aee716841f00be0e7471292ff1b7e237c25e92f29d6b06444a587d71ae20874714821d083e04646c28e7911a2237471292ff1c5935c687d9007029212fc22192690096121429182371ae135ee6bd83db07a23ad26bdcee5079e3aea6bcc4371159) (ReplayFast.packedGroup 6 0x545d847c5898e132420a84410f8a1adc8b786630d1e1e5c73352bb8f3e45ba36cc97d0f01159e21386d883a7074c2b385bc8127064c049519b817612c4458919aa56f2094300874aa5570bb438b88270e9949de3f892c2a243059c8904e378376198471b526385a6027414952198e5e15649685217a42e084c1078e16a42f38ec10c8e0ca39b490c34a51bba37647345fb87e9189947363f387ff180946ee3fd87f90fc22fea8cccec70a5a3af28b6d0051d7d458603a835b00e514463ad82f68a1714442858416a0df10fc83751538e321d32887c353069a1db287fc287050a080a87ac285248d43962058074a127013c21f83c69973324c65c504983de16340dd4f73850e0a0c01e81b89e1f0a1c14483a3239922be1438285115d39ce3ea882a9c370a141418269145e0c2c5224d2f8df21bac1438283007a2e142c981c0970b00f45c24859850e0a1442c4b8583de2e125c7c6370df21bac1418199051a086c2bc859b171d324e143828522a52efe11d84450c4e1ae43494ba589963dca576c70d242d2b6e211841f1d19246e3d4927891cb07bc2c692790376187c3d191da878b013c21f83a3078a470495b4635845e3be2319c3dd09650916212821f048916ee2b285ba8a673b442978ed88983027c4a580871a29119e3dc8ada813f39c400f8cf31bde0f4c2598e012132007c642809f1bb90c0e2c584c0803f39c400f40f9a2c2239200fc087003e343204bc2eb01d1007e73880970a66007c84c80871a3e4bcc95d81ef1a39025e00f90990a6600fc01683d308622e5c0438c6b18ce347c07c862325e608bc0c982031eea246c68e82f5082618d431981ef037a06e42b5858f052e0ec437e88d1012e42140128ceb009a012c18140f9972e00fc01683d318d6319c68f92f3045e064c7ba910f1a3a18d431981ef037a15ac2c783b10dfa2344233809701f1007e0438c6b003e33ea56ec41f177d246e68c84b31d9914ce73885328c534bcc70045e79a5e0eba299c91b0a6634741ec8ce919e603442d283b70cd6038c1f58d1715da16e437b86e71a1a11bc68245339236179c1db866b15ba18a46868b971a1a0f4c6748cf3076e038c29983e51a2e12fc87a8e791a0a234446e92c895bb179c0f7891b19d233cc68c8d0d07a645b49768ceb099649b47b981310022006c19381b892372b7448d8f0f24ee237c4698087083e36048a48df88c5307bc2c686c324f2109c5d281bb0cc61c847dc829f0c5209d4173904895bb246c2f383d3096643dc92c491b810e37ba471c4431ce5141636285048bcf179c04f8c85010e31aa2f3cddd010e33ea282c79d0cc1113e0239218864b04dc87784bd23750bfe218847725fe1ee4471891b0a09027e738801fa55600e456e801f07a6011c04f8d1f19e62efc68c8e7f1a3a1b0c192822f24e2493c17f82f5003633ac22788d11e2e424c939813324c6346a227c3b10ad60cac3304325977e0c94076812c864b493c00d822f008e39fc68e86c318ce4664675409f808e107c73f81af064a021c6ff86c3045e49c4927801b013e01d2192c047083e39fc1e98039033a00c44298f55076215ac0438dff045e493c00d8bbd00e906be0438e00833f04dc283409f84f20c94921401f813e4aac56e801e832f0f4c2b985a503c2179c93b401f808e00e492c8197190633cc20f8e7f003e37fa0cbc039010e439468e863f01ae345a00fc6c3084e0f4c927862b2502007c0cb86650ad6162c3c883b11c361bf4468846701f3113c46e847524fd027e9558add013e0f4c92c81af01f236046798dfb00be107c22c9283033e0bfc0488db881f306bc02383d3010e33a46338bbf1a3245b49768e7f088633ac68e84cb02a61b0c94e81551ee603e477790fe835f0f4c0ce81af1b0233cc6fd8219250506be0ce83d30072021c6748d1901a20a3422c8d2f1299027e9558add008e496404f81af19e6107c73f8c931e1d06be01c808719d20344315863f23aa1b0c68e409f884e011c01c819d25a63604679841f1cfe06bc787400f801e027a969c039010e33a4068863f21ca347292cce01010e347a0d7c6c30432493c940818f0ad606ba8ccc27904ee01c41a89258a1cb1b0c213822f24e218ac13c834d04ee19940f9919895bb4aac56e83d3096639c467d4adda5564b4c1db917d07ca12cc9668e71076e45f479988db109e234446e84b3007210c4633804725e6035c97f91a91a3a017468d81db0886055456e821b033a08bc772807700ea0dfc02690f095bb167c79988d91ffe12cc2bc8039083a188c78f865121ca1a6c691861d0e8e08bc0748adca5574aac6f752fb873e12d46e192fe871309ec02683889aef10846bb52ab810e4aaa969c3d309664b4a979cf3d202249da8dfc775261541ce2d2869d07b207842b885e7237d18fe1ec804703c218fc83952d985ba0792969ce7119e54b367388d16a5930edc2998ceb24fe110c0a9847509d6147a958c72105454aae7388d0c9117222c32751c38886119279bd2491e6e4542018c03123854a6e1468be0a1a7103c20190d2a52b27bc0d289fc813f00d4146809ea51315546244ce7a512339c01a8cf8a51300c40178d82835f0a340d780669d5f3b6c1e88eae82ab110c0aa524f845e42f2913c3a7080a104c33292510cc546ee43c89190a0d46de2b99226a34f0ffc2835199a3aa))))) (q (q (q (ReplayFast.packedGroup 6 0xa14595883912c625947f5891716422bb45978b270a5e0d148f344f99646207c59643ef915e324c3668cd1257e0fbc27c8825102e2d5a27cd2bf1926334445786cd07de0c242e18cd30fae1bd437582b9057a0a14141866916662d044e98b5713a22d5440e87b3100e1c1c41c8b5309a613cc5ac896312da3c645a88feb124a25fc8ef854309ee13e427f8b0b02c644240ae84250222319a334c3090fae0ae415782850506204c40f8829071e2e0c5a58b3f17022dcc41c896302f63fac8ef8b0c87df0c242e187d705720abc14282830efa1dec98e8813104a20a41c781630cd2180c5648313169a2d145a48b43095605ec1f78b0895932cdc59e8b3509564d5a334c163050a0a0c5658b39166e2cf433484af030a2b22565c16306262d1c5a28b490cd206142578acaa63b0a141418b3306262d0281ec285050640f4598c28505060c3c18c8b30a57f22bc64986ce9fdb3fdc7f64c5d8ba22a9a457c8af0d7e4e02457d385257e020c04488af18b94afe15782bb27064e1412481fd270e4afc98e808d2712092415c82af05060e4466b8c831922067408a836518ea0a3459953898236320a9c3c2af057609240fe86f90dd63dcc2cc538590b2326295fc03d257d4e0e35e93819932020c4578c70a6ff32649bec08918cd4dee28d835f01921f443798488a6f30d1c05d88a6a6ef145482f53758d261f3a9afd35f18d54dce3b69040907f20fc2cd5371880a19942cd536f869e09bc1cb536d85ba12942f28744a6d70d4c3e8492f832224ba9b4c353101e0e5a8e6c62723994d9e0218f5ca6bf4d7c64253658eea14ec5db4af995f23a1a9b1c3b91c814d864b287448cd34d5433446df92d6259448e8fbb0b021b7c22d4c7f80ca021c9a94c6f8112394a630cc7f18c201f4637535f8116326a9aec0731eb94d6e20284130ccd0fbe3aa850106960fba9acc0ed22714d5e39f935592da24942a151cb8816472a89fc675227d4d4e67980891bc525fe25087e312fd4d4616e8c1ea69f178c906534d9cae359c0428dfea697131427a52eb83164baa4bfc73f12fe478a9a4ce53268f020c6b144038806101c291516da33245b2853d0a71a393eb60e3823699eb071c96c82dd0e0a3eb2678ccf5013e33c2497cf6b010233ca281c503125d4d1693d8e9098a33bbc30f4b7d833a1de43bb8e9e96f7196c2c9417f82fe49325bbc18b01d12d762b59347268924b65ae892d0b92177c2ed8b7c925b24b42e885d516f524b65bb85e518a10fa61d185c307d22be4533892d14d14d1e2ee85d713c94d164f38ab70bb22a9a8e4c0af2391438e0c290e2a68701341198070a6831d8c89b533f9c8645a68b48d0c9a271a8474a4d0f8842109468743c18782121210bcd13042a085c683451191661442873c02908aa439a425c42110954cf628a868e8763107c1d8533b8c56491c0c986630cca16442c490b90ec6410437e84cd082d34b620d8d2ca6731d247a187150cbd4cde00a895ca66b3e543484eeb84623baa900c49d2401375e38185d70e8136ee3b287cc912f07341234225912e089269cc3df096534ce69c8dbb1bae34ca0d8c4ef06621ec20d4c62b040d000e0d8800303511dae3b58bb0a66715e42b88e9c877b0ef48088f32a6630e8c1f44ddf9bbe37ca996c50f1e391bde37b86f109a135c601c8d70a5eb10bc97a4df58dca1bc42cd495392a61d026efd32d1bbe15cc6fa532f8b8a4ca2996c56f0ae2376a995c5fd1f994ca63388986a64f261c74dc66b1df53a1e9508e871d354c9633a89878f7e1ac44aa8986a647177c911c1a51c5d1e4615f82b103e907a620d81e88caf1e4432b87a3244549ae97f90cf22a146b6048803715ae46b292dc62b24d5254e4a986b0a2870b8c8f94789839a496a3c2c7850daa1e2285dc5f522850dd614182e305950dc62f890ba854b0dd41528370a643203460d4bd1863a0c545e84fd18e0e3f4441c531f86da3ed441c519989ee40148cc4bd3861a0c6c18b8bd29ecb4b4c7b28c5918014c662159318a63b07740f18e2e922b106c48a52d38f6e4b4a576c31315d9448616c9120a37f10848df401f82c6007a79bc4231e6d409e1cf9026a607106c981530788364c1a837d28d20dd47ee19c91fa87f3106c1fc52b785da4ada931c71324c514461a28510a57710ac95d52358c6248d2845c41b21153a8e0648ea28cff10d433f50a180c64282431c02910c54c6e3b28416a5ff0f5c97f52fb91be234c978463f805618fa97ac3d725f54a761cf92f4a027110480948bfa02a012c11d86bd253a22fa861d015009e430a880d0150486440298cc62b00d2105c00a80fd04114c5e85c8666a62b188c70c8908a6271a3c7e1905ea61f1bdc373846c9d4b064c85c45958cb61652751c50f216539363be819c9a5b00dc6964e499c923a8475286af1c9539267518e490d523932751c6ad0d563a8a985c3230411306e342835d0f9d305660d8c14a5934b247495309869e0d6c0c652f398b23d9462dcc5918b54b4e9798f6518b24b4a979c7e10fd21f6c6014c5b8fea316a62cc7fb0fca3162969c7e10fb22ffa62cc7f118b1496e1ad925a9b23391472f84591b214b4613582e922954b2610e82171c19421e7498d01042233e20fbc26d03ed1a2620d90868b771a240eb85baa587497c32f516fa4ba197a82bc62308421a8482b4e6780d2) (ReplayFast.packedGroup 6 0x105a5acc2b1056a05f407b815c9303064c4c092d696af104c0118b55869a0d3c1054b53882610143c9866496a3104c2028662969f3dac5a6c405002e01a25a5d2cf0e812d263c9935a968f0b547e84b458046005c0e04b438e3e11a25a0c78b0f2e41023c9c7930f4a410259fc4b50eea437a59ec195047a42f2595c79120e103f63158445048242f4103801b004601e407e8b2a96731c8414f4b37812212dc22c894d11a2235c78b88671e6a456228bc517234522e60e586791261221644288b8966b0d440b04757838e09440f2455b8e121d5c2ad86e0966711641ce84db1216243c4568f550c4242c484548e9921a23a488584de966302448734b2fa1a63cba28ac44b0a2a1342596d0b90cc92cae315842b082d2ca640787ce964f0ba40e681f4964731fc681498193020702590d16102b92c4e97f90cf21052c3620e877d25e2114c8b14b0b8d82434245fc445117d2c2622b80d5005639e42f388d711b60684433884f0142001402e4ad1808e39fa567c0611af1024e01f8092914b09fc19e8f1b1591051e24880bd0aaa15340b184d3028d140e382848f0a0622943a14acd85da1d2a43bc705088e21da565c35b25792b263868319051d1186223809d08c12b0e38c922893b3498c7cc8b5e88bf1b5436e845e93a70ccc7d149d1865a495a4bfc71b23b525ce38d82e70541032e38184b10e89031606580c492432dbc2ce8715106123ce48e88a082b3128c05d816916bd031e06380f706ae0b2c0268158915f1c643da487f8e160a44451884311f625f422f86dd0f0521966dd8fbd0cc90bfe29882fe8ef704d465646f587a60a6233bc4e908d104d609a86768cd30f4c8d4451b8c4610e44794135826a067428d86690de91be60f781ba8cd304d40ce851b19060a1c738808118e1146e08d8668826b18dc3bd851b192204d408a8b8f18e904d631b877b0a360a1c73881348a3734bc14341359922086c2bc86f90dd618dc2cd8c830ef60ae415e8c710a36056463c813516251dee33486f5a526319a33bcc9319a1146e31b86f50dd61bec088810f198e1ecc0ce81090efa31d4238851a8cd319dc14342ff87ae0bfa288c1411f490fbe11790fe84074b4c9798c068307060c039402f840600bc143cc930a223252017cc93050e080c0178cd1042245dc0218c8a850f324c04483ef04060a1c141877b0c0a19a40e0477b84060a1c14181b90cd300f46318511808645da1f7c20305760abc0fe86f90dd60a0c2c981ba8407324c1f7802f19a2080c2888ccd192215c410d819d1ce2043c08d8c7118f2320c0938121026a32b466383f918e9146e22c8c3c8a230fbc6688511005d080e66883ef005e080c288cc91043a319a101c6c719a20fbc01786f50dd60a1c14282831922086c0ce820304de0cd409387aa87df0a1c14185110d862e140f78cd1037206ec00886030bda0a1c1428c67195a12cc1e9820907de32f2288cc930df21bac14382850506164c28d81ba89ab013c21f92de805f00bc26a8511050e493c66844ff8886151c0a4902289ab19a401784ff0d8e13543bd8cbd195a0f4c66b8c9122ea41523bdc02f12961442377c43f009e46342fb83ca8cd300bc27f8b8509aa14443348677995a023c63344ff8c6e22bc36484ff195919a62608c828a87172c91145118a223e4228dc26d0405144626a802f0d361be43758287050a14443618b85195a3344648883f22ea188c2bc8f1f040609b402c8b288a2332b445786ef005e1be437582bb055e13fc3a58511033220fc0fd8ccd0ae62eea288c4ff115e1b247ad8c9089ff135401786c5199a4c4466844d5915e334a144d02710a100be64c8289005e0aec15781f526fe3d6c0218cac87df103c1e3402f993200bc0ee8c911ee64df2144c08318e100be64c88af0d36334c6498cd10c460fbc14484d519a21bd437584ff033a40f43d98119023a00ba27fc11b022e00ba26ac4d5198500be6338c75005e402226ac3ef19060d8c27f819c85130fbc95f8b31033a0a2466184d509ff13fc09384f889ff320c37582af0df60af466384f9024231d4072846d01a6115456844d58dd61bec08f811b1fee045c6638c6718ea115479b8b650a923322144c3ef06c21dbc598819d115e324c3668cd1257e1bd415c85290a2220bc3ea828909aa048408b84f998ce022c64144d589ee2cc40ce8cd10fae31d427c8163023e046c0828541198e319c63c89211252108426a807f10fe3e845c9897305520ce409e42898dea0ae445792bf0a520d843b7882f0faa13fc598819d06c20a143b7854318ea14a4417828916c6145428d80ff18f20244334811f0236331c63384d7005e49245b48853095e2192334c2af057a320c072817502de2b0a288cb31033a22bc66992bf0c1a20342fa8cc309fe14442a1c117024a320c29c8cc68a23330c598819d0c4631d4288811f0236331c633842109aa135c02f924913b22d9c5b588510cee22b2288c2af057a320c0728175159e127c56844ff9662067437586fb1fee13e60bb8c8287df22bc64986cd257e1bac15786fb057a0fbc0ce84f90c1a20944118cc3169e2d4c24f84ad16a23fb456644f98b8613e40ce87d70dd61bec142828309fe2ccc5a08b550eb20b5441c8fd112c6259404d891715da134c2888b5910222d4c788846d16a113fe3eb8283070a204c4148c83163e)) (q (ReplayFast.packedGroup 6 0x36c38b8c250e362f6c38a8c3306c20b3c18c80ab24262b2404d81a516c202bc07140ab81b602ac5b7871518661c6c5ed83190b3902ae06d82f30156026c0728b1b02f24932072c0ab01361f5c38a8c330e362f6c18c82cf06c2036c38c8c0f067a056460e816f06de232444f8903053e48440728b6082b302ac04d80db018f061c07140ab8fae1c54619871b17b60c6416786ff0522227446382a50dfe1c54619871b17b60c641678291108625f445188fb114222443eb80db05e61c5c6128719181e1bac3748733018202ac43f878515da1e0c3208be90dba30bc1ab8463104615bc2bc8c1d0916305c77891890a3201441e38f0b17262d843ab8bcc8157036c06087d705e61c5c6128719181e1c5461986eb0e6629d426b8c1d0302208c9268c2f242a2fa41ab80c70596065405540db8e362f6c13f8717184a1c64607871518661bfc3748a7114e62bcc04e853d0fae05645f9913101b6226c451884302ea059c7bd88fb183a2c6c36d8c170e62124422380bd08c211e423d91950ab60eac21784b5218a141a0acc53d0fae1c6c5ed8af305a61c64607809d0e2e309438a8c330dca1bfc4128827068230bc60e86410946135c43f831317d20c1c58d815910de3eec48b845f0efd036e169809d063244c4451889d1082231c3a791210552305c58d80db0db6128c60e453d8e362f6c38c8c0f15e6027438a8c330dfe1ba436c8bf3063244c444d88a11146210c7bd891d11f625f42a8853d0b2a1d422a8c16302ea059c60e8551163514f61788b61056a1c6c5ed8719181e1c54619913111462494420889b126a1c5c61286e90e9e305c241848509ee0edc2d48c290dce2c6c36d8c1d0946135c3fb853c8dcf1c6c5ed8719181e1c546199131113a231c18c82d30dce0cf4890836b0fea094461790bb1799154636d8c170922111c05e8479232a13dc26985508e9f124405e8b5e8db703243d346d98e362f6c5798719181e027438a8c331e9e335c631859d9142210c48e897d0b2b170c38b8c250e362f6c38c8c0f0e2a30cc37f8ba90c92069c2be857f0db615643c38c2908a617d42fe8e36854b481458d40e5982e0bbc06180af01c90a7e1798bf305ae30cc56481a5184a1c5c2ce874d0c0220c2057c76117e6058c5d4874f18620a7c60e82a5015e2f6a152c7fd05b61c1c18b82a51192227c4b3829123de1d0c04d8af3092a3c0c60b40af8e9e30c45f98ba902c616547fc80af1866478418d8c25033a192419391fb17d116563a78c3117e60a7c60e87fd05b62ea43b0816315e606342578595054a0674464833312ce480c619459586363dcc619429f8e9e30c45d4876117e6058c2ca8c25030e05f45798b1b0db20c2418b830d06362f6c5f48c3305c61d8c27787210f660a7c080912a8db302ec19e82db06d6232444f88711de62f6c17188cb0db24474619833316711b662548c0f0e4e13ac36c48cb813602d406d84a9181d16565f9874f18620b6c5d4876102c6232c49088c9113e259c4bc8f1117b61c1c148809b1e26061c0be8af316363f5c607872309d64c3c36c8743223a1fec6198595185d3c4e2e1860510721fec6174f118e9e30c45f98ba911961d8449088c9113e25e4171925f022e47824bcc199036a47dc5ed492185b6058c152836b0fae1fec3f8833b185e30cc5e686050cb609b436948cb86363c4c619474f8ec22fcc3a78f1117522484619831b05e2058c3248979181e454c7b487d71046170c1528c2f11963a7e4aa86b292f32ea44908c330636058c4bc8c2f0fea067415288c9118e227c48b8e9f24122f6c1938be892f3208c8fc492185e22064792474f97521d845f98163183a25e47e28f6f184a248458d874f1ee70c345f48f1f81ee0d5c345474f985e190c60e8bf30ffe1d840b182a51192232c44f89551de61acc5ed85c30e9d3c4e184831717b606d48a14979983a0bc45d48bf318661fdc18d82a51192231c44f891712f23c467b78c2492f30c6c3fb8ef3241219245ed8be90f0a1c6c26b8c0f064e25e274fd131030e2bca3b0c76117e522ee2e186d28f031c44147476184ba2ea236cc49d08da112460b434187061f5c1848825103630bc619870d175219141a08bcd06462fa43ac878112f6227c8bf828f184a06640d0876116c10d0638683090c8a0c8c5f483410eb222ec36c4b7186760db2490cc2f0ffe09a44908b7116c20b5c77f88cb12aa3c425b8c9210b86309461787ff04d22dc477f88cb12aa3a7a5b8c2f10a520d8416782d917b62bcc38d874d1ff220c2490c52906c224840998c250a5205dc61787ff06c206347028dff1062176438a8b7116c13c466128c2f0ffe09a42e18e9f8d66190c5d44d7985b60dcc7da8dd69a5f3e743304cd7863a2ea2669c24b23fd332638b92b6993301441e54c918e620ab4482847c98eb43b403c4c6385a647f261ec72f03964de22d3d2d50b4d301e05d88b0977744ec7d880da97271cdc0eb82ca971f180c1f14b858d1e075c34a402583a616f41d380249707189c35a868e970314ec78948e19d3e4ccc71046d780c610741ce88e08b07011c06a805c8aff15fc36b858296e719e47314b6b87ba0a62565c1cd15952da66228c470fe22fd2417c7d5105d2d9e0ef91b681f3169407c844e96cb0f4c61043c38e721cdc1e14b638d72446232ec2b50562058232cc6590cba) (ReplayFast.packedGroup 6 0x3e627f6c413081630e47f64f99a44e1014205879326752bb65768f99156d32562e18f73192a0bb452c85cf13a9325e66985c30826101499c8c96a18f17142e589e4992f334c25585c70b8a2ada255c3611752165486384aa992b0bc47b944ab8b860e9455b8b37154e1abc5b08c95192e12aa863c3610b8616541d2873b0ff61cf43f28b37154a2aec39a875d244e32cc8da50c58e6a1d7482050bb94b6171c52a502994462b261678ac8a0134b447df91ca8b932aa42e48a6e98bb402462e8a66a01317248044ff7862e385a2eac5d30baa29b2785c3e71cdd341e0348d01a42e341c680820d19f1334e5d48cd30826008c00b8205048239dc99f4e6f94da29bc3ec8a7499a7170c5d486d0985307e40fe82b723690d061a08a0c9753008c7fb8ba904da42f25d4d0bb1fee40a432d83a317520e9c66985b91852165485890c5219e39bc73583151e16431c4f987f1140d431e1d383a521a2292452e83170fca28cc8638ac0a1a30e9c1d2831d06361f645108a3714be431e3928f889e17431c5024e6f9e1639bc2e990c6a19f38dc4f450c7957a0c6c52d50c5804609bc85e4e6f874639942d28e6ea1773fdc814865b07462ea41d38cd30b72008c85d90bca1630e9c0118017216142ee2ca83a70046005c136826f1aa242c68a390718e2e1662814cff707462ea41d38cd30b72104c0118e9120522a8c102826d13c6177c81ec3e314d140a65d48ff70826008c1d1820504da40a44f090338baa0f8c5335029874617242e5902787c6275a804c5c714d93fde124877b080a16545d48cd3244e3fb4614840b26753fb61d183a70b7232a465b8cbb0b4a1a8c5564fe58046005c7cd8fd19f3a06e27d8caaf0fc22aca7ccc5d313c93e4620283a7074a499c2cc90d69ee7104c2028fc90e961c5c32f4f69855e1bac3a54cd387462ea461482490ef6102c20986b918723da47b98cd30f093dce20290ac9ed31ae4789c413080a1992788c07b1a19335e1f18a6a99a7104c20283a7081641843ae8fb298532ea42ca8413081630a465b8cd319761ae461c4cd3874632a439a87330e6e16945578ab30fb21f94558833114ad30a65d48413004630a4669915b19ad35466a88ab099af0e8c57c8413080a30a401787930cce0e9c2cc87170e4a0e8c35c85b907c6335a785ca0513fe174c4e44cd793ea275c5368a2314d2174c0d08e2e99a7104c2028ba9185200bc3c986670d72008c00b8cd3228e335a77ac3a315f1335e1d183a70b72335a71bc9d50fe2279a6a8caaf0fe2295a66bc3a307ce2be44eb8a6d14d2174c7484cd38b2a0e8c7ce827118c70f9c57c8c33949a29b43f88a6e985309243bd8b52975332c45d44c25882610141d28663178e1d747e94c1788261044176910f07252cde59b8ab9156e1fc452c4bf397e62a6c54e87ed15312ea63618413080a2ea43324c0f882200840bc90c697e72fcc55c87f915792fce3f987ef156d2fa65328a6f0fe629aa5d4c2490ef62ea25edcb6115761f9455b4bcd94521fac51a4bc79412280c3f08a0497532ea45d94bb58a76294a5d9c413004608225b0cb610fd21fec55f4baf8fc228725d4c6c3080a0e943b18fd325012e4e5c987e90fea2b025c9cabb0fbe2ae25b0ca5f0fc2296a5afc05b13512cde5938a5d0fda296a593c7fb0fea2af258dc7fb153512ae913875d2369124e58d84ab09262a3a58dca6d092a298a579c4110816473c2934aed8b9a173c4f34acb839e1702539c721037d16565a6859514e3348c0438e0492fb0bd493949798e4e0a8a4b4c4eb016211aa490caa513c2178c5534315862a0c341878a06862b27cc18a8a5c922f240c4f983111441240e186830b13dd23ce4cb830d1321232e46589f1063a2922465c3110626281a2cace971d8e2d3469183a31d660e9400e83cf0b2a170c1f1807b119635b22cac3a31d660f3c5a68d230b2a39741d2801d05320f94465d0fb25d23b622cac163074602246918e971d66047408a8ed11b62165408d8dd5033a20c41e78ec690ff430405b473f8e0a1cfa438ca7910462a02418c41b006e2cda411c3a5074612bc24a899b231229da3e3d03318e914be75e852f1d7d0af615a8fe481cf0af415780e68f4f163468e44d9883613623c2cb851f2e1a3a27ec4fd0a02305a3c1c07b1ac91dfe20d914f21151d8640d8acc8eaf11546cd46dd8f8e1b72373c31717d91b7675e8d051b4d1b6e22b8da68db30f84745462d8c5a1b645dc87e117691b663f387f9178d18b65e18bc50fc62eca2d4c27d1eb9167615f85bd1f850f0606183c08b2b38140818d228ab710c4814455185de2b2a29ec75d0e2a20143d645198692096499244e789e625a223cc2d51bad118e17482711fdd1186197881f05c209bc8a5445f8ec61eca1d5c7170b2507660ec84a3095e2eba1a0ca1b0fe22862154c8071ef10a960178723171e11a4273862c853f13ac2ab42958e0a35420cac0bb067a229a0c0c34f04d60e5a0bac70d03420a3c8838cd282df0cb47d5415984d62c9a072cd8f0232394a06dc16d00da34da057c28f11e63bd2055c71518661c6c5ed80db01562fcc66b8717184a1bfc0c28ba9034e02bc14a809b01c502be38a8c330e362f6c66b88a1108624744be80af01562fcc38b8c250e32303c38a8c330fae20944138c2f183a190426b8784815f036c2ca8b6e8157))) (q (q (ReplayFast.packedGroup 6 0x220405981db0cb644848fa8d951c3d3096125802f0826008c3998c250f2640ec1044c2584962204664935a8497104c20286650166076c5d48595080a005c890919504960adc15787931a0e3092125c88123ea2f6c0598ba904ce280c517824b0342285c6458c8d22ed465605981db22422f6c133888105da1ccc8fa8bdb01662ea45018a2f0496068450b8c8b22ef1e4c8a551758fc22a9a8b1ca2f14621f8451a488197b62204059915984b627ca890c023002e48aa887c3e50c3543b61d383a30d063bea86bcb571c77016c4cb4d95a52a06840d18a2a995329742ca83a507462cdc52c85ef0fe61f6c52b8a5314be0ee46698a5097b72ea47214b57949a180c3038b3691032ea44408e4296a3180c59b860714d5180e3018601186526b65af8a6e931f263c56087eb1539263e3fb87df1541230e86b8abd0ffa2a72440c2630165195e2478a868aff38ec0ee8e168af7008c00b858d037d143e4ef87ff0fd6279489789ea816726b405987150e6644842098405074e005c1d2840b00423c948608fd5055e0bc44c7879320c2273481d8469139e276c05b830b013a3652059c9ad1082104c2028b57016644bc33141f78cee29fa059c5950c6e07dc868912116ae2d444d683a710820e8c35a8efb0166279c3088a6d155e2ea4017857b0f26443c1dc8a8f140a2a9c1d2850f1102230c44f857f1de612140cc8a31056a47ca2bdc3a30e7232a41dc8a8e8a1f165431b81f721a244845ab8b51135a0e9c42083a30d6a3bec0598abf0fd62a6c4f3861114da0cfc0e68aaf005e2ea42088405074a102c32b87930aae1534887816309ee0ee454784850a1e02e416089c3048e01ac09e40b3874a0b6c3f289eb1556282455986110e06156453a857b126623c442189651de643b43a28a35135612940598a8496af44844d68b570b2a196c5ed90d10b16104c1d38023074a44ae7c48208a24326b44208b5721a207dc2ca8413080a0e944ea90e722421cd4897875d0cc6324c7e9512194b618dc1d383a507462d8452c865b0c2217e452a8a4d14ae1c0c2ac857b11e225948768997231229441dc84991d0543b616f80ca8cef1c7c33b49ada1a243b44d6511d957e1f7c55e510f874639041b28e64935b21045ab90d103ee18dc2ca83a7074627544f490cf15161fd43fb8efd13ca277c4f186b50c1a306c3008d5923d2275c37289e1135a13dc28692290e1215644ee898f0af60ee405f849b12563dec23e503b8e66104c20283a708161d8c830903aa2170d7c7bc51078b2a435c3f887df1ab22afa87fc2f11e4938fe5068269142d37ae6f08e3b06d237aa6f0c36506ce37825abd0d11c7e2d5c876c413080a1994302935a96af38fc1748ba90826008c5ab92530721439e20984050c1e182433150e5880a005c7b9c0691eb938fe5d48023002e38fc7b990e5005e196c4e489e1037a47d44e681a7191a1e4c7fb50e5a1ca27ac71f859513ca1f848f889e6a1cb3dcc71f8ba90e6a0d4c1c88c930f253dce71f8ba9056e0abc1708793080a005c4e492671a0d38fe86881f7175216544f490e50d6a439c4f387d90fde27ac4ef83530f9e1f4c6ac87690a1a26b44e789dd1ee60bac170898f139a12741898e3f2275439e868859521ca104c20286010ccd43964f48413080a279432f87ed0fe6279c95589dea1bf27941748a58a1af1fc43fb8a9aa1a7269c3f88996a1a307dc7484fa38ec63e8a7fbc413004612ae8a584ab07213fb600e90e49e172be45264c95a5a23dda5a4c073267d21062098023040912ae1a6820a83ef2ea42e18c95095621045a4865b03ee0e9c011801707462abc5538a050b723f3434189e7037a28640d1824b1c1907de2558b490cb600bc64a85c31752104c20283a70046005c20583a31e1617740fb87350eba41843c98fa303823fb47f7c6810b713fb620280171a0e27fa0fbc65b005e16547f687e51f323fbc4f181f723961b420fbc2e90046005c23081c103ed3fbe1d383a30e6e16f43c98f5185663d427f6c3a707462acc7e689ea9f330e9c1d18a571f9a2752785c65b005e16541d383a315461cdc2dc85bd0d021e4c15982bf15560e443f28a54969312ac1d185c3074e2ea464a884116923e642dc86831e162864502824b1c853c2e1d185c3074e3254255884116923e642dc86810b2a17947854f9987462abc2ee85e515462e3c5344b49908212ac64a85c3175216545a48aaf1aa22ac44f187d90fde0ba45598a971ee706247f74b49874e0e8c5a485b89e270e9c1d18aa31f9a27825a4c3a707463f3434089e713d21f644f548418b860e9c1d188410b7a0acc3a84a8b93d21f7c4f548418b863e6c39984ab005e32540118017145a210432d8f930e2a1e4c0de89ff13c61d840d08ff714ad21062e18c950b2a2ac44208ab30fbe3d3c52b4841992a2ac439984ab005e170c5d4884114ae3fd46648b4890833e6c516870d0b2a005c1d2802107460b3c3fb8319152e2dbc91089a3016e29f47eb809d1146363442083690e9e2a2c669c50d0901325e55785d7154512ae5d48595192e12aa2cec413074e102c1d1859c895716542e18fed192a2ea41d383a3155a3f342de89e505760acc15f8f7316ba12ac52c839707221e4c5f9818b196701544d24c958b2a2ea464a8c978d5e390a64ac5950b86334c7f68c97192a2adc39e8f131966) (ReplayFast.packedGroup 6 0x327c1d585c30b1e2d5c30286010bda275452d8a570fb21fbc16e81c90772297c5298a511f1214349bd8ef123fa28da1d5ca5d1d261ddc1d38e6b0b261c5c52d873d1cd10c9e25584130756238419388bc91c329742ca84130046005c0dc8f9d14b62cdc3ec8a5f1c963dd21d5c413065622f212fc25f082612ac1d591a314b90eae25580b30b2a0eac631839914aa23843ba8e9298c7165405983ab23f647842558c631b3a29542fe861393aa068c4f945fd8c1e17f43098a5914ae29343f987db0772294c52f8fe5a3b62942631c59501660eac8f0876f09562cdc7498c630c0a3f3c52a4c638956165452d87ef14a61f6452f80b30ede2cdc7498fcf14aa2d5c2f68c6314ad3f3e32489f298c70f3425580b3074a0e8c2cf83b90c3629446fa8fce8757165405991e10ede12ac1d38023002e0e941d183ab14b62cdc39587d90e021fbc7498a5f14a61dd463185c31fca06f471b8b570b1e17b416e8f8914ae28dc0e483b914a214349bd8ef123fb26cc8cd89969fcb184452683d71d31318e2ca80b30ede12ac59b8e930eea296c3ec8a5f1d3a309452b85d3219e318c36943ab81660e9c7f291b707563f94011801723f206f28dbc023002e180430781bc9fcb165405991e10ede12ac52c87f30fb6294c52f91db14a243042558023002e32a47f281c099531654011801719522d5c5268613037d32a6011801719520ee40df85fd14ad097e8db825ea3f7388c3ba8e20a3cf3d242fe8a6b07722ab28f0c3a31d121dd474251db874a0e8c66951b78b2a02cc74987751d19097e209825f234702cc3d89177804645a6195820884bf097c8884c63874607bc63151118b2a2af43f28ac109562cdc20980231feb0814725c4130046306c3b482089c830074205807300ea1a146ac4d99813a0ee46cc4de1926a1a7c4af4da18e3211a26cec3a722210c0605983a706023e7438b89e90b26181c91489ac8603008c00b80211552430451981bf05e20c0454e91531e922a0c5378da1135202dc04e84a71b3936867a48a6f0e220b3c0cc8595074a0e8c0c38b6f0c1e07bc2fe9189157237845588a91015e0ee43568e40860316543ff91f91571097e6d080b30046005c50383011fea2aa40e081bd1f36183c0f78ab904be190c7254ff58046005c7ce90c103710c0605983a71fea0c04888c7170b353fd6209802323b23ce61938208860336845548a07095602cc2ca8413004628cc38883171de6069c4508e231c2e247432183351572081418090ed26422ac42ac85810b92172c7a48a8a9b4302cc20980230e2a44443d54bbb874e164c2cd860924cd2ea60368b4e96fb00bc3ca853c895745dc0c484aa96932adc55d87d9157112ae255859517523ce45a48bbb1b422a6455d84f30fba2ae25a4cba91e722d2425580b30b2a1ec45be8ab9153a1f9c5604da1a2ee05ec208840b17523ce42918185169212ac08c897f17762a644e089a514fe28bc55d809d0a0236825ddcba91e7202cc2ca91a322d12ea62559177030a05ec5a481631752170c059859517e61ec408c84f31f7246dc7fa8a9b1452267c4dd8a7905aa02ec2548bba9feb1fe451889a71fea2a028dbca991382269455b8a7f145e02ec16a84a1177702745dd4f39a2ee2d24059853d05da10140c285950822005c0108f3923b2454c27a80b716fa28cc4d48a831feb02746cd4f3996923fd45d481ef1e7146a602a89e4a3472d2420584ab04720bb44398390969345dc1c0801d08162d340bd8b48a2ef3fbc2098023040a12ac8bb8fc104d60d3c4f2918b19653ce6011801705da2e8a539c023002e1c74539432f865e3ce28cac02312b908e6209840b069e08e28bbc595016645a47e08405002e007480a8069125d45a6749869f1d29448632089fca10f0424085810d072647741a680949f833fbc1ca44ab969a12ac42080b31752421c89083950b2a3f045028331140e1f6450486cf8d0a1b3a890c01d081609bc868c075125d421e255801d08160bb49b78fed80ea33265a6892e8957104c0118cc901662ea47f6860d0c1e421c01182ed082612aa843cb4d07023f044e4805913e93fb67f78fec9f83104c01180171a0e22f41908fc103713fb65a680b30b2a421c7f6818304de0d3c968914b05c2499c6838a0513f61f8c86886851411421e20980231992421a868c7e30fde28241548a06a10f2d3499f503b87ee082a7f7c41300464c2a724c413004633225d4c41300464c2c5d44d118a263e52683d2c9210d2f6e13582049753104c0118ba917b633261378204984b0e9c1d18fee97b702cc3698ba98b2a02cc5d48c250166104c20283a70046005c1d180691406257410285b904d62ab45ed8ea11cd6087c6884c25816639245a683a707463d442de8aad267e3fb49688e9117b7431c5768aa50e2e2b325d4ce930d523a42490c9e914de2aa49918a3291032a943248ab884972d7449040b3a1a202cc5ed8b4d22d102ce0598cc9184a092c0178881175216541d383a517660d349ad858b1f1215fc0c18397056e0c047e9457f8afe341c55087d91539341e3f187ef158115fe55e8abf0fba2a6a0c1c01d0816060a059c8811752104c01180b305c212aa2bdc247040902ce683858b0166076c2bd8ba9199230945ed859508260e9c01183a504123e242bf8e1f041a281c50287d91411341e9ad8cc98496)) (q (ReplayFast.packedGroup 6 0x269402d89e488b7049464f8f9d064e1654157812521820eae18087f70fea066412f84d3145e2a645528711159213ac8ed8f49114629fc5468a6b11f6111c246845a8737008c00b8fd10381049612f839b07564764092897287570e6c193825f095602cc2ca841300460eac3f887e50c262cdc7fa8ac08c27165427783330e510eae1cd832704be02cc2ca8613075613bc394c7211f5e23f2309c41300463ce21d5c595016612ac55e83270736472486983ab00aa38da1d5ce93157a076c6468612873702cc1d5839b15163a4c3948abd191b1924502472987360eac2b58a8b04be165419388c309d61ca425583a7074a1fc43f28a3315823e24524830b066a385c0d38a0695170e6c193825f0b2a13bc5458b1b98c62c6c54c4c638ffe1ff455b4a8b8b2a0c9c1cd825f09de23f439a84f307560e9c1d2802f0f2a2a2c3fe8a3118c6322e0d38a0498c723f470b83670616376c5238b7d820e0fda545c02f0b2a23f439a875d20821bfc8978a2914f22a6c5098a8b13be06942ee82511f5a12a4247899f239e2a1a545c02f0e6a1d7482086ff074e0e8c2fc8a970b8e0b3c5458b2792ca227477989fa95170e8c3a284a51fbe299247ec8fd15421f9454d48fd8ffa1fac55f464793be1ff44f3439b864e097c0598595073613bc38a8647055e14f43b98ff111f3277c3f589ea8ee7097c27783270b2a43fc3b948f595761fac54c477393ca1ffc4ef42af8e66097c1d383a50f2a0abc79246478736097c27783ab0ad60c9c05985950c8e365464546478e2a1ccc1d383a50f2a410429e8763179a069470b830b147e15763f58a4a87370eac2b58327095616541cd8a33059e1c442ae8a6f0c8e27a449081a50bbe1dcc2fa8ab1039215642c089331086224c147836503c91dce1d189e9034a15ac1d38b93157218641328efd04f63832323c55d14de1c44193825f09a6165432384eb150647e45c991db1522111c246845b11fa210c7798a068c8f16542088405153a13d43ff87191fe22ae22aec55d1e9227a22aec327059e02cc2ca81a51c461574717860d0bf62ae455882650d3e3e022aec5950d52117455c439b87560c9c12f80b30b2a104420287f70ee623d474986490c8e1ddc2ae84f514520e6c2e192208abb16540598e930eee0eac3238649064e1f7c12f845d00b2288c53a81a50736390470b8d3d0b86047c0408dde87371c241cd83a3034a387470b8ac9024a044c09388a11b0636f46738cf9123a018c04880670b0221442ae8d7491eb1fd45178319034a385c08f81271bb6021c67c477387561c2419385950fee1fd412f84d307461dcc5c98a2f153227948ed84eb1e922a3453f8a6b088e123422d88fd108644c44d28b6f23ce3a0a3b9c3ab0e120c9c2ca87f704be134c0598e930ee247e44e689df151609fc275845d23b6276c4eb89dd091a1cc4223845b11ea23f442288430ada2b221d5c32704be12ac0598595074e005c01083a3093e0eac3098d9d155228ac4f087f50fee1f7c5528a95155617e430784eb08ba476c5518b6f14f6299c54489a1016e3662309cb37219e184c55487f1154d184e3028398893f0e9c277849f0cfa17f654a87fd154d127e1d383a50e66367454a87ff0fd62a945be8aaa87570c9c2ca83ab15521fd43f88aa5154e117402c8a6688bb0e8c30683e287570c9c25580b30b2a0e646ce8b2700b22d42193c4ab016616541d383270756166c1cc8d9d0e3a2d5c59b860500b227521d5c32704be134c2558595074e0e941d18a55075600bc2fe8a5d09de13cc5298a4f0e1e127c4ea85f91f8a295c52d90bb0fc6128452f87350f2a184c510913b12ca1b7c7dd845d051a39a224fc4ab14aa17f452e80b307563a4c017832704be0e9c1d2849f18c61e546ca8c8c893f12ac12f85fd14ba13cc527870f09de294c19384d30c2628840d2877314b612842ee849e8ee70c9c25585fd14ba097c2778a530c2628840d28e1701661c543d68763122e28da309c4ab0166165439091d90f5a296c3ae87e314bd17f60598e9309563f3a1d5c32704be12ac0598595074629641d58a5d166e19047448e230c2612ac2ca85fd1e950eae20983a700460e942778a530fce1fe452f8a5b0e2a44aa193c023002e0c9c1d588f90ee60ccc0e048f980460c9c00b83ab037a0c242558a5501663a4c6318a210e2223e452d8c9fa36e3d2a631c3331f9e29721d5c4ab064e295405983ab14ba3f3c74948f994aa06641d38023002e0e8c51081bf23ee17e44508a57123a171c470c5590b011dce255832714aa297405985950746296459b87f30fb619045298a5f1d12476c5288773218232a23b9c023002e47921d5c32704be134c25580b30b2a13bc2798a53149e0eac52c87e70ff2297c29e8a5a875712ac52a81990046005c1d5877314b63e4c6a947738e1e12ac05985950fc6128452f875d184a1eb452b87210b8e288424fc6df22750eae2558a550e1e066405985950b860eac52d87e30942297c36f875d22761eb43908a208757170c52a870f0332008c00b8fc50bea18340df8a57149a25fc2ac849f0136160447c845c864f097c25580b30b2a0e9c19383ab09de1c743d68a530b261d7452f87e70fc629643008a5a875712ac0598595074e0eac59b8f9d0e2e48a44ea90d70b250eae2558a5d016616541d383a507463a4c3bb87731cca) (q (ReplayFast.packedGroup 6 0x1c8c7c48599149206640da831512e228ca132c1950b2a0d8459b83a3171d06560b081951f3a1c5c4f49229135a181c998419582c202cc2ca8aa9032a0fd455c88fd15061c3c1d48a6f26623d242e185fb13d2430455882d704ca07245198559034a07944478de1111906560b08aa901660a84307860d13d229bc1d4819515050a860b08ac105422ac47cd847b14de3d242a1ca331552008c00b89e9037e150a23dcf9b155202cc0118017079a0ea454187191fe206fc49042a18bea3092126c60d244106565618b5e82cf1c641508f9a82c316543fb816102ce09344c783f518361b947f8819485430b9c05a91b7054109360b38161016623f4126847b08ba43b425391db06ba1a1460d8d590fa61b943a9876909ee48a47f885ef11ea0cf439789db14fa266c53b8a3b05ae072405e849b0e4d1cbe1d489e1154626845448a4105ae072405e84910e4f0ee41408c908bdf275c5308a671332298c51c8a6905ae072438580bd0e62111c14083390f8511ee12685950fea02cc1d383a3172629fc55286df23b63bf43858a6b151a2ab47a48731088e431c2ac89e5218228bc13f81a51592226c4508845123a1dc42be424d8b2a1fd41b083a7074a0e8c7ce87170bde48a41288b9314fe27944d28aad23b63e2438582d70e5e07245468a45088e02f4248828106720c3c45382ad113624147eb847b145e0ee45a88f9a82cf05842ca87f50166059c12688fd0e4e20ec5c9845d04a2129a41dc5950fea02cc209840b0746476c6888d5911c21b943a99229114620ec2f782510d25228e205933108ba17ec90d483b8cd620ec53589d714c2299c5318a390d021c2c2238281243229a241dc83b0752278402d89a09077276c02d899a8e4f02cc7ce8f49094e23843728ff11fd21c9c53544a794ea2aac1d48a84849b16543fb824c82cf05842ca87f702ce09364c783f523f206564ef824d032a094454a424d8b2a0fd43068a6511462b0c02d899e832b15ac4ef8023002e3e6c61281bf1452150c54b416782c206548fc816111fa065441d82510636117405981670b8617d41268a1513c20b5c0ba90c1145509363848649049a0ea4253424d93ae283c1268a68894f28444ed8a7d049b093416b81c7034615644474167832a20ec0b0825108ba02cc1d18b6f1f3648840b392a1063629d44eb8a0f1446309416b81750b9629a20b3ca7b137a299c4d089e11456059c05d84a703422762128cf9d0c0242c20cac1610b2a1fd41d383a51726285c4e088fd23b60cec53f8a8d0e6202fc4528aa51f3a1c5c4f292291f120b5c0e38251134a29140b38281061e06547c548a58b2a1fd405983a914d63d244f290c105ae071c51781a5114920ee0b0845d107623c247ec3a509d63682478c3a322fa23c247dca150752284247ac9bd075226da478c01d081601e45078ba9136920ee0b0845d030e264402b89f48fe30e9c1d18a690bf2275a0b0c5950fe20d8459b82af02c2291c3b48c1b108105860b0859506c21fc441d90d30b2a23c42ca82af06c2392c59b48f19186061c4e18361003a102c1a08079175120ee187875905020d842ca87f111860abc47a816113860cf459b82d902ce02ec478883b110b0bdc34086851aa2072c1a042f7838a165459b83a7074617046a881cb03920d04867835d23d209b427b824700d604f444282f691eb165459b83a707461cbc3988d51151e1a042e0850d057e1f4a478c5950fe205844e1830f067a22dc7c341618b2a0abc4618361166e1fc41d1835f02fa441c688851326f6448c3428a47151e3544620834117920a0418781cb02c2269c16c80bd107622dc8f580ed1c82056a0b0c59506c22cdc46182af0a260d7c0608e4102c123861af8bc0914702cc2ca83f514f21804394c3a915291c9e0598f9d0c1e1b7e55283a914fd180e39384708bfb263c52f8a5d0fba294a255c45b14be1f9c52c43f587ea2ae43ff8a9c87eb1fd43fb8a98864f23f41fa42afa23a1fc43f28ac084bf1c7c1d28468824b123c4cb91cf14a102ce255859508260e9c01183a504be0c9c09282af0e5202cc30184ef11fa1cd43ae85fd1536318c017912f0f2a410453981ef114517f62ca84ab04be0c9c09282af0e5202cc30184ef11fa1d7439a84f30b86066426983a7074a0b6c3fe87fb153229e401787050f2a41047d48a730bfa184453284a50dbe1d12301c1990046005c59b88c309d6238486781bf00b2180a470cb370b860e9c1d186050c2217e46198d5111c224cc478884312ca23d45188ac9157923d63f88a831466129489d48e191c21fc45418aa90ab21c142c048e1954e2af438488e081670abc0928327095602cc2ca8413074e23d42c986e50e3a2cdc47d911d18363dd247dc0b30b2a0abc47a83a70b261c7419387f1222123d63948b450249228e6f5810720751dce1d392368e5302cc2ca82af0956097c193861307570e8c1f2917d18650abe09280b30046005c1d582af0e23492c180c3a70e2e18042c942af855e0c9c12f80b30b2a0c04277853d08b723d43ff87e915410c061d58125064e12ac0598595074e008c00b90c1037e0c0438b87f50b2648a438843aba18216548fc832703b61dcc5c98f9d07560492157c3270b2a0abc394845b23f22e4a394c3270b2a0abc09283010fea12ac05983a70046005c0de87170b2648a48db871196a2) (ReplayFast.packedGroup 6 0x15c2ca814714a61fcc52c8411080a13d45618719049a265c149cff1149a061e02d89d4828f032c0b0817d14be015c47e91db149e29443858187132e0a4c2a390c114420b4c04e81468527061c47e8017004221fc47e8a4f030e265c248870b02c616548608a2105a61d3c04e886f1b6622743bc8fd682fb062402b80cb02fa0ae41a9834d06960ddc525871b146a0c4c0ce417d82fa015c17682299fde0e42112c9fb0fe6280a0bec5950196392409e837900ae0bb48ca9145165104f655d87f31541015e09e859500ae06245f9405780ae392409ec3ab0b29015e2ca82930fde058c0658161044a2cdc52f8a5300ae1da47ca83591a22306c27b850d0cd61a044d9834114a235441a380bf039601b409e8883113208a202bc59505261fbc0b0822514a605f40b08225146e165414987ef14a6058c4d98187132e0c5416f83430eb216543f7816114a6032c52f8b370e560c8445b897b05f20bdc4368963069211ec02b8c3288f70b7c2ca87ef14a61c0405983cd23b64c1c5288787093a18dc45d874486930b7c9008fe485ef02ec1a182810196058452f8595166e229c17b86850d020d0461e8d5086430d0c14080cb02c2297c2ca8b37017622148c042258b2a0a4c3f784130046082419081890e5616542bf8bf314521da41ac827f05aa06140bd832318361a044cf89bb2012284c54b80bb13be01b41a381cb04a60892190c34d05c20c841c842af80aa269a149c16114b60a4c0c289a6852716540b08a5b03122fcc02a805713ce29b43089330819705842ca87b7052615fc1578b4901961f6452d847b031216543ec8a311f821c3413f872d04de09c45028a1913ce0c741a481c705a2068402a828f134e226c17588a701722dda23dc29302c2165406587d914b61edc1578b490afe104c01182e103124dbc105844785c20d3419083928197165414987b70afe058452e80cb0826008c5aa91348697104c20882c3069a4dca065c293157a058452e85950f6e0abc5a4857f074e0e8c51982d506962a0c22382e90bf22ac423d85c30c0a18445548e6f0196258c49a88b9143606240c0447b8b2a0a4c3db83a301664cc423d454387464a82223c2930b2a1edc1d183e5088e27a21a5c293157a16543db82af169202cc1d1834b0a862e3c2f6847a8a870e9c1d185f913d228cc0118017155206fc1d485dd034a29bc2fb8e2e8697165414987b7055e2d2405983a30696150c55483a91fbe29ba2a1c2930b2a1edc1578b4901660e8c5c7860508f74a84737434b8b2a0a4c3db82af16920e8c4f4834b171e111e02c8e6e86972ac41d1910f0a850abe3f087db15790a4e05985950046005c157834b08f623f422390c10afa28cc3898f4f2556170c55483a9052629ba2bec595069611ec47e84470e161f6c15780b30046005c7a792ab0b861b7c53582939e9217ec0df8292888f2a0c3ed8a7e85271edc20584130d1e02cc2ca844715522ae451989e915620b440d2867112be38e449b8457113a0a4a223c7b70816104c347872d0fb61d545178aa513ca2ab413f82d1034a15640e485f5239e2a342238845113624ac14787770af917d651782d104fe11443968017004202dc4d2809d24c6362c6c3889b0f76033c453447b88f61f6c3ee8a9888f72ae43f38a9c86970abc7db825106962aa415782ed016629bc1d4915315050d2e12882af05da1edc2ca841308160e8c3ee834b152a23f422e8a7b14ce11ec0c58b6f26de473c2fa8a150d322a245518679091a0ee475c447b84a2117453389a11e9e183c02d89e086970abc7db85950fba0abc176834b08f617f48a98a788bfb0abc17687b70046005c1d188fd218228942fe818b16de4dbc8fc91cf174617d48e58a1113b629dc53e8679034a0ee471345fd91fa266c8fc805b13b511ee53288fd14c10d2e2ca87dd055e0bb439680b3074a0e8c1d48a651e9e170c2fa860f14d2275c0e490c1144609fc16881a508f6298c24291cf265a02e44cc89b524c60d2c78d447b834a0b440e485950fba02cc1d48a650e121d5422385fd1086224c23d828f03ca2664184824925d517f62ac872d12761b8445c827f0502283c5118a3904de0c848a5447b85a602cc1d4884322fe27d2157c7b702c202cc2ca8a5d0bfa1f6c47e8a59149e0996128845d14aa06561d48a4c82c302cc2ca836102c21edc3ef85fd055e2e4c22e88fd04a229bc54183a9155105860b08ac10b2a06544618361157a0b6c1328aa908f630cc2f7c3a307c912962ca8b37074e0e8c0e282d70b82433c6a8861103961b44136834088f72af40598595074a0e8c2ed83a91506032c4b1896f126a3dec1508d59138a0d64524847b19a62a4223dc72b093202fc45883f58b2a0e9c1d181c50b8235440e583b9068211f427b91e885432cdc33586850d020d046a881cb1261032e2ed87030746032c3a289a909323f6c54842658b2a0d840ca81611582230c55e82db04ca0a84867805918650b5e59b81c9038e354487683408543165459b83a7074617e46a882a10396392c1a042a1957a16546198b37074e0e8c2fc8d510ba2181416b83f515063f6c150849915210fd62e884a50746473c1fa42d7957a16546198b37074e0e8c2fc8d510ba2181439589a909620a84541829512de0b5c1fac65515210b5e1d1850d26f63e544e28c0714910a8630283a7074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8c02c83f587ca29ba156c91b05590ec629484aa87572044720439b8e2e2eea1cbc4a110450dde2108b3e86970c6c5e842818fd20a021a4c02f1c35051e069814685bf00cc1d8429585be0a521a3c2f31e010d0e0bd89d082ff0bac0bf4341883a343a0d8c82103610cb638a87608643112c28b42f986a648b202bc76f00ad0bde00a8e76801f00d400742d7883634d215ec4070f890ab636188e4854b00dc2f342a18836453214fc42120690a4e5d0906c85031a6c62d426582c61302126c3dd1a09061e0159024828f00dc97740af841a45ca02dc3a707464caa02bc14700ae1654057805b17e600742058175028e015c7e0405b8bde016a0c0c1a5155505d61378fec82df007420582eb12e9016e057805b028e015c2028017003a102c0b789e705d206040be416f80b602bc02c8a6c80b716540ba87ed14d6016c02c89e480b7051c02b859502c21fb4535816f05d6437c02d89a482eb02bc0a380570196165420883a5003a102c01083a302ea0ba4138846303020af41cb8abf1cde0d441a689c700f203fc932848915261264699417580ae061c0ba4235874645f20bac235015e051c02b80cb0b2a2afc73789eb0bca099451a8175143a09bc9b7839505d60c244d584b11f4e28220bac0cb046a16540578e6f13d6099451a8abf0bca0b74380802f028e015c0e3824d05d60a041c9830902ea2822140c2dd0e560e941a8834d0696271c5798a4b0e463bc45428a9326da02fc458896e849b09344f54265819600bc0a380570826104422387250eda410416490e3049908d605780cb0166165411a84a71cde27ac02d89691355093602d89aa846b015c0c3413d80aa01644cc40af80ae032c059813d11fa02bc128845d094e061e5a68e41125d02be09e88fd028e0bb43998057019602cc1d383a3030e305c1c982b9057e0d4c1a682392082430451a8a4b0b821bfc38b8313094e3d240574187828e0bb402b80cb0826008c184818726623d242fd860721821d3437f86e5015e0d4c9b48945165108966ca89e1139a069c4e440af957627ac5598aab146a190416881a5015d061e09e88fd028e032c05981872556129a0c3cb4d00ae051c09e82ed26d21ccc0598249026a061c1d3801d0746089477e82350c322b3449786e511c63d8211ac13d2556051a112c01d081643420c3c2ed02df007420581811fd904f62ca8187019604f40b783a5074e1c647c48bb282df16540c3822517d2015c0a382ed019604f49b4873306a60e4c0598249026a2d4c01182351b3a3e748dc839b0e2e05ba11ac0b30b2a1b7c3f9872914f108960598057028e0bb42ca80cb030e04f49b48249026a0d4c399841308220e9420583a3044a3d3c8c4874d0bf61b949b587cf0a3e1a4c0608234844b051c176915300ae16540658187027a0d4c1c98225065a28a43f98a2e844b0a2c02b814705da16540658187027a4da43998353072602cc124813516a610442028017004213d405b824d14f2267c54c809d04ca1dd4112839b1b3a36240d38a9484cb36dc32086a9152a181c6da424d8516005c01080b70fe629fc17c89a4830f051c176805726de101400b801d081605f603490d0828f0584059859502fa099452987f314b2094418a8a55132e051c1d48a4f0e323fc40c3414782c205f42ca826514a61fcc52c8315028e10442028a4d049a13d4149426582fa05840a38a210e1a16541328a59050229349988f490c0e170c2fd89d514aa295c16881a5039219042ac888f0d4e427a140c16111fa293c05983a914aa3e7438b89d5245238ea132c8fd149e0994059417d8b2a058402b8a5b0fde294c0be8554832b04ec6dc417d82c2165452d87ef14a6051c51082d50e1a09fc0658a5f00ae13dc286851314a226cc05f8195146e1d64189817d132e12741408c330542447c14f8a4e8543165459b816114b60b5439580cb14be1cd40598411074a24044838905113a22c44b691f71fae129489d8573149e0a9452a428182c2296c24e827f05aa065451b80bf0e5616541408907120a22c44b682d72276170c2e88f988503058452d849d017e1cac2ca8b370196297c059847d07720f4452b919b0d020fd20cac0bf02c2296c3958595166e032c52f83a7074a1da47c48359183619ac34083411aa20d1c0e588ab055a24e4482913d223e29543918a4e82fb05840658a5f0b2a296c3f78a530a1a294428989b3017e13dc0a38a2105aa1cac59b827f12d2293c88f88ff1202241c2e18877116230942d18d50828f05842ca90c114b61c043f78a5302c216540658a5f0746059c52781471866476c528817d0dca1c944708a55136602fc1f1816114b6123c2ca8b370196297c2e18611219e0b743a288ff12c613dc49a82a10f9905f652d8c3323b62944247872b166e0a0c39a83a7074a41047c48753146e0a0499885c316ae18442fb8a55219e35442ac82dd10ee4d820a3c16102ce051c5274167874a02d42758602828f05840658a5f0166104c1d38023074a0ea452a87252255015e0b0817d00ae16540a38a530fe629641288a5501660bdc7cd81670c1a065452742f782c2015c0be8595028e294c3f98a59062a0bdc149431584a2295405982f31586293c1d48a4d0c1a1d42149ca210b2a1fcc52c80170042265c1498a4f016e0be626b84a3013a36ca149c719049a0a4a17bc16102fa) (ReplayFast.packedGroup 6 0x98450345c980da35321c1c609070516061d383a31595126e2f78a4c8933390c1e78e50891b073c162c5ff0b79058671f825504b22962060c58102c203041d383a30bf2016c53785c9058a2a4424d8499091a26a455e891f15050b161d2801d058917260b08a6f074e0e8c2fc8ab10182016c1d2801d0b920ee454882c5858a37b22e4ca6f07463adc2e485d11ede2af2162c2b5058a07f22f3ca13175226ea1cbc871072e12a42518a9a872f267c1cb89a6848f179c4ce82471335179e2f38247092e29e22f3ca87094629da248c5e709222a1c2578a8e8bcf267c4d384951339179620883a508160e8c24084850192148a2efc2d5230a43aa2edc8cb13dd172e1d283a3019212222a8cabf09f62a6a248c49d092e2a6a123c4910916267a0b0c0c107460f8c0b087b70182016c12382b70b95091e06081610bb6016c123855107463a1a2a8c3a7074617e43db81db0fe229342a881cd03f2172c7fd819905c629b493b8a228aa31edc209840b0d32283c12a8b72848f00bc06081610bb6076c02d801d0816177c3f88a4d0bca19ac33c86cd141e18dc0e685e70aa23c84039824706aa491a2f3c7b71332172c7fd817105b20b8c5368a230e020c6446645e582c2176c02d80c10bbe293419f87b700ae1f5c8998983113a07e42e5819905c640a22efcc3707464a8428e45db80b603040b087b705d2172a2eccc5d1e2629a42ed8aae8b970e9c1d185f90826007420581f903fa073403a86991eba3d6c366416182c2168e02d90e482c3015c060805b002e0074205807502c216042d185cb0d0a1b3473b81f926a6491c87d8ca28b970e8c2e545a38746168c2e5caf914e9168e205801d00e601d40178735102215440f8458181824cc20f8c1f102e205cc52941f1932e05dc4cf41618816007403a81cd05d207f2060c05b21ca03045d9834d05d200bc02d801d081601d403981cd06460e3c85a81410dda44da060c6050c220e9c1d185f900b6104c2028023002e058436086bb018201a42c089fd13fe27cc0f885a3041107c600b840500d20074205807513da4cfc61f857903e1168e4fa805b003a102c1aa8897008601cc2a7851d077227e22c0c4130046341c02190e08aff010c5578a6d151e0ee428e457d9f6a0dca2a7c3a50746416a293c0431c8514761d18e8083e3095470740c183e206640b086c10c0a183c30885c3074e0e8c2fc802f00b6101400b801d081601a47ae804300ea01cc74987890a3a2a8c53389fd14aa0304544451d82c21f5c28e89ff140a281c4f985590e020b6c8c385808a3b0e8c3248a5d156229bc54880c184ba4d8a02dc05b0182145e209802322b505860b0805714b9032e02b80cb158113f69988a688707104c20283a70705016e1d183a70182016c2e18fcd082610149988af914d629a42e685c514da299c1c1c7170cca164a02dc3830982016a255c3a307ca45f4533405b8182104c20283830cbe008c7498bdb00b62d3406084fd03e607ac20984050706197c12483a3026a17bc30a873322fa12ac00e840b22c242d492c405b969a030427e81eb082610141c1865f04920e9c00e83a300b617042ff8b37202a1654749892f0a2e20b40b18efd22fa29ac5368a0f14ce0cec6bc451787464acc526450d846a288a27ec3830826101432f8edb0983130450391211405130644086450c862aa21c1c0c1082610141d3840b07460e0c3eb816100ae032c52e8ac104d60d4c33284c11f9a164c34986e50f9d1306209840b03de17cc6fa9374870703041d183831ede2adc260860b22fa29aa260cab9082610143328a0307321dcc0cc84c1145d112e8538d668707112c06083831ede104c20283a30cca0e643b98ea103324a849988a6f14da27d451184c1863a44a21c1c0c11ede165420983a703de182c11a8a6f14da27d49b887230e4a2984511831d033a2d1c1c1809b013a20d4063899888970304225860b088f08d4223444b87464cc4743844794de19144fa40c188fa03040b7c3a307ca04f2060c44700ae13041c6847d0896170c124841108160e8c8e7850d0e66209c407851d0ef605bc06084fd00b20f9453244fd89fa145a060c0c11669145e2028017074626e44e384fb1d7e3a3c75583cf053201a468d44fd82da0e8c02c83e509fa37f2286d1cf088e015c260838d08fa112c36382490822102c1d1850d10561dec39a816f00b23d7c071892f07ca147c0848a65092634cc4da450d8982111c02b8815239e0e34208801d08163d7c07180730a4e24bc091854e89d719cc55944d7a02a24ba260c44700ae112c363827c894b0164535447d87460f948be89d68897112c23dc3a315f2409a225c44700ae1f5c1248413080a0e9c1d1844b0332129431b86c508f6197c2cc847d0dfe2be41f38a6b14da483474f896a894b112c0cc839903470e8c57c83e714ce068c4fa444b882610140118017094a112c0de81b90cca1dca225c4a5088e015c362844b0ee6499a258c3a31d263abc255cc211a3d112e22584a5888e015c1d383a31c5e118c23d86bf0d8a16e41cc9033154511ee223805708c6104c202847b094a19941cc44a5954a173c551447d874e41c223dc3a7074616f40eb827688c7104c1d3840b0746172c2ef85d908c62d7455685bd0b72075c34a880f04f5118e1d383a30d7e16e481e444b802e403a223c9e9080f)) (q (ReplayFast.packedGroup 6 0x1a43498fcd0be617fc2e190a5095645f44fa829914d6190c68f422984720ba411442598fae015c17c825907220e3c1c243918826008c92992d0871f08844204385975e285a12cc41300462f6c12c437d86fa13ac55d437d8cea19e4556425980ae104c011925304b10cd68f8805684b3160402b82f905d20074205914b072201d41a891f1156e2abc55f8a19138619c412c85c8858f05f423e827105d21f5c7f78ff685732d3401780b300ae0074205807504de0e549af8793008507f6059825108ba27841d489d682fb015c2ca882103fa05f44ef881b13ce12842e1881f13ca202c4f5841308160ae434789e30ce23b1215cc5951042277c40d89e709421cfc4b58955103e279440589eb074e0e8c15c82490d6219ac33a8efb13950ae62ca881f13ca202c4f583a707460ae477d89cb098219d472d42b98b2a20844ef881b13ce128439f896b12aa207c4f2866b0b1e1ac20bec0570b2a207c1d383a505d205f415c87370b0208e4163838f169a0c3e9bf878e858f007420590e502f601ca15cc59502fa015c40f880b0826008c205868f05720df416388971eba040c345820a858f0e1402b840b0826008c00e8073028242e215cc59502fa332417480570826008c00e840b22c2494c1c7425b952a2a6c51487030bbd05f62028017003a102c1c6817c83fb015c2ca881f1036202c2028017003a102c0fe838d04b605f6135817c84b70e8c1d380250b7227944f5838313c619c476e41fd80ae165440f88211036202c12d838b06fa11ec1d183a7004a16e42ca840b05720fa416381fd061e2aec54c8ab7155a2a94250873f12c624d445c8a17112e073485a8043196d0c3e72b88eb1db507f615d81fc858f015c6678ccd16810ae602b83a7074a1c742c985990f1643d45a082c71851096e1d183a700ae207c40580250b72206c1d2825b07060fa4174871d0b260cd42cc878b0f3e4d7c8da82b9071d096e02b801d08164d348b08e9100861e7c1c782e908f5057e13181771bcd032e55385d3154503067228e610af2384202dc06d1a95015e0af80c100b60fd412d830f00ae032c4f482530d9e286a187c3f502be03041d1830f0b8611ec1f38af904c6094c5268a0f104a43b42ea8a68861f0304203830f13c6057c87685a2861f016c872840b003a01cc02d80c102be0fd412d8407088e14a423d80430d76147418789d5102627ac2a78e8f21f617f22a7c4f709f6172c4ee430f93d21f5c0bb830f0a9d14760af80c1101a18342f289d70a3a0ee44ee454f82ee27a44f3854f0e020b6c4ee8741092a25b44928540861f13dc2e589dd09f627ac4068ca313ce273c24a8339061e446a223c9df1052275412e89c8880f101c1d183e5088e0fd413185f580b229322bfc3a307ce3c2a223c57f088e1df41fa825b00b6023404480830bea180e6868e8d023a37ba2fad367008634dc08e9346888f096c1fa805b088d15fe1fa805b011a2d340ce838526a5111e74982f180860bc212dc3f502be03041d184470d8211ec1f38af904b627d2223c0c100ae27a412d8a0687eb111c0af80c1074615fc2fa805707e917d6060815f088e016c2bf83a707461b0435b83e70b7229a42f6ce571c9e169472d457f87462be402c86c100ae27a2223c05b080a005c72180431ee5057e0af857f00b6104c20286651cb1057e06083a307ca111c0af45db956e123c54645d1933605c452745a38816007403a85a28b8b2a6c7d68a128aff03042bf458f84c227222bfc57f13ca096c501457f84c2099c4e4451380664362260c26704b2272a252ca191752270a1c1caed13c62ab42f18aae866b0e9c2cc8f5b0b250bc60418d68804b104c00b801d081600841d18b85004a1a3a0fac1f513ca098c52c41f584ce09a44ea415f894a27920accfcd0b89030642081f5069e0ba40ac81990c1217d42f680570fae0734060805b09820e0c0af882b066a0bc45178ab72252170c0fe42f180ae1f5c209840b0746191417885c30d561a743c28e5a866b0c240c4838e82bf13041a7819900ae0e9c1d283a31dfa20540af83090efa0e3c19a864513fe28142ed85cd1f120fdc2c781071d950cd6501831d145d057e02b87d702be0bc43228a2f22522ada178c9ef225228120afc63700ae1f5c1d385c31ec6057c32289ff0b9a28120afca2f15322adc53f82d523ee057c60f41f582b2066430485f50bda015c3eb884101820e9c1d184c1070620b477e81f50c8a29645178ab7155a0c6c89482ef8b86174466b41f580ae1f5c4f789ff1406281430185cd22510566202801700d20e8c1d38841018217b402b8159039a016c0fa82f1105a3bf40fc85c305de0cd430485f50c6e1f5c209801d081613049b8860b0e463d7403980430a9e34042bf89ef132227dc301809d168d0cd642081591082073402d833505e207d219ac60f0a26182419a4513818217b402b882d106a016c2028017003a102c034851326b9183e42081cd00b607d2304c5f50182104c1d384c1036a1c949b845138a262d62301c9f3063227ba2fbc19d182a30445c845f5880a03042098665002e01a402d85f5187d17162e28aad0b8e2a922e2cc970b8a173455345ed81822ae42f685f68bfb02346f745f780b60e8c2fb8a6f0933126472745f780b6030420984052662182c32f84c11cb10b161d383a3058917d60218e928bdb) (ReplayFast.packedGroup 6 0x15c4058b41135605cc642418980ae016c5a682490ef606840e2817b01620cc40c48392838b0cc42098411080a0e9c20582c3069a0d448308094834305ec02b8331004a07140d0837b06a61ec42798a84838b05ec058818985d206220d0c17b00b6015c1988025074a0e4c405816f150905ee02b83a502de009402d80570826008c0bd80db9e3e0822058c52900b6015c19880251ff2027451280b1150a06843eb881b10e22a04875817b12c63fac06d41a18826008c5aa918a8163202c8c9409d816202720c4c01d169a016c02b833102fe202c17c84d7072905fe4d5817d80aa27aa05dc3311576202c05d417b8f6e14a4208840b136e148c0b685011bf9036e78f8a3b23c613dc27d85cb14ed016e202801700d2016a04ec71f012d016e02b8189004a016c53c84f300ae009412f8a7880b7016c0c4840b003a05ec0398057004a10441d2809d0f6e148c0b78a7f136e1f9c28085951a3635941c6807f1ca902760128057013a0a0c8eb8721218a2a1204ec05702fa05ec0c28163004a036c3eb880b103626ac51a809d157e21d44b791ee81b7015c06d817d830a06241d291f1072e05be38f84f308d1036e2ca8057004a0cc405d87f923e2330c5408abf0e3e431205dca7f15761d74273409d950a271c4d5871f012e02ec1698f9e80b7015c40f8595030a0624198802500b61c7c38a8a7913362a043f18a851f7e01544ed405b80ae207c2ca802f03120094862805b012e29e454287e323e22a0204bc3a509e611c202dc02f00ae431440f840b003a05ec039818503120cc40128017074a008408c87b10cb64b1c208840b0a46008c00b80b523ea118453c89b7150a27dc0de8a110a0209c4127805a804b05f401280571ff205ba012c1a1004a05f402b8405002e025c06d881f038a28bc0348057103e009404e89a502fe009404e89a5030a05d600e840b00e624ba06dc0db00ae0cc400e840b039205d41ca41c9880a005c0bd806908160074039817d03b6005c0128057004606e40c58f7e81b700940be8cb300ae0cc417581850d2e036c1c9409780ae0684012817d0136025c0e2c7d7103e206c5178a99156e1c4c250818b0bbd025e00b802108a202dc0c282eb00ae0cc41c982c1012d036e1a7840b003a01cc0d08025142e270406d8a98812f005c0108451012e02da0d0c45100ae104400b802110420cc40c484ef03022d340969075210d062e0ed8023002e06e41d382250e3a166c32d8a2f0342280a012c05723e200920c0c057066206242778b4d026100960be81c900aa269c0be8057038a208401285c304ce02cc09a8181039208a4518869b05a207940c58331231507961d383a3057e0cdc1a7823906a20d4c50c85c11386071c1be806d24de0792114c1c902fa015c0e282290582438c1574229904244d20e4c05702fa07141338821016604d401285c30302165434d82dd0fc2072411b8721218a08a467a8385069e44d211bc821146a0d4c88b80ad201613dc13541c980ae07140be8267004a170c34d8413080a072438e86630361072641085950fc21c1405981350302431411481c9141108a62548228839343143f083a7074a08dc4b881c906223ec452587370ec61bf20c0c8210b2a1a6c0cc91f50496060438e90c522c606845e3424b94620684502402582fa099c02b81c5104202cc09a85950d36076c1968183004a06648fa824b0e3a060451881a5154d06060cc91f51042165434d82dd0fc206041a99117015a402c27b826b034a26f48bc8a8884d726c48bc8a26830306048b1424b83321a6c1d390c50b32458c0d291751555009602b817d03b61a6c13381c5104202cc09a832d03061654135802483070e9c1d2838304961cdc163871d1f1d009634d8057104202cc2a1832d026a16542028e2f14e6431455f8025058e3ec43388e631eb2349c02b90c5004a338c41080b3003a102c25982991dce45840c1832f1f2109ae133869b03b6178c38287e11c5e29cc86282c71f62072402a8237045326ac24791cf152507160be82670d36015c3bd83350452178c382826b071e4d3c4b58891038a0b1c1e092d900b2072427e43c180ae05f40e283a7033247d492880592662299c0d28a22838b05f4114870500ae099c3bd833504d60e3c9a7896b12aa178c1d386b30c6e07140cc867d066a015c0be822904ce1dec135838f038a06648fa8d94872302046f741c584ce178c38282dd12a619ac9a7896b11221a6c0ed83a325b207141f28292871f1f843fc8aa084d71c142f1869b03b611441d2880b05f243142ca80b30e3a1c8453987f9152a28a41d481a514ca38bc30b868d0b8a0e5c24783c1150d08a619a817d04ce1a6c3bd81db00ae08a417c90c50e3a1c84539824b154e28c40d28e2f1c1e1a3413b4229866a2a6c0be82670d361dec0ed8057074e0e9455f87e70b2a08a439b82c70b8609ac12c8f310c3d0b1e1d383a3004a16e2135c17d04ce1dec19a8a9b157e1f9c2ca805703b608a439b83a7074a170c2f88aa704b21bf43cc872114e628c40d28e2b1c3e114c7144259874e0e8c3a987630a32291c50c8345264d08a655f877b0d36015c2098405074e102c3478383155e19c472d8cd51dba3a545a0861d0c2e3b841e6871d0966166c7ac8d2082fb104c20283a7002e007420583a302fa1f5c059847d058e0964114826b202a))) (q (q (ReplayFast.packedGroup 6 0xe6c22f81c103ee27c205ac25b074a00942ca930d00ae0e9c143878f033a240c5a08023002e20cc862871d038202c40fb8a0313fa02d419e8d7883ef0c5c2fb8a2f0c8628aa05ac9f11e3e26ba058ca31062e281204bc0c10b2a02f402b8413074e008c1d1802f102e201c15780b10bf2025c05a820882f7027411c90eb0e8602e63828a24816b009402b8411074a102c78f832b031a148c0ce809d1de20afc18b8a31146a28944d880b5144d025e0b1802500ae1c841998ff905c6450c04b818d167206d478f809b039a07dc05c86ed02f507de0ce81f7148e2904521825585b615f40f241f7861a23cc50289f705b215f46ad41cd867e0ce452540b982c6097412a8a0513ee26444f6912d039a4c2405c82ca8163015c05e80250826008c0588ff901b60632058c057074e008c00b81b90162089438e82b88163015c0fb80b0857f281450489f7135e27e405ac2db0a0502c606080b1016a008c00b81b90b2a015c40b801d08160afc3b1830726b90afe09780bd0822008460780ff072e05046a0807b19f902d605e8017004202d405b42b98cb6166a05ac01d081605e49ae4097816a025a157c0570826008c8b480250182165415786c10afd0abe06085950303060402b84130046098e22f8208830300944f980570046005c38e87210f361e5c52a8a21038217dc0ce8c15034e085467b40c1804a015c20980230182060211bc4130046015c0128181864e057c897820482bf2c6c5298a5b0ff22962060c7d7004a015c20984050e2a03047e28f9d03421d7433187aa8183015c0608263004a45644ea40c180ae00940e28715074e0e9414386fd0ec62eca05ec02500ae030405e87d7030200bc862832702be3f540f8415f80ae1f5c0c08025005e431419382bf1f8a0abc47c82510572098c11b815e8573015c54a826305710afe7e28023002e451a15ccdd9034a28a419991d884c70954131850f13950abe02b8fc5004a0a4618a826b93aa01544cb4181804a015c0c090c503430ec422d8a5283030a1c6418cc706d22ed205ec0bd03ee015a05ec0c100ae0e9c1d280bd050a060205ec12d01da165405e802500ae104404a81a1102e201c52d8a47157e0ce43ad82fb116a260c3e084f70aa206c62e58a8e834306c40d0425b84ba09a450141b189f20a1a0d0c0250b2a4c342088095018202f40d0812d01da015c20983a700460e9486286fd0ea6082c0d88a59148a2aec19c82fb116a260c3e084f709f6172c54641b1804a0e9c1d181b114be28dc1a282fb116a260c3df824f8cd619c4114cefb14ad0686012805714a62a6c40b8a9904d22c8a05ec0c100ae07242ca81a1190607dc11480bd13f507de2099176817b03040e485950342320c02b90c503ee0e9c1d28229017a27c40c0c76326be1bf205eca09067e04c404d812d01da0b6c02b841105ea1d6c04a8181116a44e44818ff9016a26444fb912d183e02f44b189f91fd6172c27b87c083030b6c4c18965183e0604525833f0f8213dc27d85cb14790606463898306720dbc1b9830b0bca093c0c091e2849f28d405a8a8483ef015c2ca802503ee27cc114c229190233b40ce8b41043e37a2114c08918be33bc5a082151c0107de02b83a7074a1e3c640808918bd072639d802500ae0c9c0fb90c50ff21ff40e441a180ae00943eb81a102ee05b44d98f1f1765068602b802503e2027439d82391ff2294c514816b21d626ec4b78f1f1f4228fc0d089268183009402b86ff0e3e1c7438a8721045207c4127823901821f5c3cd8131013609ac0bb8a951452096c0d389fa84d7295451085df034e27ca127c02514b605dc54d40c18b2a08a402b871f0e2a00940f88239018214ec72f808b1a49030602b87210e3a0094011801714a62a541b38369033a1e940e080c08453015c38a871f0452093c1358271872e08e643891cf047109ae02b87150452093c0128595064e09ac52987fb153244bc50982551bc909ae2ca80570e421c74012801d08161fe43fe8a5914aa28848978075141a2d3c03689b3221619ac3408a570b8e072c89d92d52279093e0128595064e015c52d8a9b18c644bc50c82551bce08de29b8de48453015c39087150e3e005c010879b026202dc11b822910e2473c11c824b9536122c54742398942195a11bc0570f2e1e6c390871d004a008c00b8a21038227bc12e8c1519d908a66f880570f3604c43cb87210e2a1c740128023002e08dc52d8aa704520704502825d1bb108de04d80570f2e1f5c38e86ff004a43ac2ef82d512ca2274148822913fa0c5c52a42298af238220fbc02514a6015c1938a9b218a1fec0178a9883cb1c0c2e38740839300bc52c41c58e661cd419341b182ee09a46f141a184ba27ea0c4ca5109f6297a0c0c25d13f213ec504417b80ae491c3d941738e2a43120b7c05701770e9433b40b184be015a02dc3a503ed009602b8017074a0084198805b02de092405d80b3026a009427781b103022d340e2913523162d0c05b402582de092405d80b3026a1654058805b00ae0cc40128a790e3e13cc86287b115422d340e2839305da2a6c49787e105722a6205dc0b100ae00941d280ba82df02c402d8057066200941d28395017720840b78a788163016c02b8331004a02c40bd8189072a207c40580bb135628240b982611bc50626124877b034206240bd80b100b6) (ReplayFast.packedGroup 6 0x5e451f815d06164d6204bc5950e660084065809509a6015c0bb809705b64d540bd40978822102c80d87350e660b0c39c8abf151e025c27d868b020e322205bc7330e7208e412588708043036c09687390e66255c06d84110816406c00b8021019602dc01281f1012a015c3ce87a1190e329463b8cdb19ba32d40c6811d020e10740998c6d18fa087c7f3412d80ae02543c687990f420e9c1d286fd01bb1dec1a4819c81b7025427980568197015c04a878d0f321e8401283a7074a0a0c37e82b716723fe40f887330e72124408c8c86812b101400b80690129030602a89d4813b05b451740979462291c1678abf0616449c4628feb23c6477c27b85510362270a04ac09700ae0e9c1d180950182076c04e871d0e2a036c2ca86bf0d8e032a06dc1db004a015c193912f04e50276060809d012a00bc04b802500ae431406d8595064e037430681310fd604b2098c05914e904b602b8095005e009404b80c101b61654862832701ba183418a813c81bb00942ca8749064d036e02b81db074e0e8c35f86c50d8e205c2c980cb8b72036c23180ca81b71b1c0ed8023002e06f40d18e2e818302540178097004a015c06090c50a2e275447c80da8183027404a8097004a015c1d38023002e0e8c38f871d0e2a1c840608a5b149e29544ea8a21094217e44f981c114ae069c85d89711c5e0c2436386c30f61030602b8715012a025c060864701b71654363847a8183104c011809522b6025a04ec0570826008c06d809c816b009452982cf005e092402b83a7074a4314550833f016a1bf43b18a3f06160dac464889f01ba03042ca83271f8a09444ef8a95034a1e0206ec65b13f63bcc54a40c1805e4314550833f04920e9c1d187d70d7e1b1c40b85930b722a6c54a8255152d02d65298249074e1cdc39981c5152e2a6c2ca82db0d8a1b1c1b9859311922a544b381e4813b00945298095012e015c00e840b00e626ec0b5833d17661d8c04e85e704da02d43908329219a117a05ac9df13f600bc34d83a70046005c1d28a290372062c05a8c610dfe1bf204ec057004a294c4dd833d02d6063404e8ff914f228a438989fb016b0b3c12483a7062e0dac464889f1de60a3c54a81990e3a20fa04ac0970492009402b8411074e0e943bd80bd0b2a4c3405a878f0182410c3b1812d0262294c51f80dd145202547fc818c8263104402b809704921dec05e8595004a02d41d283a7261a1e3c06090430ec604b42058523033a025c01280570bca097c0988247029e04fc185817309163fe451241739ff2289a09fca510916293a096c057012e09243bd80bd0b2a009405a83a5074e4c343c780c120861d8c3a988330e2a0e8c0968a5914be28dc1a2813f0b8614644c39329141a19ac11441318a5e04c209fca5f14b20e9c163859314ae4cbc52a412d812e0304124877b017a165401280b5074a015c1d3930d0f1e410c3b1812d02ee04fc098814f8bca097c51e848b147504fe04b82490ef602f42ca8025074a015c1d3930d0f1e0674185830d1406025c06082490ef602f42ca8025016a0e9402b83a7261a1e3c82187530ec604b40bb81cd027e053c4ca82d906e623147f5816d946a057e1d383a3227e1efc505866b0ce23bec516414f874605e46f78df7211e33ca09fc097018209243bd80bd0b2a009405a83a500ae0e9c986878f20861d8c09681771ff2025c124877b017a16540608057016a179412f824702633b0c7458d17011e37e2096c05704921dec05e8595004a0e941d3930d0f1e294c51f819d061a27ea06ec30b0339030604b82490ef602f42ca8057100a431438e87210182037454d8a9914522a54593847881bb030402b809704921dec8628721074a02f42ca83a7004a4c343c780b50eba3db406e812d144a067418b89f681bb015c04b82490ef6431439083a5017a16541d38025261a1e3c05a875d1eda104400b840b0042037428f813f0262473c05b413f8822102c28f8025239e063206ec40b003a01cc1d2809704921dec05e859500ae0e9c012930d0f1e20141d18175031a03746078ca3046225dc13d81cf058a120409f40dd874a0e8c06e848907ca04fe2498d6100f6345a096c057012e09243bd90c50e421c741d280bd0b2a0e9c012930d0f1e02d43ae8f6d100a00741af812d0faa4054124877b002e00841d1892f02f202dc1cb812f027e0f946288af90dba3a2a096c057012e09243bd90c50e420e9405e8595074e0094986878f016a1d747b6814f025a054c497414f802e00840bc81432059030602b809704921dec86287210e3a1bfc1d280bd0b2a0e9c012930d0f1e02d43ae8f6d100a1dbc5298a5914b6293c52a8a210bae0b5423c84a112a6258c4b5896d0cd63dec4aa89250d66190c31c80c109ee1f242a0816302da099422589b304921dec0968131029e026c777861f0bbe3a2c1e68d7081830e941d187d5221a0b044d984892422294205ec02500ae06840b9815e816b009402b930d1681025e0128057074603042ca8097261a02d452c80bd0c6e2d041438cb9198e319c65e82612472330a05ec0c10b2a009404b930d016a060402b83a7074a0c3a05ac0250182165404b930d00ae104c1d38023074a096c143878f168202d43908262816b025c12d83a5004a03042ca930d00ae0e9c143878f033a2d0405e81630046005c48180b50e2a)) (q (ReplayFast.packedGroup 6 0x8402b881900462abc39b8085103a2adc1348809157e1f5c1d383a50516025c52382850f1e02c40ce4097867e0e9c1d189270eb623147f591ed0f7e3a6c50c4023810a008402b8809103a1f5c1d383a300462ab455d82c7067e170c04b8a2f1072258c4b2896f1fd622747d0809b016a0a1415d8a450b821d6c90340b580ae008440e8a2f0e6e02141d383a50dfa1c745528ef31405026e042802100ae202440e8abb067e1f5c01287530ec61efc522866b124e16040fa409780ae008440e8809058e170c0428abb067e1cdc16d87d7004a0e9c1d283a305061c8437e87530f1a025c4b1896f1fd63e843df80950cd63bec0b040978e821c147a38a7e812b0dcc0b88ff91349008e042802100ae202440e87d7012a026c04b80b5017a031c0118a35139a0cfc0658a2b241e35e44b1816b1fd626c404e8f1f0eb6287a065c5f10a19008e39b80c7017a021402b87d7074e0e9441c896f1f42249c011871d0be21dec37e8763147201644e740238fae20e44b2889d018e02d405e80850042015c40c881d004a10140118017037e187c1e6806904fa089489490951c1a33dc18b928309de384a063c0b5017a02143eb85810be619ac16d80c70e0e254a063ca2b0e06254a05ec269010902d604280570042207412d802100ae202404287370e420e9c1d282830dfa1d8c0e682db0fae02d44b1896f1fd63e841b987370e420e9c1d282830dfa1d8c0e68753074605c47fc89ab227e1efc74d8992816f009402b8ff90ba102d602b87370e420e9c1d282830dfa1e3404282db0fae375c3a087051e8e29ec2f885f314c201644ed4097812a021416d802100ae20243eb8ab304d20cfc04b8a2d016a0dcc46489670e821c1405d8a7c8137025404282db0042015c404881d0fae0b1c5598269067e025c5168721013625bc7d08373016b05c47fc89a281371f5c1d38dd70e822a8c382859314fa1e7412f409785b620e498f896f06163e8452183731e3e05ac4df40958042015c404881d0b86178416384fc810b008402b8819103a009452c8a5b010a170c2e685e31f31021601287d700ae008440e8a591012297c042881914b602d41d383a501361bf43b18a37012e26144b3878d012a1cfc14a81248137009401080571032296c40e8a590fae1c7c38e8721149e2954510847912d6247404d8a5713e6069c783409b8fae009401080571032296c40e8a590e42288438e8a5508f2259444e871f149e02dc4ea81a524c642544cb809b018d02de02b8021103a202416380250fae296452f881914b61c84510871d14aa0b542eb871f149e1bfc04280b516820e941d3878f080a005c2c085ff0cd629341d4806913e6085c4a940b585060a145108a3705aa1c1c04b898512ce4d3c3a085c30b9a3e6204bc75b068a0e9c1d1913f0f7e093c5064085804a008402b880914be207452c841308161cdc61c8a570ce232ec0428ce119be009402b8453012b097c5274085804a008402b880914be207452c873714ae19c439c8a510816104c61c881914b613a4527848f19bd00860128057004202d42ca8085102e02dc52d408580ae025405a85950f1a1e6404b8025074e0e9498686fd195a04d4124937f008604746388085190502de0128021016a165402b80950f1a1e645298411074e0e94205802f100e1bf439c901b14a2062405b40b5812e0094010809500ae0e9c1d287d7038a02cc05e802f0f2a02d41938a5b0eba43148978fa90e3e1c845068a55149e09c451083a9149a032c06d89d50bba069467a40db804200943eb80b300ae02f401780b5064e431438f8a4f074e02540e283a50f2a1d747d48a55075229343908a2114b609c48978a0d012e0e8c2fc861114ae42ec0e5913b12c624d489e866b0d91032e52a8a5b074e0e8c124825313aa17e43088a570d9642ec2ac81cb0cd6169c89d40b5817a1f5c05a40bd8fae02cc04b8021004a296405e8cd10d5a04d205ac0250042015c7e28290812f008404a802500ae104c20283a708161e743d18595016607240e28a5b20c23da4017813521ce07d2010c405002e01a41d38413012a009401081c50816101402b809706ca1dec83080bd0612008c00e80b50196036c193912f00ea082c78f83f7020e12943fe85e681b7025402b8023002e3f1418081bf12fe046459140cb874e104c04a802500420714205840500ae025c1b2877b20c20c243eb83a501b608dc48b87150a7a1bf45e68763062e27c205ac3a7082602540128021038a102c2028057012e0d943bd9061017a0c243eb80cb093e036c05a83270816007402b912f00ea02cc209802304160d6435e8625096102d61d38413012a009401081c50816101402b809706ce0d943bd9061017a0c241d287150a7a1bf45e687630616157405a40dba3b2184a065c3a7082602540128021038a102c2028057012e0d943bd9061017a1f5c0118017019629cc8628711064d032e010809706ca1dec28b80bc812f00843eb80b3004a071404a8057074e0e9404b8369026a032a04bc021004a071404a8057074e0e9404b80cb8f2a067204bc0952356320a010c09500ae0e9c1d285950f321e3404b86fd09e6008205bc49519b5025e04a80570f420372010c5950042032c02b841108161ce416482c30e661cd480d80b7012e28a453c8aa1150e2a6c16790eb0a06258c4dd88b31e3e) (q (ReplayFast.packedGroup 6 0x28a02dc2e3036a497a02bc8051ef100be00b905f26361f42012cc1d25ca2fba011c21b0339007e6788d21003e3452010c25716e1007692e86c11be9005e02b80210046005c00e845d248a3f1402d813d03f9007602b802109de17bc00e823514d9007604a85ef004a008c05985950fca00bc00e84a6805f009416d80950bde005c01780230042015c3ae80ad225e0eac86291251f8e02142e1854d09ee026c04a802301660e8c47a809700da4bf204bc095004623ec0594085810a076c04b85ef0046005c02b875d1f8e00bc8628021224a02b42ec854d012a009416d84f71dea026e5308a6322f226d2042c097002e008c02b875d1f8e00bc86285ef14e6186c49680851c5d025e00b8057074e0e8c34090f905510216011801700ae1d747e3802f218a1c84112405b812a08d4530401d802e00bc02b871d218a29d400b80570e3a0074302802f218a01644f54025804a015c02d871f149e008c059871d14aa0ea424d405b87460f940428025002e008c01080b300ae293404b89d50c0a016a04bc0250be9016e02d8a54810b4cc4012801d14aa008c059802100ae293402dc3a90176293a00ec01700ae0e9c5bd4017804a016c52c8057002e007402d8ab7010a008c05985950fca2aec862825b026902162e183a707461bac38e81590305016e00e80170b86008c0598595004a015c1d383a30d5e2d8409a90c503061c747e683e8803b005c2e180230166015c38a93311ed23fa4862854308f60b1c53585cf14d1005e01180b30042009402b8097002e295400e88fd248a293c4cb83a9149a3d24060401d804a016c00b8a2104fe025c52a8085004602cc2ca802100ae104c2058b6114b61d74056872b05aa02544d98a4f075229348ed8a51017e23fc24784f722763ef43e88963066e0d742ce8fc3114e28342ff81c713a9005e04b808500b6008c05985950042015c3fd8269026a026c05690c5012a1c545408a31154e270c1d4827f059e05ac19e8a6d23b62a3c39880bf013a02c455780b714322d146458057004602cc09a90c50e2a2a9c1d4840b003a00840568073016a0a6400b40b7839619cc7a64017954e015c3ae8023080a005c1ae87cf00d22814856864319fd02d602b8021015a008c0598135218a1c544e1840b003a01cc69d8dd900da28641ae91170a8e4b8a058c3a70746123204ec085004616543fd80570042016c04b809b015a02cc1348135218a1c544e18aa71462102c00e8073004a0e9c1d18a7313ce069471786171dfa286413d806d1a75026e01185950fd202cc010802500ae2d8447e9245094e26ac7a4817c812f021401180b30b2a008401280570e3a025c09a90c516c249147ce826b0fd205fa04bc02504d209844f94085804a296402b8021004616540428ab70fca2aec05689c1067a05ac3ae805b145e0b3c04a8a7f23b62a342ed80bf11fe44ec27b896f1f2a1f447d08a4506ba0c2c0b0836a812b05bc0104085804602cc010805711fa49144d280850dbe29ac7a491a8810b015c0109245134a008c7ce91a880b7008c2ca8021004a015c1418721218a016c52c8abb0fca15d455b405b80ae1c8414190c50046165401080250aea2d82011c0570042207440c802301361c8405a80b1010a025c16d87d7013a0cfc02d837302ce02dc38280950ce2254a05ac59f074e170c57683e9036a166202dc8c51fd623244b38085067e025c16d802300ae008440e87d70e821b5438287bf0ce2016a058c08500ae008440e825a813b026c042809705b6008402b8809103a1f5c55d8269013a02c44b78fa106e605c47fc89aa8163025c011802100ae202440e8abb0b9a021416d87d70e821c1405d8a84813b015c042802110120cf404e81cc8137025c01180850042015c404881d0fae026c55d8a350b9a09a441c896f1f42249c52580b1067a0272058c83912de3e844938a4b05b60dcc0b5809d9e3e271a04dc05700422074042825b010a0cfc04d809d010a0cfc04b82db0046008402b881d0fae0e8c0588a45016a0dcc464896705de20e205ac16b1e3e2702058c0970e0e021416d80230fae19c42e68952813b021404b82db0046008402b8809103a1f5c5178a1f0b9a02c404e86d50e8225bc7d0837302d63c7c4d840b185b626144c489671f421d041b9870502e228944b489948137021419f80970046167c0108057103220743eb875b016228bc04d815e81630b6c1d3830b124e4c7c46485c307d2227c38e8599033247da04dc2db130a26244b38fa1124e0dcc51781710b9a26543a089690171025e01180850042015c4048819103a1f5c55b8abf04d219c419f80971462026c523875b110e249a04dc0850042015c40c809710122afc011881d156e19c4134840b0826167c3478763050a28c4167833f0fae104c20283a7074a02c4502836d1192231444f8feb1de61efc55386d50e3a0a3c37e8199193a329c703859a812f008402b880910322afc011881d156e19c404282690816104c2cf868f0fae00941d383a507460a0c3908097148e1d8c19486fd0e720adc64e8cc1151e47cc1dc8a6d21124cc204bc33f0eb61efc4c48fa1016a0b6404d4023810a008402b8809103220743eb8023156e2afc5578269058e170c12c8096816b0dcc0b8809b9ff2269a04bc02100ae20640118aaf0e6e0e9c1d2809714620a0c39086fc812f) (ReplayFast.packedGroup 6 0x3a02057c1ad02f501ce0408df6805f05ec017812702f6096c017c17b0856437421e862700e61ad42d78b831f8602bc09092bb214a09449bb802f0b1607c426390af08da039c661860712ad02be0bd80731926072203ac573015d01ce0bd80b5016201cc08d823680e705ec05a811b251a013c065842b21ba10f43138c9301f6070c331916100ea01cc1278683056a032464c40fba51a05ec21590dd02ee131c12b40cb82f6043c05ac259016205ec05a8236816305ec124877b019602c40ac80111ced032e0bd82490ef610ac21e8b63019642b486e8225025a05ec124877b085642b45b1871d087a189c35c8c3901f643720f2c1e502f5096e31390770856437426182418856399a0e4c1c90481095e26a82570b6a4a3c3d286fc82b310ac3138441017a1ae45b187a502b216d499e8e0a83e310ac3138441017a131c35a8c3903e1094621e86270d6a16bc98940b1887a4aec05842258856189c22080bd02ee1ae461c82248317062c4ae42418856437421e86270b5e09445c1801b07ee08220e4c42b21ba1334267843d0c4e1ad461c81c8844b0894120425981fa05ea12bc04f087a419457a8683252d094621e85af17060f2c3b385148483198c7d9928e83a70d7c88b417b8482015468a825100aa090468a8d45048201540e98cbf197a42dc0bd41d380aa090468a81d304a3022472741d380aa090468a805503a63512120c2411eba474412842559ca6390c9788e50848309441208ffc84a3094421e86b9046225dc2db925481eb03d4002806e84a34a8c7ae424f964201ca125cd1d1a2e1cf469140af815e422a11fc41b047d091e32e91dc80ff01fc69f423fa116244497042399cba394c80e8e54846b11643bf41a980fe359a0d1c22105ea06a2058c6b91dd63e544394055846a068c02a80b1040901561db823500aa074e5df81d3249d08d60d18235046f05f4105c20b1a9108d60d181ad125d069610c81a484573c446aa422983d2345a0fac459006e0a820d1c1f503463d7405ac11b0856189c17b8097217a1a1c08180b4834701541db81a2844b189c22082bd017907de25b82a0834b15cc20f851280ab07dc0d6805503ee05ee855892e80ab1ad4053862703ee1ad4124877b02f601542e181a519c9085e2d092fe83ef01540fb8205042e39dc0908127021e004435a8627040a10ac331856b044a363c7298dc11c8612dc0e74225841611140398133011a36e46c08dfb07f237ba10bc1f7040a015410b80fd1a91085e0fb820500aa03f4105c08d1a6d08169a9808d164507de35a81f503ed07f612088cf164a0fdc81b41f7814e3d720e2c2192515015602a8f5b00d63c247ae40a78236025a02ac6b50c4e0154053817d049247543bd81f7085604848568b63038a043c2c5858502b207f493a81cf072107f60408dfa83ef029c0e8c06b125d029e02a86b5014e08c48ae40a780aa01ac08d8f5c80ab015405381ada66e39da053c0a702fb020c0408de2814f015435a809782060256215817c80ab01ac4978f11012a3e140ce8add03a2346402a8101076e025a02accfb007201242198ce908b20a341e9894d054a236446888d700aa222446e8867077e029c2cf8009035a15ac5de921e83a307447c2409580d624bc7c28107076e02520e8c06b0b861bd20d2c6f51aa905ee2228c39216d025e35c823102f63bac1fb8873239a025c5de4095884e1ae4313928110b208c40e8858b0b0a02545b18eeb034a08c404bd341012e09d20fac627164a006c98041f182ee3f4c85241e5824e03f2057cf2b015d065609c819483a31ad420691670d6a109c31380dd0d260c0c2d541cf88b21ad488c90a50ede15ac3bf41cd8a5a348a0e4cfd302c1071e14c8e90838b02046c040b5816a02f20e1d25d025b1bdc26886e90b3100be096802e8383114c15041bf833a057c97c8de2837b0e040c9822f24663cec115820503da103c85a413d827a31d20dac4530ade0eb20d8c4b7115106ae0e18276834f1b048d041a584623bac0ac933483471ae4118895d1dd609e40e98379071a25dc34884410ed21f420d0c091014d063635e818c833349c4927822f003609e403a80710702490c0a090da82e705cc864418d8476028c85b418b83a605ea063c631018d0626158829a83071b1c4a341818c6208c480940ad832602b20bfc62b05ee4c5a0bec62b05ee2cb20bdc2311dd60fdc3484177888205da0bcc6bf1e1905de264862f017905d636090c082e70c0c05f41718c563ad20afc15f1cba0d9c0ce416f897e110c05e416d85c20a6a0b5c23b0145056622080cb02b10276215809d2185034e146845501a5059e146800081a7034c000416188564a020afc363033905662208c391e5202f20a7c79f0d82199209fc06320f5005e00b8658827b005c0e840c5802e0312098c017263104b600b850a8127005c0494125802e119206ec017207d036e00b8d088197005c3af40c7802e4452060c0171c7902fe00b8f2e817b005c20b40bb85fa08fc10340b988523d6409380b79cee0054088862b2089003600683fd111606aa05ac76b041102ce01c8b668163090417b90bc815b18ac59640a9802e470a051c7372571027680a8011088a1af445f8069081230e204dc10f1b71025e0e785f31f2d025600b8b2e810b36440428e4708ae364a042c45308aa3632000c0a90002))))) (q (q (q (ReplayFast.packedGroup 6 0x109c01787d70f7202b4707803110a63d543158e4f09320b7c2b5865f1f7a07b203fcc9b084e134c3bd87b90fae00bc21f8c8f033a4cec31580bf1c1e130c3e6811901ca1394146807f0cbd032e0e78229039e390c72981c700b6079c3dc87d7005e032c0ce82390ef209ac05789131c1e23bc923880310020d6418b8c5917c61d8c4e940cb839e071c02d81e70f7201443eb80bb805e18ac05d87d3019507c693a84bd1b95016e028820f045601440f381f1041e016c64781cf020e393c20f805f033a109c1ce84351b8202b425e8e0f0062214446e88ad0cda394443e83ba84570664112c11d1a05016e946843f0ef600bc0cc805b0c5602fc181856920f1083e02881e7041e066472984b51c9e0bfc728420f841e014411281990453029c6814225833a01440cc8e5304d6243c7aa8254841f079c3518051044a1dec0e3852d041e3b2a112c1f100a2252c0828e531b82089408b8d8e844b4c1448a420fa50e41ba0f8c0510332390a0f6c3e522f630ba0f3c02f03ce02240538d2083cf014401781991cb5073e0cc8050839b35940e4c0831ca9070e3e991e9246105862b5816080a3029c02841b798924b945fa40519eba029c02840cb8a9a3122058c4b504c101fe86a8be280a301fc08c87d704921dec028807f005e047c06580b11a3634843dc8d0d19f606742138ce9051a18ac86488650cca162c1518d170a62115c5f084e917b906b614d91d905c246ea058cd1b005e34843dc8d0d19f6109c3eb8d1d016215cc35181e107be314c5bf916b185d032e11580cb0b860a6403d92ca81971e0c3eb82490ef6014403f802f023e067411581ad036e086421380b1038649ec06541c38f721a8c5e241b7805e079a0d6c02f0fae09243bd805100fe109c0588e331c5a38bc3dc86a31c521cf462b8f43250102c66dd87cd1f7a45ba03fc7d7045601fc05a8d1b0162346c68c84b51a3206743bc822881633394022802f1a42457411080b101fb041467540b1887204ec5d3885f00dd01fe3c181cd04561f5c124877b00a200bc7bf80af033a0e048ae91e901fa170c03f80b081fb01ec11592cb053102be10c901c80ff01fc7c9924080ff046c03f405b836e016c72b407f80a200bc05781c903864b942a6802f01fa06b40e3862d016a083c03f41c38a9a070a0e4c051015e00bc33087170b321d2c2b1856105660ac42bd40af805e0e04330925d0f9a02bc38b81c880a33d6c02841bb83b207c207ec1b701f9016e3538edc80a33d7402881bb00b61ea40c9862b020e42e20ddc58d03de2634774924104e5016e0e780510376016c01f81ed070209420f6d2991f9200bc0f641bb839e014411283811f7232540dd422580b60144017827d1f2607b67de80b0839f01442c892470ec60cac3d740b1a2da15340584051a34201420d9cadb15ba3432028c051018b109c91d40519eb600bc06281b300a23d4491e8f7680a300bc028895b0cc215ac11281cf1dc63b7c6b68d231d2e16940248adb00660f4473d41cf80a20314330802f0b222b3497281cf1d0e032a0e7c3e3005e2be40e786a31a42079e03d8d6a839f30ac61787d9185903167ad80c4836f1a8c3578e5a818b3d74101802f04f247a4057805b9ada01ec69140519eb6490c02883ed0785014633085892486016c0d9802f00a23d4c1bc80c480a33d743308589248600bc02d838706f201441f683c7228209da02dc05b0e661cd40db405b9eba19842c49243036600bc13e805b018a067402a835504f106ce08f811b03663d74330802f0236164408b838115f208b43e981e71fd202bc08281ce83cf0e042d441b3823606cc08d8f5d0e6a1ccc1c081b7815e33620d9cf5d0cc21624921802f070208b42d480c5836607b477b81e7036e031464c4273a01e06ec01f8faa84e34a3447b426d88364b820dac421036903e621880f884bb018c12e42039e86080a0acc7f502b104b620f812c84d7108c7f141b1884206c2131c427161509661eb825884c3106c599425f87ba2c2212ec39d05ad096e01e898084b300a42c1425780c2146a128d2471f46465a112cd451a2906a61b281a883932b340e442039f363d2c0dd41f195aa42745d541e583e207948658dfc832b065479f8d36835b31140d68c4682f71fcc0bd41f18a6638120f2c5350a5a37ea0e7c92f1da208ac6d88d2d1ba9073603d8d6283933e7413e41c79ca614b472a41c3a2da05da039d27b0db24d12017c02f1eb601ca0d6c7d9189101ce039802f21463d720d4cbe517ae0c4c5ff418b972a2e341858b9a82f71fe43ff8c0282ef2da40bb8c4b0ff62fe20bbc7f50fe61fb45fb41598fb61fcc5fd412d80663f6207ece570352347207dc0891a45039e1af835b0d29032e0e38d1c816b34640e68d1a816346ec7b38c450fca2fd202ac055170e0d2c5ec831117cd02be96982031eca0a043f68c0480eb01d40578bdf062e2fe2057c31d06362f5203acb8d176e0c645cd40739e1200ba02ac36117a62e1a017c055005e05ec03980751aba020404ec11d1bed01d60f2807380e600bc02a8ea9197a05ec21581f11d023aac25a8f23039e368a039c07500aa00bc04e8d5d00aa00bc0bd811b00e5027602a802f02f632f404e811b2072393a03ac055005e3ab4754817b033a03f46ae807515f61ae40c5407580aa00bc0bd8e250212368c0578e4f00ea) (ReplayFast.packedGroup 6 0x15b42bb843f20ca2bd40279161047a051485a900d059a1d1c65085290cfe1edc3de882d0ede44241d08b4b156904de311842125ea3a2a085c103023607f207bc0e71601016e0fc839900b5039e0219349008608dc01d80ad010600b425a80431ac24bc41ee84530a56235c26c8f350efa067408781171a624c0c69440e5853e24444a640dd82360672065c4530a56136205ac28b206102c61e783bc815f20d41a9882a80b73a4470f86ab00b502b69b3809581123432033ce2b051a369a02dc57116f1003659890f322a1001e35081dd005600340034059888a0372003c909262a001c4a040518d26039c7c6403b9d1e010c0e64033836243f4270402580a200940888c8f0129009601280330fae0794028803b1d1e3b2420d8059021236a422c80d1021e06745c0890f20b23d6c810800080b349d46e680591e4636a202cc26d21e639f2028c0250076021c68d403b806637f4012c0330fae00ec012805100b2049c1ca81110fae057c21385350fae00bc4328123015e1ee421a8c010d4e37041928d8e80b30144019820480a30094213803b0a6a00cc3eb802f00b606741b38051024602d43dc843500b2027c7ac8e77002204440338da3064a371a02cc111005e042c0584051804a00cc01d805100b200bc06584270fae00bc3dc805b033a0d9c29a80e50aaa21940568bfb163a03dc1a18beb06222f82072c19d084e1f5c3dc83670a6a04342aa802f10ca2fec07081651609016602d802f033a032c04f87b906ce109c29a87d701ca00bc4328bfb23222c7409b86351b8d0146017803b004a0144019805b033a032c3dc83670a6a1f5c02c86a3021606da02cc7d70aaa0162085c42709de48ea05dc4750b3e0f22058c19502b602c49728b1680b300bc02d819d01961ee41b384270a6a1f5c43280ad17f602c405d805919c902ee03e82990432359c1e68d3f021a0ab2058c19502b62c7202dc1270fae00bc29a81a90f72155421387d710ca1ea49479285017613d462787230fda0564626837f0e990146012803b0a6a00bc74a87b9086a01440918d9b064a04446e240519a1a021c01d4025807614d401987d7005e154c058819d06ce009402d839500a21de45fc8fbd17f61ee4057c08d1cb5014676786a71ca50096028803b016206741b380330fae154c29a802f015e10ac43280251d9e1ee45fd8e711ac6016609c8247163900963eb802f085621941ce819d06ce14d420d84b51fc6242c08587b9086a06dc54f88ad0c4219b4337866318862f3c0eb855f06e22dd402c8024821700bc05ac0811ce235aa057c051007602c40ce8033036602bc0438d18815f02bc21a87b90a6a00bc25a8fe3121623b4283813302723dac0438635003d02be0178ecf1a4202bc719807d213235aa028c03b00661f5c2a9802f021601440408e711aa902c601987d70aa600ec29a802f016a042c0b087b9086a05b4215812110ca312454f86a71ca602c46c7416d806602d410241618a6a00bc7678e5b1fba12d401781211b5e058411f410b8a6a1f5c7218e950d4e0da43dc81b6816b00cc3eb8553007614d401780b501761ee474a80871a42048408540bb8fae06dc62483611f7a47a40bb8d2f04e902d601987d70aa600ec29a802f017602d4215812110ca042c3dc8435153e043c0f8816d1b4e0c946e5416d873a106c13088e91afa24640cf410b805e3b3c6d782ab1b2d02d605d80330fae154c01d8535005e05b40d4810b045a49c43e980b4821710d43eb85530a6a00bc11687d30322346467284b502722c74283815b1232042c486868919d106a601780ca82db1ee4065c0871a4102ee01d8535005e3a543dc843500a204846cd8325021e371205ac323065605646274051810e343201dc0330fae00bc7018def0f7200ec21380511bc61a9c647819d072a06fc60087d3194636ec7de82b10352491c9614051806637bc3eb802f1c061ee401d80b50196109c02840b58076323c05a80cb0fae00bc701842710ca1ee405d80e58fae155205dc123084e3d646c0819d0176377205ac0b50075032e2988df8816b00bc70186a31bfe01fc04f8df7087e02d205dc1ad253502d66428c8302e502b64328bb8807700bc70187b90fae07942a9803b1bc61a9c0db8c49038606fa01dcdfb096a1f5c2a981e5005e380c21a87b9015a10ac4328a9f085639dc01d82611b0102b60178e0300fe027c4a58df680ff06446794067887e419457a824f0466464415a80c91dda09f48c685ff03f5016e1ca815f17e901460178865251100ce02d8033039e01fc08e8d1a8067016c02887d7015a040c0d98e8f1d92346c0198105033a1de40cc8e550426019c42a8f35020236a422c916d09c502b602d80511d1e373405680a71a3502b676480ad033a1de43eb81991caa084c8b69290815b046c68d819900ff022472a405b80b6041c05a405b816a109c0f3805b0d4e1f5c01780cb191e0674056807f016a109c0f387b900b61a9c0ce8365015a30040ce811d023233ec674828d02da2f8a03fc7d319464b943e68fbd056201fa05ac0b5014e06ca05ac05b016a032c0f386a70f7202ec0538d18817706742968e6d131624347f140b58196016c0f3805102361f5c05a86a70f7202ea065c08900b501fe372829d0351016e06581cf044a032c08381e7039e390c20f805100b6032c03f8c8f033a)) (q (ReplayFast.packedGroup 6 0x68c078424b8ede1de491d86c51a4508fe0ce8d1f0c461df410d8d0d07ba35c203fc23f00fd059e22a84230496214c82c80d502cd08fe03d8f5d19f60274674823f049d094627183f109b908fe68683dd047d093e67480d508aa059c43388d725e23432125c0310339059e0b3819c848f04140ce423f9a1a0e040828d2d19d50126269807b0091070e21281c284070f6c61041f1843e474a0cdc163046d02e61ea91c6813b00ec04bc163125d00ee01d80490172358c6fd9349022a3af46d380b7013a025a05bcebd1b4e03540148f59020610647468dcb229202bc05b409d81aa00a402280611c563a341ce83dd0342234446d884f00ba076c0c18ed1013a41540ce819b020a20dc0488dca812f025c76640b99a3201260248cf3017208da0efc1dd1bb902e66fc800907ba37ba004cdef005a37e42148123024e3d646c0819d1bba035422b828d017238040d0841d043615e40044049823a01220dbce5107ba390a0d5c0831ca101260d58048835b0f5c1ee8d0a8357345c1ee8d0c8093047402440eb81d64bfa0d0c41d229103ae473884f04b102de7b890e880930464024409d8af2086c32840498076345c67480d500523d7402490f71a1a2e5c22b8e7911ae219c08390e919d5012668b8ce91a1a33ec01491ab08ae012443388d7244a39e468f84190d86219c46b8ebb0765012614681a1020e33aa01dc03b0092346408a8dfa807700ec12493471eba047411b403b8076027405b40bb863a079a05bcebd1a323b2c6b18dfb1b4e3a341ed80b71eb6046c7158103033a372c06a8045036d02de6d38e8d006e3af476583db015e3b3488188d710ce035408190e91b95027604e8429023a378c6ff81271eb202ec05b8e00817710a47ac8ddd024e0674311869d04363fcc6f7409d99d2340c6798ce51a2e10e404e804501aa00a446a8d1b0356347468b83e1008a109c21c822100da07c485e8f771a46006c67d86a30f7214c40f0805d109a211c4a788ed07da02ea04ecd031a2e33a46728045087233cc04e8d1b01d606ae0838ceb012204ec78a896081d7347468b83e119d200a406a8ce5008a347c335822101d6017442488d31e7a343204ecd1d07c200a406a8ce5008a347c34e8cf30cd610ec6868f3d11b6234c427809d00ba0884075c1db0355027621c885d129201bc82881330f6e441201dc09d1bf6027401d81151a31027601d804982460464679403b813a00ec02481ad01d6020c6af40eb9eb6080c6bd80831a5635cc6b780eb1a8600dc35285a503bd080e0418d56809345c48258afd1eb64a8457886a5023a34dc0248ddc83bf15cc0ef893d076506b68b8809d807608fc04e8ea9013a34647ad8ebd1d96369c0d68e2a813b080c04e8d150407080c7ad811d1bfe36046fc81ad1bb9080e6818d1d0b4a4a7c3358ce519d2345c1f191c708ae00dc46f88d3076615ac2b98cfb0a0a092c1018c270b2e16fc85e423f807608fc7428d191eb638846cf8e9d035a3a6211fce810076343411f811d1be508fe7ad811d1bb637c40d68d7e807700ec754803b1d96180c01d866b0b4a11ac6bd8ecd07c602bc2b78c09237a302a01dc6030076027411f811d1bfd08fe08e862880774a846728ce91a2e2e5c68e8d15007639e20d4c0d5035105d630c81750c3508f636289468177469c05d4239884e07c211acf71034102ee33d80bb0a1108ce10d845902bd058622c8160845b10a4063422ba2ae4592114c79d0a9613d20fec17103f908962dd80bc84470c8457a42138b5e10f48578c350905084606a91ac83fb18ac0fe9261020e3a920bfc42b02fd083e315866683fb491c7bb80bf06aa42fa0fdd2471eee403c8cb8b3d06aa0dd20f8c79d0d8a48ea0f6c21b230504c621f813115e9024e01f8f77232e0a5c04941e788ae035415241e587da11ac60441d79eb6046c08191b0839f3d6c0e6c11b020646ca04bc11b0d86025a0dec1bd20d5071e14480308387087c84841b783c206a20dac4c500b105ce3618172835b035431f41a981220a34431419f821e06720cac3eb0a9a2baa0b6c14100e308bc927801b00e105a63a3829282cb1b0c0cc414f8c56053a0b0c091006e12dc11f908b07f205a456b415f8efa056e20d8579076a056c46c83ff255d001e3eb86bb000d056e20d914f0769056680b906881eb12f409d80f4828b0a8c8ec829b05c21b9441740b3967616e42df86f11c2a411a024c223016601242d283f30ab504fe7ab92a682731b4c01786d08217042c98140b387a202ca057c0af0db63af209bc56f0469042e25680a0815f02bc22a84591d1502be6d284531b3502b61ce8453080100ce3be839f096e04fc45688df121600ca052c0af1ce500ee80891c6800f001c72c80070a4e001c01d8de30102352201dc03b000e029405640cba0b22cc2052c11b1c8639441ee802d033a032c08e8e528013235c796886700120292065c4b50efa032a07bc3db036902b600393671c85001e07b85fd000e047405640f7808608dc0038043023a3d72073c42f1b864bfa003c0071d26001c178405b887a4b6a003c0ad0076039c74680f7000e17f408d819d042a040c6e28063084212d480f8e951a26280421a92e6800f03dc0738e8d015a00ec70f805b0bfa040c6e280630b86084421084b51d2e32b46588cab195e042c74a8d130c4604dc21a80071d02) (q (ReplayFast.packedGroup 6 0x212a005c07d1bf10026005803900d636bc004811501b101ae00580391d2a002c01c806b001201ec69080cf1d9e106c08d8f5b033a012471940cf801600e403d80cf1a41036603d8d2080d700e40058e95001201ac08a80d9001201ac01c800b1d9e36bc97888d710ce2cc40818dd281b3033c035c0390012002c0358ee11d2a3484033c08f1eb900e60178038808b114c09640398072036476680450012019c02281150011019e74992f111ae219c6d68b3102e900e60048045022a019c022800901ee067401c877d0286108470f8d9b01aa0a3422a8001020641646e2890f2101050e0ce80390efa02dc0818dbf046635f201cc11d033a040c01c40f781ee0112033c08300cd02de25b81e880cf01140048115023a046c0ce80b71e12390c0db8d8f1062040c6e040399d1a369c0338e2b1b9602bc01c8235244903fe23580af187503de08d800881b30114067c11d001102c637485ac808b01ec022406d84062daa022c06b1eba34341ee8d1f18ca31a4784823119f63ccc46888dd008a34748e88d15086602c407b8668808b0f7479988db109e236441e8579049200b4022800902c6170c0f083ed073201745ad8bcb01b2033c036814301fe17a42f58c2303961aa47a58b6d071a2fc207fc4a9093a12bc6048c131d46306207bcfe11a35002600580811c0602046f7817d010200246fd845301ee00bc7008f0923a237746fb83b501620f3c4688dfd11ba110411540f780d608dc0408dff010207440048dfb005e38046f780f711ae3cd46fd8def08a63c246ee8eeb005e380490580ff1bfa06740c08121065638142ab846b209900260e880811bde0f74004817c828749ec1f6862507322c62076c77703da3c2467d40c1a46a067205dc90b1dd63c5c4be40b582420672009c4d308460d0468f400b8026002c0be401380f602040094049851a042a009c013017610ac00580491eb23772024c06b0076002c6f7841b08a6004c05d84d31e4637bc071846b1b02035412f8ad28027002c07680810c460304022800b08720184035803b1bde10841ce92f111a222b425b8db9021237bc97888db109e23647ff845307ba00b421084d301c611ac6c080d5049a01741f681db002602d46ee4013809208cc7028013033903b60408e008183020405dc00b19e502d605a82a4809315e48df40138d8e2e62005c07b0016004c7ad8048815b36a45988dcc809302ec7c14013817602b4009816300d601240a183dd0392020c25a852b022a07d46c740bb808a02b4005801301da3d6c68d8d0d096a14ac22983dd005a4bc426c88d10ede216c78b927907da491c7bb82f5044203046758101017503b6005816300d6073402440ad82c601ac03d803a801703b4035816300ca00ec00584530026040c08d9275033a02b476a918f0a5600b415040ad883610e403086230efa02b20a1c0831c85002e076800b01b903b60358f111eba2e5c1ce816300d6004c1ee8c211a3600ec68f84b525e2188c56788d080df18ac12040138106004c08d806b02c6004c032803b02be01bc978811511ae219c076810325e2235c433819d083635f40858f5b051a050a076c42b01da2cc46c78f5b2361057e04180130236004c037815f01da48bc721406f82e601ac0b1801300ca00ec037918f01ba1134418817582063742037c0130236004c08a80130206067403581630026019401d8173083610e4030839d0c464bc446888ad096e236c427802d008a0f746be810b00de0354145803d00ba076c817417382e6046c0094173833a002c009415f82063712005c06b02c6019401d843900c2040c08a8dc51d26366c25b862308aa00a400541439b0a2cc46df401382c601ac03d801280df114c07f8d851b7e00dc0374033884200ca028c0a300a1039e1cf80e682170f740f340ff8436057a07acc9302e5030621b80f48173109c114409d87de06f204cc4f7004901fe215820e8027020c009406f8c46114c20d839d0872018425b825d0122093c456886b1216042a009c07f0ef602e40378d03013a10e40308d0d25e2235c43388d1005a0f74229839d09a606cc63581ef0b0e03040808143099633a423580d50132079c009828b01fe1be418292a4818333ac25b8b31115a33a431086230c9a3a9493c8d1e80df02e4681809d07da01cc68692f111a2216c46c8fff008a19ac21d91c1005a114c68e84d3036610e40ba8d1f217a18ac923822100de04cc05d8101022e33ac5d883f7096e0a840608529080502ee68692f111b6213c46b8f3510ce00b422984d3036633a423580d516622e7c02e8ceb03b6041411e819d1a4602ec11f4175873a10e403086230ade22b496284b70efa091c67540b9813a02e468181ef035a027468683e51a2a4bc446888dd22ca167c0c1810119d61b5c68f90490b1a05d20c1cd0d25e2235c433845309a633a42358b3119d643dc68f81ef09a604140c187b11c9a303205ccd0d1a2a347497d80b880170354005424f8842095a005c4210efa1384485890f115a416400580a08497188c97a423f8a6e094203fc07f00f633ca0d1c4bb033903c6211803080ff01ec024cf83013a3df403f8049022e10e411f8d0d0366040497888d71e6a2344229819d008a33ac84184b71a3607a407884db0ede1de412581330a52348c201838d0d8a0fdc41a91d900a903c642d8f1700de) (ReplayFast.packedGroup 6 0x7201fccf304ca3482019c94b000100b6701809f1bed007600e80871bed007604f80871c05004e946843f24e2493c31a8b3d06ae057415a80c90d16463464c83710b2e1b0c330400d805a012400e810524fa004c0198ce919d6003468d403380be49d44a58033007e3b5475580ad10c24a7476b403f88aa4544589890f0196371a019cdaf1b5a36a41258da2803b0124016803308fe49f4009801d19d2346c9358d14803b41ac013819d003a087c0f8885111ba00fc6d481671c590126024927d070208bc0cc9099129601c459e8ee509721b0c78e915f23f20652024c16d006500fe97f8f371b4500ce097802d822e000c117894b24d245f4080895b033a49d40168e931d2a34346e28e810c46017c019402d88a600b415081e90a561df476a4003a0d642a2000c003000237ec0468e528003000c058803f0002149a01fc0b100060124000c03f1bc601bc0008b231b1e390c042904e807f020c03a806f007e0002042c14721e6418a01fc03f08d614e407192f715a62bdc2ab879f00e6053c0d38419085633ec674825f1a1901ce03983ed15cd020e045807580de36040008def011233cc97888d710ce2cc404d406f80020484102400180de0004293406f8002012604680431bdd00060008de3009231fc6818d8f033a3d6c70780d310ce235c9788e428093000463f80459e46340a01fc0af0ead00060468c7f19e600147ad819d1b023774146845501aa000443388d725e237ba002cc7f1e4633ca001c003000a31bc08d8d18800b000c058811b000a045c6748d0d25e2235c4338b3101f9001600180b10112045c6c7845501aa390c0db91ad020a3702001c0b1000606740028043017500ce0238032803b36b40b38e30800b010c7468e951a1a390c749810320ae10843be8dc5127e250c03184b71e6a4a7426f8e810a56467c7474003833a02c40018f5b007e346400e8ce90052346422a80d51a1a06cc97883dd1062042c46b88db19d60a2c4338f35109e028490580051a36017493681db0022006c0dc401d9eb631ac6338d211a1a4bc446888dd003a020c68a844f0f4d00fe637803f0112396a01fc19d007e108c23580891b1e390c0db8085008a0354941810b07ca0c5c573818517d901166c78e43036e20c423f8dc0807f00748be8c930112326c7278e4301064bc42c688d10bda1b8a00ec03f1e1e4a340278f77012616347a284d480070674058801d1cb63b3c719820d03ba02246908103022a374c6d7828d166221a444480030ad605fa00ec19d01620114060801d1c5633ec7128103022a0f5c6df8d851062387a00ec0c1033a007468c8e531d52040c08a81dd07ae011c6e581a91b4d007606080f107ca0124081819d0c56029c17b817f00de39dc85c90d50de6497400e80110c0243ec240854d200a2bac0c2807481e3030408a8d031a2a00ac0ee8d0d008e0f5c978845311a2236c46e884f020249fc02e8ceb092e07da060c0c1026233ea060c0c102623462060c0c1026201260ce8ce91a1a06cc02440c1822a343497888d71e6a482c8cf8d1a808b01140448e0e808b067405880bb04320f740228c6e8177022472140b19ac23b1405880bb01ee3b0c07880c1033a049c68b808f1d15030666280c1013a38a2060c0c112963a9c3118425045e041c9348dc9038e3afa07bc0b101ee37e404392cc81ef02c484c8e29016202ec762894b1d4e011c08e8d171d16107c73f81651d8102ee0588ec5017603c66fc8e7104c902ee05d8e290162331404e40bb816239c40588ebd1d8a345c05d8ec304ca37e410e86230846017c117894b24d23a9c75f9073243a3b0449f88511aee03c40d18ec6817702ec0438df8817702c4762822f033249c44a592690d8a1b0c6518af907d63afc763854d22da0752058c0b100863a2a058c0b11a2e3d6c0588d17017638a408e8df91ca218ac054812301c64bdc07b820d01ff049c0ce40f79c5239440ee8ebf1d8a2b1c0fc879104c61f4c2338ec6817702c468b80bb1bf2023472840bb9ca2046c7ad8103022a06747148da5041a0a340bf8e8b015e11ac86a8b8a816302247284083807e024c02581fa8103369425b81011b91002e0048e8b0012002c00ac02f1d85002e00a80650c6e002c0479366801700240058015810600540048081022a345a040c0091a2e39440048df90c6e0054040812302423af40ce8f09030238a476385570f62086c9b2408180123afc6fc802f1d860054091812102123af40ce8dc9017646ba011c19d004608547074015805e01f40358015016100e620e8039075d005603d80150012345c7608073010615bc72880811bf2047405781e51e120e6200ac07b002a03be00481aa802b039400a8441001203bc8e88ea681df10cc1e9894d11a223748ab866881cb002475e800901b2030608e8d16802b01ec00a80b18012369200ac01500123afa00ac08301b2005400480b101820f7c68b8ebd01ca0372060c437083a0e7468e8ecb096a040c6e7809102763c9c31d80ee816304d406c801500123af472880b1018203dc6e440b19d7a33141e6917d0426014c058854d23323b1c3ba80fe81ef04ec82940c181ee039406040f78206346206cc009010237e200ac07b0029033e6ff8d391bc500560418009019e3944214895d002a01a2067c0091a2d01f60048e8a80d7002476140399222)))) (q (q (ReplayFast.packedGroup 6 0xb3406d8085178612845d640db9c1e363c77f828d1711021613482671e31012e2218149255a020c25f814b0a9214841c5804a809b49f4008844302924ab4041811d00fa049401187d709a6058c27b804d0a7e248c4b384bf0296002403785490a4202148cf80c31fb62c3c06d80df0f8d036e7818347160e4d4458a408582922b1408c84a3095e2c3c4578b1480fb4ab403dc11f0105013622192ad0106052408e80110a92047c0928b110047008c2fb404b82aa1f1a00cc77b195a0924021401180de004400c844908d204643da4019802201bc8cf8fdb0292152429084430dd64692008c06f0292152429092ad088643ec00c8011009e013402583e50106121425f8567023a408c37d814b0f6e04f403d809d008501ee2a492ad02923a047498e951a1a00f40448e9108e6390c363816880df15240a49097255a020a035c52b0381019e3e7815700dd018e03380e280c33c8c01bc07d00f6018c7388f5b00c2058c01b808d1c1e37047298d8f0152061c72a842d10c101860178061023a020a030c07b061201840318e710c5601f42158de31b023774042828d041a04ac03581f91656098c0df8b88810b077c6f1407d822201f203dc0ff00f901be1ae807680c700ec01780d2807700ec0318092807701bc050842b03ae01bc050842b1a9e01bc050842b00f1001605a806f014210ac032800502c600ea002c0cb02460012037c66b010601bc96e80c080df01bc03d80dd010a02d4214811d00f1021606c80e30af208cc0b0819d0236032a03dc06f01b2038c03d80b50466067a03dc429020601e600280ca80df19ac091808280c719ac031806989a6020a031c08d00ca00ea024c5391619011603781a0807315bc79e86ab027d00d69468cbe801f18f42594005925e001405a81110162001405a803901b20374007887b20b2061c07f400f81b200e407f90ef0192061c43388d7001e41fc1f891490175003e0c388691ffe0e7400780a1083a15e401a821b08a20122007c2f50122018c068862b11aa02b41048047031e003a01cc0c1010e4b740534005808a02c401c800501b100e601b80b1007201e403480ad07a6365c06d80c880d300bc021823b088a021c80a80770022054c0348d151a360f4c6cb40799d620f4c04380791a4200440344039806e134c01c808280f3034c6cb926d1dad00e6058802f01de00bc05880a10176021c29c80a7161a067a01bc0b1008a00dc01c80d9010a02ea01cc005006e00e473e92ed087e013c4308f1722aa04cc03c82ab005e08ec0214039a2fa4bb201bc0dd1afa374c63c8c7b006e11640178dd1008603c46e383d31b2e00e46e6807b1ba903c606e802f01df471402140b19bde021c68680e3011a39c47214009801202c2000c00900010036004800c81cf002463940e58012089a071c0091aa903760048d3081b3002469440d3801235aa065c0091a6d03260048d64818f00246b340c1801234fa05dc0091ac102d60048d62815f002463840ad80123572053c00919c902860048d68813700246b6409380123522024c0090092031c6b54049801212fc31186530c9e1dbc34f84f50a8a35b2022c00909a619ac02440058102010c02280051b0101160408043012602340228d8e8127020463f408380120122040ce71215600fc03fc087129600b203ec009005e012203dc243088608ec35f8179238a440403b90130aca09ec87881f30b7901ce004902a806b0a3401a823507690026004807b01c901ae0498b1e80c34354958807e807b188c34e80f880171a9c954400980f6002468b800b01de073c06c400b80d6036406e807d007a002c311842101b210e400480610efa38a4119808100e500f6005843901de0364311811b022a040c0ce877d1eb2102401e84210c6e22f40c982f517621b94378825b0b2615ac0f781b91f5609f434d864b127e25048428f55010501ce1ce8e1900e5024e95890d50ccd020e6be908b1b8901ce10d92c0801700240058ec48093012400680011ac602c46aa81211a524bc446b88671662043c6984049801a0004058819d1ac635540398d29009235a43be8b0d016e14e469881031a6d012620d810b051a0122039cd5525e2235c79a8453083604540848d371a6214e495a400d800233940418093032200046b18d2908d602c40068d5508a6108c5b583dd01aa042c2e1928300e60fb408281850dce0672049c083000204047b54083816200046b18d5508a6339469880831a52022e1ee8210810700046988d55001a358c058808b1a6e023c0418d68811712dc73a4083822e000400680b1033a358c69884b71aaa114c5b583dd03d2170c09681a50ef20c6c1f68d3f1ada496c1c68f4717d901267ad8d3e801b00340008d63016235540248d29041601d40818d3080eb4bc4037cf7116610126000800d0092042469840498002358c6aa841b016235ac00681151a6e14e422992b512263ffc6a48f231ad2415c05a400d9eba00060588001001a39c47678d1912963aa404f80490202369c0378ecd045e0414934819d1d92085c0e1406f9d5205b404f40499d52027c68c802700be372c0248da700de02447548047013e0e7c117862b24d2428425e8ec880df3b342128623006649f476440499d52027c68c8e8d0c6600747664033897a039a00ec117000500360008e71000202c4006803f0066) (ReplayFast.packedGroup 6 0x3e003803d000634340078d1d07be00340318d230002067401f8d1f0d5203b2001c03d001e000c01780670a22001a001c007001e018c00c81412686000c364822f20fa4952001c0070002000c00cc07f000d003600381411f4a11fc002803d001e018c6918d211a361ee40388018800348d4003800d024e0002006c007020a003401f403595ea001a00fc01f000d003691a81130019005e5d28006801b0194006400f800e09243bd800f020606340068107001f001c0078017005a00f40344021809a001a00bc007009e10fc007806f0012005c377918d079617c4058803d219200ea00bc03d001e002400b86c3007602c200bc007045e001c01c843f001e014c03782490ef6015c77c84832166054477780170b6609c40288021006a02c2028c00700de10fc007805301e9008637986e900c646743d64017800e003c02982490ef610fc02b8ef902a23bbc037803d001213140588021006a005c01d403580c600e42aa803d00124d2c213803a80431ba403186170e9a0bb413a400f800e018c11d86bd001e013c2d78ef900b63d04348400f800e1af411d806300de131401c800f119e3e540e98074801f001c01c82490ef608ec35e80a3088a015c03781110cd613142e1806300aa003c01a805908121a5483380b11f2a17ec086807500a20b9c176806d25ee45f42aa8ae300421ffc5774059800e06d4037405580de04440318a70801f001c03784c500b2001c01c807304761af4051844500de0444262806308121a540588f9526d601d402a937b05d613b42788957002a003c68b40738d7a018c2aa807280eb3c14003407382ee05ec03987f70fde2ff2039c17b17fe1ff462a406f800e01ac000405380a6001a035d0ab000d0156003876504921dec22290670f9616c402a4035800e0bcc01a82490ef6111402b80e880432bfc56f8ae515c22c0c19d83190fea1ac44a88959112a3e8407282a70041018e00382490ef6018c04186bf0476028c880827880c7001c0358063001202c411c8e710075018e00382490ef61afc11d80a3088a015c088806b007202c4036806f1a2e346c06b83dd00e6121c1f28d1508ee2ba480a852500c501ce8e2800680df01ac08880b1010e01b6003802f19e6003c70040678162021c033406b800e05047d28107000101a6043803e80cf092467980cf1c01018e1c4800680af001c15a82c1029a31d202ac0071f9631d201ac007006a027c0b58cd480a700d404f8cd4809b09bc832404b986202ac3a440499296001a00ac015001100f673880068077001c01f8633035d00e684d80068047115c0454007800e02d401c802302320362011c0bb000e02d401c802301a600ec05380e308ae022c08380dc8073008c069803b125d008e01c80a7004600e40538007023a02d201cc0651eba038c017806d0175008e00380b50246001c05a842900f1001e0038f5d000e029c02580e2800f001c011812101b1008e07180390046037201cc10f000d008e034802f007a0282003c0e3033a008c04d8069005e028402480cb000a013404980070072031a026c0490196001406484b500d200bc050819d0efa008c04d838d009a023c053811501b2015409b80c12112031a024c069033a00bc05080490175012e011809b00d200bc05080af01ce30845b28d39079a02b402980c68047038c02580cb000a0324034802f0142008c46b8f3506ee114c05d404b8096025c08780e301ba12dc73a80ba80ab01a401780a101c601cc0ad404b833606741b38069005e1f5c26987b102c602843ba804b01b203440268ad901c22e72026c02f0142086c78480c08097058c497819d06ce14ec034802f01421dd4025810901b9012e034802f014206c448988c11e1218c4118820701820bd410d831e808b12d4035401183120512002c011000a134c041802f014202ec02280930302026c3ba85370096013406e404b809602ea026c011000a134c041802f014202ec082819d161a038a022c24900220014022804d01ba040c7ae404d8176026c2698083005e02843ba804a808b001400884d3010600bc05080bb211a0374022819d0efa012e05b80e2808b02ec02280d900ea038a022c24902423d7201ec0450175008e97880ba800b00440118005014d008e011804b007a004402680a10472024a026c02300220134049402384920194011404b802202d201ec011007a02d4002801101760044053804b087602b402a80a11eee030408f819d00220f5c08c80d9038a038a02ac011014e18dc011806d01c5012e00880a7024a018c050403d802202d404d8005014e008c008823101a600f402580a1009b023c071404b802208c4069822101c6004408c80d911aa02b402386f507a6041c0cb923f0b4a037406088df20320244923887907fe03ca01ec69f0d46028446a80ad0dea038a011c0111eb9001605a8005045a034a00ccd211a2a347c01e8d1c8023467c95680830032401c00892ad08860554800806680334ab427f8082802300446498019002300440a485490a424ab4221806f0106002425f811d029649f403e81250046012c8ec804d037604644bc404d81860b943e3404b809600442218149255a020c08e927d00fa0494011819d009a12fc0a58549204601bc3eb84f716fa020c269800902c601540c5811900ae13cc154853f03b224a47818f011f42)) (q (ReplayFast.packedGroup 5 0x3942018c0011b1d00b60008de2805700046e0402780020e52010c00103f1007e03b8006803b054c00340158002340a009c443000d003e21f8006801b078c889844e8003001c007802f010602a4003800f00021b0c0cc800f00021b0c0178083084e09243bd805300261054181800d0cbd004e003800f005e020c213801d017a10fc00a400d801e00043618013005e020c3ce809900190076315800e8003001c4a580008033088c003400387da007a000c0070026000425e8019001e00bc04180f7000638cc71282ff047238d2001c003001e00bc041801d023202c200ec0070026000425e800f005e020c07b801d1dba3ab417f82391dbd00760038013001e00bc07b81e1003a3ac40758dae803b001c0098001097a003c017808301ee00746d182ff047236c200ec00707d62be4009800f005e020c07b80d50c7e49c411c8ca31d661ee439e804a8003000c0008dc480070fb4007802f0106109c00f80070006003c00e80148007001c1f68003083e0064007802f01ee019402083c50042008c6d78d851b562b446d140218006107c007802f0002374c6e78dbf15a2371a00fc007087e4634849906515ea0c84112400d801a381200cc0072132003a00ac015000d004e003800f00023734747800d1bfa00bc07b8003004600746d4400f800e004c00c800519960274716822f003e01ac76b8003001e1094010819d0062215c7ff824503fe3b62010c01900d601ea00fc00700260064002806b1dae332c0078ed31296027475590731c59006604080068027001c0098080802b0034855802c8027001c0078003011e0124009842500be3a0474580330c4642ac74a40138002003c0018dc90c663712007ce93002a003c00180011ba23b340118dad001a0464700400f801e00140018027231e00540228ed4801f06bc001400d810e000e0038e71000e003c0008ceb00d6348401f80051a3612f40018d1d0d8e348c024800d1a29000e003800300d634840098cfb1a3e41cc4a58d148027001c01e801318d60272009c007007a3c2401f400f807a001c024800f2156007a007c0070092345468b83d7008e000c68f800119d631ac124877b000a346c25e92ff11ce213c11790ab013a34840418cfb05fe00ac8398d231a3a0e342a5827b03b607cc0f5805d20064172001c00100c233ac00180051a3612f40178d210092345400786c5001a348a007c0070332000a006c2ff1a2d000e003802f0492018400f80010ef6004c003802f0152020a000c03d00060034007802f003e00d40038003001a00f4007802f003e3484000819d00c6348c679836702a6346c29a80251a8e00843dc855517f5) (q (ReplayFast.packedGroup 4 0x348434d800d000a0002006cd15002a346c00f82ff25fe094c1ff81588017000c003800f0085000e00584270005002e68e8d1507b2005c023801500160234003802f008200e4690801919e6003422785a5000a152c083856b11ce05c40fe884f033a004467d802100ba0a3406680b2801700a400c4007991e03143ce8041006e001c01380050045001e3ce802f008200dc0038f2505623de4009801d0015004e0208037002a1e7407d4007808200bc012879d000e004c2a580a50de61b94261846f0171004e02080370001001e0208037084e001400380130251009601f8041006e008e00e80251a45007e00c8d1b01d63452005c19d002a0d94690801f0016346a00fc005002a02346794011a562004200ec089002900660208ce8802f078c00ac035007a00bc0418035007a018400a80410062005c01580230065005e01a803d00c2005404381070059004e00e8013002e080400f400f801e006405f4041809a0104024801500c2013e01e80b0809301340468048801b1a9400640418082013608c8083005e00f40258065022a3432025c03d012a00d2024c0b1007a01040308cf2800f05bc003400180020812022c3fb000d010e37780068083000463f403f8152001a01ec0070002010a01dcb25000d00e60008138806b000472140338002) (ReplayFast.packedGroup 1 0x8083008a006c01d4001800600040274003823a012c000c061003a00bc00480070006002c3608d23005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33736 : (runProg 6 (evenMask 217) (s33736,get4 s33736 0) p33736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h40 h68 h78 h85 h86 h98 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33736 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3285,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1083 85),(R Z4355 u86 86),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1888 37),Z5749,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2684,(R (R Z7465 u40 40) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3463,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4612,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2217 u108 108),Z6304,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2837,(R (R (R Z7733 u40 40) u98 98) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u78 Z698 78),Z3718,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u85 Z1482 85),Z5039,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2392,(R Z6972 u98 98),Z2392,Z2392⟩,(R u57 Z2947 57)⟩,⟨⟨Z810,Z3881,Z810,Z810⟩,⟨Z1646,Z5415,Z1646,Z1646⟩,⟨Z2565,(R (R Z7194 u40 40) u104 104),Z2565,Z2565⟩,Z3180⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3306,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z4428,Z1148,Z1148⟩,⟨(R u37 Z1913 37),Z5775,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2700,(R Z7525 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R Z481 u14 14),Z3568,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1357,Z4672,Z1357,Z1357⟩,⟨Z2235,(R (R Z6502 u40 40) u104 104),Z2235,Z2235⟩,⟨Z2863,(R Z7763 u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u78 Z714 78),Z3758,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1527,(R Z5315 u86 86),Z1527,Z1527⟩,⟨Z2431,(R (R Z7014 u40 40) u104 104),Z2431,Z2431⟩,(R u121 Z2979 121)⟩,⟨⟨Z894,Z4100,Z894,Z894⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5467 u86 86),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2595,(R Z7252 u98 98),Z2595,Z2595⟩,Z3200⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3337,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u85 Z1190 85),Z4492,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1998 101),Z5829,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2764,(R Z7643 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z544 91),Z3603,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z4732,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),Z6596,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2896,(R (R (R Z7799 u40 40) u104 104) u108 108),Z2896,Z2896⟩⟩,⟨⟨Z752,Z3813,Z752,Z752⟩,⟨(R u27 Z1564 27),Z5352,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2460 u40 40),(R Z7088 u108 108),(R Z2460 u40 40),(R Z2460 u40 40)⟩,Z3074⟩,⟨⟨(R Z934 u86 86),Z4240,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1799,(R Z5497 u86 86),Z1799,Z1799⟩,⟨Z2646,(R (R Z7335 u40 40) u104 104),Z2646,Z2646⟩,Z3234⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3412,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u8 Z1217 8),Z4556,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2141,Z6048,Z2141,Z2141⟩,⟨(R Z2801 u86 86),(R Z7670 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z612 u68 68),Z3645,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1421 91),Z4984,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2354 u14 14),Z6668,(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨(R u57 Z2929 57),(R (R Z7815 u40 40) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z775,Z3854,Z775,Z775⟩,⟨Z1606,Z5381,Z1606,Z1606⟩,⟨(R u121 Z2519 121),(R (R (R Z7145 u40 40) u104 104) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u4 Z1005 4),Z4292,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u4 Z1838 4),Z5637,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2664,(R Z7424 u98 98),Z2664,Z2664⟩,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3293,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z4368 u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 Z1892 101),Z5755,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2688,(R Z7471 u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3495,(R u8 (R u4 Z365 4) 8),(R u8 (R u4 Z365 4) 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4628,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,Z6332,Z2222,Z2222⟩,⟨Z2845,(R Z7738 u98 98),Z2845,Z2845⟩⟩,⟨⟨(R u78 Z702 78),Z3726,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1500,Z5196,Z1500,Z1500⟩,⟨Z2407,(R (R Z6984 u40 40) u104 104),Z2407,Z2407⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z819 78),Z3886,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1650,(R Z5432 u86 86),Z1650,Z1650⟩,⟨Z2574,Z7212,Z2574,Z2574⟩,Z3184⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3310,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1174 u21 21),Z4444,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1940 101),Z5782,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2732 101),(R (R (R Z7539 u40 40) u104 104) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z485 u14 14),Z3574,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u27 Z1365 27),Z4688,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2239,(R Z6536 u98 98),Z2239,Z2239⟩,⟨Z2870,(R (R Z7770 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z718 78),Z3764,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1533,(R Z5321 u86 86),Z1533,Z1533⟩,⟨Z2435,(R (R Z7045 u40 40) u104 104),Z2435,Z2435⟩,Z2998⟩,⟨⟨Z905,Z4116,Z905,Z905⟩,⟨Z1726,(R Z5472 u86 86),Z1726,Z1726⟩,⟨Z2618,(R (R Z7267 u40 40) u104 104),Z2618,Z2618⟩,Z3204⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1201,Z4508,Z1201,Z1201⟩,⟨(R u121 Z2093 121),Z5849,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2771,(R Z7648 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z557 91),Z3616,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1392 91),Z4939,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),(R (R Z6610 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z2906 u104 104),(R (R Z7803 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z759,Z3820,Z759,Z759⟩,⟨(R u27 Z1571 27),Z5360,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2471,(R (R Z7110 u40 40) u104 104),Z2471,Z2471⟩,(R Z3099 u108 108)⟩,⟨⟨(R u27 Z945 27),(R Z4256 u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1815,Z5529,Z1815,Z1815⟩,⟨Z2650,(R (R (R Z7370 u40 40) u104 104) u108 108),Z2650,Z2650⟩,Z3247⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z3418,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u8 Z1221 8),Z4572,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6071 u40 40) u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z2805 u86 86),(R (R Z7690 u98 98) u108 108),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3661,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1425 91),Z5013,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,(R (R Z6909 u40 40) u104 104),Z2367,Z2367⟩,(R u121 Z2933 121)⟩,⟨⟨Z784,Z3861,Z784,Z784⟩,⟨Z1626,Z5387,Z1626,Z1626⟩,⟨Z2537,(R (R Z7149 u40 40) u104 104),Z2537,Z2537⟩,(R u121 Z3144 121)⟩,⟨⟨Z1019,Z4308,Z1019,Z1019⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5671,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2671,Z7431,Z2671,Z2671⟩,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3298,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z4388,Z1108,Z1108⟩,⟨(R u101 Z1898 101),Z5761,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2692,(R Z7505 u108 108),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z411 1),Z3512,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1330,Z4644,Z1330,Z1330⟩,⟨Z2227,(R (R Z6370 u40 40) u104 104),Z2227,Z2227⟩,⟨Z2854,(R (R (R Z7744 u40 40) u98 98) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u78 Z706 78),Z3746,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1505,(R Z5215 u86 86),Z1505,Z1505⟩,⟨Z2416,(R Z6997 u98 98),Z2416,Z2416⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z859 65),(R Z4064 u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1654,(R Z5441 u86 86),Z1654,Z1654⟩,⟨Z2585,(R Z7231 u108 108),Z2585,Z2585⟩,Z3192⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3314,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1178 85),Z4460,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1970 37),Z5787,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7543 u40 40) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u78 Z498 78),Z3579,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u91 Z1379 91),Z4704,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2243,(R (R (R Z6540 u40 40) u98 98) u104 104),Z2243,Z2243⟩,⟨(R Z2884 u40 40),(R (R Z7774 u40 40) u104 104),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u78 Z723 78),Z3780,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u78 Z1542 78),Z5340,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2441,(R (R Z7060 u40 40) u104 104),Z2441,Z2441⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z909,Z4204,Z909,Z909⟩,⟨Z1735,(R Z5479 u86 86),Z1735,Z1735⟩,⟨Z2627,(R (R Z7271 u40 40) u104 104),Z2627,Z2627⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3372,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,Z4524,Z1206,Z1206⟩,⟨Z2117,Z5854,Z2117,Z2117⟩,⟨Z2777,(R (R (R Z7660 u40 40) u104 104) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u4 Z576 4),Z3632,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u27 Z1396 27),Z4943,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,(R (R Z6618 u40 40) u104 104),Z2325,Z2325⟩,⟨(R Z2910 u104 104),(R (R Z7807 u40 40) u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z764,Z3826,Z764,Z764⟩,⟨(R u91 Z1585 91),Z5364,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2484 u108 108),Z7124,(R Z2484 u108 108),(R Z2484 u108 108)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u91 Z973 91),Z4269,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1821,Z5587,Z1821,Z1821⟩,⟨Z2655,(R (R Z7374 u40 40) u104 104),Z2655,Z2655⟩,Z3260⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3434,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1245,Z4585,Z1245,Z1245⟩,⟨(R Z2168 u98 98),(R (R Z6138 u40 40) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2811,(R (R Z7697 u40 40) u104 104),Z2811,Z2811⟩⟩,⟨⟨(R Z642 u14 14),Z3668,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1429 91),Z5018,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u78 Z2373 78),Z6937,(R u78 Z2373 78),(R u78 Z2373 78)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u8 Z794 8),Z3866,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1630,Z5400,Z1630,Z1630⟩,⟨Z2554,(R Z7153 u108 108),Z2554,Z2554⟩,Z3160⟩,⟨⟨Z1030,(R Z4324 u86 86),Z1030,Z1030⟩,⟨(R u37 Z1875 37),Z5711,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2676,(R (R Z7446 u98 98) u108 108),Z2676,Z2676⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,Z4412,Z1112,Z1112⟩,⟨Z1905,Z5768,Z1905,Z1905⟩,⟨Z2696,(R (R Z7514 u40 40) u104 104),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z450 65),Z3540,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1350,Z4660,Z1350,Z1350⟩,⟨Z2231,(R (R Z6462 u40 40) u104 104),Z2231,Z2231⟩,⟨Z2858,(R (R Z7748 u98 98) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u78 Z710 78),Z3752,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1513,Z5271,Z1513,Z1513⟩,⟨Z2426,(R (R Z7010 u40 40) u104 104),Z2426,Z2426⟩,(R u121 Z2975 121)⟩,⟨⟨Z883,Z4084,Z883,Z883⟩,⟨Z1658,(R Z5454 u86 86),Z1658,Z1658⟩,⟨(R Z2591 u98 98),(R Z7248 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3196⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1183,Z4476,Z1183,Z1183⟩,⟨(R u37 Z1974 37),Z5799,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2754,(R Z7550 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z512,Z3595,Z512,Z512⟩,⟨(R u91 Z1383 91),Z4716,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2287 37),(R Z6558 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2889,(R Z7780 u108 108),Z2889,Z2889⟩⟩,⟨⟨Z733,Z3789,Z733,Z733⟩,⟨(R u27 Z1554 27),Z5346,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2448,(R Z7075 u108 108),Z2448,Z2448⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z930 u86 86),Z4224,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1773,(R Z5493 u86 86),Z1773,Z1773⟩,⟨Z2641,(R (R Z7299 u40 40) u104 104),Z2641,Z2641⟩,Z3219⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3380,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u8 Z1211 8),Z4540,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2135,Z5871,Z2135,Z2135⟩,⟨Z2784,(R (R Z7664 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u4 Z585 4),Z3639,(R u4 Z585 4),(R u4 Z585 4)⟩,⟨(R u27 Z1400 27),(R Z4964 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2350,(R (R Z6628 u40 40) u104 104),Z2350,Z2350⟩,⟨(R u57 Z2917 57),(R (R Z7811 u40 40) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z771,Z3832,Z771,Z771⟩,⟨(R u91 Z1592 91),Z5372,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),(R Z7133 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u57 Z3112 57)⟩,⟨⟨Z985,Z4279,Z985,Z985⟩,⟨(R u4 Z1828 4),Z5606,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2660,Z7399,Z2660,Z2660⟩,Z3265⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3443,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1251 u72 72) u86 86),Z4596,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2193,(R (R Z6262 u40 40) u104 104),Z2193,Z2193⟩,⟨Z2824,(R (R Z7708 u40 40) u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u78 Z650 78),Z3712,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨Z1470,Z5026,Z1470,Z1470⟩,⟨Z2385,(R Z6949 u98 98),Z2385,Z2385⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z804 78),Z3875,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1640,Z5404,Z1640,Z1640⟩,⟨Z2560,Z7169,Z2560,Z2560⟩,Z3174⟩,⟨⟨(R Z1038 u68 68),(R Z4340 u86 86),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1880 37),Z5736,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2680,(R (R (R Z7461 u40 40) u104 104) u108 108),Z2680,Z2680⟩,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3288,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z4356 u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1889 101),Z5750,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2685,(R (R Z7466 u40 40) u104 104),Z2685,Z2685⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3464,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4616,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2219 u108 108),(R (R Z6318 u40 40) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2839,(R (R Z7734 u98 98) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u78 Z699 78),Z3719,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u85 Z1487 85),Z5040,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2401,(R (R Z6974 u40 40) u104 104),Z2401,Z2401⟩,(R u57 Z2948 57)⟩,⟨⟨Z813,Z3882,Z813,Z813⟩,⟨Z1647,Z5417,Z1647,Z1647⟩,⟨Z2567,(R Z7205 u98 98),Z2567,Z2567⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3307,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1158,Z4432,Z1158,Z1158⟩,⟨(R u37 Z1914 37),Z5776,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u37 Z2703 37),(R Z7528 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z482 u14 14),Z3569,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1358,Z4676,Z1358,Z1358⟩,⟨Z2236,(R (R Z6504 u40 40) u104 104),Z2236,Z2236⟩,⟨Z2864,(R Z7765 u98 98),Z2864,Z2864⟩⟩,⟨⟨(R u78 Z715 78),Z3760,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u78 Z1529 78),(R Z5316 u86 86),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2432,(R (R Z7015 u40 40) u104 104),Z2432,Z2432⟩,(R u121 Z2980 121)⟩,⟨⟨Z896,Z4104,Z896,Z896⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5468 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2598,(R (R Z7257 u40 40) u104 104),Z2598,Z2598⟩,Z3201⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨Z1193,Z4496,Z1193,Z1193⟩,⟨(R u101 Z1999 101),Z5846,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2766,(R (R (R Z7644 u40 40) u98 98) u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u91 Z548 91),Z3613,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),Z4921,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z6602 u40 40) u104 104) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2898,(R (R (R Z7800 u40 40) u104 104) u108 108),Z2898,Z2898⟩⟩,⟨⟨Z754,Z3814,Z754,Z754⟩,⟨(R u27 Z1565 27),Z5353,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2461 u40 40),Z7089,(R Z2461 u40 40),(R Z2461 u40 40)⟩,Z3075⟩,⟨⟨(R Z935 u86 86),Z4244,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1812,(R Z5503 u86 86),Z1812,Z1812⟩,⟨Z2647,(R (R Z7345 u40 40) u104 104),Z2647,Z2647⟩,Z3240⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3413,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u8 Z1218 8),Z4560,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2142,(R Z6062 u98 98),Z2142,Z2142⟩,⟨(R Z2802 u86 86),Z7683,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3647,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1422 91),Z5002,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2355 u14 14),Z6696,(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨(R u121 Z2930 121),(R (R Z7817 u40 40) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z777,Z3858,Z777,Z777⟩,⟨Z1620,Z5382,Z1620,Z1620⟩,⟨(R u121 Z2523 121),(R (R Z7146 u40 40) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u4 Z1008 4),Z4296,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5649,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2665,(R (R Z7426 u40 40) u104 104),Z2665,Z2665⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3294,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4372,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1894 101),Z5756,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2689,Z7501,Z2689,Z2689⟩⟩,⟨⟨(R u8 Z367 8),Z3496,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1307,Z4632,Z1307,Z1307⟩,⟨Z2224,(R Z6362 u98 98),Z2224,Z2224⟩,⟨Z2847,(R (R (R (R Z7741 u40 40) u98 98) u104 104) u108 108),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z703 78),Z3742,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1501,Z5197,Z1501,Z1501⟩,⟨Z2411,(R Z6992 u98 98),Z2411,Z2411⟩,(R u57 Z2952 57)⟩,⟨⟨Z822,Z3888,Z822,Z822⟩,⟨Z1651,(R Z5434 u86 86),Z1651,Z1651⟩,⟨Z2578,Z7213,Z2578,Z2578⟩,Z3186⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3311,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u85 Z1175 85),Z4448,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1941 101),Z5783,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7540 u40 40) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u78 Z486 78),Z3575,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u27 Z1372 27),Z4692,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2240,(R (R (R Z6537 u40 40) u98 98) u104 104),Z2240,Z2240⟩,⟨Z2872,(R (R Z7771 u40 40) u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z720 78),Z3775,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u78 Z1536 78),(R Z5324 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2436,Z7047,Z2436,Z2436⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z906,Z4120,Z906,Z906⟩,⟨Z1729,(R Z5474 u86 86),Z1729,Z1729⟩,⟨Z2621,(R (R Z7268 u40 40) u104 104),Z2621,Z2621⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1202,Z4512,Z1202,Z1202⟩,⟨(R u121 Z2102 121),Z5850,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2774,(R Z7649 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u91 Z558 91),Z3617,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),Z4940,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),(R (R Z6612 u40 40) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2907,(R (R Z7804 u40 40) u104 104),Z2907,Z2907⟩⟩,⟨⟨Z760,Z3822,Z760,Z760⟩,⟨(R u27 Z1572 27),Z5361,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2477,Z7113,Z2477,Z2477⟩,Z3100⟩,⟨⟨(R u27 Z954 27),Z4260,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,Z5545,Z1817,Z1817⟩,⟨Z2651,(R (R Z7371 u40 40) u104 104),Z2651,Z2651⟩,Z3252⟩⟩,⟨⟨⟨Z300,Z3420,Z300,Z300⟩,⟨Z1232,Z4576,Z1232,Z1232⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6072 u40 40) u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2806,(R Z7693 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3663,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1426 91),Z5014,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u78 Z2368 78),(R (R Z6924 u40 40) u104 104),(R u78 Z2368 78),(R u78 Z2368 78)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u8 Z785 8),Z3862,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1627,Z5389,Z1627,Z1627⟩,⟨Z2541,(R (R Z7150 u40 40) u104 104),Z2541,Z2541⟩,(R u121 Z3150 121)⟩,⟨⟨Z1022,Z4312,Z1022,Z1022⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5692,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2673,(R Z7434 u98 98),Z2673,Z2673⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3299,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,Z4396,Z1109,Z1109⟩,⟨(R u101 Z1899 101),Z5762,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2693,Z7506,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z434 65),Z3515,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1331,Z4648,Z1331,Z1331⟩,⟨Z2228,(R (R Z6372 u40 40) u104 104),Z2228,Z2228⟩,⟨Z2855,(R (R (R Z7745 u40 40) u98 98) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u78 Z707 78),Z3747,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1507,(R Z5216 u86 86),Z1507,Z1507⟩,⟨Z2418,(R Z6998 u98 98),Z2418,Z2418⟩,(R u57 Z2956 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4068,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1655,(R Z5443 u86 86),Z1655,Z1655⟩,⟨(R Z2588 u98 98),Z7232,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3315,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1180,Z4464,Z1180,Z1180⟩,⟨(R u37 Z1971 37),Z5788,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7544 u40 40) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z501,Z3589,Z501,Z501⟩,⟨(R u91 Z1380 91),Z4708,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2245,(R (R Z6542 u98 98) u108 108),Z2245,Z2245⟩,⟨(R Z2885 u40 40),(R (R Z7775 u40 40) u104 104),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z724,Z3783,Z724,Z724⟩,⟨(R u78 Z1545 78),Z5341,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2442,(R Z7061 u108 108),Z2442,Z2442⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z913,Z4212,Z913,Z913⟩,⟨Z1736,(R Z5490 u86 86),Z1736,Z1736⟩,⟨Z2630,(R Z7272 u108 108),Z2630,Z2630⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1207 8),Z4528,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2128,Z5859,Z2128,Z2128⟩,⟨Z2778,(R (R Z7661 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z578,Z3633,Z578,Z578⟩,⟨(R u27 Z1397 27),(R Z4957 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,(R (R Z6622 u40 40) u104 104),Z2329,Z2329⟩,⟨(R Z2911 u104 104),(R (R Z7808 u40 40) u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z765,Z3828,Z765,Z765⟩,⟨(R u91 Z1586 91),Z5366,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2485 u104 104),Z7126,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3105⟩,⟨⟨(R u91 Z977 91),Z4271,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u4 Z1822 4),Z5596,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2656,(R (R Z7375 u40 40) u104 104),Z2656,Z2656⟩,Z3262⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3437,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R (R Z1248 u72 72) u86 86),Z4587,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6140 u40 40) u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2813,(R (R (R Z7705 u40 40) u104 104) u108 108),Z2813,Z2813⟩⟩,⟨⟨(R Z643 u14 14),Z3670,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1430 91),Z5020,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u78 Z2374 78),(R (R Z6938 u40 40) u104 104),(R u78 Z2374 78),(R u78 Z2374 78)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u8 Z795 8),Z3868,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1631,Z5401,Z1631,Z1631⟩,⟨Z2557,Z7159,Z2557,Z2557⟩,Z3169⟩,⟨⟨Z1033,(R Z4328 u86 86),Z1033,Z1033⟩,⟨(R u37 Z1876 37),Z5716,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2677,(R Z7449 u98 98),Z2677,Z2677⟩,Z3278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3303,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,Z4416,Z1113,Z1113⟩,⟨(R u37 Z1910 37),Z5771,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2697,Z7519,Z2697,Z2697⟩⟩,⟨⟨Z459,Z3563,Z459,Z459⟩,⟨Z1354,Z4664,Z1354,Z1354⟩,⟨Z2232,(R (R Z6464 u40 40) u104 104),Z2232,Z2232⟩,⟨Z2859,(R (R Z7750 u98 98) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z711 78),Z3754,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1515,Z5276,Z1515,Z1515⟩,⟨Z2427,(R (R Z7011 u40 40) u104 104),Z2427,Z2427⟩,(R u121 Z2976 121)⟩,⟨⟨Z884,Z4088,Z884,Z884⟩,⟨Z1659,(R Z5457 u86 86),Z1659,Z1659⟩,⟨(R Z2592 u98 98),(R (R (R Z7249 u40 40) u98 98) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3323,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1184,Z4480,Z1184,Z1184⟩,⟨(R u101 Z1995 101),Z5800,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2758,(R Z7633 u98 98),Z2758,Z2758⟩⟩,⟨⟨(R u27 Z518 27),Z3596,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),Z4720,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2290 37),(R Z6564 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2890,Z7783,Z2890,Z2890⟩⟩,⟨⟨Z739,Z3792,Z739,Z739⟩,⟨(R u27 Z1558 27),Z5347,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2451,Z7083,Z2451,Z2451⟩,Z3052⟩,⟨⟨(R Z931 u86 86),Z4228,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1786,(R Z5494 u86 86),Z1786,Z1786⟩,⟨Z2642,(R Z7300 u108 108),Z2642,Z2642⟩,Z3220⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3382,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u8 Z1213 8),Z4544,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2138,Z5872,Z2138,Z2138⟩,⟨Z2790,(R (R Z7665 u40 40) u104 104),Z2790,Z2790⟩⟩,⟨⟨Z588,Z3641,Z588,Z588⟩,⟨(R u27 Z1401 27),(R Z4965 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2351 u14 14),(R Z6636 u108 108),(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨(R u57 Z2923 57),(R (R Z7812 u40 40) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z772,Z3833,Z772,Z772⟩,⟨(R u91 Z1596 91),Z5376,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2493 57),(R Z7134 u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R u57 Z3118 57)⟩,⟨⟨Z989,Z4280,Z989,Z989⟩,⟨Z1832,Z5616,Z1832,Z1832⟩,⟨Z2661,(R Z7401 u98 98),Z2661,Z2661⟩,Z3266⟩⟩,⟨⟨⟨(R u8 (R u4 Z354 4) 8),Z3445,(R u8 (R u4 Z354 4) 8),(R u8 (R u4 Z354 4) 8)⟩,⟨(R Z1252 u72 72),Z4600,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2194,(R (R Z6264 u40 40) u104 104),Z2194,Z2194⟩,⟨Z2827,(R (R Z7709 u40 40) u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z654 78),Z3713,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R Z1473 u21 21),Z5029,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2388,(R (R Z6951 u40 40) u104 104),Z2388,Z2388⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z806 78),Z3876,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1641,Z5405,Z1641,Z1641⟩,⟨Z2562,Z7172,Z2562,Z2562⟩,Z3176⟩,⟨⟨(R Z1039 u68 68),(R Z4344 u86 86),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1881 37),Z5737,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2681,(R (R Z7462 u40 40) u104 104),Z2681,Z2681⟩,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3291,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z4360 u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u101 Z1890 101),Z5751,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2686,(R (R Z7467 u40 40) u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u8 Z361 8),Z3465,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4620,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2220 u108 108),(R (R Z6320 u40 40) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2841,(R Z7735 u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z700 78),Z3722,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u85 Z1493 85),Z5041,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2403,Z6979,Z2403,Z2403⟩,(R u57 Z2949 57)⟩,⟨⟨(R u78 Z815 78),Z3883,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1648,(R Z5421 u86 86),Z1648,Z1648⟩,⟨Z2568,(R (R Z7207 u40 40) u104 104),Z2568,Z2568⟩,Z3182⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3308,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1169 u21 21),Z4436,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1915 37),Z5778,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u37 Z2714 37),(R (R Z7531 u40 40) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z483,Z3570,Z483,Z483⟩,⟨(R u27 Z1363 27),Z4680,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2237,(R Z6508 u108 108),Z2237,Z2237⟩,⟨Z2866,(R Z7767 u98 98),Z2866,Z2866⟩⟩,⟨⟨(R u78 Z716 78),Z3762,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1530,(R Z5318 u86 86),Z1530,Z1530⟩,⟨Z2433,(R Z7016 u108 108),Z2433,Z2433⟩,(R u121 Z2981 121)⟩,⟨⟨Z898,Z4108,Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5469 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2600,(R (R (R Z7265 u40 40) u104 104) u108 108),Z2600,Z2600⟩,Z3202⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3341,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1194,Z4500,Z1194,Z1194⟩,⟨(R u101 Z2000 101),Z5847,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2768,(R (R Z7645 u98 98) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u91 Z554 91),Z3614,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R Z4922 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),(R (R (R Z6604 u40 40) u104 104) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2900,(R (R (R Z7801 u40 40) u104 104) u108 108),Z2900,Z2900⟩⟩,⟨⟨Z755,Z3816,Z755,Z755⟩,⟨(R u27 Z1566 27),Z5356,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2464,Z7091,Z2464,Z2464⟩,Z3076⟩,⟨⟨Z936,Z4248,Z936,Z936⟩,⟨Z1813,(R Z5505 u86 86),Z1813,Z1813⟩,⟨Z2648,(R (R (R Z7354 u40 40) u98 98) u104 104),Z2648,Z2648⟩,Z3245⟩⟩,⟨⟨⟨Z247,Z3415,Z247,Z247⟩,⟨Z1219,Z4564,Z1219,Z1219⟩,⟨Z2143,(R (R Z6069 u40 40) u104 104),Z2143,Z2143⟩,⟨(R Z2803 u86 86),(R Z7688 u98 98),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z614 u108 108),Z3649,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1423 91),Z5005,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u78 Z2365 78),(R (R Z6893 u40 40) u104 104),(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R u121 Z2931 121),(R Z7819 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z782 8),Z3859,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1621,Z5383,Z1621,Z1621⟩,⟨(R u121 Z2525 121),(R (R Z7147 u40 40) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u121 Z3142 121)⟩,⟨⟨Z1011,Z4300,Z1011,Z1011⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5659,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2667,(R Z7427 u108 108),Z2667,Z2667⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3295,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,Z4380,Z1106,Z1106⟩,⟨(R u101 Z1895 101),Z5759,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2690,(R Z7502 u98 98),Z2690,Z2690⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3508,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1324,Z4636,Z1324,Z1324⟩,⟨Z2225,(R Z6364 u98 98),Z2225,Z2225⟩,⟨Z2850,(R (R (R Z7742 u40 40) u98 98) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z704 78),Z3743,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1502,Z5206,Z1502,Z1502⟩,⟨Z2414,(R (R (R Z6993 u40 40) u98 98) u104 104),Z2414,Z2414⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z828 u72 72),Z3891,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1652,(R Z5436 u86 86),Z1652,Z1652⟩,⟨Z2580,(R Z7228 u98 98),Z2580,Z2580⟩,Z3187⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3312,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u85 Z1176 85),Z4452,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1958,Z5784,Z1958,Z1958⟩,⟨(R u101 Z2738 101),(R (R Z7541 u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u78 Z496 78),Z3577,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u27 Z1377 27),Z4696,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2241,(R (R (R Z6538 u40 40) u98 98) u104 104),Z2241,Z2241⟩,⟨Z2874,(R (R Z7772 u40 40) u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z721 78),Z3776,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u78 Z1538 78),(R Z5325 u86 86),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2438,Z7049,Z2438,Z2438⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z907,Z4192,Z907,Z907⟩,⟨Z1733,(R Z5477 u86 86),Z1733,Z1733⟩,⟨Z2623,(R (R Z7269 u40 40) u104 104),Z2623,Z2623⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,Z4516,Z1203,Z1203⟩,⟨(R u121 Z2106 121),Z5851,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2775,(R Z7651 u98 98),Z2775,Z2775⟩⟩,⟨⟨Z565,Z3619,Z565,Z565⟩,⟨Z1394,Z4941,Z1394,Z1394⟩,⟨(R u101 Z2320 101),(R (R Z6614 u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z2908 u104 104),(R (R Z7805 u40 40) u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z761,Z3823,Z761,Z761⟩,⟨(R u91 Z1580 91),Z5362,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7116,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z967 91),Z4264,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1818,Z5550,Z1818,Z1818⟩,⟨Z2652,(R (R Z7372 u40 40) u104 104),Z2652,Z2652⟩,Z3258⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3432,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1234,Z4580,Z1234,Z1234⟩,⟨(R Z2166 u108 108),(R Z6076 u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2807,(R Z7694 u98 98),Z2807,Z2807⟩⟩,⟨⟨Z618,Z3665,Z618,Z618⟩,⟨(R u91 Z1427 91),Z5016,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u78 Z2370 78),Z6934,(R u78 Z2370 78),(R u78 Z2370 78)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u8 Z786 8),Z3863,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1628,Z5390,Z1628,Z1628⟩,⟨Z2548,(R (R Z7151 u40 40) u104 104),Z2548,Z2548⟩,Z3155⟩,⟨⟨Z1026,(R Z4316 u86 86),Z1026,Z1026⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5708,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2674,(R (R Z7436 u40 40) u104 104),Z2674,Z2674⟩,Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3300,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,Z4400,Z1110,Z1110⟩,⟨(R u101 Z1901 101),Z5765,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2694,Z7509,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z437 65),Z3536,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1332,Z4652,Z1332,Z1332⟩,⟨Z2229,(R Z6454 u98 98),Z2229,Z2229⟩,⟨Z2856,(R (R (R Z7746 u40 40) u98 98) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z708 78),Z3749,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1509,(R Z5219 u86 86),Z1509,Z1509⟩,⟨Z2420,(R (R Z7001 u40 40) u104 104),Z2420,Z2420⟩,(R u121 Z2973 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4072,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1656,(R Z5447 u86 86),Z1656,Z1656⟩,⟨Z2589,(R Z7238 u98 98),Z2589,Z2589⟩,Z3194⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3316,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,Z4468,Z1181,Z1181⟩,⟨(R u37 Z1972 37),Z5789,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7545 u40 40) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u78 Z504 78),Z3591,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u91 Z1381 91),Z4711,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),(R (R Z6544 u98 98) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2886,(R Z7776 u108 108),Z2886,Z2886⟩⟩,⟨⟨Z726,Z3784,Z726,Z726⟩,⟨(R Z1548 u86 86),Z5342,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2445,Z7066,Z2445,Z2445⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z924,Z4216,Z924,Z924⟩,⟨Z1737,(R Z5491 u86 86),Z1737,Z1737⟩,⟨Z2632,Z7279,Z2632,Z2632⟩,Z3210⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3376,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u8 Z1209 8),Z4532,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2130,Z5869,Z2130,Z2130⟩,⟨Z2779,(R (R Z7662 u40 40) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u4 Z580 4),Z3635,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R u27 Z1398 27),(R Z4959 u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2332,(R (R Z6624 u40 40) u104 104),Z2332,Z2332⟩,⟨(R u57 Z2915 57),(R (R Z7809 u40 40) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z768,Z3829,Z768,Z768⟩,⟨(R u91 Z1590 91),Z5370,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z7129 u40 40) u98 98) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z979 91),Z4272,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1826,Z5601,Z1826,Z1826⟩,⟨Z2657,(R (R Z7376 u40 40) u104 104),Z2657,Z2657⟩,Z3263⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3439,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1249 u86 86),Z4588,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2170,(R (R Z6202 u40 40) u104 104),Z2170,Z2170⟩,⟨Z2815,(R (R Z7706 u40 40) u104 104),Z2815,Z2815⟩⟩,⟨⟨Z644,Z3707,Z644,Z644⟩,⟨Z1447,Z5021,Z1447,Z1447⟩,⟨Z2376,Z6944,Z2376,Z2376⟩,(R u121 Z2941 121)⟩,⟨⟨Z796,Z3873,Z796,Z796⟩,⟨Z1632,Z5402,Z1632,Z1632⟩,⟨Z2558,Z7167,Z2558,Z2558⟩,Z3172⟩,⟨⟨(R Z1036 u68 68),(R Z4332 u86 86),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1878 37),Z5734,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2678,(R Z7450 u98 98),Z2678,Z2678⟩,Z3279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3304,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z4420,Z1114,Z1114⟩,⟨(R u37 Z1911 37),Z5773,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2698,(R Z7522 u98 98),Z2698,Z2698⟩⟩,⟨⟨Z475,Z3564,Z475,Z475⟩,⟨Z1355,Z4668,Z1355,Z1355⟩,⟨Z2233,Z6488,Z2233,Z2233⟩,⟨Z2860,(R Z7755 u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u78 Z712 78),Z3756,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1518,Z5297,Z1518,Z1518⟩,⟨Z2429,(R (R Z7012 u40 40) u104 104),Z2429,Z2429⟩,(R u121 Z2977 121)⟩,⟨⟨Z885,Z4092,Z885,Z885⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5462 u86 86),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2593 u98 98),(R (R Z7250 u98 98) u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3326,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1186 85),Z4484,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1996 101),Z5805,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2760,(R (R Z7635 u40 40) u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u27 Z522 27),Z3598,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),Z4724,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),(R (R Z6570 u40 40) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2892,(R (R (R Z7797 u40 40) u104 104) u108 108),Z2892,Z2892⟩⟩,⟨⟨Z749,Z3799,Z749,Z749⟩,⟨(R u27 Z1559 27),Z5349,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2458,(R Z7085 u98 98),Z2458,Z2458⟩,Z3069⟩,⟨⟨(R Z932 u86 86),Z4232,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1787,(R Z5495 u86 86),Z1787,Z1787⟩,⟨Z2644,(R Z7310 u98 98),Z2644,Z2644⟩,Z3225⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3384,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R u8 Z1215 8),Z4548,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2139,Z6030,Z2139,Z2139⟩,⟨Z2796,(R (R Z7666 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z592,Z3642,Z592,Z592⟩,⟨(R u27 Z1403 27),Z4969,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2352 u14 14),(R Z6644 u108 108),(R Z2352 u14 14),(R Z2352 u14 14)⟩,⟨(R u57 Z2924 57),(R (R Z7813 u40 40) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z773,Z3835,Z773,Z773⟩,⟨(R u91 Z1597 91),Z5377,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2497 57),(R (R Z7137 u40 40) u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u4 Z1001 4),Z4284,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u4 Z1833 4),Z5624,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2662,(R (R Z7403 u40 40) u104 104),Z2662,Z2662⟩,Z3267⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3449,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R (R Z1253 u72 72) u86 86),Z4604,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2195,(R Z6268 u108 108),Z2195,Z2195⟩,⟨Z2829,(R (R Z7710 u40 40) u104 104),Z2829,Z2829⟩⟩,⟨⟨Z660,Z3715,Z660,Z660⟩,⟨(R u85 Z1475 85),Z5033,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2389,(R Z6952 u108 108),Z2389,Z2389⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z807 78),Z3879,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1642,Z5409,Z1642,Z1642⟩,⟨Z2563,(R (R Z7180 u40 40) u104 104),Z2563,Z2563⟩,Z3178⟩,⟨⟨(R Z1040 u68 68),(R Z4348 u86 86),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1883 37),Z5747,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2682,(R (R Z7463 u40 40) u104 104),Z2682,Z2682⟩,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3292,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z4364 u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1891 101),Z5752,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2687,(R Z7469 u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3491,(R u8 (R u4 Z364 4) 8),(R u8 (R u4 Z364 4) 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4624,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2221 u108 108),(R Z6324 u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2842,(R Z7737 u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u78 Z701 78),Z3724,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1496,(R Z5193 u86 86),Z1496,Z1496⟩,⟨Z2406,(R Z6982 u98 98),Z2406,Z2406⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z816 78),Z3884,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1649,(R Z5431 u86 86),Z1649,Z1649⟩,⟨Z2571,(R Z7208 u108 108),Z2571,Z2571⟩,Z3183⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3309,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1173,Z4440,Z1173,Z1173⟩,⟨(R u101 Z1939 101),Z5780,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2729 101),Z7537,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z484 u14 14),Z3572,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u27 Z1364 27),Z4684,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2238,Z6528,Z2238,Z2238⟩,⟨Z2868,(R (R (R Z7769 u40 40) u104 104) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z717 78),Z3763,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u78 Z1532 78),(R Z5320 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2434,Z7032,Z2434,Z2434⟩,(R u121 Z2982 121)⟩,⟨⟨Z901,Z4112,Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5470 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2616,(R (R Z7266 u40 40) u104 104),Z2616,Z2616⟩,Z3203⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3351,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1199,Z4504,Z1199,Z1199⟩,⟨(R u57 Z2067 57),Z5848,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2770,(R Z7646 u98 98),Z2770,Z2770⟩⟩,⟨⟨(R u91 Z555 91),Z3615,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1391 91),(R Z4937 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),(R (R Z6606 u40 40) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2903,(R (R (R Z7802 u40 40) u104 104) u108 108),Z2903,Z2903⟩⟩,⟨⟨Z758,Z3817,Z758,Z758⟩,⟨(R u27 Z1570 27),Z5357,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2465,Z7092,Z2465,Z2465⟩,Z3096⟩,⟨⟨(R u27 Z941 27),Z4252,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1814,(R Z5507 u86 86),Z1814,Z1814⟩,⟨Z2649,(R (R Z7362 u40 40) u104 104),Z2649,Z2649⟩,Z3246⟩⟩,⟨⟨⟨(R Z272 u14 14),Z3417,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u8 Z1220 8),Z4568,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2150,(R (R Z6070 u40 40) u104 104),Z2150,Z2150⟩,⟨(R Z2804 u86 86),(R (R (R Z7689 u40 40) u98 98) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3651,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1424 91),Z5012,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2366,(R Z6907 u98 98),Z2366,Z2366⟩,⟨(R u121 Z2932 121),Z7849,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z783,Z3860,Z783,Z783⟩,⟨Z1622,Z5385,Z1622,Z1622⟩,⟨(R u121 Z2529 121),(R (R Z7148 u40 40) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u121 Z3143 121)⟩,⟨⟨Z1016,Z4304,Z1016,Z1016⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5661,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2670,Z7428,Z2670,Z2670⟩,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3297,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,Z4384,Z1107,Z1107⟩,⟨(R u101 Z1896 101),Z5760,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2691,(R (R Z7504 u40 40) u104 104),Z2691,Z2691⟩⟩,⟨⟨Z406,Z3509,Z406,Z406⟩,⟨Z1329,Z4640,Z1329,Z1329⟩,⟨Z2226,Z6365,Z2226,Z2226⟩,⟨Z2853,(R (R (R Z7743 u40 40) u98 98) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z705 78),Z3745,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1504,(R Z5213 u86 86),Z1504,Z1504⟩,⟨Z2415,(R Z6995 u98 98),Z2415,Z2415⟩,(R u57 Z2954 57)⟩,⟨⟨Z830,Z4060,Z830,Z830⟩,⟨Z1653,(R Z5437 u86 86),Z1653,Z1653⟩,⟨Z2582,(R (R Z7230 u40 40) u104 104),Z2582,Z2582⟩,Z3188⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3313,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1177 85),Z4456,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1969 37),Z5785,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2740 101),(R (R Z7542 u40 40) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u78 Z497 78),Z3578,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u91 Z1378 91),Z4700,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2242,(R (R (R Z6539 u40 40) u98 98) u104 104),Z2242,Z2242⟩,⟨Z2877,(R (R Z7773 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z722 78),Z3778,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1539,(R Z5326 u86 86),Z1539,Z1539⟩,⟨Z2439,Z7051,Z2439,Z2439⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z908,(R Z4196 u86 86),Z908,Z908⟩,⟨Z1734,(R Z5478 u86 86),Z1734,Z1734⟩,⟨Z2626,(R (R Z7270 u40 40) u104 104),Z2626,Z2626⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1204 8),Z4520,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2112,Z5852,Z2112,Z2112⟩,⟨Z2776,(R (R Z7652 u40 40) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u4 Z574 4),Z3620,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u27 Z1395 27),Z4942,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),(R (R Z6616 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z2909 u104 104),(R (R Z7806 u40 40) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z763,Z3824,Z763,Z763⟩,⟨(R u91 Z1584 91),Z5363,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7120 u40 40) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z971 91),Z4268,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1820,Z5571,Z1820,Z1820⟩,⟨Z2654,(R (R Z7373 u40 40) u104 104),Z2654,Z2654⟩,Z3259⟩⟩,⟨⟨⟨Z326,Z3433,Z326,Z326⟩,⟨Z1236,Z4584,Z1236,Z1236⟩,⟨(R (R Z2167 u98 98) u108 108),Z6116,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2810,(R Z7695 u98 98),Z2810,Z2810⟩⟩,⟨⟨(R Z640 u14 14),Z3666,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1428 91),Z5017,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u78 Z2371 78),Z6935,(R u78 Z2371 78),(R u78 Z2371 78)⟩,(R u121 Z2938 121)⟩,⟨⟨Z787,Z3864,Z787,Z787⟩,⟨Z1629,Z5394,Z1629,Z1629⟩,⟨Z2553,(R Z7152 u108 108),Z2553,Z2553⟩,Z3158⟩,⟨⟨Z1028,(R Z4320 u86 86),Z1028,Z1028⟩,⟨(R u37 Z1873 37),Z5710,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2675,(R (R (R Z7445 u40 40) u98 98) u104 104),Z2675,Z2675⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3301,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1111,Z4408,Z1111,Z1111⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5767,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2695,(R Z7512 u98 98),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z441 65),Z3539,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z4656,Z1347,Z1347⟩,⟨Z2230,(R Z6456 u98 98),Z2230,Z2230⟩,⟨Z2857,(R (R (R Z7747 u40 40) u98 98) u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u78 Z709 78),Z3750,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1511,Z5261,Z1511,Z1511⟩,⟨Z2421,(R (R (R Z7009 u40 40) u104 104) u108 108),Z2421,Z2421⟩,(R u121 Z2974 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4080,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1657,(R Z5452 u86 86),Z1657,Z1657⟩,⟨(R Z2590 u98 98),(R (R Z7240 u40 40) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,Z4472,Z1182,Z1182⟩,⟨(R u37 Z1973 37),Z5793,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2753,(R Z7549 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z509,Z3593,Z509,Z509⟩,⟨(R u91 Z1382 91),Z4712,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),(R Z6556 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2887,(R Z7778 u108 108),Z2887,Z2887⟩⟩,⟨⟨Z728,Z3786,Z728,Z728⟩,⟨Z1553,Z5345,Z1553,Z1553⟩,⟨Z2447,(R (R Z7074 u40 40) u104 104),Z2447,Z2447⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z925,Z4220,Z925,Z925⟩,⟨Z1765,(R Z5492 u86 86),Z1765,Z1765⟩,⟨Z2639,Z7280,Z2639,Z2639⟩,Z3211⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3378,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1210,Z4536,Z1210,Z1210⟩,⟨Z2132,Z5870,Z2132,Z2132⟩,⟨Z2781,(R (R Z7663 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u4 Z583 4),Z3637,(R u4 Z583 4),(R u4 Z583 4)⟩,⟨(R u27 Z1399 27),(R Z4963 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,(R (R Z6626 u40 40) u104 104),Z2341,Z2341⟩,⟨(R u57 Z2916 57),(R (R Z7810 u40 40) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z770,Z3830,Z770,Z770⟩,⟨(R u91 Z1591 91),Z5371,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7131 u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u91 Z980 91),Z4276,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u4 Z1827 4),Z5604,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,(R Z7378 u108 108),Z2658,Z2658⟩,Z3264⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3441,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R (R Z1250 u72 72) u86 86),Z4592,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨Z2175,(R Z6208 u108 108),Z2175,Z2175⟩,⟨Z2823,(R (R Z7707 u40 40) u104 104),Z2823,Z2823⟩⟩,⟨⟨(R u78 Z647 78),Z3708,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R Z1469 u21 21),Z5022,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2382,Z6947,Z2382,Z2382⟩,(R u121 Z2942 121)⟩,⟨⟨(R u8 Z797 8),Z3874,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1635,Z5403,Z1635,Z1635⟩,⟨Z2559,Z7168,Z2559,Z2559⟩,Z3173⟩,⟨⟨Z1037,(R Z4336 u86 86),Z1037,Z1037⟩,⟨(R u37 Z1879 37),Z5735,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2679,(R (R Z7453 u40 40) u104 104),Z2679,Z2679⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3305,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z4424,Z1115,Z1115⟩,⟨(R u37 Z1912 37),Z5774,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2699,(R (R (R Z7523 u40 40) u98 98) u104 104),Z2699,Z2699⟩⟩,⟨⟨(R Z480 u14 14),Z3566,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1356,Z4669,Z1356,Z1356⟩,⟨Z2234,(R Z6495 u98 98),Z2234,Z2234⟩,⟨Z2861,(R Z7756 u98 98),Z2861,Z2861⟩⟩,⟨⟨(R u78 Z713 78),Z3757,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R Z1524 u14 14),(R Z5314 u86 86),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2430,(R (R Z7013 u40 40) u104 104),Z2430,Z2430⟩,(R u121 Z2978 121)⟩,⟨⟨Z888,Z4096,Z888,Z888⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5464 u86 86),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,(R Z7251 u98 98),Z2594,Z2594⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3327,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1188 85),Z4488,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1997 101),Z5820,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2762,Z7640,Z2762,Z2762⟩⟩,⟨⟨(R u27 Z531 27),Z3602,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z4728,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),(R (R Z6572 u40 40) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2894,(R (R (R Z7798 u40 40) u104 104) u108 108),Z2894,Z2894⟩⟩,⟨⟨Z751,Z3810,Z751,Z751⟩,⟨(R u27 Z1560 27),Z5350,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2459 u40 40),(R (R Z7087 u40 40) u104 104),(R Z2459 u40 40),(R Z2459 u40 40)⟩,Z3073⟩,⟨⟨Z933,Z4236,Z933,Z933⟩,⟨Z1788,(R Z5496 u86 86),Z1788,Z1788⟩,⟨Z2645,(R (R Z7312 u40 40) u104 104),Z2645,Z2645⟩,Z3233⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3390,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1216,Z4552,Z1216,Z1216⟩,⟨Z2140,Z6044,Z2140,Z2140⟩,⟨Z2800,(R Z7667 u108 108),Z2800,Z2800⟩⟩,⟨⟨Z603,Z3644,Z603,Z603⟩,⟨(R u27 Z1404 27),Z4972,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2353 u14 14),(R Z6648 u108 108),(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨(R u57 Z2926 57),(R (R Z7814 u40 40) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z774,Z3841,Z774,Z774⟩,⟨(R u91 Z1598 91),Z5379,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),Z7139,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u121 Z3136 121)⟩,⟨⟨Z1002,Z4288,Z1002,Z1002⟩,⟨(R u4 Z1834 4),Z5636,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,Z7408,Z2663,Z2663⟩,Z3268⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3460,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4608,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2207,Z6296,Z2207,Z2207⟩,⟨Z2830,(R (R Z7711 u40 40) u104 104),Z2830,Z2830⟩⟩,⟨⟨(R Z670 u69 69),Z3716,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1481 85),Z5038,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2390,Z6956,Z2390,Z2390⟩,Z2946⟩,⟨⟨Z809,Z3880,Z809,Z809⟩,⟨Z1643,Z5414,Z1643,Z1643⟩,⟨Z2564,(R Z7192 u98 98),Z2564,Z2564⟩,Z3179⟩,⟨⟨(R Z1041 u68 68),(R Z4352 u86 86),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1885 37),Z5748,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2683,(R (R Z7464 u40 40) u104 104),Z2683,Z2683⟩,Z3284⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33736 ok33736)
