import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 140748495257636) (lf 57349)) (node (lf 15235080355) (lf 131953878499386) (lf 15235080355) (lf 15235080355)) (node (lf 8523341871) (lf 9372062998708729348180) (lf 8523341871) (lf 8523341871)) (node (lf 57731273498665) (lf 122055320911886) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 221195) (lf 3350935) (lf 7305793455477668479024) (lf 221195)) (node (lf 128104447402121) (lf 8486258964412544385052) (lf 128104447402121) (lf 128104447402121)) (node (lf 4765294601) (lf 1114120) (lf 4765294601) (lf 4765294601)) (node (lf 13503521126143666995246) (lf 127553281785876) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 18143619768329) (lf 3211631) (lf 127556503011396) (lf 18143619768329)) (node (lf 35737416622125) (lf 7895981169550786134046) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376104027) (lf 6936642381429482881036) (lf 6376104027) (lf 6376104027)) (node (lf 8121131093) (lf 127553684439066) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914654638229) (lf 139648446742556) (lf 9445777921807710224476) (lf 103914654638229)) (node (lf 12953526441) (lf 9371909854331165917228) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564942032) (lf 8707709956493916209164) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872510601273245884) (lf 8560172043696106668064) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335443) (lf 3227925) (lf 107764756545596) (lf 1335443)) (node (lf 125905424130211) (lf 138552693194836) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222010401) (lf 9372063007504822370404) (lf 35738222010401) (lf 35738222010401)) (node (lf 8121032745) (lf 108861181181966) (lf 8121032745) (lf 8121032745))) (node (node (lf 96217938911367) (lf 3162443) (lf 122057602613296) (lf 96217938911367)) (node (lf 8560118009301034107016) (lf 7822203199355556839452) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1827015) (lf 7305793433487435923464) (lf 1827015) (lf 1827015)) (node (lf 62129722695761) (lf 8191237155624174780436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 828750302635278472) (lf 3473785) (lf 114362497499206) (lf 828750302635278472)) (node (lf 106114751783081) (lf 7822203205952626606120) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441811996) (lf 8191048000041778364428) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2039929) (lf 8117450182627737239578) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165851) (lf 98967321215016) (lf 52229017165851) (lf 52229017165851)) (node (lf 1548349) (lf 9298194936729743179822) (lf 1548349) (lf 1548349)) (node (lf 59930430971941) (lf 8117504218126684389388) (lf 59930430971941) (lf 59930430971941)) (node (lf 2105473) (lf 8781650066171335786528) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3211553) (lf 1622086) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 139653278580836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557105825) (lf 78074452492296) (lf 106115557105825) (lf 106115557105825)) (node (lf 8255283307) (lf 8781650056275731136526) (lf 8255283307) (lf 8255283307))) (node (node (lf 46732801187861) (lf 3424599) (lf 8560172059089269456956) (lf 46732801187861)) (node (lf 130304812916909) (lf 8265006121918684200988) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916691) (lf 8117504215927661133832) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363505) (lf 127553281785876) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143888236557) (lf 3539327) (lf 120960238452816) (lf 18143888236557)) (node (lf 101716973625493) (lf 8855473075661373751336) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451359) (lf 90169349013516) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523833435) (lf 129752707727386) (lf 8523833435) (lf 8523833435))) (node (node (lf 8191075032088930599054) (lf 123156845821996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810925) (lf 8412670162993851039802) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081112293) (lf 9445732841830971326476) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889394241) (lf 7305703376888051138596) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355901063) (lf 3326257) (lf 1933420) (lf 13355901063)) (node (lf 1384489) (lf 8264952076524132401176) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 87970057289736) (lf 1613893) (lf 1613893)) (node (lf 139104396091565) (lf 8117288049742616723476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 8707854098070271393852) (lf 7822230220957683957892)) (node (lf 61026049777679) (lf 8486529180390187106332) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330671253) (lf 8781650052977196253192) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007733) (lf 8191075029336124031002) (lf 1007733) (lf 1007733))) (node (node (lf 51129237020685) (lf 131951596797976) (lf 129757136912476) (lf 51129237020685)) (node (lf 1564823) (lf 8855247897879028072492) (lf 1564823) (lf 1564823)) (node (lf 70925010313297) (lf 122055186694156) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768221) (lf 122056528871456) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863954589) (lf 139649654702126) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 9371954901322555981888) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 7231844330904412749838) (lf 1892455) (lf 1892455)) (node (lf 141304224751809) (lf 8117450188125295378468) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 90119) (lf 3244301) (lf 8781695104366632828964) (lf 90119)) (node (lf 55528088969251) (lf 116561118134336) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575583) (lf 9150666047623862812768) (lf 12953575583) (lf 12953575583)) (node (lf 8121032807) (lf 96766553096206) (lf 8121032807) (lf 8121032807))) (node (node (lf 1206988891270258698) (lf 3522881) (lf 8560172052492199690288) (lf 1206988891270258698)) (node (lf 101716168319113) (lf 9371702679952213475356) (lf 101716168319113) (lf 101716168319113)) (node (lf 7047094341) (lf 129751499767816) (lf 7047094341) (lf 7047094341)) (node (lf 1974385) (lf 7674638249566820237332) (lf 1974385) (lf 1974385))) (node (node (lf 10330428900450345598984) (lf 3375473) (lf 8191345268403510935620) (lf 10330428900450345598984)) (node (lf 62126769446959) (lf 8265006123018195828766) (lf 62126769446959) (lf 62126769446959)) (node (lf 104576584825608357357961242) (lf 8117234002149041668108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852564565) (lf 96767358402586) (lf 7852564565) (lf 7852564565))) (node (node (lf 121508719763613) (lf 102265185058846) (lf 9445795942803289505896) (lf 121508719763613)) (node (lf 16711622825) (lf 9371954890327439704108) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564843680) (lf 107761535320076) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 14093889002893577273406) (lf 8191291205416773091360) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 127555966140476) (lf 1409359877)) (node (lf 99517413531813) (lf 138552827412566) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862469153) (lf 9298276032309361573990) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835915945) (lf 9445624756539425865742) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5570207763) (lf 3293515) (lf 140749300564016) (lf 5570207763)) (node (lf 59926672416805) (lf 9150368772665060474908) (lf 59926672416805) (lf 59926672416805)) (node (lf 1826959) (lf 8191237149027105013768) (lf 1826959) (lf 1826959)) (node (lf 62129722499121) (lf 8117459186528457113620) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 32437539397651) (lf 3219847) (lf 122059079008326) (lf 32437539397651)) (node (lf 132504104607917) (lf 8265006128515753967656) (lf 132504104607917) (lf 132504104607917)) (node (lf 139103053717661) (lf 6051252709085342334988) (lf 139103053717661) (lf 139103053717661)) (node (lf 1693419988130267192) (lf 108861986488346) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 17044242358287) (lf 125355600674856) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064504365) (lf 9298276001523035996206) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930162274341) (lf 120955675049996) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841345) (lf 96768029491236) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 129755660517446) (lf 11074183301)) (node (lf 6912548903) (lf 139653412798566) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695665) (lf 81372987424776) (lf 141300197695665) (lf 141300197695665)) (node (lf 68726792478821) (lf 9445804900524521013262) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980840616371454885892) (lf 3178845) (lf 108864268189756) (lf 83418980840616371454885892)) (node (lf 130303739076749) (lf 8855392004271011168284) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 8781587002582412951560) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347153) (lf 8560280123490093989908) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 33537051025429) (lf 15033171979) (lf 130855843250256) (lf 33537051025429)) (node (lf 1098981675520925860) (lf 9150666016837537234984) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12913288357932669026334) (lf 8117306059743079727116) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 16980598971) (lf 8560280126788628873242) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140077751713934) (lf 138550008840236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899516968988) (lf 9298113878533520130106) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134705812644005) (lf 9445804899425009385484) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926084087873) (lf 8707655926492527198244) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2751668233) (lf 3359031) (lf 127558113624156) (lf 2751668233)) (node (lf 57727649128485) (lf 7822131141761518780444) (lf 57727649128485) (lf 57727649128485)) (node (lf 15302557893) (lf 6936714436824497684488) (lf 15302557893) (lf 15302557893)) (node (lf 138554573168812) (lf 7231862348601457147924) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 5838675991) (lf 3408231) (lf 8117459212916736180292) (lf 5838675991)) (node (lf 11142328850567594819598) (lf 9371972895929856196636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1098999269653364884) (lf 9445804897225986129928) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 811091) (lf 6936714446720102334490) (lf 811091) (lf 811091))) (node (node (lf 85837127663781805736280076) (lf 92369446043676) (lf 129757271130206) (lf 85837127663781805736280076)) (node (lf 4362543157) (lf 8855274919476792344620) (lf 4362543157) (lf 4362543157)) (node (lf 12987084341976450695200) (lf 140746884644876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719069) (lf 7674638256163890004000) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 106113677893785) (lf 123157382692916) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697948) (lf 9298276011418640646208) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13208364209916567142438) (lf 7305649321597894688782) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 141303956119745) (lf 8117459195324550135844) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 108863462883376) (lf 286739)) (node (lf 55528894308389) (lf 126456722931776) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 9372063005305799114848) (lf 17114325179) (lf 17114325179)) (node (lf 7584161893) (lf 7305757407988951777294) (lf 7584161893) (lf 7584161893))) (node (node (lf 11543879812) (lf 3227973) (lf 8191246178216592326704) (lf 11543879812)) (node (lf 128105521225897) (lf 8264916049926136627228) (lf 128105521225897) (lf 128105521225897)) (node (lf 1477224662940811272) (lf 96766150443016) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 62129856946225) (lf 7231970434992514236436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520954912905) (lf 3359091) (lf 9445723865418042146884) (lf 88520954912905)) (node (lf 11215908654132681343016) (lf 9298194927933650157598) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725987057749) (lf 5903651734897633214476) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114389) (lf 7231970438291049119770) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730829) (lf 123155906297886) (lf 121508719730829) (lf 121508719730829)) (node (lf 1414197357230645274) (lf 9150666019036560490540) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 15504023779) (lf 8707745985290935238668) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985951) (lf 127554087092256) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2483134469) (lf 3162395) (lf 114362363281476) (lf 2483134469)) (node (lf 99517413499013) (lf 131956428636256) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268019740704) (lf 9372081028500401651824) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136905372803241) (lf 122055320911886) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403094675) (lf 3260753) (lf 8781641067768174051376) (lf 10403094675)) (node (lf 33538124849165) (lf 7822257242551085383708) (lf 33538124849165) (lf 33538124849165)) (node (lf 7584096337) (lf 7674737322161552801800) (lf 7584096337) (lf 7584096337)) (node (lf 70926083956785) (lf 114359142055956) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 85232590957988797898440714) (lf 3441021) (lf 140750776959046) (lf 85232590957988797898440714)) (node (lf 1080961229026328744) (lf 9371900844932887904296) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 138553297895580) (lf 7231844329804901122060) (lf 138553297895580) (lf 138553297895580)) (node (lf 1153058410180968632) (lf 114359544709146) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 52231030431759) (lf 138549740404776) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860077) (lf 9297996781644673400884) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678058756990325784612) (lf 130851279847436) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023743073) (lf 114360215797796) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1006706695) (lf 3424553) (lf 120960238452816) (lf 1006706695)) (node (lf 11342766215) (lf 138555109113976) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595545776) (lf 8117233999950018412552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68726792429613) (lf 7674539170375017906196) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339658901) (lf 3342685) (lf 114361826410556) (lf 99516339658901)) (node (lf 1062946280693858444) (lf 8265105201110486532124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544200348022960848916) (lf 129751499767816) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419314353) (lf 9445777882225291624468) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 51131384569883) (lf 1135006070465912884) (lf 9445723872015111913552) (lf 51131384569883)) (node (lf 516153) (lf 9372062974519473537064) (lf 516153) (lf 516153)) (node (lf 1144037465621446814) (lf 8781388846397831544844) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889492573) (lf 8781695098869074690074) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53328528793625) (lf 105564793733166) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021045) (lf 9298239979323086733370) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497435301) (lf 7305577264003856629774) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304359002361) (lf 103365099356196) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 756688309476966532) (lf 3522871) (lf 127558247841886) (lf 756688309476966532)) (node (lf 89464347826474012186542088) (lf 8855148809891132719132) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 125358554259588) (lf 8117306057544056471560) (lf 125358554259588) (lf 125358554259588)) (node (lf 69826572574827) (lf 9445471637450629873684) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268893319) (lf 3539303) (lf 9445624786226239815748) (lf 10268893319)) (node (lf 131403519221903) (lf 9150666010240467468316) (lf 131403519221903) (lf 131403519221903)) (node (lf 1540278906820018198) (lf 7231763265011608305676) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2007251) (lf 8781388854094412939290) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682651) (lf 102265050841116) (lf 130857453863016) (lf 121506840682651)) (node (lf 4362543145) (lf 9298023798844391161900) (lf 4362543145) (lf 4362543145)) (node (lf 123710025212065) (lf 8560081960708442816524) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104664527069) (lf 8707655924293503942688) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 864779649745649816) (lf 136351522422836) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592315) (lf 8486511196778003169364) (lf 4362592315) (lf 4362592315)) (node (lf 1071984270166999206) (lf 8781388847497343172622) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 9482770506746634698944) (lf 9445624768634053771300) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 122057602613296) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 139650862661696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9371810785588751483038) (lf 9298194966416557129828) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7047258153) (lf 7674728318260832927758) (lf 7047258153) (lf 7047258153))) (node (node (lf 1215988393071165446) (lf 3162439) (lf 8191291214212866113584) (lf 1215988393071165446)) (node (lf 8560118009301034123428) (lf 9150359765465805717532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712327) (lf 103363220307976) (lf 1712327) (lf 1712327)) (node (lf 70926084202577) (lf 8707709960891962720276) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6789122479188201341064) (lf 3375481) (lf 8781695121958818873412) (lf 6789122479188201341064)) (node (lf 11216124835161333661736) (lf 8264916056523206393896) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12839492374438441861204) (lf 7231817308207136849932) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549813) (lf 8781496940485470027802) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117414155484147122316) (lf 138549069316126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138001394393243) (lf 8855301942174068244526) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 8191246158425383026700) (lf 1876069) (lf 1876069)) (node (lf 1153061709118554302) (lf 8560280130087163756576) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 4630814725) (lf 3326235) (lf 127556503011396) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 126459138850916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 76974940848136) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117024664621465768) (lf 140747018862606) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 945840594210685075) (lf 3391829) (lf 8781695110963702595632) (lf 945840594210685075)) (node (lf 103915728511141) (lf 8855274910680699322396) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 8560181037701221892104) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363565) (lf 8707800032884510294036) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 102265051635858) (lf 3383707) (lf 8781695123058330501190) (lf 102265051635858)) (node (lf 1482805) (lf 9371954888128416448552) (lf 1482805) (lf 1482805)) (node (lf 53332690034719) (lf 8117288045344570212364) (lf 53332690034719) (lf 53332690034719)) (node (lf 2056315) (lf 8707800036183045177370) (lf 2056315) (lf 2056315))) (node (node (lf 122606352326811) (lf 102266124582956) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311925) (lf 8855473082258443518004) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108474425509) (lf 8707854071681992327180) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889590881) (lf 127554355527716) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 9597689991) (lf 3522863) (lf 140751448047696) (lf 9597689991)) (node (lf 11745419399) (lf 8264843990133075312664) (lf 11745419399) (lf 11745419399)) (node (lf 9445602263833815416992) (lf 7305604282303086018568) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13429788191944845590572) (lf 6051252713483388846100) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136348821) (lf 3318163) (lf 129754989428796) (lf 117110136348821)) (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 8560280116893024223240) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445818464107210014896) (lf 6936696432321592819738) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 33537319477261) (lf 98966247473176) (lf 8781695128555888640080) (lf 33537319477261)) (node (lf 1564857) (lf 8264925065921484406828) (lf 1564857) (lf 1564857)) (node (lf 53332690051105) (lf 108861046964236) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852675792889672658419804) (lf 8117306070738196004896) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10625756950164884652056) (lf 126455514972206) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472885) (lf 8412724209487914467392) (lf 139101174472885) (lf 139101174472885)) (node (lf 8707908163813707907236) (lf 7305604285601620901902) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304358904001) (lf 8781496945983028166692) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 92369178402950) (lf 3522875) (lf 130857453863016) (lf 92369178402950)) (node (lf 92919941079177) (lf 6862945485923151052828) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023044231) (lf 96766150443016) (lf 127008023044231) (lf 127008023044231)) (node (lf 69826572574767) (lf 108861583835156) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546503) (lf 3260781) (lf 8560226106682844512324) (lf 10671546503)) (node (lf 8781505959783715618958) (lf 9372062967922403770396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122060220809366) (lf 9445372553860781031436) (lf 122060220809366) (lf 122060220809366)) (node (lf 137455329886418) (lf 114359544709146) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 103914386186381) (lf 125354795368476) (lf 140753461313646) (lf 103914386186381)) (node (lf 12953526453) (lf 9298113870836938735660) (lf 12953526453) (lf 12953526453)) (node (lf 141302345474257) (lf 7305757406889440149516) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872513900345131196) (lf 8560136014899087638560) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1008911880453079192) (lf 116560715481146) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341807) (lf 9150666041026793046100) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 108861181181966) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 122056797306916) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 8707854084876131860516) (lf 155653)) (node (lf 124255955353763) (lf 136351925076026) (lf 124255955353763) (lf 124255955353763)) (node (lf 8523341855) (lf 9372081013107238862932) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642343) (lf 127552879132686) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3375425) (lf 107763951239216) (lf 1155085)) (node (lf 101716705222821) (lf 8855193845887406506012) (lf 101716705222821) (lf 101716705222821)) (node (lf 7047094343) (lf 120955406614536) (lf 7047094343) (lf 7047094343)) (node (lf 13503584177088541573166) (lf 130851816718356) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 18143619751945) (lf 3285391) (lf 129755526299716) (lf 18143619751945)) (node (lf 62125695688749) (lf 8264916051025648255006) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241869851) (lf 7231790286609372577804) (lf 6241869851) (lf 6241869851)) (node (lf 8121131061) (lf 130852219371546) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682645) (lf 92369580261406) (lf 9445804943405474496604) (lf 121506840682645)) (node (lf 12953526425) (lf 8855446056262632734764) (lf 12953526425) (lf 12953526425)) (node (lf 1013431976714698912) (lf 8781496932788888633356) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2089087) (lf 8707745996286051516448) (lf 2089087) (lf 2089087)))) (node (node (node (lf 89070240841860) (lf 3277077) (lf 108864268189756) (lf 89070240841860)) (node (lf 99517413499043) (lf 123159664394326) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221944865) (lf 9150666050922397696102) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835916005) (lf 8117459183229922230286) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95668115988614) (lf 3195211) (lf 127555160834096) (lf 95668115988614)) (node (lf 1417261) (lf 8264925057125391384604) (lf 1417261) (lf 1417261)) (node (lf 1958087) (lf 7674728314962298044424) (lf 1958087) (lf 1958087)) (node (lf 62129722695729) (lf 8560172037099036901396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 828750302635262088) (lf 3506553) (lf 8191291226307494019142) (lf 828750302635262088)) (node (lf 132504104607919) (lf 9297942731852075089960) (lf 132504104607919) (lf 132504104607919)) (node (lf 139103322218709) (lf 8559982881516640485388) (lf 139103322218709) (lf 139103322218709)) (node (lf 1693423836756607080) (lf 8191237158922709663770) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 18144022421519) (lf 102265856147496) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 9150666020136072118318) (lf 35738222026805) (lf 35738222026805)) (node (lf 57731139018789) (lf 8560226075896518934540) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023841401) (lf 9445732852826087604256) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 120959567364166) (lf 10000375941)) (node (lf 8412526040113757855876) (lf 131956831289446) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728433) (lf 78074452492296) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449960547) (lf 8707908115977032499214) (lf 7449960547) (lf 7449960547))) (node (node (lf 83417800140907063963435012) (lf 3490135) (lf 8707746011679214305340) (lf 83417800140907063963435012)) (node (lf 130304007577741) (lf 8855301932278463594524) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 8191291192222633558024) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 129752305074196) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 33537319477275) (lf 3277185) (lf 122059750096976) (lf 33537319477275)) (node (lf 103915996881045) (lf 9150620980841263448104) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364418591) (lf 6936714439023520940044) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833403) (lf 130852219371546) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104918) (lf 125355869110316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810909) (lf 8486457139288823463994) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132933) (lf 8707908114877520871436) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926621089889) (lf 7674638258362913259556) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 1949806) (lf 13356032135)) (node (lf 26940786663461) (lf 8264979098121896673304) (lf 26940786663461) (lf 26940786663461)) (node (lf 6778691653) (lf 8781370829800298774536) (lf 6778691653) (lf 6778691653)) (node (lf 139104127590573) (lf 8560009907512451268628) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309060) (lf 3391845) (lf 8781641074365243818044) (lf 7822230220957885309060)) (node (lf 61027123585039) (lf 8855464061865049227292) (lf 61027123585039) (lf 61027123585039)) (node (lf 134704470204565) (lf 8707908112678497615880) (lf 134704470204565) (lf 134704470204565)) (node (lf 958563) (lf 8560009910810986151962) (lf 958563) (lf 958563))) (node (node (lf 51131384569877) (lf 138548666662936) (lf 130856648556636) (lf 51131384569877)) (node (lf 1368215) (lf 9297969755648862617644) (lf 1368215) (lf 1368215)) (node (lf 53332555735073) (lf 127552744914956) (lf 53332555735073) (lf 53332555735073)) (node (lf 139105067180253) (lf 127554087092256) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677910169) (lf 102266661453876) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 9150666030031676768320) (lf 139100905971869) (lf 139100905971869)) (node (lf 61029942616135) (lf 87970459942926) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224686273) (lf 8191237164420267802660) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 155655) (lf 3260685) (lf 9445777891021384646692) (lf 155655)) (node (lf 55528894275619) (lf 117660629778496) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114341567) (lf 9298240000213807661152) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 8560081961807954444302) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887652997285959254020) (lf 3547567) (lf 8781532981377116962864) (lf 9887652997285959254020)) (node (lf 128105521160357) (lf 6420241642551826022428) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436383241) (lf 130851011411976) (lf 5436383241) (lf 5436383241)) (node (lf 62129856946281) (lf 96766955749396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954929301) (lf 3441009) (lf 8560280149878373056580) (lf 88520954929301)) (node (lf 35737416605737) (lf 8855392005370522796062) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810525) (lf 8191020978444014092300) (lf 1810525) (lf 1810525)) (node (lf 7852564533) (lf 8117360110635189665818) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914386137229) (lf 105563719991326) (lf 9445804950002544263272) (lf 103914386137229)) (node (lf 16711622809) (lf 8486529189186280128556) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214430625952) (lf 8117450174931155845132) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 14093889002892771967038) (lf 9445669802431304302624) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 129754989428796) (lf 2483101701)) (node (lf 125905692598437) (lf 139652339056726) (lf 125905692598437) (lf 125905692598437)) (node (lf 96716463925156082222497824) (lf 9372081023002843512934) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136905372803301) (lf 114358739402766) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812127763) (lf 3342667) (lf 8191345257408394657840) (lf 1812127763)) (node (lf 33538393350157) (lf 9297942725255005323292) (lf 33538393350157) (lf 33538393350157)) (node (lf 1958031) (lf 8560172030501967134728) (lf 1958031) (lf 1958031)) (node (lf 70926084153425) (lf 8707754996888236507156) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 85231410240267290920763402) (lf 3375485) (lf 127556637229126) (lf 85231410240267290920763402)) (node (lf 132504104607913) (lf 8486457129393218813992) (lf 132504104607913) (lf 132504104607913)) (node (lf 138553499295956) (lf 87970325725196) (lf 138553499295956) (lf 138553499295956)) (node (lf 1693423836756508728) (lf 8117459189826991996954) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 52228882915351) (lf 126455112319016) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064504349) (lf 9372080992216517935150) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678076773038304280644) (lf 122055186694156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023808625) (lf 103365099356196) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 130855172161606) (lf 13221666949)) (node (lf 6912598055) (lf 136355548954736) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695649) (lf 7231790284410349322248) (lf 141300197695649) (lf 141300197695649)) (node (lf 68727060930661) (lf 6051225691885624573972) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 83418980840616371656237060) (lf 3195229) (lf 8117459208518689669180) (lf 83418980840616371656237060)) (node (lf 130304812884109) (lf 9150539909450900865052) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132995510293) (lf 120955406614536) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419347121) (lf 8707854076080038838292) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 51129237069845) (lf 16107044875) (lf 140751448047696) (lf 51129237069845)) (node (lf 1098981675520925844) (lf 9298239969427482083368) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12913288357932668993566) (lf 8191093036038052151308) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 17114816699) (lf 8781641055673546145818) (lf 17114816699) (lf 17114816699))) (node (node (lf 1318945) (lf 139649520484396) (lf 1318945) (lf 1318945)) (node (lf 106115557187765) (lf 8486529196882861523002) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108474179749) (lf 6051198666989325418510) (lf 128108474179749) (lf 128108474179749)) (node (lf 116061638510497148659695712) (lf 8781442902787499622436) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 9740061028098481635332) (lf 3424567) (lf 129757136912476) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 7895918118056491204636) (lf 57727112224777) (lf 57727112224777)) (node (lf 14228693124) (lf 7231862342004387381256) (lf 14228693124) (lf 14228693124)) (node (lf 138554371768492) (lf 7305649324896429572116) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5838725143) (lf 3424615) (lf 8191246189211708604484) (lf 5838725143)) (node (lf 97318524477583) (lf 8855473069064303984668) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098995421161226388) (lf 6051171644292049518604) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1666398940121808978) (lf 7305649328194964455450) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 88521223397525) (lf 94568469331996) (lf 130856782774366) (lf 88521223397525)) (node (lf 3825639465) (lf 9150422824656682041388) (lf 3825639465) (lf 3825639465)) (node (lf 12987084341976316379168) (lf 7231916387398939181068) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304224653533) (lf 96767761055776) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123705863938201) (lf 125356405981236) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401632412) (lf 9372062987713613070400) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 128108608643271) (lf 90169483231246) (lf 128108608643271) (lf 128108608643271)) (node (lf 141303419248833) (lf 8191246171619522560036) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 114361021104176) (lf 548883)) (node (lf 55528088969221) (lf 131954281152576) (lf 55528088969221) (lf 55528088969221)) (node (lf 12819226783) (lf 9372081019704308629600) (lf 12819226783) (lf 12819226783)) (node (lf 62129454227497) (lf 103363622961166) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11544002701) (lf 3260741) (lf 8781541988576371720240) (lf 11544002701)) (node (lf 128104984289417) (lf 8412490002516081475612) (lf 128104984289417) (lf 128104984289417)) (node (lf 1477237857080344584) (lf 8781442887394336833544) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 70926084202601) (lf 103364025614356) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 101715631349909) (lf 3391859) (lf 8560289157077627813956) (lf 101715631349909)) (node (lf 11216124826914795126824) (lf 9298239963929923944478) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332555767837) (lf 6051225687487578062860) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114357) (lf 103364428267546) (lf 16712114357) (lf 16712114357))) (node (node (lf 6936696433977169445004) (lf 126454441230366) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1414197357364863002) (lf 9298276000423524368428) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 15369789603) (lf 8781532961585907662860) (lf 15369789603) (lf 15369789603)) (node (lf 141304358985919) (lf 129753110380576) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4630618117) (lf 3195163) (lf 1605700) (lf 4630618117)) (node (lf 125906229502117) (lf 136354475212896) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421873) (lf 76974940848136) (lf 106115691421873) (lf 106115691421873)) (node (lf 1117024664621465828) (lf 127552879132686) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161191059) (lf 3293521) (lf 8560289146082511536176) (lf 14161191059)) (node (lf 59927477723173) (lf 8264979100320919928860) (lf 59927477723173) (lf 59927477723173)) (node (lf 184725470445649) (lf 108860778528776) (lf 184725470445649) (lf 184725470445649)) (node (lf 111225898279995991999184944) (lf 8117504222524730900500) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 837756402579759250) (lf 3473789) (lf 8781641079862801956934) (lf 837756402579759250)) (node (lf 1080969475564880044) (lf 8855446054063609479208) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1135030266232471708) (lf 7305631306099873546252) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 140754200461496) (lf 8117504225823265783834) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 88521357615255) (lf 139649252048936) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860061) (lf 8265006135112823734324) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304034852) (lf 140746884644876) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70927023743041) (lf 1343524) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1543626759) (lf 3457321) (lf 122059750096976) (lf 1543626759)) (node (lf 15503532199) (lf 139654620758136) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545760) (lf 8559955857719852957704) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314408036) (lf 84672327663636) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 117108525703317) (lf 3162463) (lf 120958896275516) (lf 117108525703317)) (node (lf 1062952877965025420) (lf 8855401011470265925660) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12544308438262509879316) (lf 130851011411976) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132506789224625) (lf 8781713109969049321492) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18143888187405) (lf 85772107743256) (lf 8560289163674697580624) (lf 18143888187405)) (node (lf 466967) (lf 9372080988917983051816) (lf 466967) (lf 466967)) (node (lf 1843297) (lf 96766418878476) (lf 1843297) (lf 1843297)) (node (lf 70926889492541) (lf 6493992592248802672672) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 35736342732825) (lf 116559910174766) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021037) (lf 9372026955618059157562) (lf 139100906021037) (lf 139100906021037)) (node (lf 134705543946405) (lf 81373390077966) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304359002337) (lf 8117414159328276348964) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 83572078723204) (lf 3359035) (lf 129757271130206) (lf 83572078723204)) (node (lf 89464347826477860678582280) (lf 9297870667660967264284) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 8191093033839028895752) (lf 1630279) (lf 1630279)) (node (lf 62129856929839) (lf 96766955749396) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429659287) (lf 3178861) (lf 114362363281476) (lf 14429659287)) (node (lf 1071961176731410598) (lf 9298239962830412316700) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1540282755446259734) (lf 78074720927756) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 2056419) (lf 96767358402586) (lf 2056419) (lf 2056419))) (node (node (lf 86322065875085) (lf 105563585773596) (lf 140753058660456) (lf 86322065875085)) (node (lf 8120705081) (lf 8265096202707324796972) (lf 8120705081) (lf 8120705081)) (node (lf 141302345490641) (lf 8707655913298387664908) (lf 141302345490641) (lf 141302345490641)) (node (lf 139104664395965) (lf 8781442900588476366880) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1008894837821505688) (lf 138550545711156) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592303) (lf 9298185950421209350228) (lf 4362592303) (lf 4362592303)) (node (lf 1044962122311188646) (lf 96766553096206) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 9482770504547611443392) (lf 114360215797796) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 127555160834096) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 123159530176596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 9371981942711529554020) (lf 1581121) (lf 1581121)) (node (lf 8121098345) (lf 107761669537806) (lf 8121098345) (lf 8121098345))) (node (node (lf 1215997189164187654) (lf 3211591) (lf 8560226095687728234544) (lf 1215997189164187654)) (node (lf 8560081976655523119240) (lf 9297933718055750565916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1827025) (lf 8117414143935113560072) (lf 1827025) (lf 1827025)) (node (lf 70926084202545) (lf 7305793440084505690132) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 720660063086346376) (lf 3408249) (lf 9445777908613570691140) (lf 720660063086346376)) (node (lf 97318524526761) (lf 8412490009113151242280) (lf 97318524526761) (lf 97318524526761)) (node (lf 12839366271999406669852) (lf 7674539165976971395084) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547861) (lf 7305793443383040573466) (lf 16443547861) (lf 16443547861))) (node (node (lf 8117414157133615890572) (lf 139648580960286) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 104466222637210) (lf 8855392014166615818286) (lf 104466222637210) (lf 104466222637210)) (node (lf 59930162520133) (lf 8707754992490189996044) (lf 59930162520133) (lf 59930162520133)) (node (lf 1153061709118423230) (lf 8707854082677108604960) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 130855037943876) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 131956697071716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744817) (lf 8190984947447971807240) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117024664621449384) (lf 8191345238716696985614) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1220629) (lf 3424597) (lf 7305793462074738245692) (lf 1220629)) (node (lf 97318390243469) (lf 9150422815860589019164) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 8781541966586139164680) (lf 6107586579) (lf 6107586579)) (node (lf 132507192107185) (lf 9445669795834234535956) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102265185853586) (lf 3408255) (lf 8781713137456840015942) (lf 102265185853586)) (node (lf 33538661720085) (lf 8486529186987256873000) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701911) (lf 8560009903114404757516) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523849851) (lf 120956614574106) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014166282383) (lf 105564659515436) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221912093) (lf 9372026952319524274228) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307497681093) (lf 8781641047976964751372) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889590849) (lf 129753378816036) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 1802332) (lf 10134560903)) (node (lf 15503581351) (lf 8264898033328603856920) (lf 15503581351) (lf 15503581351)) (node (lf 565315) (lf 84671522357256) (lf 565315) (lf 565315)) (node (lf 13429788193594314358828) (lf 6493974571253223391252) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 6641530511650192507012) (lf 3342687) (lf 130854501072956) (lf 6641530511650192507012)) (node (lf 26941189316623) (lf 9150593952646429409308) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785941) (lf 8781641045777941495816) (lf 121510330785941) (lf 121510330785941)) (node (lf 8892402629997261095088) (lf 7231844337501482516506) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 51129505521677) (lf 116558433779736) (lf 9445777915210640457808) (lf 51129505521677)) (node (lf 1515687) (lf 6862999537914772619308) (lf 1515687) (lf 1515687)) (node (lf 70925010329681) (lf 114358605185036) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658419772) (lf 107762877497376) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625756967207516225564) (lf 131953073193006) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557073053) (lf 8855446067257749012544) (lf 106115557073053) (lf 106115557073053)) (node (lf 9003056068993060733092) (lf 84671925010446) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304358772929) (lf 7305793448880598712356) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 92369178402948) (lf 3178813) (lf 140753058660456) (lf 92369178402948)) (node (lf 128104447402149) (lf 7822176177757792567324) (lf 128104447402149) (lf 128104447402149)) (node (lf 126458200121478) (lf 103363220307976) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826438324271) (lf 114359142055956) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429642887) (lf 3309933) (lf 9445669822222513602628) (lf 14429642887)) (node (lf 1071961176664227982) (lf 9372080982320913285148) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211594469526) (lf 5682263784414951669772) (lf 118211594469526) (lf 118211594469526)) (node (lf 2007157) (lf 1261594) (lf 2007157) (lf 2007157))) (node (node (lf 121506572230797) (lf 131951865233436) (lf 8560289170271767347292) (lf 121506572230797)) (node (lf 12416622761) (lf 9371900847131911159852) (lf 12416622761) (lf 12416622761)) (node (lf 123709890896033) (lf 103363488743436) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445872513900345000124) (lf 8781496943784004911136) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1008911880453062808) (lf 123157785346106) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341791) (lf 9298239993616737894484) (lf 4228341791) (lf 4228341791)) (node (lf 62129454243941) (lf 114358739402766) (lf 62129454243941) (lf 62129454243941)) (node (lf 3514795) (lf 127554355527716) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 8781641061171104284708) (lf 286725)) (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 9150612004428334268512) (lf 12953575611) (lf 12953575611)) (node (lf 7584161895) (lf 140747018862606) (lf 7584161895) (lf 7584161895))) (node (node (lf 1206980094170578948) (lf 3408193) (lf 8117450194722365145136) (lf 1206980094170578948)) (node (lf 97318121808009) (lf 9150341751067296202780) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436399625) (lf 122054918258696) (lf 5436399625) (lf 5436399625)) (node (lf 13503584177088541540398) (lf 140747421515796) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10330428900450345598996) (lf 3309935) (lf 130855037943876) (lf 10330428900450345598996)) (node (lf 35737416622121) (lf 9371720695450234617886) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087635) (lf 7674512144379207122956) (lf 6376087635) (lf 6376087635)) (node (lf 8389566565) (lf 7231916395095520575514) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914654638221) (lf 94568603549726) (lf 8781695136252470034526) (lf 103914654638221)) (node (lf 16711688377) (lf 9150593961442522431532) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564941984) (lf 7305793435686459179020) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023726687) (lf 8781532972581023940640) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1089541) (lf 3293461) (lf 1540156) (lf 1089541)) (node (lf 125905692565667) (lf 125358687682646) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 9298240003512342544486) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608659625) (lf 8191246159524894654478) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1204243) (lf 3244363) (lf 129754184122416) (lf 1204243)) (node (lf 33538393350181) (lf 8412499009715336232988) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630351) (lf 107761266884616) (lf 1630351) (lf 1630351)) (node (lf 70926084186193) (lf 8781532965983954173972) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1269787) (lf 3539321) (lf 8560226107782356140102) (lf 1269787)) (node (lf 106114751766697) (lf 7822257249148155150376) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890928797) (lf 8707556834106585333772) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872528070710125199416) (lf 8560172040397571784730) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 34636831121423) (lf 105564391079976) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026797) (lf 9298239972726016966702) (lf 35738222026797) (lf 35738222026797)) (node (lf 64328745918533) (lf 8781587004781436207116) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841393) (lf 8781695102167609573408) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074117765) (lf 3326241) (lf 122059079008326) (lf 11074117765)) (node (lf 1368103) (lf 136354877866086) (lf 1368103) (lf 1368103)) (node (lf 141300197728417) (lf 8190993954647226564616) (lf 141300197728417) (lf 141300197728417)) (node (lf 1941613) (lf 8781695092272004923406) (lf 1941613) (lf 1941613))) (node (node (lf 83418980732527781374738436) (lf 3539287) (lf 8781532987974186729532) (lf 83418980732527781374738436)) (node (lf 103915460010125) (lf 8265096193911231774748) (lf 103915460010125) (lf 103915460010125)) (node (lf 117661972979858) (lf 8560226073697495678984) (lf 117661972979858) (lf 117661972979858)) (node (lf 132507057856721) (lf 130851816718356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 51129505521691) (lf 3309953) (lf 127557308317776) (lf 51129505521691)) (node (lf 134702322458773) (lf 9298194933431208296488) (lf 134702322458773) (lf 134702322458773)) (node (lf 12913288357932669026390) (lf 7231862344203410636812) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 8255266875) (lf 140747824168986) (lf 8255266875) (lf 8255266875))) (node (node (lf 8191210140627843104910) (lf 131952938975276) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570745373) (lf 8855392020763685584954) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132901) (lf 8781695091172493295628) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926621089857) (lf 96768029491236) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 7305658333200028598407) (lf 3473717) (lf 2097280) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 6346391615862070296604) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953940565910645915652) (lf 9445453616455050592264) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 138554573168868) (lf 8707583860102396117012) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1237015) (lf 3457381) (lf 8781695117560772362300) (lf 1237015)) (node (lf 11142328850567662002214) (lf 9150611967044938924060) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1098999269653364932) (lf 8781695088973470040072) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 958547) (lf 8707583863400931000346) (lf 958547) (lf 958547))) (node (node (lf 51131384569869) (lf 139648178307096) (lf 140752253354076) (lf 51131384569869)) (node (lf 104465954029718) (lf 7084387488397454164012) (lf 104465954029718) (lf 104465954029718)) (node (lf 70925010313249) (lf 129751768203276) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067049149) (lf 130852622024736) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123705863954585) (lf 105565196386356) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 9298239982621621616704) (lf 139100905906333) (lf 139100905906333)) (node (lf 13208364209916567371814) (lf 8781370833098833657870) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 141304224555201) (lf 8781532974780047196196) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 286727) (lf 3293453) (lf 103365904662576) (lf 286727)) (node (lf 29140078370853) (lf 123158187999296) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 9372026976508780085344) (lf 12819325103) (lf 12819325103)) (node (lf 7047274537) (lf 8781442890692871716878) (lf 7047274537) (lf 7047274537))) (node (node (lf 94568470126724) (lf 3178821) (lf 108863462883376) (lf 94568470126724)) (node (lf 128104447385737) (lf 6862963500321660567580) (lf 128104447385737) (lf 128104447385737)) (node (lf 7046995977) (lf 140746616209416) (lf 7046995977) (lf 7046995977)) (node (lf 70926084202605) (lf 8117360107336654782484) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 84122774184073) (lf 3457393) (lf 8707854102468317904964) (lf 84122774184073)) (node (lf 62125695672361) (lf 9150539910550412492830) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725987057755) (lf 8559955859918876213260) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980582645) (lf 8560081968405024210970) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572181645) (lf 116558836432926) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414197357364871227) (lf 9150611975841031946284) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 6913040483) (lf 8191237151226128269324) (lf 6913040483) (lf 6913040483)) (node (lf 14093884496544365527102) (lf 120957017227296) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 130854501072956) (lf 4630585349)) (node (lf 125906229469349) (lf 125359358771296) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 9298276037806919712880) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132506789388457) (lf 8191291195521168441358) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5570256915) (lf 3178833) (lf 8560280138883256778800) (lf 5570256915)) (node (lf 59927477755949) (lf 8264952078723155656732) (lf 59927477755949) (lf 59927477755949)) (node (lf 1071978771065127054) (lf 8781532959386884407304) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 70926084153393) (lf 8781541973183208931348) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 85232590831888008332066826) (lf 3391869) (lf 129755660517446) (lf 85232590831888008332066826)) (node (lf 864788446912544936) (lf 8855392010868080934952) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123160135106716) (lf 6493974566855176880140) (lf 123160135106716) (lf 123160135106716)) (node (lf 141303956283625) (lf 8707755000186771390490) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52228882915343) (lf 131952670539816) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860085) (lf 7084387492795500675124) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 127552744914956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808609) (lf 107763145932836) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 140750776959046) (lf 13221798021)) (node (lf 11342766243) (lf 138554572243056) (lf 11342766243) (lf 11342766243)) (node (lf 141300197630113) (lf 7305577260705321746440) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129722662957) (lf 6936669407425293664276) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516071190675) (lf 3244381) (lf 8560181066288524214332) (lf 99516071190675)) (node (lf 846773498580074636) (lf 9298113862040845713436) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 64327135043605) (lf 122054918258696) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057660081) (lf 8781641052375011262484) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537051025421) (lf 16107044931) (lf 8191345275000580702288) (lf 33537051025421)) (node (lf 1098979476296204436) (lf 9372026945722454507560) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 140202833862871) (lf 8560027917512914272268) (lf 140202833862871) (lf 140202833862871)) (node (lf 139654890217658) (lf 8560289133987883630618) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 53328528793629) (lf 98967723868206) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472891) (lf 9298185936127558189114) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081079493) (lf 81373390077966) (lf 134706081079493) (lf 134706081079493)) (node (lf 116061638510497148659695680) (lf 7231970443788607258660) (lf 116061638510497148659695680) (lf 116061638510497148659695680)))) (node (node (node (lf 92919001325703) (lf 3473719) (lf 130856648556636) (lf 92919001325703)) (node (lf 57727649128457) (lf 8264852999531353325596) (lf 57727649128457) (lf 57727649128457)) (node (lf 15302434948) (lf 7305649318299359805448) (lf 15302434948) (lf 15302434948)) (node (lf 1135039063399366828) (lf 90169885884436) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10268893331) (lf 3457383) (lf 8560181070686570725444) (lf 10268893331)) (node (lf 131403519221927) (lf 9150620974244193681436) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653250196) (lf 78074720927756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056437) (lf 90170288537626) (lf 2056437) (lf 2056437))) (node (node (lf 88521223397517) (lf 95667980976156) (lf 140752387571806) (lf 88521223397517)) (node (lf 3825639449) (lf 9297996777246626889772) (lf 3825639449) (lf 3825639449)) (node (lf 123710025212113) (lf 96766418878476) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224653501) (lf 8117360113933724549152) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 123708011454621) (lf 126455917625396) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808193998979228) (lf 9372081002112122585152) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608413863) (lf 8117306060842591354894) (lf 128108608413863) (lf 128108608413863)) (node (lf 9482770506747171700960) (lf 8707755005684329529380) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 1441840) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 136352327729216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 8855473108646722584676) (lf 17114325167) (lf 17114325167)) (node (lf 8121032805) (lf 8560136005003482988558) (lf 8121032805) (lf 8121032805))) (node (node (lf 94568470126724) (lf 3293509) (lf 114361021104176) (lf 94568470126724)) (node (lf 128105521160329) (lf 8486276978811053899804) (lf 128105521160329) (lf 128105521160329)) (node (lf 876635) (lf 7231970428395444469768) (lf 876635) (lf 876635)) (node (lf 62129856913489) (lf 8117414150532183326740) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094446217) (lf 3506547) (lf 8781650085962545086532) (lf 101715094446217)) (node (lf 11216124835161333678124) (lf 9372080983420424912926) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 68725987057693) (lf 84671790792716) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549861) (lf 8117414153830718210074) (lf 16980549861) (lf 16980549861))) (node (node (lf 8117288054694580748428) (lf 131951999451166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105016045559963) (lf 9372080991117006307372) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007331) (lf 9445615748240659480588) (lf 15504007331) (lf 15504007331)) (node (lf 141304358887615) (lf 130852622024736) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483200005) (lf 3244315) (lf 120959433146436) (lf 2483200005)) (node (lf 125905692565637) (lf 138553498501216) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691421857) (lf 7231754255613330292744) (lf 106115691421857) (lf 106115691421857)) (node (lf 1080992019110461608) (lf 129751902421006) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10403111059) (lf 3342673) (lf 8781650074967428808752) (lf 10403111059)) (node (lf 59926403915789) (lf 8412553052910864777244) (lf 59926403915789) (lf 59926403915789)) (node (lf 16107962577) (lf 8117459179931387346952) (lf 16107962577) (lf 16107962577)) (node (lf 111225898279995991730552880) (lf 8191291198819703324692) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 86871888846994) (lf 3539325) (lf 9445723866517553774662) (lf 86871888846994)) (node (lf 1080969475564880040) (lf 9150593959243499175976) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1826911) (lf 7674566187574735667212) (lf 1826911) (lf 1826911)) (node (lf 136905574121656) (lf 8191291202118238208026) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 88521357615247) (lf 95669054717996) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977645) (lf 8855301945472603127860) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307766132963) (lf 8191345237617185357836) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023611969) (lf 120957285662756) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 127557308317776) (lf 2617368583)) (node (lf 11745419427) (lf 139654889193596) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595480224) (lf 8781316786604770230280) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13429734148749317144620) (lf 8117261028144852451348) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516071190661) (lf 3211615) (lf 122058407919676) (lf 99516071190661)) (node (lf 1062952877763625100) (lf 9371909845535072895004) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308434414017740820) (lf 140746616209416) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419117745) (lf 6051252716781923729434) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 33537319477269) (lf 86871619387416) (lf 9445732879214366670928) (lf 33537319477269)) (node (lf 516119) (lf 6641611587432091074604) (lf 516119) (lf 516119)) (node (lf 53332690051153) (lf 103363488743436) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889361469) (lf 6936714450018637217824) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53330676293657) (lf 123156980039726) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138605) (lf 9298276008120105762874) (lf 106115557138605) (lf 106115557138605)) (node (lf 9003074085041039229124) (lf 84671925010446) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304359002305) (lf 8560136017098110894116) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 92368171745412) (lf 3391803) (lf 130856782774366) (lf 92368171745412)) (node (lf 89464347826477860678565896) (lf 9371657643955939688476) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6912925767) (lf 8781388844198808289288) (lf 6912925767) (lf 6912925767)) (node (lf 69826572574823) (lf 103364025614356) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546515) (lf 3195245) (lf 8117504248913009967172) (lf 10671546515)) (node (lf 1071953480082833550) (lf 9372026939125384740892) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 118211661586583) (lf 8117206980551277395980) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 107762474844186) (lf 2056403) (lf 2056403))) (node (node (lf 103914386186389) (lf 116558702215196) (lf 130857722298476) (lf 103914386186389)) (node (lf 8120639529) (lf 8855392013067104190508) (lf 8120639529) (lf 8120639529)) (node (lf 123710025113761) (lf 8781442889593360089100) (lf 123710025113761) (lf 123710025113761)) (node (lf 139104127525053) (lf 103364830920736) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8265006124671624773784) (lf 139650057355316) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592287) (lf 8855473099850629562452) (lf 4362592287) (lf 4362592287)) (node (lf 1071984270166769830) (lf 103363622961166) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 9482761497348356702400) (lf 8191291207615796346916) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 129754184122416) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 125358553464916) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356260913) (lf 9150666049822886068324) (lf 35738356260913) (lf 35738356260913)) (node (lf 66528037642281) (lf 8191237152325639897102) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1215997190170861578) (lf 3375433) (lf 8781587024572645507120) (lf 1215997190170861578)) (node (lf 8560118005452542083208) (lf 9371720694350722990108) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1958097) (lf 8560136001704948105224) (lf 1958097) (lf 1958097)) (node (lf 62129856716849) (lf 7674728321559367811092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 828750302635278484) (lf 3424633) (lf 9445795923012080205892) (lf 828750302635278484)) (node (lf 106114751783085) (lf 8486276985408123666472) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492374438441861148) (lf 84671790792716) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443547829) (lf 7674728324857902694426) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302559) (lf 94569274638376) (lf 1302559) (lf 1302559)) (node (lf 137451705696443) (lf 9150539919346505515054) (lf 137451705696443) (lf 137451705696443)) (node (lf 59930162520101) (lf 9445624755439914237964) (lf 59930162520101) (lf 59930162520101)) (node (lf 1153061708313116862) (lf 8781641058972081029152) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 140750642741316) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 136354743648356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744801) (lf 8559919828922833928200) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449976939) (lf 8560280120191559106574) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 3490133) (lf 107764756545596) (lf 29139004497941)) (node (lf 130304007577765) (lf 9297996768450533867548) (lf 130304007577765) (lf 130304007577765)) (node (lf 102157552558725185994768402) (lf 9445624753240890982408) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419363561) (lf 120956211920916) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1286173) (lf 3441023) (lf 9445795924111591833670) (lf 1286173)) (node (lf 11363716799950966136852) (lf 8855464068462118993960) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 53332690001951) (lf 8707583855704349605900) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615707) (lf 122056126218266) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606218076303) (lf 116559775957036) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311917) (lf 8855301948771138011194) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307497681061) (lf 8560289126291302236172) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525345) (lf 130852890460196) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 1818718) (lf 11208302727)) (node (lf 15503515783) (lf 8855211858086892765208) (lf 15503515783) (lf 15503515783)) (node (lf 581699) (lf 8117261021547782684680) (lf 581699) (lf 581699)) (node (lf 139104396091621) (lf 6936696429023057936404) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822122132367603810436) (lf 3408225) (lf 140750105870396) (lf 7822122132367603810436)) (node (lf 34637904994319) (lf 9298167905236374257692) (lf 34637904994319) (lf 34637904994319)) (node (lf 117112149942421) (lf 9445723832432693313544) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818464107209818288) (lf 87971265249306) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 51131384602653) (lf 123155503644696) (lf 122060555403356) (lf 51131384602653)) (node (lf 1515671) (lf 7084360466799689891884) (lf 1515671) (lf 1515671)) (node (lf 53332689952801) (lf 1146892) (lf 53332689952801) (lf 53332689952801)) (node (lf 114852675792889672658288700) (lf 1310752) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625756967207516225560) (lf 136351119769646) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472877) (lf 9150593972437638709312) (lf 139101174472877) (lf 139101174472877)) (node (lf 9003074083391570215076) (lf 8559982882616152113166) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304224751857) (lf 7674728330355460833316) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 106507) (lf 3309885) (lf 103365904662576) (lf 106507)) (node (lf 97318121824393) (lf 8264898035527627112476) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436399685) (lf 107761266884616) (lf 5436399685) (lf 5436399685)) (node (lf 69826438291503) (lf 1212436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7895918115861830975622) (lf 3342701) (lf 120959433146436) (lf 7895918115861830975622)) (node (lf 1450033) (lf 7822176178857304195102) (lf 1450033) (lf 1450033)) (node (lf 122060220711062) (lf 5903624713299868942348) (lf 122060220711062) (lf 122060220711062)) (node (lf 8389599349) (lf 120956614574106) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730843) (lf 136349911810076) (lf 9445732885811436437596) (lf 121508719730843)) (node (lf 12416622745) (lf 8265105209906579554348) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474209) (lf 8117414146134136815628) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513899808129212) (lf 107762877497376) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11208532131) (lf 125356808634426) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 9372026969911710318676) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755045) (lf 1163278) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 129753378816036) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3195149) (lf 9445723847825856102436) (lf 548869)) (node (lf 29139809902627) (lf 139650460008506) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575599) (lf 9298185957018279116896) (lf 12953575599) (lf 12953575599)) (node (lf 62129454243881) (lf 7231916388498450808846) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1206988890263601156) (lf 3440961) (lf 8191237171017337569328) (lf 1206988890263601156)) (node (lf 128104984289445) (lf 9297915703657241051164) (lf 128104984289445) (lf 128104984289445)) (node (lf 7047012361) (lf 127552476479496) (lf 7047012361) (lf 7047012361)) (node (lf 1144046262788341934) (lf 7231916391796985692180) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10330428896601853558792) (lf 3342703) (lf 140750642741316) (lf 10330428896601853558792)) (node (lf 62125695688745) (lf 9297942726354516951070) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376087579) (lf 81373255860236) (lf 6376087579) (lf 6376087579)) (node (lf 8389566549) (lf 7674638252865355120666) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682637) (lf 95668115193886) (lf 8781713156148537688168) (lf 121506840682637)) (node (lf 12416524441) (lf 9298167914032467279916) (lf 12416524441) (lf 12416524441)) (node (lf 9445746397716005126304) (lf 7674728317161321299980) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 14093889002893577404478) (lf 8117504229121800667168) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 872488965) (lf 3326229) (lf 120958896275516) (lf 872488965)) (node (lf 125906229436579) (lf 131955757547606) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567457) (lf 9372026979807314968678) (lf 70922862567457) (lf 70922862567457)) (node (lf 132506789404841) (lf 8781541969884674048014) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812111379) (lf 3260747) (lf 130853695766576) (lf 1812111379)) (node (lf 26941055082509) (lf 8855220867485170778140) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958111) (lf 8117450172732132589576) (lf 1958111) (lf 1958111)) (node (lf 70926084186161) (lf 108861583835156) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 32437673631771) (lf 3187075) (lf 120959567364166) (lf 32437673631771)) (node (lf 132503030833321) (lf 9297996775047603634216) (lf 132503030833321) (lf 132503030833321)) (node (lf 139103322218653) (lf 8781343810401557757964) (lf 139103322218653) (lf 139103322218653)) (node (lf 1693423836756607032) (lf 8781532969282489057306) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 52229017165839) (lf 123156577386536) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311931) (lf 9372026949020989390894) (lf 68723839311931) (lf 68723839311931)) (node (lf 64328745918501) (lf 9445669791436188024844) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023841377) (lf 9445777888822361391136) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 127556637229126) (lf 13221601413)) (node (lf 3154452519) (lf 138553901154406) (lf 3154452519) (lf 3154452519)) (node (lf 106115288670369) (lf 8781289765007005958152) (lf 106115288670369) (lf 106115288670369)) (node (lf 68727060930667) (lf 9445777878926756741134) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83418980840616371656237074) (lf 3490139) (lf 9445615774628938547260) (lf 83418980840616371656237074)) (node (lf 130304812884133) (lf 8412670146501176623132) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 8707800026287440527368) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 140747421515796) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15944730714125) (lf 11677491246) (lf 129756331606096) (lf 15944730714125)) (node (lf 846777897163456660) (lf 9371981909726180720680) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12913153249393756520478) (lf 90169349013516) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 17114833147) (lf 8191345245313766752282) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843072142) (lf 136350985551916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714830349899919687724) (lf 9150539925943575281722) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 134705812644037) (lf 9445777877827245113356) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926620958785) (lf 8117360116132747804708) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1122313) (lf 3506485) (lf 122060555403356) (lf 1122313)) (node (lf 26940786647049) (lf 6862900449926877265948) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377182341) (lf 90169080578056) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957302001836) (lf 90169885884436) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 2080579607) (lf 3359079) (lf 108864805060676) (lf 2080579607)) (node (lf 91277957943850287122137102) (lf 9298185919634883772444) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990909030104334484) (lf 9445777875628221857800) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007715) (lf 90170288537626) (lf 1007715) (lf 1007715))) (node (node (lf 85837127663781805736280084) (lf 86871887822876) (lf 127558247841886) (lf 85837127663781805736280084)) (node (lf 1515577) (lf 7822257251347178405932) (lf 1515577) (lf 1515577)) (node (lf 70925010214945) (lf 130851279847436) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224719085) (lf 7231916398394055458848) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123708011454623) (lf 116560312827956) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 9372026958916594040896) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13208337187768711561254) (lf 90169483231246) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 141303956250817) (lf 108862657576996) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 548871) (lf 3326221) (lf 107763951239216) (lf 548871)) (node (lf 55528357437477) (lf 125357211287616) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 9298276029010826690656) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642341) (lf 7231970431693979353102) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10470137988) (lf 3195205) (lf 8117459201921619902512) (lf 10470137988)) (node (lf 101716705222793) (lf 7822194192156302082076) (lf 101716705222793) (lf 101716705222793)) (node (lf 7047094281) (lf 7231916385199915925512) (lf 7047094281) (lf 7047094281)) (node (lf 62129856946257) (lf 8781442893991406600212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88520954929289) (lf 3482023) (lf 8781641078763290329156) (lf 88520954929289)) (node (lf 62126769446953) (lf 9298113863140357341214) (lf 62126769446953) (lf 62126769446953)) (node (lf 68725718605853) (lf 8781316788803793485836) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114405) (lf 8781442897289941483546) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719730837) (lf 117658348077086) (lf 121508719730837) (lf 121508719730837)) (node (lf 11585104751533025091610) (lf 9150620983040286703660) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 7181492323) (lf 8560172032700990390284) (lf 7181492323) (lf 7181492323)) (node (lf 141304358985967) (lf 122056528871456) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 108864805060676) (lf 1409392645)) (node (lf 125905424130181) (lf 126458870415456) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241696) (lf 9372063014101892137072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835899561) (lf 120955809267726) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3211601) (lf 8707854091473201627184) (lf 10134659219)) (node (lf 59926672416781) (lf 8855247889082935050268) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 9445615746041636225032) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 9445624759837960749076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590957989897477251082) (lf 3416479) (lf 130855172161606) (lf 85232590957989897477251082)) (node (lf 8855301943827497320616) (lf 9298113868637915480104) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 138553499295900) (lf 6936696424625011425292) (lf 138553499295900) (lf 138553499295900)) (node (lf 140754200461544) (lf 8781541976481743814682) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 52228882882575) (lf 136350717116456) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064438813) (lf 8855274923874838855732) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598382910851810972958756) (lf 129751768203276) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023808577) (lf 108862657576996) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1105927) (lf 3375401) (lf 1704016) (lf 1105927)) (node (lf 11745435815) (lf 139654083887216) (lf 11745435815) (lf 11745435815)) (node (lf 7121298999747529801888) (lf 81372987424776) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 68727060930605) (lf 7231817312605183361044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670547) (lf 3277149) (lf 8781541995173441486908) (lf 117108525670547)) (node (lf 1062952877965025444) (lf 9371900838335818137628) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12544308438262509879364) (lf 127552476479496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419314385) (lf 8781695095570539806740) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 51129237069837) (lf 1080947480969371672) (lf 8560280156475442823248) (lf 51129237069837)) (node (lf 1098981675319459988) (lf 9298275998224501112872) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 140202833862815) (lf 8707601870102859120652) (lf 140202833862815) (lf 140202833862815)) (node (lf 2072701) (lf 8781650062872800903194) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749209) (lf 102266258800686) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399665325) (lf 9298194943326812946490) (lf 103916399665325) (lf 103916399665325)) (node (lf 134706081079461) (lf 7231790287708884205582) (lf 134706081079461) (lf 134706081079461)) (node (lf 116061638510497148122693696) (lf 7305757420083579682852) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 92919001325701) (lf 3506487) (lf 140752253354076) (lf 92919001325701)) (node (lf 89464347826477860678582308) (lf 8412426952121298173980) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125358554259588) (lf 90169080578056) (lf 125358554259588) (lf 125358554259588)) (node (lf 1957999) (lf 8781388850795878055956) (lf 1957999) (lf 1957999))) (node (node (lf 10671562903) (lf 3506535) (lf 8781541999571487998020) (lf 10671562903)) (node (lf 131404458762415) (lf 9298194926834138529820) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 6936615359831718608908) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 8117306067439661121562) (lf 2007267) (lf 2007267))) (node (node (lf 103914654638235) (lf 98966515908636) (lf 129757942218856) (lf 103914654638235)) (node (lf 8120639541) (lf 8265006130714777223212) (lf 8120639541) (lf 8120639541)) (node (lf 141302345490653) (lf 8117360102938608271372) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224522429) (lf 8191147090228696973344) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123708011454617) (lf 131953475846196) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 1071984270166999238) (lf 8191093037137563779086) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 9482770506747171700928) (lf 8781541981979301953572) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 120958090969136) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 138551351017536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325151) (lf 9150621013826612281444) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 8781496933888400261134) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1171471) (lf 3342661) (lf 8117504237917893689392) (lf 1171471)) (node (lf 6789194545579406164104) (lf 8855211860285916020764) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246157188874250) (lf 7305757404690416893960) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 62129856913457) (lf 8560136008302017871892) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715631349897) (lf 3252619) (lf 8707908145663846449220) (lf 101715631349897)) (node (lf 11216124835161333678120) (lf 7822194198753371848744) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 68725718556701) (lf 6936669403027247153164) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549845) (lf 8560136011600552755226) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117414157133615939732) (lf 136350046027806) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001528627387) (lf 9297996778346138517550) (lf 138001528627387) (lf 138001528627387)) (node (lf 126459139874978) (lf 108861046964236) (lf 126459139874978) (lf 126459139874978)) (node (lf 1153061709118554334) (lf 8191345248612301635616) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 4630683653) (lf 3277083) (lf 122058944790596) (lf 4630683653)) (node (lf 125906229436549) (lf 139653010145376) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744829) (lf 7674476113383164837896) (lf 141300197744829) (lf 141300197744829)) (node (lf 1117020816129425576) (lf 130851414065166) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14161240211) (lf 3277139) (lf 8707908134668730171440) (lf 14161240211)) (node (lf 59927477723149) (lf 8486340029205837201436) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839167571) (lf 8191246156226359771144) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 8560226080294565445652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 102265185861787) (lf 3359103) (lf 8707908146763358076998) (lf 102265185861787)) (node (lf 1080969475564863656) (lf 9298167911833444024360) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 69825498701915) (lf 87970325725196) (lf 69825498701915) (lf 69825498701915)) (node (lf 140754200363192) (lf 8560226083593100328986) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 105014166282395) (lf 98967589650476) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977629) (lf 9298023803242437673012) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108474425541) (lf 8560280119092047478796) (lf 128108474425541) (lf 128108474425541)) (node (lf 70926889590897) (lf 122056797306916) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 130855843250256) (lf 4764852231)) (node (lf 15503515811) (lf 6641530511643681980440) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933327044768) (lf 6051225685288554807304) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13429788193594314407980) (lf 8191048004439824875540) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 117110136316053) (lf 3277151) (lf 127555966140476) (lf 117110136316053)) (node (lf 8707709976289488437388) (lf 8412724189696705167388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308438262509764628) (lf 8191345235418162102280) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445818464107210014928) (lf 87971265249306) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 51129505521685) (lf 95667712540696) (lf 8707908152260916215888) (lf 51129505521685)) (node (lf 1396149973103722518) (lf 7895990184446622285868) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 70925010329693) (lf 107761535320076) (lf 70925010329693) (lf 70925010329693)) (node (lf 68726792364093) (lf 90170691190816) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625612834976808796184) (lf 125356003328046) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138589) (lf 9372080998813587701818) (lf 106115557138589) (lf 106115557138589)) (node (lf 9003074085041039229092) (lf 7231817309306648477710) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358969569) (lf 8707709969688055742500) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 756688309476966532) (lf 3440955) (lf 129757942218856) (lf 756688309476966532)) (node (lf 97318121824421) (lf 6346436651858344083484) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504384708614) (lf 9445471630853560107016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856897071) (lf 107762072190996) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429642899) (lf 3244397) (lf 8191291225207982391364) (lf 14429642899)) (node (lf 1071961176731410574) (lf 9298275991627431346204) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122060220809414) (lf 8781289767206029213708) (lf 122060220809414) (lf 122060220809414)) (node (lf 1859795) (lf 108861986488346) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230805) (lf 123155772080156) (lf 140753327095916) (lf 121506572230805)) (node (lf 8120639513) (lf 9150539918246993887276) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490593) (lf 7231970430594467725324) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131228) (lf 8117414157129253093408) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1008911880453079196) (lf 105565599039546) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523358271) (lf 9150621005030519259220) (lf 8523358271) (lf 8523358271)) (node (lf 1071983720075411622) (lf 107761669537806) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3162371) (lf 120957285662756) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 130853695766576) (lf 1335431)) (node (lf 99517145063587) (lf 131955623329876) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862583857) (lf 9298276031209849946212) (lf 70922862583857) (lf 70922862583857)) (node (lf 7584161833) (lf 8781532962685419290638) (lf 7584161833) (lf 7584161833))) (node (node (lf 9961448981879698046982) (lf 3490121) (lf 120958090969136) (lf 9961448981879698046982)) (node (lf 8560118009301034123400) (lf 6862972507520915324956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1712271) (lf 8781496930589865377800) (lf 1712271) (lf 1712271)) (node (lf 70926084186217) (lf 107762072190996) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 828746454143238280) (lf 3449251) (lf 9445804930211334963268) (lf 828746454143238280)) (node (lf 132503030849709) (lf 8855211866882985787432) (lf 132503030849709) (lf 132503030849709)) (node (lf 12839492372788973043740) (lf 8117261023746805940236) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443416757) (lf 107762474844186) (lf 16443416757) (lf 16443416757))) (node (node (lf 18144022454287) (lf 95668786282536) (lf 18144022454287) (lf 18144022454287)) (node (lf 137451571470490) (lf 8855473078959908634670) (lf 137451571470490) (lf 137451571470490)) (node (lf 59930430971973) (lf 114358605185036) (lf 59930430971973) (lf 59930430971973)) (node (lf 1148555359906676926) (lf 9445723845626832846880) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074084997) (lf 3178785) (lf 114362497499206) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 138553766936676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171361) (lf 8781280757807751200776) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742819) (lf 8781641049076476379150) (lf 7315742819) (lf 7315742819))) (node (node (lf 46732801155093) (lf 3359063) (lf 8117450201319434911804) (lf 46732801155093)) (node (lf 103915728511117) (lf 9371783744745506291740) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 114358336749576) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074417) (lf 122055723565076) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143888236565) (lf 3473791) (lf 9445804931310846591046) (lf 18143888236565)) (node (lf 11363716797751741415444) (lf 9150611973642008690728) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 69825498701855) (lf 8781370831999322030092) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389615675) (lf 127553684439066) (lf 8389615675) (lf 8389615675))) (node (node (lf 7010483411371519295630) (lf 117659287601196) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33538661785629) (lf 9298023806540972556346) (lf 33538661785629) (lf 33538661785629)) (node (lf 125909316706469) (lf 8781650055176219508748) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889525313) (lf 7231916400593078714404) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13355786375) (lf 3309873) (lf 1900648) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 7822203197156533583896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 8191047997842755108872) (lf 680003) (lf 680003)) (node (lf 132507057823917) (lf 87970862596116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230220957885309074) (lf 3490145) (lf 8560280145480326545468) (lf 7822230220957885309074)) (node (lf 61026184060943) (lf 9371954881531346681884) (lf 61026184060943) (lf 61026184060943)) (node (lf 134705007206597) (lf 8560289124092278980616) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445818464106941382832) (lf 8117288053041151606810) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 33537050976269) (lf 125354526933016) (lf 127558113624156) (lf 33537050976269)) (node (lf 1564839) (lf 8264952087519248678956) (lf 1564839) (lf 1564839)) (node (lf 70925010329633) (lf 120955675049996) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768237) (lf 120957017227296) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10625756967207516209176) (lf 138550143057966) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472861) (lf 9298167925027583557696) (lf 139101174472861) (lf 139101174472861)) (node (lf 9003074085041038983332) (lf 8781343811501069385742) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304224751841) (lf 107763145932836) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 122891) (lf 3326269) (lf 8707709976285125509168) (lf 122891)) (node (lf 128104984289447) (lf 8412471988117571960860) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047012421) (lf 114358336749576) (lf 7047012421) (lf 7047012421)) (node (lf 13503584177088541573222) (lf 122055723565076) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1253401) (lf 3162479) (lf 122058944790596) (lf 1253401)) (node (lf 26941189365801) (lf 6420241643651337650206) (lf 26941189365801) (lf 26941189365801)) (node (lf 999917328870719638) (lf 81373255860236) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131109) (lf 122056126218266) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521223348365) (lf 138548935098396) (lf 8781695135152958406748) (lf 88521223348365)) (node (lf 16711622837) (lf 8855401020266358947884) (lf 16711622837) (lf 16711622837)) (node (lf 141302345375905) (lf 8560136003903971360780) (lf 141302345375905) (lf 141302345375905)) (node (lf 9335178535360133824700) (lf 8191237162221244547104) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15235063971) (lf 126456320278586) (lf 15235063971) (lf 15235063971)) (node (lf 4228243487) (lf 9298276022413756923988) (lf 4228243487) (lf 4228243487)) (node (lf 7047274597) (lf 120955809267726) (lf 7047274597) (lf 7047274597)) (node (lf 3383707) (lf 130852890460196) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p30878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ea980c7150efd4b4e14a836490e30d5c4458870a4571fc496987f2906724a441948cba456232a97fc63b0c7216442fb472d8e5a1fd276cced91a5e345c0a28d7c9db33b640a0815b1e293b667bb814f1db14bf61578d54900f24a440352fb809a11b297cc42921b9431e85f8751218d233e467890311254bde0328022a5eb4bd46da81511a414bd60a681651e8d2d3e3ab8656966f2d3c59b87ad16a54bce2658ec4a5e3473418a52ef80b23b7e01e80709a3f4b3c2974d119a2205640a1815d1a3d344676f816502a2344276fcd39029a3b7a976c75520d54bae50c8a0d0f5a2852974c84303ad4b9e211831491d7247c475486191022182972c4bf0df1244e48986eaa5c7007c11e52e1803e08e296fc7eb152d21ee8d2887aa52f03bc94b52dd8a364b6e96188ae91eb23d449488ae903f24a440f49179016077e42181de9043245c41048c1923e2302418c831124e20fa96cc059007601d2422c881108922e621181da905320a445c52d7814e030a96ac03f022e0a2403d52d38e1a1dfa968c40f259f1d241ce52cd8076023a965c5570a394b2619c821ca58f044403952c585a627126cdc2ad0556366a407c881101d210e4818842a57f4afc43552c39252232a435c86b06ad4b0647592bf923e24f23bcc7170ef14af60ae851ca577011c2e5846ca57302c409a52b7830e023a95ac027010d4ace42f88b2a56306240fd4837920620da957c26923a14ab615792aba546021a954c2b906594a9e3ab82b702ca195c8d08088a54b10f42258364a547468432b52a1a2ba158c7c7529f8e9e195a42fc8d910bd025600c8094a53b0a5408a8076a537012c270846aa53301f4017815301094a5e03a8073070e047294ac02f01164a4e8d0865491f7236447d5291809a11ba947c0f709f11e6e208879aa51b0f4c3a48778879f0f3c1a583490736012411180b100454a2e39d87a50cf21e1a944c0d1250f0df41a548118312060427448019022249c40041c986ba0d640e452858ae214ba455c8ab092d4a0e40788811169200e48b8802a47f1bb43994937a47e24da940c81324ff24a447a527da44a0cf293dc38b238149e620587d908ad49de288909ea4eb049c1c7527386ba0d640df5271910649be49c8936a4db0e24398526b8a0e06b40965269a4c2021a447c929111d499e0969265a34a2012931c4bf09f549864078881112d497e469892711592226444888b126921ce49c8872a4bb11f4844525b84a617ca92cc71507020f641168348a4af0c8417a45b58b6a1be292ac0eb096e13c20e2c1c50679494e1c49220a4a318bc398524f849e0bea926c6f50ef5492e2e4823ea493059474b524782c6347a922c7470f2d490e48d8d35925e22e2699cd331a6211f469a5237a46e041a920c3d906f21c641a5523f9272246291ac375246948f6918827290a7243c429523b9a56357c91cc1451a29221e443891d923e247291bc7fb124548d613992338e5248c6429890f12410716431891a838307041b081c4a45f0764916c807245724a442047778de61dda726ce4d029e3a52914c7190ef51ff63fe888892233d246db81411f3120b648f882c91db243c476482b8e260dfc3984829925e20aa3ffc7ff12221baa17bc2f71051489e2c885f2a44b2214431c92f10c51e6e3a5879a90d31ffc4348356a447221c428c91f10a1239e49c88e6a4431c34398490d921e243290fc71d069948761768364905f053c0a08e608ff71fec417521b9f52407415a8d52a4330adc80648bf8e7e0e3217bc939117d0bd617a835f05ed208e0c181fa8f03240c411477d8f021bb43be52178e920e7a90ac0f3097e13e2909c70f23b9484638a877f241f1bcc2eb520d8e2e1dfa8dac3f30862177e1ab91b51105176612b85950be1116637686f509d1048e2ec86ef0bbd046e091835d0235115622c835908a9482e1c487110e6948265f08c0d0f8a30425f1cbe3185a1ea46175207830613842965205830e480e023808ea4031c6c2ea51ff8fb647f6205879aa3f70e1c14f51f98242047c8fbc17f23e9034e06991f58086023a8f9c44908760d928f8c2c923df011404851ed91ee224648b8890a3d70e0414f91e986be114259ac043031a023a39bc3850e6d296e52d91db1669479e023846ca3cb011c04851df87121cda276d1df06c21e72273c4e70de213b28f1c6ed0dea13928f0c2bb0121215e49f890f10ad477e27c86f50f2d0a8612985f485370a6c1ad82a0a3bb0e2439a51db87161cda8ecc38b0e69475e12d91d58b2217c28e9c70f0e5d474601882a7010e473e18991cd900e24a442e51cb8b3e19528e4c80b238f240c467484d91b221328e2c49d093e0bea8e1c2df0135021e03e8086a3831c34399409b80fe026a8dfc03904d2168c10c51bd803e006c8ddc29300e922664938898a373007c00d8074a36f1a4432a51b5927221a28d9c28500e946c608181d8a35f015c04d51ad851a01d28d5c8052353249c40851a7821e0d928d2c9271061468e41989291025468647d88d910192126404891710910d561a98355085d467e28887070eb9237e47088dea33b094c1b24221844208bc011519b81e613ec2509192a3330e0c0f4811ca32f096c2fb4613a32e308c3098b42a32f17ec3008b48a32b094c2f8519381e613e28c8c29104fe0d928c7c369074610b28c6c58d0bc9) (ReplayFast.packedGroup 6 0x14b2a1bc043031a0232994c4e3265150b636380470586170ca165435873a04eaa19c0272863056c042542f830e4e9aa16c08d08de14a4336542b892e471c28c542982d606e495c54278b86466aa12c287057a0cdaa11c4d90df150862268336a83f206c45a541d8ed614aaa0dd2830109506632a9417a342021aa0ac50311414d76053935ca82700bc043541186260274a07d1a910b550362c98591004611ec250928ea817069c04e540989424852a03c37d02394ff62e182ce837b06f495c531d8e3a4ff2437d31d10dd5016154863d27b2500e47d886ea80300e42d48464a7ff015c04c53fd84660d229fdc2df01394b4609c92d102694fe60bd808ea7ef1d442b28520a7eb0dbc39253f3914a23223a5c0a7279510463a584110f314fc62078138a7df288c23a8a2ea7db0b0c04853eb897e13a29f4c1a70ab24f0a9f3c5bb0b9a1be29f2d1c7092d4f8e9ad93b927c3206c46853df8d024f764828818a52f4a5c03953db833e463a2cac2570b2a080a9ecc5a9236d4f5e01e84e123360374070871d022a0d229eac80f011546de31e91b6a5a70a0496953d3807e01648d9535b8ab24d6a9e8c177279f02c409c53cd844e008a9e5c1a10fef141c0964207840e1fda45ec8bd0dd520c641881d8a693140c0cf934902594f2608a930a814b029406253c7803e08fa9e2c87111894f0e9dc93c183b24efe4218816a77b018c1b253bb833e02629dcc1a701314ede207839ca76b015c0cf8141276702648d58084a76317448cd53af86fa04829d6c5c323cd4eae16493a9808a02329d3c2c301254e969309320a7471e0440553a18bda11ea41ac82110694e7e1538086a73b0b7c9ca539b8ed64702105c20b01914dde3899376a73304d409c852f036e4b3a47fc1ad11fd4e5e2e19318a71b4e348d75395835a02729c9c0b101b6087e10f8022a723036c38f80dca6af128c9ab538f8afa14ba9c6c813100e021a9c5c0db01ba1c7c1a453898e3a0d3a9c3c0a7028e22ea9c2c239047a173c1a553838d964e063b58668a6ff1d3c28c52c9898e118c96480dea6fb203c4554801a6662004035537b8bd61be29bcc1ff0bd717ac2cb537786fe1cca987c5d125f5038e987834a81bf038c00c80de8b5b23a446385aca6eb051c9a35373835a02629b8c80701154d3e020934ea6df0a3c03847678ece1be29b6c76b0cc94dae2e89318a6af017c020934f263211ac03a85bb0b8609f42f89356a6d30b0c8f25367900a022a9b2c04d0ba211ba9b1c7f50fe623b63a3879e8b8310443a5879e8b6b17042da47f991da1fe241bc837092d4d862cc8666a6bf1adc333535d8a0e22ac41c812ca6b7140428d51a7822e469a9acc80f01094d5e481847aa6ab1c5c3bd5353898e03129a8c6c70b86199a15dc0450576023299ac03726694d3e02f8072a69b029c0a5812ca69746a404c5349906e205c04c5347814e04b29a2c1b702724d0e1ce92cf0dea1bb42758530a6831d44353865a8c93192428f533f88d64cf638d85d6a67300d499c533ba346027a99cc21d01921664263846ea66f4c2c03853358caa47b49904827904e23f2999c05123854cc60b592b8a65f4c54236532d85260cd2995c1fd00454ca626e86f8928321e44a0532782c200bc0455325809611ba991c657092a147249cc16b1271174e2df85d30df14c862658464a63f043c14741138092044a98ec9050d014c46020929d80be01d2098c503014e04c294ac03f050a01c2935c4392621499e01380849dbf044476f519b80961384237518f80a202624a2c2af2569082e10587f69287014404d493981620372497c0870002026a496c74b08220e72494c2df235d249e0d688bb123f002c04c49158c7a0b7c341428f84fa0a3c1b2491380a220148d4809a921f01f494a4903897e466a47fc02f24cd239615692fc91c300f494e48bb810249aa417c147105d119622d846488ef117423b412b810204aa098c081026104be040812e825b0204096409d80fe027204fc07f013d026603f809891170fc48c7408580fa0212044c07d0111022e03e808a90f3222c43c485991162162435c91f10d5220648f88ba90ff220443f4839910220e2413c881104d206e440881a914324a4450401592520052423c929108d142647085089187238446148bd91c222f244fc8e1113d20f6470883c91c7243c47248d9925e244a469c92f1259231e49788e290eb24bc43a483b925e20ea42ac93910a922de46c894490fb236443e44bd920612f2454c903128521b6493886c8fef249c3fb48a7924e23fa452c92711a51bae48a86ea8a13231c28444bd916e12f224bc8a7092d228e45284969143228c24b486f9152125a436c8a1092d0d5e43783568ff321b41ab40158ff200523fbc7f700294c6e0b6808ea35f01fc8d75319808211b2945c40125154a3e261928ea4a30e2492852138c5e484a98bc4c70a59235e48188d6a4cf01f40a380a724ce022a089c36502260d0406d4471809a137c2e9847085d706d409a81f7003a02d421c844701460bac1b2490591b2241298ac5b70b8e1be2989c7850d05081e10380c2a61304449845311888e4c2a987c04904794c2e02d930aa61b10e41778334a61701741b2530981ba4c1e00e8070a60b061c9664fab856a3eaa03dc29300f301e400b807aa6071d5c28e424385160d9211dc2430036)) (q (ReplayFast.packedGroup 6 0x3b666888ed8a50f1c7c06b9286a31b092c33b918cab6b0dd4392472b86ea1874395557d87fa55f2ad9c931123a1c9aad8c2b520c1222637e861d0e4910be1b986fd074e1cfc21788890eb556be1bc95ad8e320d22ad5c7e1070a4702ad4c0d10239064e0688192ab4f0a1411e55a58e1a1cbaad1c6790f661d0ca2755a183de0cdaacfc4150f3956763d4959b8e761e22accd34b24cd565e469891aab2b1b0c3995593a83e4e52ac8c8490435563e0a6815f1ca5221e37e8886ab1b14c42cc84c708c9562e3b7852eab131d0c3c45587834e3cf2ac2c37b0e3a08b41a65583a02a0aac81255818912428aabfc48d214555f63a1853f0f1155de3899576aaf7014c02a886aaaf30dfc1a5557786fe1cd2abac37f0e260d22ab9d5731dba053c7c655738282056c79d55719e2605047ba556f82b23b72ab6c3af204955ae0a38efaaad31b2c3b68668aacf2144137556586863fdaab1c87307195586ab08de3034238c2ab0c1ad033e3e3aaafc7750cd1228e44888a2aabb1c448ec555ba3b6477c03c55599036236a1edc3db08a9555e04e940f0629555621287550f9d554e0ad8088aaa30c4c1b88314a187430c1558d90aa9f0a94973554d832254e2aa5c17b0119552615581650111551e19d89e8a73f00c49cf47738ee61be2aa2c267054e0c62aa1c17323e9550699982df2a7f503c1895539808a54e2a9ec563096554ee02282c5012154e6162808ca363055c8d855378bfa26baa9ac37d068d54ce13091d0aa5754ac04d52dba5b61472a98c6f50dda13aaa97c05303460262a96d39109ca0372971c01725c554ae40c89050d0554a631089aaaa4f16442f741f9833a03fc2a981f8aa4b0cec4f9552380760242a90c2df239e0222a8fc813100e516a958c441256154760db81f0aa3705ec9665519816a06cc09a551786f60d1aa8ac185011906f60ba81bcaa27060422283ecaa2309e40fe8238aa1f0a1419b550d8b9e16f437c550ba8be516aa84c5550965541e1b7833eaa0b1d5c31e92a2aa070df406b811eaa0309242c685e6a9ff1a3c25954fd927a1e229afc5c505924d7aa7dc2cb012553e6281814502594c0e0ae85590a024c0aa7bc8f50ca953d61578086a62f04f498b48cf919e1462a79c5c50cd94d6628e935911a1507638b84e8a77b499404246e58ade507226bd47d0111134626b86e509a14e8603193a080c301849de54f182f614b2a77c927100953b625385f69faf12647eb54eb8da618eaa74c14d124d539e5598ac107462ab2a72c04708dd538ea0f84b2a9c348cc13754df8c2a1ca2269c4b709a553761ce8138a9b70cec52b54d98282515aa6bc48b19a153561c18452a9a703cc27d54d186c20d6409054cf8e52231c48d53c7802e4f1a9dbc139276e04d2a66c021047d532e1d289e4a993010423748bb814e22eaa63c1ad231d53160af8084a9870ac404554c192ea118c4bc54bf9436118c51654bd830e024aa5dc7010e4d153e2a794b9882e1e72a5bc191011952d627d84a109f152c61bb80e710d53f2625889c09b0327bc50983a314012d7615b8b5c96e341dc15b902896cb0aac90c901c96b33f246c04b57a25a440c23e914695ff2bfc5ab853d16b11cb63b4872c96c706241f54b5d85623eea5adcb5b16e22d8c1d18b6c96b72d6c5b283ad16b92d6e1d383b916b54486a5891212967122c87354b1890212148794fd7a20644b42408cd081e3035c7eb40ed81e203b401154af8066021aa56c9a90c3a28eaa55c18929531dbc2994fc9855e3f22a53c8ad0965249e8d291a9124d5296134833b04394dc635c8668a0ff4e54a46881300064dc27ebc71f06993f267eb907f05623f227ebc2ab054e3f5a6c0d4a11b020a946a74dc381ea008a6a6cd4d0b52370a0e8c3f3060a091c0e851b5860a091c8da54a380ae027aa50c2af05520ab46a153f58e064fd2a4fc91d121552763058aeaa93721cc49546058c0a186c30f8b42a933053404454978092036aa4ac0af01b5524e2428ccea923029c0a4948ca91f0c54a0791aea91b4e54a45d1a311755226a44948b0c3e184459f548ba9122d2430c8c1ca913186c31086151679521e31e886ca90b1aa4259534b80a24d2c4025483855e1a4432b40a581fe0292a40c91f025951fe0b0945b28fb472428d547b8a022282a2ec80723525174042547981f203bc0395477806650c2a3ad1c70a4151ce01d93eca8e31e142a4546f832251b615f8092a8d7006404752a3a546022aa34c4410665519e0b88134a8cb1d5c28f534d8a064d32a31c8cf0a3d518641c88d0a6df044401e84390882111c9c5930b015e4dbaa2fd28309654d169a28134a8bb000404c545b805e05840425459829e515e01980848c9319242325455820604fc05380c5103b20748d493da83a30dc40e8523f8f3a1e5c1ac923ea8a71bfc391545188fa120465f523584b617c28ffc0690c4248d22a6c54d23fe1bd48c95223804609541b241d184e6488c218410981ce0744084544f88021e1aa26c017003e0902905d213241611ba8eec7f30fe21c348ee544b80621684a0c54498e061ca2a23c743071d511639d8786a8871ea41fb842e87c70f8c94448878f760dcc3938887085d4b2e28092caa88300c415a8086a87f1d3c334543d82f6024aa1dc86d11e6195a8f0c04523c14fc69f892b885d705c4175543982e2) (ReplayFast.packedGroup 6 0x5b6e0b88136a8cb132c2809464a53f11140b781f4815f02bc94f43cd880a0f3496756d9830614cab6bc0bf04395b560b0875125451a8e34886a322b14ef60a093bd27955b4e0ff8022ac33157c21481dc8d4f1a9cb0c53cb82824f2a29bc63d0d1e01f4043880d100a201c4829487115e19fc29b84b2a39f24dc3c34509a39e53d2054c0a9014e1422b68c1890a655b3e1538fecad9b0de41b25515808a5452b64c0b309c921be31e886e96af12945ab5461ad9251849a656cb8c7a1a02b64c5030996052c28d5515858a5452b63c2ad0eae196ab62c22901bd5b0e2638532ad834b4cb2956bf836a519ab5ec2d107d95aee94383e30a555ae6943834b0e3214cab20c03f022e590296bc14302060cec96b51eda3da1962b5bc74f0a655ad60ce95fcad6718f445054758fd61152375c40b0f39142628486ea912751d4449529f8162070a2d6d4370b5a0a8c94f459783fe165ab53c0452d4d5abe04096aead6318f432b53cf855a1d5c991c15d264516b60c6853082e705cc9e743418b1a16b42f24115822a0d02b57c503290d5ab631e8f64a6bb02049ae56ab8b523f12b54c1911fa15a9e162969aad4b158c85556a39042030ab50c69d22e95a7e01d92cd01225a760c882cead37062c046569982ea04e21e3c4250ea60f1ab4bc0ef06c90d061a09496a5cf0ab497340fd821a02bc07e569583425a32b49c15511715a46350868f21715a3e34e86af230d0a263a592cd02f63d0211cc03f051208e2b46c14311712d3e1568b4ea68f04fc9a356898a065a22a1dc63d0d2250ea43fc87f11f95a2e00880c8ad13051428d540588b65012b43c4290abe076a13dc0810a0654f4a4388ac848709ec12140b5816a04eab42c47d1b2d5a0e0bc82ce84730d0411c568191f61962b3fc1a10a0e151ab3ec0810a0e20dc3a5567ba4fe21729adc15726b559e60588175292d4d6e265935aacef0204b25567586860472b39c5a905521952b38c4a52cdf59bc81fd05508fe40fab37c4892cdb11f4895566b8812113a658d66b08fe1234658566ba24a120466254f7a9ee58eab34ccbf2ccf122cb305665891236b2b31cc7f2cc31224643565f82b2076ab2ec5652cb7109c0ed53cd846e4f32b2cc23b24820cdab2bca391476180c51e4f4b8066053c7a58f77a392022a7a5c503029e147278cc44107d93986730814d02ca3d2a730cf19029e438a72ece6102ca058472e4e619eee057c7305655897e1392b28d6511f79594e8d38078aca30ac481652ef82224bba7d1c2c118cb1dd43364c6398c61a646324f998aaa15847d14e639f320584731564f8582557ab26ccd30d323352b25c50710d932fe8a2848d197d5926661848d22a553ce36394f2ac8f140c2808f34825f141c0d0812eac8b016401e91baac87158c2ae906681eb03d407794969dab3d640a78ed4a2fb15742b3917cac830a24038563f816205d4024834301c158f602c92c6ac7715742595639836e018c0895637a8be0212b1ac71d069158ce37686f30bb558c64f6867513e94a163ba8189250958be2f186930f0a309ab16c785149d58ae1a1823aaa0b4a0ca9e44f581ee13d2a62c2b72a09529601a94a4a36b0dc48da5349828a4d229c9c04927250fae92283ea885f1eec21748ff8a0e23faa25c2b5289524563488914a54f01f495348898f6e222201bc0372989537e37f94dea933120ca49545580525152a12c2b729312d961d08b64a4330abc90c4fab856e3eaa25ec6c72849117e22f84bca64300dc99055c5881257128c6c5fb2319544601f9510ab3b0fdcace558987fa5622a80c6012a01541e3819506a95715f4a55544986de5122a23c3fd288d04c60a58130ab5f0f64ad756298fbe49eab13c04708d503c61be80f087c71c641f1526381e6498a928c70f24a158965298a190f762952b11c441066d46b601f91ac81c7038c11d562180be46cab0fc0ef038d58760b8852eac370794a33561988520c5217cc40705f1585e3ba95f8ac2b1a44340561380be4b1a33dc67b0a91584633c8548a4bf14042aa86730cf6542492f8548ac1f19cc04d552d8aae51c227ac0f309ea54b2b06c03d00e5547601e92c7022205ac98f926b2a3924e601e81111271569e01f95a6ab4301ec36982932b4212d2b05c1b7087207dab04c5910c4a46522b8c5710a594e9601993a528b5581e2b084b2ac0b132ca005603808e0232b00c103018557fe09e9202abfb05dc95c55fba746030a9ecc2a927b157e60be8530abef05bc1ca81b702654c7eafb8073263e01d2afbc05d00b6469c1478078abeb06e40b78134abe70b2c04855f18a0251fa68fc56d1a3d4b1e01e92c6a52b044494a51b3807e46caaf7c2df23a157b639986ef0e1e17dc31a55eb87161ccaaa9d53d2506554aaf4c0412375579e01e9308abcb029caf1c2df29195786ae08548abbf033401147ff80a24ee23aec7ff12561d723a5c13f0e955776164866aabb71c4439755d9a58649fc28d84950ca94bee2e592faabaf1174ae455d5809611b2ae9c5c308d95746020846aab9f010c04655cd8da612d2ae5c4bf09ed5726280886cab8f18f43458654a787069c9e155c583c65352ae1c4a1094e17baae0c3fd0e860e344a08786ab7f02c4099406380c64caaadec0f302390fae3ce879b08160faaaddc73f0eb956e6382873f0c961d6aadbc70b0679))) (q (q (ReplayFast.packedGroup 6 0x1a3434f96f119a6588489c53178dae59b43ca801f1faa1d448e58033262e0a14b1080790222505c2cf847f266a3a9aa0bd1711d8218f4b6a53178ea200cc66996fb0c7a5b54951814f189e50a462d51cb891a45c495a91a10d81007e63b857b003e1a2425a4fd59faa332cb109009a2be11fc8934fd5891a457a00fcc770dae15ec24c8c73007e0a148d992d500f2044400f859911ee472c32a48f7806623dc47e8891101e119498b808a803f007c11f92e305725aecb5c4c7398e63f5423f8cb29fab333c639c48d090244aa3cad66d0f2a1a3434f91708f2b59b463b8c73096a1b5c2bd8fd50ea21e5431e900927ab505c32d4fd59fee458c2d4863d0d1a598a639cc732cda1b5c34493d51fa95bee669942b19994f56b7d87950c7a5bc4897805f258e4f5499a8ec48f2b1d443ca56fb8ea2334ca0b86c09fab1a2436b966d18ee3f547fb85a922c65b8e31e9663a82e19527eac4992cc604f40c48fd5239718f4b78912e9fab00cc045880d11f64a8c8e586550ea616a47ea5663ac721d3ca0b865b0d8240262d4859f201131ceb3686d7091a598c8b88ffb0d124ad431e8c72adaf1e145fe566d98ee1b4c24e96638dae31dc25a857b0066021c40688fb20c6416ca0cc7510d814a4e251913098ef413cb71904f18ee122c244970120bd31de82790630dae00cc7d985a9283131ce2d492928daf1b5c23f848d2d623204b1090408daf0adc15a82a30dae417c81284410d7e0cdc1438fb28daf0adc36b8c7321a240a415b82ef21ba1b4c25a857b0aea436c869942b21a931ce15b86d708fa122c86b82b7056a3f4464c96d721911b5e22086d720be0ad415182ef0da6568425a8337066615ec2ba828705b2598c6388c7318ea50ac63b5663acda37aa36bc441056a0a8c17786452df61b5c7dc950f2cc65bec2459054adf75ac4b7d904f2e0311f482096d71901125e24b96f7a38e147a41bc07d0a0e20dc9c356d7850e00fc94e56c380be11ea20cc1b7083150ae3a8863d00fa116c2ab85012b9250ac47984632ca55ac615a8fb2acdb01447ff90011ff218f434687852a55594e31e868d0ca558e62bd852eac57057c86f5249a4923b2228cc5010a314f562d4859f1f714c2624a8518a4971d4481351bd8da60a1c8de803f2c4246b496a805d25fe4ddc9258732822702c408948978d1a18f444b521d83064c228eec57509693fce088807a912f1d4c0af92a28f2b00cc95546c18d1a5ac2324c15f0115105ea8c84168a1f0ae4b1544178306012499880b12c710bbe17788972cce105c15a850f091240fcb108ff28a1f599c4af805f23663fea20bc89705de1924244859f082e1b043449667006640fc8a4805f0c7a4b1c8d991cb1d623fcc47b9335121e143c4489141027a11949ea96c28c93105c360966712be017c8d99707228a00cc04391a12e11105e32484890b3e1134b339705207e3fcc02f92c71d62143cb36810f022e48748ee828f0f2a105c8a481f70c7a1a2cb7b521dacce167c7f9850f1d6219142308123089a0cdc19a9489243a47648a497010e1a18f434596f72ca5143e758803308b615f48a09703264e0584265850eacdb599c226803303f604f4251808b2292203431e868b11f6472a324c64508c2599cb8281230c920444b83966d0afa07ac4bc8ec102c2457ab36d6672e0a5c1c32284610246451451d84b114591926b33864912bf59b481f4649acce5c14b83807904c21914230812300be4b1cb85857d09ce257a287c6490a1d257e0198087101a257c50e8ffb1d822134b6b570bacce5c1c226803303f604f4251808b101a23ec8a297099e9645c2b83c5a91ff55c1601f828500ea5bf602f966eadef04f44874897912e0bbcb7b54178066505a9eac74f0ede196486888fd02be4f52b77d6ef03f5594eb298532adef599c65f521da61a4872b77c0ef03ed599e36a96f4aca755743fa489785de599a446c3b9136d0bbe226803301061b4417796fd05260cdc151888d2dee5bbc2d4965300f20444b80857d2e0a225444b88fb101e022c82b813d0c7a19643a7852eae0b1914a0084c729560b52b80c5a9054600cc22d91490c7a5c04b81d4012282132c75857018a1e4142b29c44d0da20a4c996930d05da594ab77d6f71fe5223622696fd0da20a4c19b82a3265a0b6417780331bfa021c4068805101223ec42691a91122026c006804f1f6616a4a00821b098e4b1cb718f4b2dde3b14a55833b21b5143e03e8895111a225c47d886d101e1964287808aadcb18f434786569e9718f4347865485df1b4414382ef0afa12d4b7e803f253a5b9482742ef850e1b4422680832dfa00fc996950f00f201d4b7a929d05460ae4088801d00ba0bbc17d840d08265b94868813b1e6206640fb90510aa61d5c7a54e2bae0238aa177c6d12dfa00fc226932d05de4c7ab80c47d1c415bf6b7e8c80adff0d6c17d48238222208aa62c16529895bf6b7b96fb8916413ab7cc5a90cb15bde36896f58afe12d299ac03302c2132c99a93270c93125440591c71012224432456f382fa14bab78c47f22e144fe89f847f23155bbe762932122c559e61a19678addb051c04254198d1e18f4a0c5367828e59dc9b356e7adce413ab75c2a7055e3ff2b74c05923595b9e25296e588fa4102b71c47d2dc3128c82056df8912417aa54c18f29515b7631e868b2395) (ReplayFast.packedGroup 6 0x9c03e863d02064a640a988051012201c41088af29fe5cf42478553226244ac89386d125f6253c7f39487056a4a8c487874f0e7a1c142ce852b01524d4aa82d50528655d8e3478e792532201c457963b22515d8600396aeaebf001c042575d891e36b28aad1510ab24552badc48f22015d5eb829757194a5d66b82913eaeaf129489057558d1e18f4270919b0b323d2c32982b70e9e40940c7853091635c14644450f850e172c28748a9915222c2b4dc0432d354d0e0bd93f9003204d409c840f26855d4eb828c86aea3123c7fd574fa6d240d2ba6c48519015d2e23e8c7cae93131cb135747884e1d4c36087cf115223e2b5cc37d2d715d16ba08485209d5c460d0874b0a0e5c4243fc15506760acc3a9887eae8715bc29587f109b21e4437c5741ae0a320245ec8bd099d5cfe2e1846898cb0b042e18c64ae7b159c34c84b2ae7702c4b4c57398eae4372b9bca4f0a9e2652b9ad7051949594e3a89652ae670afc0bc809290ff0bc443f865aae630acc6bb572f86ea09ba290c7570a414afe21092beac97141c0d0814100fa4ef40428013100a201c452964b115e1524338963aa98700c4a61467f8a7619fab96c5270cd15cae330852eae0b127cb8248db9072236ab94c56709655c16b9497050906413ab82d70520bd5ca62529040ae4f120c7f3572580160cec061572381e613f2b90c58918195c7e15b82b51f995c7681082b11f595c6e19d821aae3339a468180351a8939a6018802f1cd15c1602c95e92e0a40caac8c15f06765644045571791ea3d2ab4dc2bf2d3505fe0bf92ccae2b546c7765713a34e01eab88c83311aa1522425c4950a911e063c0884aae1f51cc6a3570daa6a01e2b85cd7f028634eab5fcb8b1636182c5c65531828e3c5276ac15b1da93b5e0ad8ed69d971a648bb4e999d32058476547798ef254c42964fb9ad7e3ee2926c6f1249939561588fb29c9b39340a681651ca95c261088ffaae0f1dd4b795705893e5b9ab81cb7112d545f63b796f28ee71d943b94fc99f922712824d049056a3eba8a6c56322f915962b2914cae03517c04347798a5a1de42974b5d9f562d7216ac2d506595bee23f9076ade3136c05980dc92e725ec4b987b31301139638d84e50dee176a20bc183082d480690086f709d52d765ae902aadc7132c8b04575837215d40fb56d586b6047a141c28304ee0d92a7cc1b7072a5b6a48fc19f123e53e2b5fc2b120513e8e872869921b90fb60c4844105821dd41f68fa32b0a588ab5dc36306b60472a75c6c70cca58a4a75566da1a60ac47fb54f3857a53ca712ce4109463892556c1711559596605b84eaac8b39d41588e6698cf31ec1588c66a9e71b1c14385c52cb253ca870c32f06b65912765c15f21c13a6674c81651d95598e0a78926ac8b0d6417d5621816205ac09c55ed85261b1c16096228ae3060c2b84f77806605947bb94e18eaa4b2aa38d3d12bfa103c7d192cf0cc951462028334a85712d42bc849d2bda4bfa90ec03d2439505e2b6852c9f3702c40b580da9daf053c76b4ee59f36053c77253d3833e53e21e8c3d101c13b9e36386669673053c7734b338a0e06b4a384b2996662ce43d98b2898cb1b1c63253c98eea19aa9bec1a727fd4bbe01e8075279201e2954c38b023949861988337080e47cca6a51cba1b6128c8644e4b82ea4ae26f4c573096932362518de88ebb02dc37c44bb89761d724afc55309691e0e3688443065d0bc63a98427079106d63c192eb0f5e1ed4519401f803e129424f895f003e0bc46468059014606d424f92c727a612ac019807d08b601ecb5891cb25de078c99692610d1218f4ae488f3100a195404593270b52053c725503f891211f42458cb885e3007c24f801f05e259c24afc95f207d0bc600f82f100fa116c64684a92c8a4f4c252849f237a5ac48e592610c7a572440293271cf611f47534c8d803e3234b33913e991b007c954849f191a122c82c5335889a1b449964f3382ca053479952a9803e127c954411382d6044a954d2a9003e4cd4252903ea66b4aa400f895f891212944af46c18ea61b0298bc37529c14aa600f849f2552007c977942b24c3007c25284ab24c14bbe25284a923794aa600f849f003e12ac00f92a92dd244fa954c01f2d6244fc8e5c01f00b212a4252829325de01d400c91bd239649868a4847d225d472e019845b0c7a472c8a08eb126ce5afc79851cb8066116c23e91271d4e5afc9b38f28a37b450c23e9128a27f129463b500ba29239c62458cd298ef514423088f7a24232ca3cac48b19990bbe22092a8803f31dc24e8e710f2a0bbc8bc801f0daf1a2c8b9401f85de1e54738900b22f21b5c019801f298a23dc86e82b9050a46cc03c92e30222166499a500ba2e6123466a48f7a0165b8a00fce710f2a31dc36b82ef22ca126489f863d003e402c2bd88f70ca9402e2d4859f201539c663b849d18ee1b4c25a85750f2a1b5c17791cb262e39c48de8cd49ce30bbc36b879518ee1b4c25a857523964c5c2bd846119aa01ec7f98293022e07ac273937d1ce23b1c9939261264139c62cc85a908c6192c31d8e7123820584566537da6fa4cd699a8e84a6fb16a42318e7102c22b2298bc07d08b645b48bc92b50a0218f49be51cb98ee1b4c25a857b0f2a0bbc8b24fd58b5219523cacc77093a59b436b8795003e3f543a891cb262e)) (q (ReplayFast.packedGroup 6 0x28148f091f708a6285c1d189f32f920d741b180f906921bbc6e144538122478419497c908a6127c6f481c0af93126c0e1445387420d741b180f908a6370c50b86ef07465f1e1a489f2a5db062c97657c586be0d6414b5755827a580ab8bc04b2ba5573e0a095ceac971574019964a8e8b521c3a255cf924e2014a6c549f88121142a4dd3872346531a462d71729fd152e2d497548a0b21c4436854b118a141427852ed8596573a261c4c3029e53ba2f4c6b50bd223ac485524ba93e1ad25d8c73f0eb62eb6a4d838e89ff1bcc37a84ff06c617da5c4c37b2b592e06307945296fb0dec1b248ed882a23b245fc3fb117d2c163d98c1296072c0c92590d896071d4c97643c187820ec45d641c58e0607149fa4b0196022df4581854317112c065c08b010a762c125c0c53d0a7e2e021d2c3a5077a0ed45d8560996ba35529a7c05f00824d3c03a92152c125b0a9bac04126e95f0e9dc941f2c755d5e020969180be01da815c26704da3fea74ac15b02a63a52418c1a110612d965b2902a9a9f1ebc6a7500d854e4032b30d7572cc11a8e35486a2ad1f1aa4b47503f8d525a42658d03f19613e662b18f98885f0fc4217462b870a18aa9f8c0b127e15de61fe97789cd300cc73440fd80b603f2444c3751111082e01a820a840f00d410352c980724b22be0d22d28ad5e3ebc78928af7f01fc8d4886d001e4ee2418c74b0aba04fc0818830ad971a3cb6557bd88ba521a815d219205550a6a148f10af77172c98c57b980be46b248fc8af123e22b2bdbc19f14d95ed6457850d29fd5ece8fb92cd2a464c6438d804100ea01cc11581eb2f5a12d4274862d0dee175abd8c2a904315ebe8db928112515eb625a865f23cd520e31e94828cb34c64020859908d619642639676af571a5cbd4c2df255d4aa602e805b00f24aa497f57a78dee1bbc27452e9a5d2205a1c1c1f303ee0e0c08f57a58d9e5bd2b67c2af2d9d5e8e0f78078a8fb132c0b0947d264d5e864e289c90c96270abcfc46313795e7634585e32d955e067829087035a381a3bbc7150eee1772b12c019003a01d2801c2a7055e400a5f4d78122052f8eb128be917c65e74bcf4be98f561ecc3d28be8af3b1f143d7979caf3f1eac3d18be4af3b1eec6184d4f8f461eb45ef489f913e248a6a6cd4f1a995e0615a82af1f7d5bb68818d6b05523512afccd4f220616846a24d4f8b3e168c6a74b8b971618245c6553faa7e026aa5cc69b2c594f5e2af8785132252e451b5375a632017ca069780a4cb00bc9ba92652dd948be0a9922f253105de02080b102ee13849eb818f831e57e2bcdc17b24055e660bd82c32c054e3e3b5938eaf2f1664a72546582c651929bfc4c726fd5e5615b979382be243abc8c2cb296d5e3e34e91a9115a54f248fc8332352247abc6d1a923855e2e37c84dd09895e2631e8691169d5e1e3489556af0b1a44973546d830a51b2bc1c5630d5254f445792c324fe4f3abc0d319267a5742a9cc69d0965022e013808aa7d705e4a9c43d1833e4ffa0c7c18f01620f449e8521d89c2487241ec71127d5059e19e8167107a219a315c7e70c561cc2a6ec61d27e94cae1c2870f0fd21cca531c1ef070656f2530c62b23a5043627380b1022a00fc9858a61021a4cac1b24a6189ce02c48f1967929b9296652c8a6307562982bbfcaf515e21eb456c4bebaefe2fac5ee87b318214036158900c97d71ec43e48beaaeff1f143e187ab17c1090602483430481345e6be8d010296345abbdd77b22ca15548a5577d836a28dabbdc5570ab645028b6d16d228615848ae56d586c65b527d1d0dd0d563e8a6e1c2031b860d92731d77b1cc634eabbdd77b1b6e054c764577b82ae056c68657798e860e329b8c76b26e1130e0a7808481ef130c07b80b8aeef1c443995775935a2694184899e825b20cc09649e789960cec4f35773857a0a1c2e2823aada31dd4b6854fb830a53eabb8c33b13dd5dbe23180c8aedb27ec4f483ad14695dae0b692ccaed3180c30e89aaaecf0bec1965469858251a2af8c5552be15d962e18664aec71abc9575761a81e0c42bafc5d105995c6e4f289f7075a285ab3fd40f25cd59de24a851eaa4b46aca2b545d915e51744565505807a0a4c03b54b3806a5c6a9dec2bf032d191e961807f0ac60514281953d1142191c28e527d833e463c8d488ad10264b0c028807f0ac6051428193492a7a1474009864711411d1645694fe815b1d5ca9240ab8a0e06842ae80272c964ef40a08013015a02ac93388051016201c8d288a52cee210c457812f2cfe15243a281db2c760fc43d98787090a24f446084f0996b0e8c93e888a98b327ec4f483a3141923de165808c8e0b029c9a441bdae8a1c1482784a52966365c347863d2e0a23dca82929b196a056c953953d192e22bc45681bd100e3164bb08084aa0b23dc34795052ec55d5615a9441234346847a548f7ae0a23daa59c4a5209e1c14ba28d970d1e18f4b82807d296632dcb1d88af100e49fcbb29755196a056cbaf947aaecb5c14a598c77194152ce347950529665d8e94d9042aeb7123c8af5661acc23292babc48b2eb55cc6b988d4499bf32a42448cdead33123c88940098012003ca435353907e0762951c0b107325a62290c15d0a41253e15b86c08e0b5d14b8284a519665d142529757209e365cb82976302363a9c34795050a6a) (ReplayFast.packedGroup 6 0x73e3be87a10bf2484492d826f0bf627fc4ec81cf149109be4fe89d71482073e44592712b4504063a3873917121df43d084af139a073c4fa83f3289e040449e849d093217e447582a1242227b48c689ea838b106c3be86d505fa0cd413780af038a27c213fc70d0e3227c2137c77d0f420da4137877f0e2a1c345018a3d04eb222c1d192252b6d09be3be87a10e7209bc1f8888b0746558c441426f815e280a07dc675020103ae050841b166a5a6c02193ed0efa1b543d09543242e478417e84af01761c84075833504de09d407d89a30c3a5374490891b121a218c35a95070cde08444fe92110e2a12643bf86f3232e18e213ac0bb242e09bc1b9827507e20fdc4f18a070e321d1c3bf42758efa1e8425781c51342187413a877f0df61bbc3928921121a1ad4337849b093223b48cb963084eb12bc37987390e8e27d424e84990202465c33a89ec84df1df43d08a0101f627bc0e2d5ad06b60d648e240fb86e603ea075c0a106e62cd4b4d804327da1df436a87a12a86485c8f082fd01762e240758a0101f627ba075d1e12d362e240508373166a010c9f6877d0f42550c90b82fd017603ac2fc860f242227f44f580fb8e0632d2075d1e12d362e2402180910636028459a93ed0efa1b543d09543242e0bf425780bb01f60dcc07581cf038a0e8c5038679139d073e4e6867913e903ae35a890b12122474937872527ea1b844e6944f13e90396639910081432cd4b4d804327da1df436a87a10122478417e84af01420c6c1928b8913a2284c4f280e5142a03ac9fa8921121a1ad433c8a1901f71f4c25a40eb8bf2183c9088a0e81cb1df4057c7df0969028659a969b00864fb43be86d52a86485c04891e1095e02bc050836706ea0dacad689f10fc22792057c77d0f420bf44d289ad13461f5418e87e11366267c4d783fd0e8619e408085f90c1e48444d440a1966a5a6c02193ed0efa1b543d09543242e023c8f082fd23ee12bc0728a1313ee0cd40758a150c3a073c48c892124de243405086b50fa61054337849b26c5028650987a1095e28643f983fd0e8615cc080867514221654ac480fb1416150c4c581c108260284057802281f74a3c011847901f613f20e7c61d29ba1c944f2870101b22822075ca130efa1e8425787d10fbe286424d8a0d2456127424f84990de607048cb898b142255f4303867501d5039659a969b00864fb43be86d50f42550c90b809123c247dc3ea831d0fca56bc3f084490936127424f81c101ca292c4cb8a5313ba28cc33c853f1c823d3c0cf8fa081cb126caa191f7093e070407289cf13b6261c4ea89cd13c255f449b94dc81cb0bf425780e5140e28044f186790c3a492ca6e40e5848e126caa191f7093e070417e84af07f203945188995149e55f449e891d296252ec4b080d3143d03961fc82470c3a03943a181a38cf204063c380eb8d6a039e486893e81cb18744cd89f529ba2464490886910a60394073827312ca019c09040cf8086024459a91f7019e29440d186d3149a040407587a10f860b9c51a410186e60dd450b8325136103ae0d186d3149a12642fc80cf14a2010c047954301225a6c17e91f7095e0c7c48c8921121a1ad43378101142e0c7419289df136206a413a8679048e28145238a5507f2102c43480e52f92266424d80eb0f3e13fc514410185fa12bc0d185f90da62934021808f019e294418f8921121a1ad449287fd10a62464048969b039e291c33b867513be295418d892d13622814124888b07e221a413989f3086204048ff41cf85fa12bc0d185f90da62934021808f019e294418f8921121a1ad433789250ffa1264aa180912d36478413f89df0636465c0d486ef140a222c1f889f3085a10c4068834912c60d640e7826e84ff106c3378a4d05fa0b6433c833514aa09fc148892d0bee2814377888b2f8d0c7e39293f50e0227cc06c8a2084eb092c33b827485cf126c2c242758d6a242c475891d0bca1b8c392426f88a626620d4c39b081a51420d1c0cf14a2010caa1809123ee127418f8a4d0936127c24c81c11332068c4d881a9048a09242fa8a468353010c048808f019e294424e831f149a126c24f84992a8647dc0e089990346370c4d841a38c360bf4257831b064a0a844ef8a17148e0ffc1b987c5049619dc13a40cf8086023c048969b27da47848fb957513e612740d180cf13620c9c18d9213149a277c51f91e7093218441508ffb148e19dc8c385a92231033e17e80cf0daa06a45308a3e83531864b8440cf84c202ec526861f093e12641378a3f02461c3c23585d723b21cd4067859300f20d741ad92f683474784b4d957513e6010caa18091166a0bf48fb84af017617e43698499149a12d424d849f038226640d18a3f0c5e188c4d88a4706d609240d489df063a285c1fa85850f421f5c52a867504eb1ad42f4890b08ea21ac51480e509f906a616c932b0669068e24f849b038226643698a4d0bf20bf413789b106360c9431489df142e291c1f98369049619dc8c688f110b221c417381a9034606bc770426f8e160dac108833f10ca214c13a826f00ce01a4122824712c6277ca6891c4a3ff03444b1431f8086024418f89df011e0c9c4d882470da6370e9f691e105fa18847fd8dc313e61c0c10891ff147e258c09180d308d5370e06c80d11442258c38091fe88a7550c02183a10736)))) (q (q (q (ReplayFast.packedGroup 6 0x2a7c3e98a78927f29dc5458a990fa7091c3e947478efa1d1c4858925924a431c86c49258eaa1d4c886490b95e62bdc3d58afa8e8f1df486e9111223a1d1c6ca48edaefe23b43de87a515bd23b657b87c315b90ffe7d3918119ce371c1ff85530ac612d48ad45ff86fa17fc1a448eb86fa0d244758285024123ae1be843b06964bbc9d747fd99621ff4876848521f1184e792910b02a24302057c5f92aee02ba303d60302723b62302c6130c0a18243108b408c07181c3eb8a810c062a0a3ebc61d2939181e5428af10c0e2bb2308c4090fad18062a8878b21a902be3088601015e23aa2f9c6090c422a02107c43929a102be05785f9041e16442f9837d0e3a0d2c06693cc8be70974b6685f30872017ca6848eb8c1254a2445c609156d083e07580af111623ac19486110c02083c94392e311da0354068823d03fa2424520890b03de1faca6a91b329a1242e51689fd0f5a17e43a1890b14fe2a9456383750c161c043938ae112321764937866f289d242e19491f321ba0ebc4e1490988165b32476c37d023e0df44758329015e569c0fe96cd08720472475c88b015e1804198820f046652b4308488b8c221804191825b1116187446ac60b1485222ebb489ac84b7101c12d96cc90d7181c52246138c0a308c3068b488c2303ac50186130c22271a3ebc139037d1f4620484392b7e3b62392ca850c1a2bb2308c6112ada25f235dc1ef0241184e30080af04660ca4a444611841e4a2438e8a3c8c0302bc14293af015e08b4195820f06fa10e48ce9656841f02bc10782770c0210e45be4601841e02bc2ffc285275d1656068919884eb09d42ca8cfb02a234222cac149248d09d60af8e4c841f186430a89ae81730d2c37880b8815f0df41a486ef2a6a034406a95af2aea58d42fc80eb250e02bcb6691f30816083c15182750b2a17c4a44846f0d760234b048b5d2bf221aa2cac5ff0b2a2f2c5708c171832306c1d787a321b917fe39290dd0bfe1804a9b45ff948a185c5a287a3168d0a7614e85ff0c3218545a1429d853a1656304860d167d0a7659d8621182d09d61be95352aea58d42fc832b04ea09feb2b85ff0c221854611420f86fa55d4b1a95350bf2083c1928275171617fc30a8b8e84eb0df414e806d04e9083e1be95752c6a083ca4442758b2a17ea107c329041e2e343108b1a841f18644ce40afaa6a0354068837d2c6a55d4066928701d656bc1a4831f04ae02bc194808d06be1bb4309820f04ea09fc2fe86170fa109fe5c98a9907662daa13ac32904ea07bcb6c844d21ba09fc86c86cd21a21f5c2b090d28faf2c6430b8b8484eb0ca42fc94d50fd61b2c29990d90b4209d47e98d4302b6191a107c7252c121aec10786cb29a9083e07f81ef2db2113486e87991116083c59b86170c0230a2107d0dd0bf2083c46a8d7b0bfa1f5cb3648d594b61e9c5a8420f8c02083c3eb8fd29117185457686011509220e5598abb0f5a2afa392c72507620f1453c861715751c9639283af150e185c57b4725979e18045934613815e0ca430981ef089a5afc392886b87360f141d78bcc8e4b5afc05790dd2c121aec3cc886b0e4a28e2435cc21183e1e9c60247258c1626a2309c0af065253543f586cb0a6604e430996091385184e688839b95ce2ad41d88a9284af095c42c40eb86fa10141cd8725069102be0578613183a03ac60b486586fa01842fd485984ba17ea3feccb119551fce28b851514351f4eb9786fd0fa51f5e28b851517e10d0633e83408fa32a0458e83c516890e6e202839d07361bb41be87d106951f4e918872286370dd418d47d1889e0a0c97781208e8f0adc3ab8a9a8737078c0f48747080a4ae41cd478b8f161f44568854315bd1f4629f853d15a91e2e5368a6b0a7629d23a3c37d080a0d2c392c6ed07391c3e38189770a2225d2381c97f1442144c51a46e1a1860ab41578d768d6b1d5c0b184cb1599191e5488a9b0a222a3a317d3cd2c69094664c90d1091642f2126c251049a17ee06a95de863f094418f45f590e65de22f4c045011d175e28392648ae714042aa829089ff067c493935288f312849a74453834e14042b18813115e235404e96112a7910c63a892ca885b46ac9dc44158e5e474c386866487ff50cc0ad891687e3067c9a480990026204c8d488ad0c8d0d9e0d393fa867f434419f8483091242ea19fd0c108fa4332193c22917110c7e1268022863719e43d584010e4a24dc3c54291899651fa10ed5611dba561c6ed4217805601aa002c21d000a085a050c29101420c6c3ab8b3520b50c6e02193ed20c1034e069962685235a6c812427f8b423f4213acf790b423d52137c6ed241d073e2c98202838b1b546f441a3adee23e2080c6ed0de6177207dcb13160e19e458a40eb8c0e2cfa067c1a7033e3d32057c0af019e2cf42fe8b40819f185c3058c14815f1874301860f16750286aa1804301222cd4b4d93ed23c20bf48fb80bb019e1df490b87a10daa028407580fb0efe1d1c0578a4b149e1f7c24d849f146228040e089950a7e55d486a83a313dd02be17e877d0f4203ec3bf86d5038a0c6c05740fb8e2a1c3413f8a03147a0da413a40af8efa1bcc3a38101015e12640e740af8e8e1ce437980fb093202ba07dc3f107e6273a057c7a1095e068c07d80af14a5068e14881a313ba09bc4ec429194a62924137c62924b5) (ReplayFast.packedGroup 6 0x14b2308cdab029a3cf2303c53d0a7e28aa300c4072d99070e0f184090385134620382592d9902e61be80cd01710d16bbd916c8643078c308427787622a4213ac7ad15f509463d18ade841f083c6918d7f02a236da107c20f205108f60ac814d1db504660fe823c81c709d40718e4d02c254c2071c2751a2d02be05782fd01d64a1c1be827706520c8c195811906924a2410280e306424ebc226937704a10c86102832b06460ca417e91b325c618ac128c321068a13442ff8251137a0ebc4fc45ff938e0ebc50144d1939e0ebc4da4345933a0ebc4d1433f848e4c5a190c96912ea25b44be8251848e5cbc1ba87012465083e0a681651e91038e08c827706fa0d241a580af01c6083c08890d70da6172c128420f81c60df408c834b019a0354075827706520d2494482bb065602bc943833f041e172c8688251253a42f423e90c8841f434415d8d7f0642083c8d996fd21810cfe19486d30d9a1b546bf95c516e256fc4b1896a86430aec6bf8c9d041e122c860420fa6ca4a6c303970281c70df408c827706520d2419580e303fa46e410796cc85db52fc810411984ee0cac19480af01d64a1c37887190e3a046447580d5019a03441a2846f011a0c840889705050601d4308840b0fa2017c17694d309a2180436685fe864309dc38e811911d6035419480d1011a4a1c23780cd015e03ac19086b5218235fc86f89172b8a078c30886d5094a0cfa48bd5bf1e2e053ca6046b5864209dc38e88eb01aa4a1c23786d304a10c8613b87190e261c7408c88eb01aa0ca4068808d250e11bc1a280cd065602bc07582ed0fa25b3409c832104ae18da190c2770e321c7408c88eb068a02bc07580d1250e03542378329011a1ad4176c32112d60bb43638fb91b1d23ae195832906fa54d497191b3023d1bbe74b8d7f02c2437a08cc71d04ee0cac194837d0dde54d48cc96b925c607bc8d981188ddf1c7494384690e261c64377827706560ca405780eb06fa0354068834527a22cd4335853303de1faca6a835f09a2258c35f86370bee4a7409044d192d60bb4b0483218736118c4c542eda2065c7cb984277815e03ac943837d06421bec38c87130e3a09dca9a80bb01aa034423782ed0a164f4429981ef166a23ac48b8af115922b8c579846309a234d448d87230f421e8ca6a840b15e9245e48b8965064a25ac4b883b112fd262e5478ab107622b324b2c50b017625a44ba94c112fa25fc444924309a1245e48b83250c76530486049178cda4364bd0864d12f123ae29981ef12c618ec14981208e8f1d1c50283af13911d1e1e283b313710c766a68d8e85db0c8438e928704ee54d406a846f01a21c4c057831d096a0bb421c936f0e8e1e66b30861321f11d1e8c8863a8d6b457c79f815121ad184eb308cbe85db0c7413b953501a2033406a83210e3a1c4c38c80af01d64a1c1be82ed08760ffe141812085db11bca6a8613064a18ec8fa94d50816106c07f87d111da446c17683fe8c27102c237866d011a184a18ec3210e3a4a1c13b953501aa11bc06887130e3203ac18e863b064a4644336808d081610ec309c7d129821d1a18ec1ef04ee54d41be831d014204842ffc1ef050610ec2c5431d84ee02bc7fd81ef0aa60c8438e92872a6a0354237841b01fe0c7488590c11b1e3e040b2891729850c7613b80af03de0c8438e92872a6a034406680eb06fa0484176d7050c2256fc4b194c085070a3c977427786421c7438980af250e0d1494885ff12ca466415d827703de26a213bc3210e261c741a2837d12ca17fc94380af13ca10e414182772c4a047a13bd28701d602bc19087190e261c741a285ff12ca27940f184392d9a0a0c22684b523320aec94886ed0266262c8d982ed04ee0c74336861311da1ad481c46138c2623ac00f8e9884ef46cc25a8331046209da176c4b50f320bb419882311341262e190871d068a1c4c94380af0bfe25944f284392d9a12d400b805d04b2262a4f2d19905764a444d4ce6312151ad676890dd23121ad48c045ffa50e4a4405780eb06fa25948cc96b9057607bc08c9705050a5894308813512c6242a190c37d069217fc1a58439019a03544d4831d06425b340fe8259279a08f24d4c5ff089a0df41a4834b26ee07bc25a81110872033406a80af250e262a4d0c2771211262e4b296cd04ef09dc03183310ffa08cc23745ff86fa17fc0904965850e18ec31c82331341150e51b8a230a862642475cc3d0916368a2ffc37d069617fc94d80eb27a24a241a480af250e0aec4b2896311d608cc485d4c1207123ae1be834b0bfe4a241a4928712ca242c94d8285131623aa4d2d6c3094617624c5c37d06920a141a580cd01aa1754b69833104b249824b2c37d13160a144b286391343096c198498b8e6656ac3f4853292cb0a1411992ef0c7610ec399490b86fa17fc485812092c7258cb858d2292c7258c78b81591dc5258e0a681411ef1242e1be8349057a5c1414283312366101c12c94d526e20bea475d1b92b4d17fe1be834b01aa0d2494388eb29aa101c2ff896512160af4198493f8b8a18ea485c0eb251253541be834b06920aec3e893770bfe102c06a80af250e24fc485896292cb11bc119833092c71d1c88d82330c75242e3be890b08d6249249fc0eb251253541be834b06920aec3e885ff06be4a1c930823329811f4e49f83b11576)) (q (ReplayFast.packedGroup 6 0x3440c9837d01ce4c7413a823104462ad45378ae9158e2b9456b853f0e7217d2111c23104ea181c068819300ca5b34204890901d64a1c1d8822311060f8c4cd825115b50ec637f870915950d264b8891712fa0ce62fa8980844708c494380eb12125b34032860701a2064c1be80e7263a09d429980af07620ce4111811106920b5c22a86fb0fda1b0c36486b9264a36b47c88f3f22e2457c8a291010ac6592c47543e38b2a2bea19cc60701a2064c94382750a66039c15180652d9a0df407f8339023a10f41f145958e4a2b742fa8af687c73d146d98ec722ca029c01795fb264d0ec630380d103264a1c29980652d9a0df4090843d0e1e4592111c2230bf6044402f84550fda08a40c9837d263a102413b83b10aa2459c36182d287634a1ca6997230dee129c99285f70c6e242a13bc5352e461e2a118c27506fa039c98e860701a2064c03296cd0812242494387132aea08c41148733254a1f9cabb8121253a0ec4b91878b04ed0ec6204855129a61bdca76863484ef4a4425a91bd21fd09d6073860701a2064c03296cd0c02242405780eb03de259422a87a10fd225b41be928707de4c7413a827715d22b1c5718ae525161ce41f1427784ee25ea19fc73f048e0dd4ada891910e649bc434959b03560e4a13bc37d07de4c7413a8981251624f448e945312f909d655e8afb15562b9c5798af70e8619e43c3893d123a514a073c60701a2064c03296cd0812180448480af01d609d42cc833f0e560ec413b81ef12ca115433687a101ce2a6c579864d2039039e073865116ca35ca073ca9d152e19e4945864b01ce1aca13bd28713161c242cc853304ee49dc1be8abd15f61c9454d85f515ee1c4c6a9901b16ca565433643b181d61804032860701a2064c057890904ea0cfc39592871316165415583030762259429982771abe14444bf45f58f5a1ad21d8caf307622ae22cac0650c0e03440c9896a867f1664943833f0b2a2a6c5478a9d151a2a6439f87a321ba17d4495919f2b7224da2cac7890cda18ac2ca4789a0fa4bf486c462b8d8640a22cad0dd073725fc4c087a312f90cfe83e859906fa1c4c4b592fd21b219b43f3873284eb181c068819300ca180448480af01d609d483e833f0e2655d42ca822d0c560e6c5458a77060e2a5a2cacaa515260c0c17f902915c618c453f433fa0fa4a1c1be89792c6a08b419f839ba5fa43642e29028867f2a6c5478a9d151a2a6453b87070f4617d448c95b484eb181c068819300ca5b3448480eb250e0df41cd898b0e3a0d2c19f81ef087a5b6413b93770b2a26a413a9064867f03ac1be9635045a4a1c032860701a2064c4c580af08aa0cfc3f48277250e14cc4bf851120b50cfe0578455040a4a1c07580650c0e03440c9898b2d9a10241f7860112121ce419f459595762bdc1d88a98867f1e8439585950f122bdc543833f15351e263d087d30f12299454e8a770a7e0c1c49bd2df15211e261d882ff14f11cae54f8aab07622a2a2cac5950e562a7c1d88aaa8e731c043838af68e5716543958abb07622bda395c723067e246453c8a8924de56222caca9b153a2a64acd83e3926e1c8a0c9c1e9032503462ca80d0867f0bfc19f40d181a20f8c0f78b352d710f8e0688b35280d0c6e1ba94ba81a30194b66840907de180448480eb250e0df4068871907c656b410293ab0efa1dfc3d087e50fc21f8c39c89e50f121cac18d8a6915422b3c5658ac914f655f41238375060e1874ab3893c8f132b7c5518ac515b62b6453e87010cf2473c3c449e586fa56b402283e3064e02323c4c61d2b690c6e06883e306fa56b49d5877d0fc61f843f296cd00ca1024300890906351cae5338abf15762ae429f8789127a24745c0872b156a08b453c431b86fa56b41f18045011a4c74193897d0e0225b44c0891712f625a44bc860f063503460328909015e034422a81e9250e25d422a81e903de25fc9bb8977135314448b2899b8f721e9c57c40d18c0e4a9406891f513352686167808c8e4b2b74539853f15f509de559827715b917ce2f987248c3325a4310861915c9266e1be92a5023903460688196931f271c30a89c2931b28fc30a8a508c0f0df430381e92b51259e2ac85551ed125960f79474922f25dc4b3853f130123ae56d8ab315be1ad639189372b11181e07596cd081204da032d6cd081203ac1be813d00ca07bc30395bf0239181e03281ef11d65b3409e92cd29a1019609e96cd081203ac03286072b7e1ad4475c8eb122e050c0a68d2a922f55bc68a48ebaae235523f9d6431f191d1e3a385130a2a2fca3a3cbef0a2e301a35ac607027a47d2303d40700cb04f4b66840901d6019409b813d2d7254d42f480e28a8704f43f9870285db41f4746815f1add019607589092d9a102421e86b526ee044409e95bf250e181c254855100ca150c176874724521bd425084fa8e8f04f45028703024e3cea176c51505da0ecc50186f18f724592176c51521ba3c543dc8127140501962a880cd01aa4a1c1be84a100ca534c011862f0de21bd499283490ef6088c3a382ec8c0f04f4adf860723ee23aa303c53b23261bc437a877b0c0e27ec50d8991146a049c28b83b31e29181e2a1853f140e295409383b31e25150e4c689971336144c3d691648a77150c303899b0a76263a475d2f521a91f4686e90d50ab6434235ac13d250e) (ReplayFast.packedGroup 6 0x16c4195872906ea26c210fc21f25224212111c1ef131e271c4e189c9137a1bfc23182230f461edc4e589c50a9a49e44df832b096e267426783751a6a246c39442238446271a073c59500ca0f541eb83cb07b20e840738513131e271c4e189c913821ee4111c2230a75039e03283d707b209340734223ab2e514a10fc5431f8d078e14282ec81cf0e3c1a880e708de40d2073c065079603441c7835120d60ad415780e70b2a0f5c1ec837d0032035409981e30bea3c84221821f044644420f1d291023a11047e340e786a216541c780d100ca0f5c1e583d907420df40f1840901ce443412c846e81cf0ad430080e712f11806328864d131a29445108a4d0dfe16c439194df0f420dd422b832b136116c6490891b11c634d42d886e9099d039e5168a3d143a27f40738a3e86a3165403283d707960f641d094bf298210f42fd8651147a28744fe80e78f721bf439f80e7126224ac48e887329760d441c645fb871e034483545f78ca241aa2fad10d055e42122cac71300ca0df4abb8733088a10dc08e81212d9a0a04977457187aa0f5c046838f1b5114567da82b520d502be3a380ae8a27191c28a8513170d145628b851516e515ae4e489c7049a1bc44e04543a006150a0e6cf8d138225ac0e689848a8736e41548d488a27144c5bc453b939226e44e386fd2b75144612b96cc889f18ec8ce8632887b28842318a3e87f70f5c298433f936a27244dc89c7130a272c4ce86fd0f460cfa0dfc409037e5c1422b41fd851e0df40fe43e3807652da1c7c06507b20f5c1c781ef069214c21d9d6eb24350806b66930b0402008a1d8c1ef275d0e3e03283d707b214cca81806507ae0f6429980f107aa00fc1c7827984f204621c7c06504ba01941eb83d9069214ca101c343040617ea1a4c37d01ae047219cc1ad28c10bb601f92e300e909d614692e32359097621a91a684b3035408e425192223cfc0a2814f1a7509362a1870e8463132c7294223844608c409389770f7225fa118ca050f7227ea111c9910f72266210fc97d1406049c4cb41fda5de04720c9cf971b6a05047a340eb868a14ec4bb854322b9034603283d907aa19aa05cc1ef0fd6115a057cae7158e144456b406586fa0194057824d2a6a09e408f40af86fa02bc03280eb250e02e406887192b5a490406a80cd06be113c08881e303d207f422887e30fc21f540f7802300c209740c9821f0aa213ec2b886f50efe4d9424d893f0c0a1ff210fd5bf23ea184486a41938a6a5c8c29d40d181720df4057806506be113c0f481e303de114407592870a66034438995750fce0d2cadf8193043e08c42a18222846307f412c85fa8447088c1d98f15024e261c4c183071329088e4d18a01060e273a10fc0af2029064e1be80af00ca0d7c22780eb03c607a40f792870a6602e4502821f0e06064a10fc37d015e01941af80d10e260d2caba81fd08a21f9c10f89b08327064c0938998843f033406a8a4d00460c1c26889de81a30df4057806506be113c0f481ef250e14cc07580d1043e28140758a03017203ac4d1837d015e01941af844f03de03ac4fd80eb015e0df4032835f08a2113c0e581e30a2e262438387a10636246448d892311ce234c46f856b0ad214fc84f837d015e01941af84510f4209140758a070fb2280430e86a9060e1a743ac89cf0dce096c2f289fe843f03441be80af00ca0d7c22780b908a21e840f1821f0a2e1c1c1d9873f01ce24c4495891d10e6089c11180af06fa01941af844f03c6265a113c3fb24e9088e18d94bb06a20e3c0938982843f0df4057806506be113c0f78a3506fa02bc032835f089e078c4cc80b901a2049c07580af06fa01941af844f03c607a40f792870a66144c09b8efc83273c2cadf813328d60bb2068d28714420df4057806506be113c0f481ef250e14cc50d80b906fa02bc032835f08a21e8422781e903c603ac943851501a22c345e383fb024e0ecc39f838f1e2a21e4adf893506961bec07340d1817214541be80af00ca0d7c22887a1089e078c07592870dfa03441ba81930c2e182c10f95b301cd087e943837d17822f0c38e82570695064e3d085150dfa56d448d88d313f2039e1d995ba81a32bf459283fb024e0ecc39f8bad2b7502e61be80af00ca0d7c22781e9250e25d41be80af00ca0d7c22781e903de4a1c073874f0a66034405c84510f42078c0e580eb0e72064c3ec897712fa1444391891b1246234c46f856b12e225ec39f87590d52427a0c9c97712fa1d3c39c825081cf034405c80af00ca03ac1be835f089e078c22881e903de4a1c4bf87d512ee09d41a440d186fa02bc032835f08a2113c0f487132aea1f9c1a581fd01aa0444abb80d110ca18d4b7a931d0b8a172c046912118ee323c370896a81a307f442c40b98bf255dc05c837d015e01941af844f03d2186205cc5f906fa02bc032835f089e07a438e9635044e0d2cabb85fb04ba17ca032c0e70bf255dc0738607017202bc032806d8bf20df414c91fb00de01b410f406581ce181c068819300ca25f4310896881cf0df407387190462088c30380d103260194943827592ea1c044be42318fc21cca051c0590145088e05780e70462088c30380d103260194b668409121203ac4bb8251922e0ce44b8423183de1f9422a422380ca181c068819312f9039e94380eb12125b3420480650c0e))) (q (q (ReplayFast.packedGroup 6 0x47403283d907aa2e541be80d5019a095c18f80d118562d4c3438bab0cee0c3480f40fb844e01b413c87db0fd6019421b87a107420ff43a180fb1232093c3c3893b10ea511c0a2814f05e607bc1be811d024201941a180cd01aa1f6c3f5843703de02bc38e83d507ae0df4100821f01a21a1c69f42f380ca10dc0f7837d071d093e2ca806507b219e433a824f06362ea412d8c28849f01941ec837d148e096c8ce8b2281f721cc93780fa844f01b413c87db0fd61e840f783490b2a01941e583d907420bcc127891910e649bc1138517186203ec5e8422797fa2f143a194472b12089c092853503862c2a179cc2d0a2e2fe2127c06d04f21f6c3f58065086e1e840f7834907960f641d0837d0356093c179825b071a145c1a88bf4871b1fac0d587a1184a0d46304872285e70d4428b8b4b174a30c45e8919d05e630921a8cb2d17362ff45e2919d17ea0bce33e95c0849f01941ec81ef06921fac0d587a106a106ae38086fd17f501b63ed87eb00ca10dc3d081ef069216541ea83d707960f641d0837d07f20e4457a806d154e570433e838f15d501b603283a107ae1e8422184370fd60df41ec83cb07aa16540f783490fb60fe41c88af115ea2bcc39f81ab12321bf4057825b05e62a0cac2824f019a01b439142f38fae56d20d5c3fd10e649bc1c694472b121e1c55381250a6a19bc0e182f314e2091412781ab15060dd4434439186fa01941d083d907960f5c1ea859503de0d243d084370fd61f6c1fc839115322a6c54e86fd0e7e0ff41fd891924de1e1c94586751516096c54a43fb87f62a621c8c39106fa01941d083d907960f5c1ea859503de0d243d084370fd61f6c1fc843d15ee2b3457d8739089e24641fd444f8e860ff4439926f071a1e1c555867504b62bba21ec73f0c9e1d6c39c86fd15950e461be806507420f641e583d707aa16540f783490f4210dc3f587db07f224c44958933123a21cc486839104c210f4267873f11120e34554825b0c06113a267c0650f4207bc1a4859507ae0f6457b831b1599113e18688890c9e2bb457c86750d6510f654c888915350e46495926f06fa01941d083d907960f5c1ea859503de0d243d084370fd61f6c1fc8391150e2bec8ce83fd0e861e1c33a8aee872324ac439837d00ca0e841ec83cb07ae0f542ca81ef06921e8421b87eb0fb60fe41c8892b24de0df403283a107b20f2c1eb83d50b2a07bc1a487a1086e1fac3ed83f9233a10f45768af907fa19d4a22443d9262247437e83fb8c361c8a1fcca8d15722af455f8ab11576193c39d87390eb624c448e888914f24674445872287235de4544438d87f20e321c7c51102390b96186861d06ea0c6c48c892110aa214c1728b9704b62f3c124827300ce1aea172c30d0cf2091c20082e481f701941ec83a107fa1d0c11394472b121e1c0928535038603ec589825b0cea2c421a8c6212b690c763a1887324de089ca23958906a22c3a13cc27900ca110c0f783d507ae0df408e812106860c740fe827486a3049429a81c284f307bc1be811d00ca10dc057871d07aa0f5c1be80d5019a0d0c13c821f04021aea13cc279063b07bc1a4806507b20fea176c46b0bb509e603283d507ae0f2c0f78da92e7655cc4b542759abe405c1538fb484473b5c91c8d32843f4bb4b0185dc81cf14d48fe8b0081af14546af40d1880e134491140af815e540c03283d5015e03c406b837d01a2097408e40d1807e09e205cc1452f6d02be10f80d500ca0f541eb808d04ea11bc1a180e701a20f6405780b9044607bc12642239a7a34c42d48d28817303440738065043e0d0c06a846f07aa0f5c04680af04ea0f641be81cb049a088c22184370fd21fac05c96cd02420c74977825304fd088e1be806507b20f2c1eb83d501a2039c10f834301aa11bc13a808d015e072cb9d822308660ffa111c2231a8a34646c88d951ad6051415487511535088ea6081451a4a16a468940af80ca0f641eb8275015e07bc10f80d507aa02341a180cd01ce0e3c1e5837d0b2a048411183212b7e34dc68e814514de067c6794275843e035403280e70ae1087e1be811d00ca0f5c1ec81ef049a0194220821f01ce0e3c13a8d5f2a2a077a13ac06501ce0e3c1ea83d7012609d42348d8a84eb5e7c4e1421f871e0344032940703de0f5c1ec824d20d507f601d808c83bf405c1548fb481cf0df407381ef024201941ec83d707aa087c17680e703de154c2ca80d1083603fca6481fd06a2077c13a839112fe25e44be94c10ca2185488b439182b6058472d82af1cc9077e73481df02b6058472c82b51cc9077e4bf897929820214328880b03be3e0a1a8d4c900ca0f641eb83d5043e0bb407381ef0b2a0e3c06883cb06fa0354066834304460c84adf835112fe25e4a60865122050d460ad8ed5056a3b92176c9c912d6145c4de41fd83de019421981fc84475c1402c8075044610dc3f5844f04b30c7c14c4223893e162a05cc0b9089d087e07381ef0b2a0e3c03283d507ae0f2c1ec83a106fa088c10f8979147a28744fe8a3f0dfa1cfc2fd82b504b2298c4178a25072221dc44084d302a63d7a12cc38f2aca019210fc37d00ca0e841ec83cb07aa16540738223071e034410f85f714a1087e37f837d00ca0e841ec83cb07aa1654073822301060e3c06885fb055e0ad4328864d087a2884526821f0c2a) (ReplayFast.packedGroup 6 0x22141aa81048b63589c2d7d7a726791656331930087c314a4906432787c20c9a2c9cf1f1e5211f479845919c56386a2c5c91b289115c61c297768ad7042c036454da4e659aa2a1c5d10ccd14ee0ab815d1a0114ce15f95228a2f00c4158808688a7140403f856308a651ec3398671013a55642a44515923e12ca289c5610879144699982df27bd1436361875f0cc913c62d786e30b6513be16f903a815f1584057934089a7564ca8444d18eda0d0c1639512899f302460587bb17b5115e2be86d10fe90fa62be958a872f0e5c1f4444fa8be4e7a221c55b087b53d49419484886f010498c846b0b6e13643b9852e84a3131c1284433a35218f4436800f2385104e36284b488171dd43b786d8881353d48d591c287ff304460987bb17c10ff61ae8359038d063e02584e1031d0fee159833b006a3d2c41380c887f30de41c0823e87ef1254329435f82f20afcb01429f86be0d6414f43f389b211a21ecc3f3110d0f5e21282a506290f563c293130d0a12542f0854509de5b0a1e5c4cb0a362334448936126410ece961943f0a390ec635f8293261a095a190c63d06410e4615791b711e623f48d4880f23860004a7a438f8aaa542a1c6c2a920f9085e1548267067d07e60fc821686fb522ca63412d825a204a1bac69704da55021b4c2df0f0a1a121a8c50d29050d2632185e6867f1a44aa0400985be1aa447988fd11f6002445388611166245418a87b529fd0476132800506d20c62076c0ed02390cae8f293bd24050c8e3698293255257a2190c68b28950c7e03f886c863b0e14398431b88265a5a17bc7112bd50bce3899578820f03a408340bf81d212dc05f84f105ee041a176c4bf29690b9e922866885cb1a64b03427da75617449b285292bb909e6149929c84ef131cbcb4273a3ca5a74901425f832209763ba852e84b717e433787a10d261e149228c270c121834617926d1699095e12b805d00b65b0212bc07300ea0a048d342518b32035a126c63d115508de280855526b1089e3c2971084475d24a2a42038b323d2a100c913256907f616f953e839b015ca9f41c391f63d2a004c8f3114e23f443091a905be24548e1809d062a55441fb80090a8255ec3a094fc837f46a416f89152386027418a95510e760fdc00485412af653f20c9c45d2875048e02b978c82430614901411f831207da07dc185059d03564f983a3140902be47a9484811b203406b88fb098e5adc32d406d81f60df40908065815e01941ea83d706fa01b4a8a808d01aa487a036c065088a11040c980fb00da16541ea83d707b20df4a81811f0686048c2b5419381f601b403283d707b2540c29940fb815e0df407d8111243e08dcac2806504ba052e02e807481f701941be967500dd03ae46a8a4a81cf039c542861f15e1039e310861b150503367b789671ed901be032806f086e0df498580af06fa487c03283cb2e760df4057921f019a0354011859301e201b4032806f2952039c22183d507ae0f2c1ec820304aa03ac05184a9038503ae190824d04ea0732073c06507aa0f5c0fe406f80ca0df4b3a806e81af00cc934846480df02bc38e837d243e03c406a80d705da01941e583d5015e0df407580fb01ae0f5c90f8201019a0354078806f00da16541ec86f70de616442c9973b037e052c20584330046017ca69855101ce17cc13b907081cf14cc09180e682975b34985825e81af01bc8dc837d00ca0f2c1eb80af243e033407580d507b20f542ca806d00de03c407d814b08ae5cec20483ef24f214cc046802300be035c091896a81af17e41ec83d507960cfc1eb83d90a66035c13a85c30d8a088a073c5330a26039c0c94123849a09d2075c06507960f5c1be80af243e03341ec83d50e3a1654036806f01e2035407584330506487a075c53308ae0d7c204840b2b7e03ac100812300be489c302825111da09348c0412386be09e2075c6390b2219a4113406f815e1c7403283d507b20df4116806f04b603c412b846b02460a4c22b80eb0cd21772075c40900ca0f5c1ec806d01e214cc48484b50dee52d42a880ea824719a4091406d80ca0f5c1ec81ef069201b41394279839e008a139c53105ce162a12dc35f04fa115a12bc32b0c5a115c1af8298849f291c23a8a28848b0ecc6ae422788d617720a5c4330295035e06b8ed72475087e3d189b28403580c976812282970ffc08e40fb880e0c8c22b40d18f46272a036c20104f201b40688517044e1f6c032843708861e840f783490b2a0f541e583a12d9a09141d88067043e193c127814b01f62c945e3888906ea187491e40fb84ae1bf460080fb288e2fdc43a825b12764a2c5ce42578e7e1d6c5d8893107fa247460088891661052e0a2814f029634b47b892ed1cb5093e186830316622c94590825b2b8219d4595421f962e2dec5bb8b6711120dd430e873b0dfa0ff448c8921123649bc42988d30f0e09cc348875a81f70ff433a944712825112068c065086e07bc1a480af07b2034410f80fb165d087e03283a107b207bc1a487a100da03441e58bc90fb6300c18e884f0b2a2ffc1ea8b79044e10dc1be830d06ea1874090806704e60914b6640d1844e1f6c03287a10b2a0f541e583d906fa03445b68bd517ae08041728b268403019421b80af01f7561406a80cd063e5b32068c2270fb61fac0328437088607bc07d96cd06fa)) (q (ReplayFast.packedGroup 6 0x1374951931488eb00ec02c92d900e6094c3169263148611d451347eb82f2480a3f4d37d27c24c0a3f3c757257903be159815501dd1f9649482df2cfd1f8e00c93068fbf11f43ef87db0fc64e5c6b147e388fa355c3efc7df0fc340cc9cb905e8fbf524c24293ad19491f6e2428c388fb3108c97c4081810250523ebc1491db91f5631e868f00fa00c415a94412556201440397b52f791f4e7cc8f9e8f73545cb864659a40604f48f282a30526589c03c84c701fe031c412882111f6233432c40d38526034c03c43fba632589c2cc84c707f51e26a4593728f0f137c2e394e48edb156c1eb875ba56612ca3acc2a900111d1e064800b23851d0e40f884726711cfe361936c8e770afc8124739857e52da399d42d1f251caea7985d12ba91ca60b595be8c4b16e4166437b8e3e0dec1a6425384a6189491346e5994a5c1470d44678aa61b943b586cb0b9a14ac2e184671eba1ca422687350fe91ca61ac931f0e4f417c2478c808dcb154c365876b0aba1c9c372871b206616ec2e184d92e861be422487910e6a1fb2393c5990ed61b2c87f85d11ff200c4295852f098e138409e8ebf2c9e021486a88090676191c392c8212d151c8e99f9318879f427c0508da8838f1c6c97240f9831a036ca1b40ef86765a2ca59402d805a119206dc0b1008605cc09a93f1038e0ff407780f927220f3c06d45118a6a069c9eb40cb8c7a1a4428840c78196000c0634719a83e0d9a38ad41b2e791c4e500897b075627ba116c37b045a58d2388c60305f11c3e2948a588e1318a493647078c0a475ca44435180fa0d44a4345afa63216bcae84703aad63a3a380c4450fe91bf61c68fbf055a3f321c6c2b3071919560ac82b70111002631e80090ca918060ad860088a7069c22946fb9f2645a40d38e348de35b8c76146e999a21b9e7c981031d851b8e0aa81431cad1b8645b87ce8d7705e447b46b98556365a35ac2df0d6700cc9c640e98dfe03a2351c35b06f64bfa343c47d211919de7c8855d228919d6b288d668ce319c484d86a322ad19c6b47903f216d19467fd8fff0bc63f9a327d01305be37ea326d53b032d191e01a864687d306241f443c1858255a2037c06500dd0ef61de83c08c6f00bc31b45b98b724de22f9c70d0be5192e017936684f71a3c13d464785625642321d7ad23c918e60149600837b072c0de4637856e225a315c02b25ad186e22e96b28c330574b2e4613854a5292308c1ad1db9182e305956b1aee052468c460b9d22393c0a68d028c0f2fa4b7645b58e9a16d22d5d4cf0b5513be6fb84ef201d180e1ad91e88c03069c9d945fb855a43722f2c7f90bc917d626594548a2b158c28a4215802208522eec6af0d3a462a2ecc2af05be4e322bfc185011d13ee02f805b09f503a60748377246e1c9a2bbc15f298512de25b93b68133015c0d38099277e22e227ec0df2d92036a26ac5c51b5912de05b950c86970d6c1a59510816b06cc05a422f8a0217ea0cdc6ab2151039e32e8045045e01242ec84fd0c16066c07385c50bba1842073c76d0aee1f7c073419b8cba08bc30584fd0bb2012401f80450ba2171430386010eda1f7c073857f0be9039e0cd80e709aa12dc0ac815d02aa3422300c60b009200fc30086190c06123423f84991899180e3058049007e1744625848709323a6a300c6010c1600fc2de85c50cba180c246847f093232dc38a849d0bde32f412d8cba8c071804305803f0b7a17442e287150cba126424e85ef0c06121c6578ca904b632b2301d0eb0e2a12742f790f104b643ba300c6070c1613f42a985d9009200fc02280250ba217143a785990c02186c309848d0c06330230dcc37091a361a30cc4fd0bb21602309d0f51d3a186487b4611882a1812303c60b0ba20094022803f00921844247874f0912181a308c60b0bb200fc2e886110912329a308c48f0c17182c27e8049008a17442e2874f0b321844309861b0936368a30dc55309363adc87c81610996224c99046138bb217148af461189fa17640248045004a17442e2874f0b32457c2a986110c26444c75186198a0205849ac4613a74a3b02308cdb71a1a363c6de85010996233c99044fd8bb2012402285d10b8a19742cc84fd0c22184a301c1610996140430146138c2612d46d14613896a184a30bcda30c27453c75b93a521f1184627e860b8bb2012401f80450ba217142cc860b09164402305ccd9187a32ac9d28c528c0f30d46258ca902c208da301d46326411806b2490f68bf7155c9ac45f38fc20c7227ec5d9009200fc2e885c50e2a197427385f30e6a10541ae875f2a1a17ec2fa80190936126427e84c48bf717142e8803f2cc117ce2e8803f045e171432e85f28bbb16f42e295c28bb300fc11785d10b8a19742ec85dd0be718142f985f7acc217d630990f28be7126424e95268bbb00fc2e885c50bba12643cc45dd807e17442e280e48bb7437415590a88bb31dac2e2865d082917564e2899d060e26d211fc5d923aa08fa2d9c5db057a1752192c32500f1142634882af03fa0b7c0008508885b10b494c430f88361a2418797748a770b14b0144d59cba12dc67e81631a7108e638d9200822b08e40108114896f12dc74a853b1af912de72e8d2e876f428cba98e32867b42944588e34820b02f41db810506790d561fa8868820f12dc083882909a9041643388630ff6) (ReplayFast.packedGroup 6 0x11cc24180d301de0b3c414936923ce589c83081210e360d3c8f28e7d1f66409422c859501590b3e16788288a7714042aa92db2a110b3e24182cf20be020c239848301a647948f392cd030a4ff2167d1e7010611cc24180d3090a04848f282cf0b86321a290c16d2405143e769947318a913560b69203206512f69028f5c880f5c146fe43fba3e241821fbc1850a750fc638e94e4876f18fc2f2428980ae1e22077cb35010611cc24180ee84f70afc0c5960284270444b6295e6841315547184145adce37f2097c75726122d3a077d1f701a7005406980ef1ab904663fa8a0c81df478482d8f5d01de04bc08c805707e23c049f5901b2f0640a2097cf5d20b603bc09784852576321c0a2978310a9051681482c52a4504be23e83fa81df03bc1db80ef23e211f488b40efa5764d7c09740d3802a3d7406980ef028a08246798da90ac636c4bc794ff115e22b496191a9235e0b643ed8d531ac60a1402685cb08de131c2908d550a1e0ae467f878302ae4fdc6b4420988fa355a0a2cf5d02320514109805722be158c1f8827b0d1e53fc45792c324fe3c049f58209205109ee7a893eb21ca5e0c8f090b8842711747228e3d0d1e09ec2b1953d1bba22bc9f592c324fe3854104c20904ee14820a2ce0320d2084cbc791e124b9046695d882881df034c00a80ef0232358c6d78f5d0e5636a467981451acd046600a80d301de35946b1801501a603bc7ae8da9023233ca0a2d78f1aa5046626a81452f1e0a2415e86c7050e53cc25e83310092101c08c82fa851311f46b5414588fa364a077cf5d028a03bc95d8289230e390cbc791e1216d0a262e891e6842711f488c4145a3e204be23e910281df47c48b040d3802a12a46ae845d1eba416c2b180d301de4784242812f0d1e18f413d94ff115e0514a3d92bb0c8a12bc36d894a828b4784850978321aa0b149f5952318bd04be7ae905b01a603bc8f092bb21725e0ca9d90e481df158c22e84af090a03bc31e94ff2dce22bc81b814528f503be2578289042612bcb73908b01de04bc1628f2702f24ea2144d6e72229034e14492bb01a50ede9879076851312bc8f88b5684275c1464542098eae0fdc3f340efa1165e0c86240d3a3e245ba00acd5d01a63d7400a847d094e0a2410482132066025c077905d0aba069cb1392cd2a3614941db40ef808e015c32c937d2f86204c24286a9103e211c8f3929b2c4e32442cc8c4f098e1ce401a80ef204919662428ccc8b5b040c0aa833b1e7a12ee0bd8a5684273f7c7fc937d10261214419929b18de39b43a5971484133d7423e84a70512084c322974d041238c42ae9627259a546c29281c1043a2642144c4a708fa3d7425d86591eba16b48b4937d102620cc2428cd125360a2476145ad808e025c7ae85ad2f22459c86b855d26fa205c4218485199e51cc85180992d2a055479f80f91d81196604b90ff220615740d3937d102e210c2428ca5007651ccbc89083217a22e4b4a81551e3e03e474f45ad8d6e170cbb294e50a52480a25dc47d097612ac71944bb87f6121425d84ab1c6912ee255939718850fee2558e1a876f07044c8401581a6142c7ae865908fa418c1db8fb3002a121481984bb19024054a8d946f259a39f477d9025027a029c1fd44bb89c216b21dbd06308fa121410983b72e9911d615194b707190ede34784bb076e4c64b1384751bf912ee32282fd04e5084e2428645194a1b94b4f4209ae0a09ca00ac63d0d1e015c03f845d05520b7c49487e503fa5ebca9588131032084c2ce85a7041249fc30d885f002a5b943a086a7097516b60c6863d0d1e14b42a984b3115e49fc2d64659a0c2034c32c8f5d08fa418c24287e128e63294a168cce8fc31ff40239791104a32049cb90a30fc2435a412cffb272e31ba3fecfdf194a00ecbc89083217a1f8634e82df1252503caa747df9d82088c79f4659a0c2121432c847d0fc21dac6678ca50d865d9232cc7df0cb11fd63ec90a9084e41f23f4ce1b272e38ca3efc2c3059611547ae84af0fbe16243f490a920fa159c2138a0c8fd31f64506855d20b91f7e2548dfc8cb31214a918c8087a3040c6e640d38fbe357482f8f5d2e9a416c83088290ffa3ecc1e893192c4e1fd4069835f2029034e98c96270fea131c2e3859900ae158c25787e901a6480c8f2834f027a0a8c9f188c50cb2129c86a8e7f0b06551a32cc0d3205a196474147e98ac60e3483e88c50fd24284253901e8feb131c2cc8057012e158c17e978f0d52521415497c3115e576409e81572c060b3c3fa84a701b639fa3fac7f51d050f46412884f07a23c22427c3d100ae5e3c35497c31e06129c77f47fd905241847ae905b2e9a213c3fe88531c665c1496696832a45215670197052035214e22e8e031e0209ec25590788ffb3d742b184af26321ff4b13885310aa37cc1af80d31bea373432cc7570676196242ac4c70b32158c3549783290a0aa445795d902ae37343fa8df490a7589c2638853104a37ca429c563290a22bc96196891ba9213e7ae8563095e1ff46f3482f8eae158ca9e88af258649fc991482988fa40ca0a2c583129104be22e8563290a22bc28088b5108a22b445288332f060514b5781a1025e5a1caf048279fc65b9c6f7482581a60caa1e8c5632e920f449f096888ffb589c98c803b00b24b64039825312064fbc25485828feb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e02483430302042ca4a47818222466c2708183243a08b406f4761869e1c7c2e694c88e4b0cec2bb86470e4a2022395c1712689184e01a833b0c261e04064444b88961caa10ac21501911cae0b8872b0cc9043649c816b266206dc08644b782e212da3aec55f2cb51d0e2368469003214a4968473d82a2346a1d9c3b310810b2e165955e8c23069c308472b8ee21d8c3ae92d08c9355ac0a68e508b2f1d0c42e4251805e1922120c66504a214aa010c5c5058e165c0108240899b02c40b5938a8993132426688d88dcb005482746bf8de2440a353c835269903ae075861d10d5169e63f902b213609ac7e14593a3921caa15cc0b1009a0ae41a185932da616fca26459d8d621a6480f42ef850a0bba2cbc3430302525a2cac0b12da6164a069d15f2536440200ac829002a4bec06945518aa23d720a9c15b02a63b322c9d2a3265258fa2b7d24902c258aa2a8c15b02b2438a28cc6af22e1129e0b28161029e4354a148e90890b0aac813447d8f421622225c2c727911126238804d08de165ca1144078aaa14621d8c01929990cb6020931e802b120c00a42e599a65c1471b42db993e5c1470b42d58f1e1fb43f8844b0e690a269cf900e825b04b49ff4207814e0524064411fa5a2148c00c846e81df1604518401581de11f400a40998a021d147ff40159f66417c00a8207206612146408057013200c408f815b2766069c144939720c10a263ea859520c5047e018848505b612140438ccb101a20149cb88fb235245849be915d094e458c7a585992631026604c8f5d20b6047c24282a3056a0ac4640939705263fcc86c8441065a0b648d78813100e516c761411f9eba12140188087100a46a48d782d9100e22bc144811f19a20b5499a917505ca45da144c031010e20148d491af05b21f541448c8105aa4cd48bc42db856a320c9cb906a815b155428080ac851315843529700840f081c04c4015802a417a054d29b1d9d005604c8015056a1214819906118ca4e5c6334015802a02640548485023e40ca054c0311eba021c40291a9040e02a4253937d20b902a60188087100a46a49ff819d26fa4ed424280570152201c457880d11f61174239828919a6334462d94ff2bfa154c2c98c4e85134c642cc828907620b6c8ba973d22ed0b6e16d8f4b22f10ec698c804108d6136498a85b70b8e0a4c368856f0ec21e44ba18551089210ec9319336851345a47a5916a840f101cba640a98062021c4048821100a46a440688fb0a1601f422e9103040e015c9da937d27fe3c7c87f819d2bfa129c74f910502a602a2103c4850dc9005600a905e80df0ac48124015802a1214037811fa72e3202037c4850132005403782b118fa57b4812406f890a026400a86c7051200c40438805235246bc16c974b2bda4cb47f9807b1d3e409408781e900de0cec0af896e802b0a2404c95b1090a081c02b8031002a11740438805235246bc9ff82d9023e320416ac0410761047e2ce8031010e201c457811f0aa612cc344964d265a07bc03d411f833a4a6c08f8cd1189e164c669411fabd249ac08f95e9052649ac16a459d833a00c40438805234a4a6c2be933519a2313c2c98cd3094e33349c38c5b02e2519cb6d852f003202dc3a4932e8b2700c40438807115e2024410807d100a203447d880f0a160934b7294ff0e9e14e4297813d0151081e24280570a1601f4257845d08e6440cba582b528820a4c7f9807b101a201440496251d3e03fc47d91a9104246bc9ff82d9033a4cd4a3391070b2655ac3528927014e02a410391050d7e26b225cc55b22d50cf62e186c726d90a2604c848505121b1c19e9705095612e4372964d0b864db225cc33d2e0a1b1c372942718ca170c627902508d20cec26f834f13dd0cf63f48c428513121404c84732e820bf4257833d1886164415a944100824c6440683b10b3223ec7a58e368417029c1444203a2c615548b5409988fa00543c18d6d0f06026485387830d4e082c3c18fc50062080c15a901b272e4292101c087101a428c47d93972632080c852420b8f06420a054d4871e965b9439e859d0b4e12e4054820a8f071e0c81944b9897222f23c4c4ef01351d7e3af87ee8f0703bc7d9878320be0a9c9cf880d11f65d349cb93190b3246dc83047838132418a3a0c56302b658da395c7572cee4a9a04cc4ab01311c7633b9166813302646fe46b79c5e38d4354950885b71a94b94411d8d62581a04cd05f2e9a03bc819939720c24c642ca90150b32015c33782af0d523ecc9cf8031101a201421e885f109a46a404d93ff05b60b7408e80988d4f121464846598ab65c022f2c16529c1172e15380310d621584b804595894e41721dbc445059903be00a8d5c815b170cbb2937f08d1026644c805708ba14e429e81af063e0edc23b40158132478407780ad010611cc0c3801481df4b342e540158906005204cc47d0132420c04c8483090a02b404184732146324495d9305002902664148099090602b4041847323ce16642ca93051eba0054aa691f1257645bcb47917121ae18f415687e529ee38cc2549166813312bc07780ad0906172c23993051eba020c00a88292a9a4c1495d8ec121ae129c255815522ce38cc33b80988b971214ba58595890602b4041847329324aec9028014859f596496840ad905202b495d80d38906417a056d05b0106) (ReplayFast.packedGroup 6 0x214c375806d0e6e19a4038821f06c101c602f803f0b9e01c40f481ef0a5d087e30182f923d6087c3cc96690c42187c2778ba287370af43344235846a0d863e29058861712248b942358f7a1bba114d2e12c810196142806481d71604383406d80da03aa0e8c6930d5a42720cdc6b103361a6485c40eb90a612b2036d1f10fde214c0e886eb0e6e03ac02f8669057a59041a2858108a2239c1b0840500da08a4bb6406d807e01c4036976c81d7214c3f781d10e6e19a415e91eb046a03aca4442358dd641ec38388790736079c10793310add03ae33482bd03a21fbc8f5860310a61cdc37585d1046608d48ea81130e0e087c43c839b03de03ac2b78f9b041d0746332885306160e943de8067057a0bd40e5822b068a160426789d5141a269c30e81d08f7b474c33243a586160e942e7c22b0cc90e9618582bd10a60bd43f783a50b9e1bbca4490a922b6462c723869d0f5b0b7c4ed45cf857a214c2c0879b0b9e1cc63ce879706b21bb439845cf9056173c089479babb64d922e7c7b30f7a1e6c44543a58ba223dc377811286170e9433685cf0fde0c2c3d6926d045a1bbc44647ad8cda173c3d6872f0ddd1eb61d2885321520bd42ea43a58cda173c2e887ef10a6543c3d6926d045a044c5f185c1074a1f442c084ce8f5b543c33685cf0b7a1744429832f2b3e48d43d683590e622f8c82c860511991eb6429866d065e567ca8785cf0ba223ac3d6487983da21e247bc5cf0e5d23aeb7f87308fdf0b1c334406580ca4cda3d6cbe302251c1e38388f714961eb45274707946e28cc3d58a308d4717e438343c7855a0f1a1bfc37f0d4504160e981048fa7474c3e947bd8f7a23aa3dfc7bf0fdd248e49195d0837f1a440df443380fe10ca12dc53504b504161b68104924b1e844924457889a115a05fc36d017d0da634d8368849b01fc1264923a60a5eca1d8c1eb00f10c1e2c087b283c30c1c4e8413b85e60ec46c080e3027204ec0f08c590f931f243d88a1881c7038c0cc897292434ddc8e0828b047507c60f8962903ed247e01f882b24424f1c1c58070923b4f1cb20479b8fa210941d68be50f361e9c5f3413392360ec4099491b8762525a35cc6b920450ffe1a283fe81a3271c06889c8875b10941d646b98d72404248bd1351b3a43c49d28eae826704cc07149138b8a19923e3c48922cd15963e38913122e15947c441a1834238747bf819f1e4506863088de10342375a148c291220d246618190a880cb043c0329511234d23d660488f518151f168b98489220d1bbe37789190f7e1f145284919942a1edc50b47d39056477c11d430393820c0c4ea47c78fa645547c541b5a5d606d4bbe87c714a5245e2af85571f0d244e2b38f990ab63e5a481c82b24da08ea445c9030aae158484c45d591161752488c97f12fa1edc4bd4903a156156c84b430daeea175417f830d13b5222e44589ad05fe276a066c0cd0aba5a9243cc90310f124365258a4f0f462932485d6612cd23a7470c8d87194643dca4d8f1c9213303460587a917b51ece5068a310f6628da481c8f7149e1e9c52648f78f861ec4529461d946228cc30e89a691170c34181899e90f321e451a43a7942628041d38a4c8617434483e90dd11161ac49288a13138a0c2c4d648e7a1a241f486e87d10d62239c60488f58f463032471c8e30f5f1ebc3e287b314a5233e46790d08f5f292c3d78a4e911b176c4dd888d1391018603080229117434483e90dd0d621bbe5268a4b0f76284a1dac3b511150eb65de8bb5075a2f922b7c56f0ddd23b684281651ad515be2b78d0d02c636da3add0d120fa1d6c18c44cf899e23b460787c517bd23b63df87bd0f6e2f72475c7c90f622fb2473d0d120fa1f443588c0a8fdf1e943de8be083e707cca4f81fa843f26c410f89ae8ecf017c76f4113acc2452a031c0490162018c08943ff87fe353c60787a917b9176e2ed8d5c8ebf1d7c3b387ee8fcf434486a90dd1c2a1f9c78b43b5876a0ea4a6543b593c60ed44fb48e3942628543d58a18877b0ef486848639b46218c87c40d5ae3603541d383b913c5237eac0908890ab42b46b8908910aa382a46ad4890f31234e6d391511d764e9487d48cf919e36840b18d04919f05940af8eb28e7b3ccc39e8da0917b2fac9048c090f5e2f6a44bcadb0f562b7a1dec8bd112d0e961d28b5b077a2edc1d48bbe919b339c245911a874b106c1d28b5a8fa745343e948bd891622c624790c091573a240a48f06812b0254a3348998996399a44bcc95091232723f9d2a10aaa1fca449c7a10b01222e4db89b9074626ea444c1a702b21d72443c48f225522162ae8f5c9107123c8b34881809e026a43cca310f6e28ca439c48f20bd21ae0b194e090d30544493460180a21802433cb392c6d20fe420883f106646a4a404547834e15742a34865854e5c0235dc03b0d751b96372908c8f1f1e3c7d740fd807a51e407e478f8f1e3562431d14f22b63ddc8a948598a020a4242acf0d2166053ca77945890a7128c3ed484f891238ca41ac1652c6d2096244915e83371abc0cd47fd8d565c023f3c6b10fcd1fb60a887e68fd340347e082ab1f9d1f9e2ad8927294d1f8e166866c8fc3037496482610fc5085619d815f04291f6e37290408fab0a9c35897008f23156c894478f8562408a14cd2152eae0a641ae84f88f07155428092dd2a11)) (q (ReplayFast.packedGroup 6 0x1e148c784070f961f3c04d8545036206bc92a837305c24f120e8c4b3115e201c018971d010d066e88a90c5221e32b46c98fe50eaa0594015823682cf355c42987a100920e6c0938fad058200c4b1b813d07d60e6c3d0903b206e04ee3c281338b023032093c85301d71a6481d40e789123fea071c0312c6d03060b28755045d01b67e68fe31fc217946a2406580ca01b42208853248a0e92036c44105820194429845080cb214c03286eb00da013439b890c80cb01b43778853009a1cc41a2806480db0b0433440658b022422024d1f100ca0124987803f20b20d8400a828d253a4132032c049007e019403680c1022203ac3b187750ee2060cb7886f92a1a07fc33382130a46208c1fc81f28183012401f885301820a3494e84ac818304cc03680eb0092038c0328853248a039c92083cd0a16072c42987070a46149c0f386ad009a292c4f78a011476287c38989950dfe0dbc09380c102cd04ce03680eb0ee21dd402480e300ca214c17a92450b8a198c2de84b7009a0d2c2f888e3248204ca09bc137152e2d841d58b68826f04dc1df83af175d04de55c83a9155d04ce4e28a4f13b627bc5218a010cfa0ea481640eb80da012407188530b9d039e429806d248a012447180e381c6039c14691c126ee2472073d253123d038e01f85c50cc64944910882b0451038600a8790816b5a44b3740b387760ebc5de404d8336074482a4049a0ca02d4026804900da1dc43b1806510a60bd492280e301c2039c05986f90b7212b2073c0e711c503869d880490ee21dd43b180e10be602cc8f5950d11a9038e05a804d009201b43b8876300ca03ac07180b30df216e437240e380da019405a804d01d61714429924511c64ddc071892081d71dd402487710ec6214c92280e10be602cc8f5950d2912428a070c72f11c50136832806d016a1dd40328853248a013492083cd2b561c1c29381e70d5a5b6c07090250e261ac434d86491b49038683e88ab0e261a643818d74809b0384026806d016a1dd4032885305ea491447182f301c6039e038828b2381038e429806d248a019447185c5016a1dd483e86e50c4a112c90b8d810f921ecc29391c1039207c2070c04d0b8a01b405a877510a649140f19241079a24843838527204a1ab42ff87130f56272c1d78a06809b01b405a87750ec6019442982f5248a038402685d126ca1e6c29485230e0e42a407192410c0647ac11f844881c701c40fd96d523f5038603680b50eea019442982f5248a038433180e32152416486e85dd01ce17cc8f5948920f5039e0388327053e4b3c6c040e38eea214c92281e10be647ac46a40e18eea038485485db0baa27144da91eb061226ea070c7710eea038448188e3248247ac11d40e18eea214c25b80e10be6180c8f591d50baa181446f909a81c3238c929882b061a0ed483e40b580ca01b410280e10b8a04dc16380b525f6214c17a821f10a6491407585f90e9e1c343bd87492c42039cad5885305ea491432280e311160c1a071c70d0d6201c451d8a4f13b60c9c38489ef14861c2c1258340816b01b409b82c7249a0a8c07085c500ca214c11682f5043e491405a87070f5e238c2a981ed03ce07bc92083cd0d5a233c099826101c61ac4389875a81c741f438988ed0d320be205ac2f5248a1c343bd87492b56038c05a8419048601c409d413781c2019442982f5026e01b20f1c92111c504de2e28853248a16041a2892114621c1c48c40e180ca214c0369245026e038415182c70cc6078c3cd85810e0e0d145188a2d1466183c83d41e390a649140f181e10be60f348f58707291207b40f395bf10aa083c3f3897b0336218a0f0c41511c503862a1806510a601b492281e30c3a038209bc06510a601b409b82c70cc649340f0822da83a4d920f0c2f5248a078c30e88e30e1a494c3bd80710e9204ee09d907c826f019442982f500da491409b879b0b021c1c8548345060628c209bc06510a601b492281370b32078407581e385ea087a0f0c70d120504de17a924503c604dc2f980eb03c1078e17a861711a607444ed84ef0c9e101209bc2f5026e07860f090a8826f4914070c7d311c502ce0c196f10166136c2b580e0822705bc09b406580da0af403285c5050e248449f40e7a1a21cf46ad80e720a2591c9ac855720a5039e01380331945019615e856f00ca044c03680e70ade019415e87bd00da078c25b87750ade019486e82bd10a6543c2289059119a0cbc11683b4865f0af442986a3065d15be15e854280cb0af4333806d0ade17cc1e681e3057a214c92280e700ca1e6492c87070a46149c0f381ef01be5b6c4854799857a214c19886a30f3115be03682bd10a6491422888e2896f1dd43b184b7242d078e987856f057a01b43d887c30227078c08947c3857a039c3dec11300cb10e422380648f630af4a8781128c3b16042f987068adf01b42b788530c391ab64be897b0f56260230fc8970f861ec457c461d8be6173e92280ea8adf01b44299245057a0e94228d25321c24882202d159091a33221d2c3450b0222f21cdc5610ab64422187c6ab0d3244642458ce4843f42a482c81e183c2087c4ed82df1c090be66ba90b11eee42d211ac015204501b6489806c843f1a740f0d11f091633a2038d77500e20c3c0f0407194260c144ed406d80da1744332406d90a612b43f782350736) (ReplayFast.packedGroup 6 0x491491f84ce80cb0254829809500ca07c403681e70d361e1432787a110a653ec86884250452567c3888be684532e9c3758b9883e302540f88dfa843f00e419d80a7099203220ffc517239a0f5a0f8c09500da079c0f881ff043e356a0e8c2ab03a1087e16f869b0f0a4abc153939f2bde1acc406880504ca098c42f890523520c541b4868327f6107c2c785e7035e1fe20ffc7a100923ec20f8c095206101b604a806c81c7099caa04095812a3804071885300ca02548b5869905be06c617a89da81c70194850809581c61e84024855b026606c498294fb03e202546fa84250d3212cc459885f1bce0a9418c826718810256a7d9305030e1a642ad82df03fe12cc45988ad10be46a49fd9395033a087c212876d062a315c1518094843f4c1463d41ffa9c64cca0f8c06501c606c40f89305091631e20f8c065201d06c609980e30f4201240f881b129f61e1434c855b096622cc45b8df52aaa37fa0d8c7850d32156c16f801529f6087c25988af116622b4961888f10be241445b91a9114a0da434193fb2666470c9ca858f092a06c40d7800100aa151411484890eda179c47788f1118607fc64d976b1e2908a611495551dde5dac638422998d25dac774421f85be1e1434c821f0eda0b7c85f84d32a123c44456976b23524ccc64a421f8ab63f847e69509115255520f8c0651be6019407181330d32156c42981f1096622b44528b33091631e4bb58ef283e31a642ad90852a1222b48d488a516663c14bb58c8f00a21e22099c85320c5038e0998dab00ca1e8402480e30266214c8b590191c021a643d0885305be3edc153939f089e203442f83d7062a1f443e0877505ea2e920e8d2f1295d05a63da87a7079104ce07187a100920194429855b026607440f3816903e1084e60686eb17b507c634c821282d3156c34c844f0a16072c16f801503e212243b684b3116622b448291a9114a0da4989933323864e542c78c3300aa179c474883b02d2087c1ea8d78843f062417a8aa683e3156c34c844f1aad079e032901483a3214c03287a10092038c09981cb1f8a351c6f386990ab612cc45688a5235222cc48288af100e00543c287a110a6079c16f892f0546557c1ea87e882673ef42ad90a70d62113c6d840e38f42012403280e31f6e40646b085cb20cd038e2ad80650f42012407181d10d3207c40998df30427113c676413383e2038c01c848900ca1e8402481d10f0a1a642ad813305be219400a84b3115e22cc45692c3111e217c48291a9114a0da498993fb2386163c24a81b1035e01542a285e711de23c44618d5f03ff005492a840708ca1d3c2cc88710cda0a8caa8413383e2038c01c80650f4201240e887850d32156c4298d532c6e5c0409e82a3201a0fac09941f18f4201246f380650f42012407181d10d32156c4298fc505be12cc45691a927f6470c9ca80011a8206742ad86991f8a1e143d096372e0204f415182ab04ea07c452785c107d61ca477441f18d32156ca858e6c83cf28c4527879d0b821bac922959f0a9e0fbcbe28a13074e276c4ca89ad00e20dc421582e1035e177a0e8c8531ffe214c6d880390ab61f54853413ba162216474740e38736214c03287a10092038c34c84b3115e201c7d680650512355a071d08b1b26443c2e58fe480cb0194a1793a723ee0b0c09e80e32062414c73d90510a02155c1e540e380ca1e8442982c305ce51cc07187950f42214c16182e7274e04f48fb942f0ab6074434c813a83a3156c16194730c8a122c66d850f01cf14041e540e3a06e07b481d40c1868e55d41bc8bea80cb01946ae406fa6964ad2032c065209d01b64299148800b0cec2bb88490009019642980652c9e1e8402480c100da122c03790d522d61a647fc8c851fe61ee4bb88ebe80df122c01988532c9e1e84024855b01c61a643c280e700de5c02073c1d118dd038e4298fff02ce0a4c7f987b9204a038c762406da06e214c06080652c9e1e84024855b00da07fc0f88293218a01ec7f995351d4a038e19d815f13d20ec44b7406d8ab6441434c878500da00c434c855b2e3a5c02036cfcd18d6009c03684b28183214c03287a10092030407387c70066593c2ad82130912087c07181e721c9087e34c91708427156c019964f1ff61aac07196512e01039e42987a100920194060964f061e039c2458cde81cf00cc2ad80e703ce0ef2060d0370182593c2ad81ff03e200c4862911905621ff20ffcfe503e31a64071c78503a103060609699195103062ad830f2c9e030401880e303cf0ac4b8040e391623252060d75118d501b6b1b970111660f141dd86e080cb01b46ad806d228601b4071806521a203048a041d183e2293a060c0330181038e03687a1009243d47ee806503ce4342036c06d10a6038c0f88dab03da36c2071c06d0f420124429806503e2074486a916b0d32038c019906703e7158441a40e3873644247f184a701c507460e881ed8d3258b20e8c1ed22c63ffc0e8902483e31e843758797248a567c99686ed0dde49b419a41eda21e3f9486281e78a2e47242f2406580da1e84af6806483c746a4b07831e80db01b482741e1a98e556459941d185623dda036c06d0337122c640416790a6402a036c0150f420124429839b02ce066c34c84b3115e22cc45692c3116e46a4452806d03a235dc6c58c3519e236343aa850100a2))) (q (q (ReplayFast.packedGroup 6 0x54a093c7b307be56ac30f40eb8d32072cb2788531f2a1e842ad858101d50466018935881d71e8442982c105ce11043d940a38146414c093811900ca1e840b3856702b6065434c80ea832b059c08c87a100ca049c0ad80a30ace214c85a86b101d5049e0519053014604640b380650f42214c83a8699024e11543fa8a1282770564116412790a6028c0b3907502b61dd40d0973d115e201c447813b1ac1046605180650f42065408c82c3286e06ec7c48eb5024e4354213943d1f1243540aa94731986040c79a81f103ae3e240cf8e2d2e8a129489141f19082207c31591e11fe906ee08c81950586028c4298167034250f4161943728e6593c86a84270dc606ec2b380152e7a22d442281db0916317c65b819f094a31120ddd47303e1068605190fe8233028c8a18195014601943d088530342059c0dd90d5045245ac117813d02b2055468580b128e257f40ce90d5084e159c00a973d1b3222d442281dd01fe122c61d9705007a017c1fe8118845f028c0b38853032a06843d0806503764354114822f22d508a621385671b1a44540ac973d0e2a22d401788451d425ad4b2f41a1814601944298f8f045243540d09075045e05640a18d20845f36ac116c0330e29068621385671b1a445411e87152e7a009c45a8ca9108a5c140d0965e8453593c0ca42138eea1e8429588f50ae224220f8c48b19c10656051905302b7028c03287a10aca161c429815b22d5059e0328f8f0147028c82740eb8b12097c0754141916622b448288a507a904ee01994af28ae0a8c09e958d0cd9028e03280a30d62039a093c58904bd046631794972715028e03280a301cf1e842c480aa8147039c051855b00ca214c34c8127027635d43d08853059611547b985890f42046209dc853027651cc3d0848b2c9904ee42986991b61049e6c98f85211651cc1618cad286e3a94418943d1e4d039e03287a10b0e039c05540eb88aa1fd45ed40e780ca028c429869901ce03ac09384a5002a424a093c6992e0a39c2073c6990ab6049c07390b11aea38347b981a70916324c0a0813b20f9050697686bb1d1e518478740e78d321e840a086990ab6039c245816728e636ec67b8d83034e04ee0ae813b0c31059e2ad8c9f187e336c623842702ba0b0c28081a70766076a073c2c10916039ca398db081cf30fc66d92ed18aa055c07341419a7e51cc2458c62824f156c70f8d93221e3e1484581a728e632b48c78817108618648d890c525da3a92051c55b00ca214c05181270282065401981f104263d7438a81670965084e0198f73096658dc0b3c8af02b2201c83e8167295d07c601980970ab6214cb8281f12e8a3d7438a964f02b212942458c9683e300cc7b2964f2c6e05640f841958282049c0518195002a129484041958ab601943d088532e0a06543c297451eba12cc45788070426129485d8ca102b2499a0cacf85195a009cb1b81592c9e43120a0c12710a61a640ca90a70d3205020f8c48b05b5065634c812710a6005425290ee824f028c0328127032a08a43c2855b0f42214c25988af100e52bc15181f0845301940518127032a1e142ad87a110a608a47038f671462069cb9b42298ab6019442982291eb612cc45788ad116a201c4528845253208b47078dcf02b21d740ce95fd034108b63c287a1166622247888e9127a21044b9042298f0a156c03287a10427214c16081f185ce5c820cac55b10a60654019855b10a63e542599637115e056440394af03cf0a8caaf9024832b3e1470f84b32f86069ca2e800102b25c0486281678546557a093c0a300ca1e844298699024e059c7068f73009a0054ae7909309163c3c649805f235a3ef40dd819520f906ee2c4970682cf049c34c80a300ca214c7ca964f1c6e059c8124195911248b428b416791120564be040a380ca1e842c380a30ab6056e34c8a308147028c4299105214e0506b828166814701943d085870ab6028c51840ab8ab628c2051c0650f42161c2ad88530d56028c05581410aa2515c4058843238e056c0ca8e3f1112438a0cac5e52049056e7ce85e51ef505062a88f851c3e431488788890277232ca7040ab90a6050405590b102763dcc0ad817512ed02ae160803322c602ac7ca41419f0a387c845910f223200540d382c102b643bcacc8cad052602ac000802527d203fcb4840ab82b650fc11b40a38d561e842c3855b0382028c0558f0f1c1a573c7b940ab8ab61e842c381c1015655cc0339457100a0b944938f42817339144938f50815726443088de51bbe02ac62340a381063e1470f908b1e4e443c88c80150156050427f80b921de32b407f819500be5412032d05d209e01943d088530376079c051913e837706ec09986990ab601943d0885303ce1e742e086eb248a0b9c1ac8665094a00540f8931d075a42ea0f8d4fb058e36142278fda83db005481741bb80ca06ec0f684a50d0d07b60dd975900c9079e0f68132837706ec09980650f42214c0f38c8f014607b20f3c1bb2e6a01920ddc48b2106122c42981330f0a156c34c809503ce1e844298a4f0dd6567c19982c31aad025609986990f0a1e84429809481471e74acf81bb0145079e3d08027096658dc45788b3100e22dc04382a303ce41f41e283bb0f9d079e52786eb2b3e0cca04ad4692b3e293a036c1330d32156c3c287a110a616041098c0d0836) (ReplayFast.packedGroup 6 0x8f411d4089a5f60264a4288af087a00bc35482af100e022409e927f0082019c230819501a604448cd84e12de2166406f84f70cb655dc119874f16ea2e4452e8b7f03560ddc08341958132005482182af290a22bc4038089087a00bc0698111002a55240a78ef72cf2408a069c0151cf1026600a82af00821aa42a985552262449c23892fb240e3a9ca09880d11f64c64235859909b2196c7a585d30e9e0b5489740078d5212940698195089e10f4017937509460684003929b1bda054c8024007887a001c354844f00fa02620d0cdcb02a639ba0cac0410d520abc069805f002a019c23085530aaa416c94d931926ea11ac2e385f903e213640d0819505ae08f64088436832b2e445b08493113e5122069c195087a00bc11e929b01a63a1211ed485115e10f401782af100e022409e88ad23520004252805f1cfa0444bab9393047a37fc9b98efc847b0abca4288af100e022421e800700fa14040a7874509463c0a0cac55520b64194069c04108d6136498c847125365eec02f83e905a60d2c25191d52d864a3c8c981948147413c069823d18721aa40558d372536046c0518d06847f157469b423da09e034c35480ab20ba08f411f843d005e4a6c624423f8aba318211ec6a9055e2714013843d091e19dc97d82d082b7178429b40d381a636cc82780d3002a3354898815b094a38e40a984a322f1056e247917281a7413c82e823f1aba0abc069823d0afa056a11ec07d002a1aa4124844f087a31b463880070a021d142518c7481a7034c1578027087a154c11e815b87d2056a11ec027087a155400a9127094a128c12140d399020a6c15786a908c240ac0138b1f087a0b5c24785530aaa08f406981890ede5bcc760956b150508fe97d823e849315546654243928a009c403843d040622bc0a986b6847f1c9c827423daeb6332a011c05f098212fc4d28022845f15f40c48445045e52acaae81fa84771114117876f031255dcb5e42378082589cbd38722845f15f43b78700822706dc1ca8112845b574498c84a308f1052e9138253029508a60aa94da84271d3cb0e421182be1c92106c05d00b64a920f8c1f12eae574490a96c30c464c620f8d21326310686078837b00ed0656110975682cf00548de90ea82b70b5c7e441538a12098416f82af0722166431a85e12d9624044838807103624ba093d3f90382047e10e899482331aa415485a9001103be15488c481d7128c85a40e7901a241442f88051c3a06fc88a40c1802a44a205ec6a90157160c3f98a3081530abc348863d05be0e4428491c3122a24a49fd95510d020924a80805308061fe2051c10312c1025640d824c80db028c05480ab012a059c03640ada63211e4ae8409581561e842c488530f4202a492280952c5a02ac42987a10152491404a80a311261dc429385230e5e4d9405e40ab812a02aa054c0a32eca214c04a87a1034206544864095812a214c2ce40958ab61e84054858914621e8405180a901821624429815b012a156c07386990ab602b4a1687070f424ddc08c40ad8e0e1e843a785c30ab64ddc333977305460b0c05640e790a61e84051815b0b12054a060c0a901ce02a404a855b01461e8442986990d563e8c7d2842708fa030492287070f421e6c41592530be63fec5948bb3042208345ec866316dd03062ad87a101821bac07540c18ab61e8409380c101de304c3db8c1081df1e943d58c0e81830c742e68664815302542ad80a30f42214c05487850d3203042e1815b181a03bc44994270ee2149c2918af5023e4d9490b834f204a2f4c1d58bba818302a43c280c083771bfc2c685fd0b55068605187a12bb6474c23440c18d321e8442980c1248a293a060c8530d321e840608a4f032b1bac37740c18e62293a054c0a9014603040ca80ab02ce224a0cac0c101df5d9405140c18152156c51880c1057a0a8c05480a326d202542ad8853112636c425988af100e021c95a9413006239bc3c08c7481d71cc426740c18152028c9b480950ab61e8442982e7018203bc3b8856f01d6149c291872f017b25ec47181ef2b5e258406f89ef017a3b12075d36901d503be42980a30ab602549b480a90f42150c2c080eb8cea2e0a060c66d0ba219d44e240a98d56028c9b480950ab61e8442980a901d603bc0ad80c12eca059e291973e8183509c15e815301821c1c08cc7630f4256ac9cd927b06b20e241ce8b291b62509c2e193970232327c62a973f02be14a4a73411980d211a4387902481d71aac054809501461e8442980eb02b6160408c415ba48a5d9208cc6ab01d60af4151855b02a61d3c9b4855b015b36c49cb80ad193e336c63a850102ca0462056d2b51016471c056916282a728dc3d28a34824f1efc5828bde8153028c054889301de170c336852308d103be42991708153028c3d0885305ce02542ad80ef0152170c33687070ab656ac3d940a981461e8442982e726d243946e287070f3620ac7fd82b116be0cec05440efa6a203ae00a93690ab643946e2913922fe1d549ab850102ca4d640138ce4812b025407587a110a60b04173855b01de162410940ef81d61e842ad80ee81d7593c07586ab0d32028c429812706be51cc13d93ad1f4a3d4467288311d9d049e07587a10b0e028c42982c105ce1aac34c82c10ab63e548b885c30cda049c0a98dbb02ae5c5c6874153ae2e)) (q (ReplayFast.packedGroup 6 0x44c434e938f0306062475390c92dd23f9c3dc9770836700540d984a5225106ce429963d05a61a7400a96e9053e1294893407d8092413c03e801501731294873407dace2012600180b9009242a42be876b2c3a4e3c0c1807d210e5e0478285d71d0d01f69c7813d214215f43b5961d28ae201470489271e11012682780b9036640cc82e800308b617e400a807d10a609040248e3922f2400416f869d054e4e7c22795ef101a2014132826310be24148d4831527f60fd429c853f035e0b1a120c57d0ed64e3cb0e813d03120b5470982ab04810b56a2b8805124e3bea125cec51c6e4e1c7a141b3a09e02e481987c7000606cc09e818902e2515c4028489049638ca0d9d38f061502e605c901481d3044401e80e8817302e482e418f802a44a4718916b04765a4416f869d2a663fe205cd04f10a602e40c781b3220a1a7416a41b3807a044400a90fd21ce44142aa823b0d3a113c7ef418f90a606cc0c782d59d3e0e3c87e418f90a6063a0d9c69d0d5e44620c7ce1b21fa440488282df0d5e5d8c269818f1fbd02e6827885301720b54088803d002a06cc11d90408367044401e8033002a0b6c34e81b305a238bc8938ff72bde0984b4841b3822200f49988f9b036e06cc969969106fe4cda16dc111007a005471b912f22c63ffcb48939f05022014b318f4301d34cc47cd81b703662df205cd04f0006214c07480b905ab0b4c34e905b0aaa542c73e42d39d8a15cc8b1429f8aaa542c2278e6c81d3214c1a285dd0092113c80040b981d200cc16984d10172122414f42d380660b3c34e882505a31554227886681d3044401e80bb00ce05ac49c80b1021a3e6c27293912aee5954074869d059d03a65138961149603a451d42cf891245c2165c2a307950b1e438886d0d0a23c41a4429f8d3a083c0429637100a15548d48f49273a38f205cc0331cc2021440280b90912461205cc4890171052605381492bc50a2e0aa907c850f231414387828513156428093030512232431e97be8513069c280930302ba232446891a9114a5efc42293b92a5e02742a4864103b60154a278401257d0a1e151975484f71a1c841400380064052117c1890afa10dc11742778946429a13acf6b1922040c745425f802a4232124c4832119023604694ae847f128c858423d8c520a6a054c85f120a46a4054420d82f653c42978769059d077e0be820c8007000c0ef415b855e504a0a2d4e9100a5092001c00320c1035e2ae823c8007413c0cd8003028902f66f58007a7b238da001d05d017a5b9c82780030d524c14a8d80068007413cb73800320ba035c6798033087a15746f140d7a09e000c82e80d7047e5a142518d37047a36c206bc6a9055e00cc44297008007413c82e96e7017a000c124825f04ea5b9c71c827719e652ac263845b055e122401980d70b3238cc2c8828d094618d40ad8e3684ef52ac2638cf3055e035c2d48dea84bf092482796e704be09d62458c4284bf092482796e704be5b9c24480151c425ee4719425f99e652840198087002a203447d8e211bd64f64129c4a31c6d092682780bd04920fa46d98015091245cc949815322f1092e79f94e921ad092682788e50d524b12121c2d729422712106d5fd27e2587cb3c41438a0e050c106423b851a5a42106c83f2d1907c62be8823041a3b7a05ec003017a440c05e91612dce02f471a823b20ba07c42aa80bd02ee128c7c99175047b1c64a9c423b83e202f4a6b81f1017a000c0bb805f09464b1c27386f12d42287a119c05d25fd0846244916e83e3451c05ec0bd03bf000c81940bda09e066c82780bd01565ee4b6f40bd817a5b9c8278ff7002a449c2518e2f0232458a05ec0bd0336413a05ed04f20ba5b9c0ef80ab09461aa42809509115e22b493f91a903e24f6405e8f9483e3379c2198fbc83bf413c82e86a90a02155400180ab00be128c96384e708b6252c50f874525e5025622d8095266506ae09f948c8343116c04a8366832b38bc0549162831f043477a40a3814610ca0bbc015225904be8b7848f19a1049e2ae8f928007000c8304107804e180206fc42303b902f66fe836720c5000e82780030157005482040598aaa449a003c61103822652001c00300b209cc00340a3922a15049fd400985520cfa003c4a500b2000c827905d23ce589c2cc84c709461aa400380090f0604f4b0182a3118a418a004c6a91bfe077c004906c80b3000c023904f0d52129402c81270179016600192050006413c82e8007290a22bc93f92c307ee1aa4812905b2d8e09dc09740078aaa416a001d04f000602ac0444003800e028c82786a920ba0abc00a805901563d742ae963b2aa6113c21e88af1fd2000c0178833279639ac0bb8eea815708b40514059a09e005400380a30d52417406f8f5d0aba58ec21e88af0002000c017880710665f0c9e5865500b202ac6e88dd9031e384202ccf5d0d5258ec45788070caa0abc419855d087a000c9e5802f2aa600540208059032a1aa4b1d88af100e1954419855d087a000c9e5802f002a041c73c41959d523cac2ca90ca820f3ca40c790c881bf0abc82780a30d524c444e2822b2631026613485a12f61001e82e904f000e028a044c0151b2d001e6ae86a9002a001c0448099089e3eba04cc0150082154c2aa8fe72262449c0189319253611ac2cc871b1d4e131c26c82112192) (ReplayFast.packedGroup 6 0x2f47f68065227503760df90d8819300547358ead0a963aaa05ac917227a16a47f84077a3564fea032c33b0e8d008682d80770302044401e904f0046008404480b50ece189c03240b5a09e0084b324065ad86128427a928f05da0372010d04f002a01dc0888023006602d4429802100ca1b0c0648111007a1a2407440c9a262172c7f34065804604440108853007a0a62010c02109a2019205ac0770302044401e904f0046032436d80b506860a3427e85c9123502d601186db0d1200cc088803d016a03a63b382810942063c07482d0816b00540bb80b51fcd0326011904f2dbe005425186bd25260b1c0bb40b5ad9e0aaa03bc0c91b520324717904f002a03244298111007a008c3448077021a02d411d9126816b214c24280b480ef3fdc03b9162819303ec429904f004603240f986c3002a044401e811d0476356208ec689040602243b382610942047445988ad10be070c10882a51af5080e088803d099a0a543b3968483e7008c07d80c90d86044401e904f0d1207cc00a823b040644c20f9c0230d1200cc36190650b9607cc7e840c99aba008c344904f10a6560c088803d0532043442780b58912032405a820f04c2548214cc2cf0912213c03b8ffa84230c4c18c821119de109467c421185be08446c1411d823a54246e042119a4e36fc3f68dc88407158400a80330d725c020e1cd431a96344c4348cea8253354416f8cea81f7044401e904f002a03ec1089127094608ec5ac9161094204a401994af087a20341018299038504a60948cf4853316a4101804d1bd9084607d8111007a413c01186890422017c251823b0ece23845ac8627099a5b0c250928f271604f414f8d7b053236ba14fc03305a2063a14cc757017a14ec6d54211a09e00540118689219205dc00a8211011202f60b287572a9202f42c942119b3643641578d7881f7413c412829f0046413c3448299042259940b292a7092a03ea14fc8e516ca359214cc48921ad03ee3ab80fb0a3e234440795492cc903eeb3280bd88c64f52054d2cd01f60242032c8530dbd013640680a91009008e80a8023009a214c0564023817a214c01180650952413c17a8dfd0d621eb48314247884a0742026c04d211a005484a804d817a413c02684a9004601b425480c0809b01340d8c131209d013605e8853012e008c1239397209e005489782df10a61e8402681b0848f02f4429802300ca091c25486b1002a0bd44ed8df905be412a138c0150d621584a8585cb1cd5091e05e802300ca12a442982f51bf6415c16f869b13b5090ea8f8928817b02f4116c22d0fb504060c4804108d6136498c85b7086e4c543b981ef072e095a05ed015017a008c080904f260a1e84a8a877d0d622c0c5264101a09e008c05e81010486040435893050f42386c25483450b02091c0c292cc848f1e84492877d1815090e358809703da128c27781b082031ac4982803b0f4202ac02f929d258e139c50f84631476040492887770dde243425091fc817b405405e906082a7156c22740bda06602f46ae4141828212ca094cd49023236ea05ed6e70252413c01186b1058e05a405584a32f720abca57880d11f602f401982af2e02054c14c85531ffe062414f4169adbe413a094d033209e091c47280232dce04a435882432f720222094c12902d2384a094c01500661ac403397010ab6054c09491ca848f413c0118247055a48646bd4247acca1224a57880d11f6005486b912b129e128c0644169a95e203445b885f11f600cc35884250ea6253c18c831527aa4aac1308247087a1664320855b0c761c843e6840105d2215c3c64129a95e203445b887d10be202c01985f9084a1d4c0e8831927aa4aac12382dd04c216642cd85a90b4a118c24a86410c761c843e6878d127624f443a8851118209c41a9836b11b213cc1e3816908be04a41c942c78066144a155d4af10122244406884d007a500426387e0853f16a40464131802a3882064c2cf220901de16f869d273e47444028261235201dc02791c2818b140c053934d0262147c06280c9117e0db443b882d021106fe1578015219e06fca41429982a6458a011c023209e09ee25080aa84cb06e494f424984ee423211ac43f086a0d92024c0151bb23c6c7968eeb02323cba011c0232ed605fc982904f009208b482d8e7d2066417477d8555067208be2528dfc809340540018853209e008c024939702fe00ec98281b323e24b340c2876100b239f411a90410d3a08ba120c5031dfd08be7d9905f0676178c5dc40498092413a03ec015224d012641490408047214c02480ad004602246cf80238092000c827802300fa42a41178241270101f642980ad272e099400a929b22623a9c2be876b045e14acb0e90c9098e55ac794936d014e16642e886132e4d016600a912e8047413c0018049272e016403e80230492428a03ec0030092214c088807d209e1b9402cc01500b209ec011912884f70054429811100fa411202cc015272e09ec011805922561abc25988af100e449ca2d8ea684f70054429811100fa4102132c015208d0906baf936c804701049cb95d12632173401184e88367549c2f797a708dd01f69cb95d126325d5c9b5805f09ba16ec8ca847b296a0d8c14c40499aba413c024807d094a09ea03ed04f0092129400a90e7209e000c429804900fa06cc00a84a5225e)))) (q (q (q (ReplayFast.packedGroup 6 0x45a476181ff043e1a64028842d24ce4ecc8bb8f93100a20240ce81af089a15f40b891a9100605dc4a141678d1221ccb8b973f0b865d9429185290e861dac0b384b12b1e25da09bcdaf0d12092c0f58db0816702cc830811f18ca12bc09b81b1027a06fc013822c837f3194bae41b18eea0f042c4852e826f31943ba82c1088206245b18d5d004e14bc2a99637026e55ac94d81be826f585c1cc84d927ce4f2208fc1b12eb502ce8308d5d20b602cc10181c1026e1b1c08f4137816604dc0139637091e258a101c2030d8e170c3a19764840704dc10740b381661b1cb8b973f0b864bec19e976502ce137c3b185290e860d3c1cf8712816709140598137826e1b2c233936c826f123c10140b3804e58dc25988af100e4ad41519383261e0a8cab5813d2c8a13848cd8531242e19740b380b32b5e04da122c245041f4c3c107425da0ce1ffc7af424baba65cfc2e197650036137c26c876326f509162a994392c3a13643b193e70e8508b6b1b848f0e39087e7a08e351d860846a4d9168824f049c8b4420f804e5c042478fb88407459c2ad917283ff36bc0af8ec28283050480a41f5895e1a243528002830305740c0828883e746a40f94141828232020f9c1a702b6497c04e4141a06605040bf41e9894a02aa0e3c2a307cd050605584a51bfa050405581c70d1e21ccb1384c703d2048415f87eb2c0604f43c184a11f1e49f479e41e9838e07a4b1384c723ce1664250868f0c7a142c3f994ff118a22bc151927f2c06194c09e87570f0643520f4d1e70b6e171cb1392fb0c8a011c285852100c347dc0309024839f123c3ef41c7838e4eb483041c7a6d204ba0dcc48f1ec501861a78459038e13a43bf839f2742130406a81cf0872111c0304141837207a40a08d5c83d335740dc80ab10e607a40f984a11f6e4c3c83941f383e64c3c83041e9840a07a40f9c5550a024184b9f9717098e07ccaf8964509ad07ce0b081651ce907ae34a8dac837321cc0dc80ab1aba4bec7d980270d1e0ad4b80855503d3128482e41b9837221ca0e8c48f1c05070e34a905e837f123c74041b9a0c206c62e182c11dcd063e2d891e68307005444341818ea21a9429d417f8042418a0bbc1cb03ea03fc03591b5158612c45604169a2d645c4b9f9717098e57c47624167895e437403690d480870b0c9f680930086065a0adc5012f7d054e0b681b928d604d20a0c0270d1e53148124115a7b24a049fd40f58686045472593f12a2203d41b2411d8d225e2416f88fd10c24b9a084c7570b5250040848895092a5a02086c7a10d7a000a084d463280103ee34887e481d35b0c17695d081cf08b400340dd854a09a419d859706250136026815a811b1d4c3aa90ae80e706b40538b3311b61fda003d0152066413c003816900935ee40554023ad860bb42964021802a5b82003c021260a001c6ab87db094a001c6fb800700461f6c010808d094613bc344807301ba1b0c81d8fad207a01240ff9037250a408206ed03b1f5a5ea481c407380461f6c0038021260a023425186db2206181c36e83e900e50236818800780425b9c00393051ab9001e7d98dfd209e4e7c406885f004605a400386c310a61f6c010868920c60b7c046928520ca0f5c812408d889e418caf782610ece154c04680a583120972003c853209e00cc3ed8021260a008c34482450dba021c1f480071bce3ef40268fba80e71e8498280732e32021c25088052352203448288fb220a10ccb72891527f615040734073894201ca046d39f100e22bc052808d2a7238e42ad8e30814b4e7c4048821100a46a4406884d054e00cc22787d1014a0b7c8e181ff001a002c76394b30676057cbb740a5897245e2046ce4102a63922003c033010e203447d857d0f4202340038e34811b00cc0438809104220148d291a9101a217c47d80672e0202342a582df2bde4fec8e190d903a2554413082630016014c20e876706ae02943fd833b02be0424061408d8066142c0e5917521b616a4b39808d0c7e190409e817103063d0c12580a5043e23742b440a980f25894b0d407380be00f4088818311c21d9c9c58627251e5b0a010d0332dce0084429817f01ba37dc011904f00421f6c0548853007605fc966809101ba198402f884f253a01cc36186270c6207a40f596c3094213b41ff8e3881bb0bd481984e720b639f426589d301930b7c83140a9a06600843ed803b02d25ee405440c58996274a05ec01521d100868278021017a031400a84a521d1031601084a5017a0084254904f00461a24b1e8d89002a43ac1c78e9a817b5b9c01040b5aa12140421988ac8043008481940498ab60502010d05b1aba05a405a97b902d2008c02486c30d12413c01090650ac2542c73685cb1d8d02d6011816900921b0c8278021002a008c3448e792a1615848324049a09e00cc22d8049016a128c71a8e37055e021c4068805087a23ec1a840b5836201260b480492f721f6a052cec31d8a0196157804d010d0126827816900461a24010804909460194a85945b0aaa12848b5804d22d101962518e6d1d86152c76240498d1200cc00a80672d9e09c4a579701101a2014404880b0aa6155447d885f120a469441091c7016a1af406481610996059c03280dd017a012413280a52be902f6265816100660312032c4cb02c20054b6794af1012208440291a90066) (ReplayFast.packedGroup 6 0x5a54a8d8f1a8133211c04c41b9804243fa077c5a901dd06be25781ae836312bc0748016835f039c7b5419b804212bc00b80e71eb50656b6f8168817b008405e418380423eb20bbc0211c3505a6010903282cf0aa41568fd8828b378c08c8f56826f05ec29741298042420a093c021207504160108015217503ce87780571c3d03a60738f5c814712bc00b80e71ec1008601080a280e34a6cae893192eae16fc03840c9a7120d3c26f94c880e3010406480712b7a03cc1ad85f101d101c6b61807123a9038e23a8fc1055a3f3a064d4091349028e00a9041015a005a038c35b01d901662838c5a804b22cc45689052352028a00bcc81091e005a004d02b1ff600247194017a0be00946ae801702d1000e00186bd1c51005e05592bb00e2066c02c82fd002e19141394071894609ec0f492bb00e2479c2cc819b00b2005c3549063019238bc3ac8ff68193589c26391e70b32005c0cd80590d52155414340718336016400b86a920ea3edc15482672a823802034c2a901c500960558017033601640b484a5094201a497d89451012200c40291a9101a217c15786a9094645ac7ff8e370ffe00947ca4069894212940b492fb0336016400b82af024e16644a28807115e54e440291a9266619bc4048821101a2414426885f004e1aa41048e311bd60654221963b04ce4a6c2348e391bc6374c26383e9042a4092012c2672a8a106c0158051231e07e4b804017802e02aa00dc74120b5005e640906102d24c3c257819b00b20bf4252801710a60bd40b481b105fa12bc42982f50bf2574c2e1973f00360fcc26f85eb0df21d8c28697650cd61a241518dfd01920144a9f826700d2009200bc01723e205a400b93ad0336016425284af008e57cc42981af2056123c09b81d11ff6059c86b402593ae255c27880f105ee231c4e6858b13b9005e0b4930f094a12bc429819b00b20bf417a81b1094212bc0cd805905fa129442982f502d25c5c00b85830fe6046c4ea817712b9005e0b4973f2e2e1164ae98025002e170c25084af0336016417e84a510a60bd403897c506f61e7c0948145020a1b0c31386310b020d145178a2d146627a41b781ba820b0dec4f781050c6620f423d41058336016451d870b05fa17b411e829706ba0e041c381831426238c4b08301020a27144bd83e5059905164ed86c30b020d144ea41298bf212bc429869d028a36c2038c2fd095e214c17a80710d121b0c2c08345134e275413382ff2e0204a2038c2fd0c7617540388385076e5dda0d8d02b0536267c09b82df03a105de0bb82df07a2378a0d7c69d0a31060e0e589db14961f8c52683a1046a0f64509417781123d920b4c19b206503dea1b954b01ed059e1529540828b05a48b141418ac6157471d4077a9b2067c03b412f8eea1b1c334411f83120b043ba8f19256203c4b6840e190a60b04bb340d9882e12b2069c63d28063d2a059c2b31fa901f606c84e680db0f0c10d405980b24052030c2b704a10166640814100b2018407081ed00da00542558df880db047c03e92051eba011c39c8015023601b40bd82bb0166034c0818fe70452432208fcb3500f90386251806180c202aa059c34f09be0fc2030c4a500c102260818e7c80c301640a08061206601f400a8e21240a3d74023929b27f201b6069801504463ca2030c059028240cc030806d01120744a168e348113011c95b80892536046c059812f2f32073a059c0470e724adca1692bb0f0e4364373834f1d863ff41118155067612ec7a040898112011c95b873280db4da48354061894201840368089026e074434780512f86220a044c047256e06e2036c0470e724adc95d878725360d3c08d84bd0112011c39c902500da3ffc762817b020608a2044d1e70b321e1c023873925760d3c31e868f011240946f58e31056653da044c68f00a25f0c86a8ebf1ff2088c2d6406189425d6c03091631c5e590ca7f88ad23521ffc8ae406d9e863b141118e3680c33d7c29091e70b8e16dcb1392bb0c8a011c090806080b3008481981410166047c03e808900da3d7402c930f03060054632878f256a201c457912f0b860054b9e873f226101667ae8059002a12bc0de912c80db03842548183002a0cf43639129002a12bc036913081c30054897818325f64a6c25480150182412495a8807115e44b4753863d0d1e53fc2a980e105d644c479486d1129a192a08fc4a5016702ac25080ab0282047c0594127a3424ad208fcdfd1aba416c82e811f024e014494d8ec5085a3e52093c0510d1e5f0c7ae411f823e051409386a507d245e2093c11f004e21cc97d83e922f2049c7ff414582ce1a94350917125f64a6c8bc86a122e21a242be844d0e5a0d3c25890251ffe3b140a2833b02be2ab47a1416780a2009c09b929b204a3b1415b814502be5c047a193b30aa6156c0b894392a3214f48bc84d909f21b445694137891e45c208fc0270c7a1a3c08f887325f64a6c1f4813729365ac4b8092ab0aa6156c3a796f31e8904de7368ec7024f0ad432c411f8d1e18f4013811f204a0adc0a297012556154c2ad874f2c3a3d1208fc68f0c7a009c2be9025056e0514955874f2c3a3bea059c0b3026e047c344964f024e3b2c8ba41278d12593c6d7929b07d2049c3738ec30df648bc7c9411f823e458209bc0b320b604dc0b390d92536009c34491751c6a)) (q (ReplayFast.packedGroup 6 0x159c09d81e72e01008e0198003094241742ae970105464e0a010c0a3002d001e7ae806d095e000c0108017000e02ac05795ed0046409403d8ff301fe3ecc28b8809104239f40af8010804712bc03680ab015e214c0c1812700461a240108699207a00c401084af002e001c14980032bda005499a942105b20a8c0439035205e408440288090ece05948d4882100f639dc04d80ff2e49008e0188021095e005c0038293000657b400a808310a602cc87790c500461d9c28b860b1e4e01ec7528809014e03fc19d96a281671a240108699207a000c01084af002e001c14995ed089a1dac2be845703e21fc40599020815f02bc0e184af10a60b3a057c021095e214c0579104816724b417980d4815f008434a90388157065401084af002e001c00186c72bda40947f987b913de3ecc19d8e7c81475c3c001408d833e4eca008c33b0066031c06184630022191a001c00320c100967c98daf260a4582001c00302d2122400b80ab2f72417a001c0ab000605a42518fb30a96418a001c025045e000c01280c080073574001802504f612bc0dd96e70261009600180f504f607d46ae8025011a05fc05180d720ce5e0c28a90d527d63bfa051c017095e039c05180b51f190236012800304f603d40fa80171aba00ec0ca954d011a06c4057855d034e58ec45a88450166128c11d902d01fe037a059c55d034e005404b84af002e039c8119693028639e407c8ef6815f005482284a320e902366ae80032a9a009413d80f503ea0b7c03680d721aa0ab421192e72aae217442f819f24fe22ccb7294850e9e154c09b8efe804b000c13d80f503ea12bc00b80e71aba023400a80250172033425988af258602cc05e80af094608fc0c0935b20fa5a9c74740b3895e005c07380cd096622b405990188173005407a80b904ee03d480840bd81d6424205cc0f51aba000caa6907d004a116c046807f012e09ec0fa84af002e039c01d8195214215740d3963b0e8a22d42838845015e08ec07f8ef303b203e40aa8e72815f03d412f402581ea04a2001c27b01ea07d4257801701ce00940698f5d01725b9c06d963b115e49fc071825304f6065407a81f5004a02f406980b9002e12bc0738f5d002a5b9c06d963b115e49fc07180bf0b520aa47118e27015e000a071c4af2dce4f646f340db84f612bc00b80f501ce009405e80d31eba02e4b738141002a008441380ef1c4902e600a8021017205da069c025018303d425781292dce37ca05fcc8d1be102f66ae80f52d3e005a012c27b01ea07d400b8067018200940d8855d034e5f0cb1d8015001a000445788ad116a49fc423888f23522294422809d01b6035c05e80d3055202fa069c01501a502f606080f504f607d40d881a72c7622b48d4809d002a025c05e40db836258ec4568015049202ce0f99016804b0094060809704f603d40fa80171aba019c1f182a3002a01b42ae81a72f8658ec0068001115e22b445a927f108e223c8d488a5108a027405980bd049202fc069cfbd09463eba05ec02109de128c81740b3834e02742ae8097004219bc06b88c52d5613ba036c017095e03d40744025818209ec07a81f51aba005c03380bd00da11cc25180e3004a15740d397c30966003400088af115a22d493f8847111e46a44528845013a02cc0868167017e4014bc18fd88167157425988af24fe22b431e80d703e641f40598fc6804b12bc00b80e71f2a01fc257801701ce034c01280b529fe036c7ac40d388b612bc00b80e71ea63db42d4838d0a02034a071c01700da128c239827b1aba03d40fa80c1017a025c25780e700ce038c2ae81a72f8612cc0068001115e22b445a927f108e223c8d488a5108a0274082810d02ce043c05fc5a92ce6086c10c9401092a0c142a380bf03b9043e7ec968d2d263bc407c8e6e821b3f2c83e85a9071a086c32d83c30772076a082c27b01ea07d407180c10aba12cc457927f1aba02f431e80d720fa02cc7d440e3802e01b425180f5095e039c7ca801704f6357407a81f5018202f404b84af01ce051404640db80fe045429c9404811b005c07a81ae80db09ec0ca8d5d01ea07d406080bd095e005c0738f5d0aba12cc00a88af258649fc03680db01c6043422a87f50b0e1df45ef808d020a3f3c86590dd0b520e340574105a79e1d4c89a408da0fa023485440e3895e005c0738f5d2266433cbc1909281b722b4257801701ce3d7400a802503e6423a036c4af002e03d40738f5d0182069c13d81f50aba12cc45a8845115e211c93f97c30002003400a81951aba02f401d80e301b601b408687f503b604f44d0406d9fde433c84985a9117201b432d40db895e005c0738f5d002a157401288c50b523f0205ec0210dfa02f40cd855d0966025c01084a3034e22b48d484ef013902f604b84af002e039c01d80211eba15740d381050966005441788b5210202f442296952d2622e478d8e9b027a036caa540c184f603d40dc80c10946043a060c27b0181043e8b590a102323fe207ac0171aba065401d8279015502a60ba80f4804701ec087829302e202a4011960b0bda5c4a0dec1ad26b9042615984cb02c604220ddc4af002e0bf407386a900423d7400a90eb2c7622bc41981bb017a5e0c85d96a7058a3a6c9d4874b02f23c6a0ddc6a9095e005c17e80e71eba58ec45a88450aba0054010954d2176) (ReplayFast.packedGroup 6 0x40c0aa8c5b1966082c666405f9dda39b4637819f27b6040c0539455027e204c40b837d098e207c41988431ff218e409581d7282e0e8cb5440218002072c337806d09324b34a8d8017093604f410e81c100be0b7c010405f966a3a2c850908d04163c22024d43701f205cc9f8856d0a5e0f4c68f402b98fa0454644401b8846000e17a8002801b00ac02882671001002636980250969000e1d081cb033e261c2a689d0800300046fe80092a9a478403691f10932000c851912b0146435a001c00305be40cc23f90c9225a1a5c15692e72cf65b72004d54d0012006c0248499001a0b7c02f93331032217c04d90d704fa028e07d916e81375534866827d2f0a44da02fd54d193a32e413e80fb19c50126055920302f6063405a401b80125534337801b05fa0b7c34b80490932026c13e805e81371a5c16f933304da206442f8317090e108c864405f99a2023c6594049a3e20bd436d89da8037002400d91e10932032200dc02300120aec0bd818d013500260e5866f23c2017c004800d05be006ca8d849b019e0704010c2f5130d006eaa680d3003609f407d80c6801b478480d40098cde072c00482df00be478402295232ba24c640a5822b05ea00c44cf4009a3c24052000cdfd0042002482f800120661234640400980420004004800d2a461264151905f0092405416f869704d2073482040499fbe11fc7f3400d8002021c01d979101a6008c00a80a305be1a5c13482a52a9e54fc42e800d108e46fa004c0212d3d000e841847f21190006023804900025e44001849900123fec8518ccf21ae024616f82672666108c152976080135e4400480c905be1a5c0488375090e0a948644091993232cc21182a5291d00260608c6e80070a6c337800305ea035c4cf40018092024424c8001214645bc0048cce800302bc064800119a2032e243912c81933244243908c815f19bc7e28c6f1ffa194406540918536011c33780030db626b459a93f90ce21a2c057404984e6012402382732f2202440698023010e2cd416f869704d20a9405c953f02aa002c06e40918122012400a40919ff64dd400a92cd2a364a6c24d819101223f140478ffc81233f047758fcf1fd605247354021812200849b494730bed026e05c80b30446026a048c09101910336a3780a126850326036849920be030e6408487208103062438fe6816b033411180b4815f030c0608223015d024603684990122417c819847f2081024601d8739204a2cd404893f9259a574498c80c9004a14a413784b5073e0ca406a40998af245f2047c2df12524f74bce400184d21a5c154808f000207f2047c26905be1a5c154809880d34bfc1c5942a800f416c0038f5c80430b0c0108092804b589c2929202802f1b4c050803b05264aa48dd4007800e005c982818700da15ec8fb849b011e4814a5e84b5003214b4b1c86cf0d8a1c5c946877902720f7406f4017800e005c2bd8cf30826001c00b802500d2126461c8d890902365a034c0170af64bec61c8daf1a8e12d434486d300d235b2012c07f0af65e9424c849b096a1a2436980e31ada0b7c6d580251b12365c6d9863d26262404483927f0c36206c9ec85072946351c68e819d051a5894a3340e38af612d4369849b09325e94337929b2ba24c6402092fb2b9618b403a807900ba045c0788d071ada36ac0128d4702020b7c15482d71af6038c19d831b16a9038e57f959f1601037e0fb81fb2dde07248fc40dbac3a50e43b884eb09821caa001c0030b4d035e001864e81a7000c86840cd80063ada063c00322ad030e0018cc68183000c75c40bf8006451a05ec003092102e60018eb0816b000c79b40b380063be2057c0031e7102ae0018cc48147000c818409d8006414a043c00320a901c600190588037000c892401580063ec2003c0071f1a001c8af806d093201b400380151b52126c6398e2f003601c48748487194d01c616f91f7008e4794090931b05460dd46288cd71936524462e401b802a31cc0038da923ee006c84f91e1031e021a00ac00700da36a48fb92cd2ed6126c24c8185201200540388e3d1d923d248bd814921bd01c624c90091c5e43f434b9523054619bc8fb84990076574449181b3009e07f4018c2610c42183403c955d14890056003801b0029001e7ae806d0cde15ec6ae91f7260a061c90285e9000e0a6c25a84990a5a14bc01880e504721c5c36c84eb0fba1bdc2f7829c800f47dca17800680bf017c01d931900e216fc1158221232a03dcb61409b800631fa04cc1fd0626003404c885c810f43f42468cca80db000c8274049a59a574429286428073000c8a04031a97a061c2bd972b0969008e001909480431b34b9684b4803736a4ba79016802f000c6cf4015a13e478411b9034800f061c902857b28de599c3bc400383d237f400b800300920652001c17f003605a422d827b000e000c229905c8007416c001801b0d3a4052001c02104f6000c00d8007002a05a422d803309623ecc0e1905d0062008c8124031834e01fc0ac851727662014405805300aa46a44528843013a597c17186730cf210842824023858204ba010c01b0d3a03d480a401b82fe001c13d801b01ae417200dd01502fe05a40038023004200e400d80f48043001c011802102d200cc3a08ff6804705a407a8033000e005400184892082417c363802320ca))) (q (q (ReplayFast.packedGroup 6 0x1e142f1824f149229143dd86eb1421014e98c952705be41940298651054e26d4acf80d080a727645228a472b3e1e8c524404d893a418a024ca4b0c12290a01fc6cd28d100460368005190200448308187206618f4337966701764c6424d95d10082166438d803f016a13a497d84c1263e012481286370dae5e52024c2ef2bee0b6482e80e51df500feae893190e3616642bd80a30d125e548128113065a10e41ac80bb069a00fc0c494f903ee55ac20781c7121d00fe8128fab2f2500460c380051902004401f9161214a1264121912c807f00fc34486910d1a031a01fc005005e405416f94f5055e1024406880500aa014c02b885f235202f4aa8831527f60d5444e402189364282008c02f009215ec24d84b5093a1a240088021214244a42ec91688043126c24e857b096a1a240089061009200bc31e80212ad600fc16f82af081241fc02b8f28807f4234784845d106d0086344857b005e05c4b0e874f255a420c98c85990ca623f44078061021a4092008c57b005e429c8ba916b220a53d41579319101a23fc2cc88fb1e86084c32d40059902061c017800501ce004402697a5202a0b7c03991770d36091c86c80871ffa00fc14697b904ae589489695f72ad60082043d01501ce0134bd28011005e01cc15386b5009244b2039c2df29ea18f415786910722102440692ab0b52013c42f8905235a0c5448a87a92001013600880e7009a01cc23f8499211901ce073807301fd01368b7804d214501ce2cf83908023405400882df0073118405d84e70036025c17a80c520b500460738461017601242bd84130022126c06d956b0072423489495e51e5100e6ab581290043549449440118af60292002c1870176025c00f801104c20a4c1428191017e021c00a800501a600e41f69285023e0084365809d0aa602ccab5807300e100e60c880110526021c14280150b464e9401c419180220a14149801b2cce556c0c886cd0936126425a80a30542154c0ca916722be14040b082cb28f90656230801b04fe58cc3cb847f08c202ec2739131224e44a434984cb2dad0646149801f22de03fe23f80e3893244b2008c01f00da418403c80ff2cce118400d86cd0936038c25a80a300f607bc8ed8337066a0b04351902500223fea002c5a3056200120c7c15f0f15061e00d9062830732448468487214506063228b032e7245920bfc49b20b905f6820848720bd05e65f1906482ef05e49664175a142531c7844173891a45ba0b4c49b00d9059ea6c8efa82934ffc8934145a8ee3d720a1c55f08522c220a0d1292b9e3ca209fc74b1e7504ee24c91288273061c2f441378206069c3ff93bf2c3104d6666842d18c104b6053813f033e04b2098cec3003e397a097c42d20b904ae23f905e825311fc8514127834e5a1a08cc1550fad045e24c806c81bb15ec06e4113831258e43b295d109b2174c98c410fa63257442e684e8821b10dc20540cdaf360332082d733193503be05091e1093a03ba080c6bf12b503de24e806881eb4aec07640d78d2218f416f8423055a03ec973955710ba216c0d381a524fe46a445386570d8246dc8e180d7122a166c02a959b2582179a076d5d126321c6c9669523008e08dc22c84e9058a089411584c1032e01e424d80ed06b20ff4a1a409185ea297a025c29300964c44191406980d20242018d3190bf201040a595d10bf200c403c89ab2aba18244d740f1a7120d3c38f94e480bb4f048c7405b8b52594a025c04b08d6137423685b70b8e1b4c14991bb093212d424d80792c4a017402d84fb2f16161497792ff0f2647ccb14874d081a0cd2040c08110264eea00bc499002d03be24c9473064608da071c097057a1b3414296232a1e0cc4223843901c64a5402e82fa81d75e9436285c5051a4b5449f91c10cc9038e14282bd007e038c9c240e98b52500415991ec81cb06b441b9387001e4cea071c25505f50386bc487570345037e16f863d0d22245432b9551062a510c938959c81bb54641c140d78c7a5852067c7a1019d03561e78038819f19bc28840af88b601fc31e80ae81931b24b7a40c7adea42a203dc4990da63fccad097a52bda0a4c03d962509ce12d41d881ef03ca53acb91932d026a198c262959f035216d2060c6d32e7e4d44bb2845905824d5205ac4992ba201042d7966700f646ec369829305ee08ca057c8a3280101a6369803d23760a4c24c805d00d201e2055c19d2bfa1842051c57b0969024614986d309320242008c15f0aee4e8c008409180f212d4034857b2d75017e2bd86cd0969012624c80e680430b04b0b877502fa1104a8c81132c723c64147871f01c20d6c1a6401b893a214a004c0071aba00040e5802100da006c0bd804900da00247d9901519020224006402b88460a9418840098012033200dc02100da000402f929b1f66024400d92ed0056026e10b90608057316c0cf802a8037024416f9437054602840c681cb0036099c999800d1032217c24d8311043a07040e987d903aa15e453640918142405202fc06d00be02440c8946f1cfa026c0578c808137324478480a7027e51541be84c7282e4282048c09b0146313c74980911d15028e05180ab015f040c00640ab8146006e16f866f1932006c62d40a399223c24812881d0c55026e0e5811b09320024812849b043a07044aa809b189e3a7c2408ea68137) (ReplayFast.packedGroup 6 0x40ca02ac0152066061c026802d004e014402a806120c2102415b902505724052030d6b120c1013600a802d009a5c5c819404d80da12640be4015800a39f400a804d20ba01560138054809b013400a81870162018499982df1026080440382a72b06416c7d98145021657dc24080632081018680a804da0ba0054013804d00ab416c2618efa809b013402a8015030e02c40b5905b0a02116c028866f012e01b4366803f204a0594a2b897b03c6201201fd5f705821b34b11924f007d013600a804c80ab015400f906080ab005482e804d9eba041c82d4015a0ba001473e8187002a0b7c10082a7004e014420482fd009a3bec8309583012e3eccb83806d0af6077a026d33310260b7c100888f004e014420482fd00ee3d7483082a3004e560c3ba93c90b32119426396d92956154c2bd81e100e1005600a819d035a069c02a80ab2bfa02cc784801f0099015600280b91d16397c02f8130802b0054016c0051cf900568c788132b3201bc00a9025005a01b403782a300aa557c36686c52afd015624080e3231e204c403806f056a3d747d9809703be059a016c88f054601542bd802d202a007cae68172805b15ecb6884c727921664016405588c2008c00f80bf2abe1b1c2fb4015827a061c337809707420adc158814d02b23d7402a80b301b2005202ac055009b01347a040558af602c49cc4019a86200644024041a0c20c847d94005822e0012017d01506ce417200ec55f044d001600e80051eb900760368005017600bc00e81870cde05a40308055009e015c8948cb3034e4c640208323029601d494b912b2416264c304899680c3014402ac169025d014e065916e80630a140184019914a46a400c401d803a40ca010c127277e4ee200ec01d00424234010801d00ae10b40b49018804300848208057090210b423f805700da126c0368005026a03dc8b3402f803a4052010c02102fe01b2010d2991016471c40291a9034e4d6c0a4401d830e4a6440291a91252410200cc5590a02069c0ad867b28150016002806c8023116c1264005802200740028051005e061c20490148023007400d80192cce416c0b0945b1016471c00891790862126c8b540118032004400e966720b6516c40591c720ca058431b8431204a05bc220857520b9007600c905b09364174002945b100a46a44a182d90a02202c8e380212cce0074830803f0d9a409425a886b0aa60a4200ec00528b620148d4894305b2202c8e380190176599c830803f204a126443580c122e6121c89840118032001400e849b00a600441088f4080a73ceca4d915c8023126c008850104810046002849d09360044017956b010a201403f8049af7a12648204037893244ba00ed56b0032001402880bb0106007440291a90936006c00891c3128605d416c96670d9a00fc0cc897b0cf22604922923f12224192010c01b202a4ccc831401d80320014a2d8f3b2936126c8ae4019800a15ec010801d093a00640ce918f1026201c02480371e810126002849d003206748c78813100e15ec024970700a64c3c812815f1caa022a029c57b00925c1c05d80da8093001400e80671fae007424e9175003215ec002819d231e204c4038499225a121c8b795cd25f642947fe82df054e099c2bb941121b21a6c04c91768033007424d80210af60014028804900323d0401b88052352470c026c05f1e1100de01b80a51e2500de01b85771e3e4c3c77640198af602ecb0e817128725b6ca3387170b821d2400c80b7251e13ac236804d27ce45a2026c7490f16057c026970720c101369f390d880933d0c8ba916b2e0e05c4b6d946721b61704947818e803b15ec00280bb00925874a1c8717009a014c40291a9231e0674a3380b709d6519c00c846d0b3202dc00e857b2c3a5b6c3a4801b28721c5c03386f90b6e50340c1839120c5014e4a29014809b15ec024961d02e2006c24d800500ce02ecb3380a30da6037492295a5033a56640af9025088206d483240498036126c010800500a200bc00884091e12028c36984991e7e121c7944021805e051c0428005293620140248021090e126c09d4049800a01448d4857b2b9a01348e190148043126c8b34011a2d6526c7a14005830e00440368c81093a001405d849b0192008424c84b50af6012402980732ab6018402a93190b9a549c03c905d04b6419203cc06d1902008425a857b000a004424e818709360124039905e80ab440402a952705425222039d39700f6420a030c021002201b464086650cd202ec002849d0936032425a857b030e012402984992ab6549c02a936b2ba2010408784c102f207bc03c83250702096202ad0ff220e439cb17910080a71e5c17392450dea1bb43798665021e420c03d85b28093032424d849d0c8a072c16f80490dd6567c91f9245082227444ef89dd085e273a024c4990192126c24e8049272e43fca5c910680930b7c25a80972ab6014c883917326321a5ca93804880a71a6c47189db24ae5e8a010c06d19020044064849b030e127400286cd0d8a556c010908321fe441c88082df0f0a014c02a8a530c2a290202ac6eb2b3e49144e889df0f762772029c0c90d8a556c366849b093a197402989df13c227743dd86eb13a1014e24e809705e9008606486c52ab61b3424d849d015a4c649b595d12a4e197c32e95cb00a6008484690a92146)) (q (ReplayFast.packedGroup 6 0x6404d8fb28033003417e866f0062009c0bb8c80801b0b7c17e866f001600c428580970032003477d82f5190205dcaa190251cfa00e419d90330ec22732006c01905be004c0189333001a099c40c810310be00ac00fce7d25da409200ccfb3001700c401a802d0026072c018850b00161934966400b8066142c273801b005a00c48f080130396025c08d803b00163c7c7298f0918b608c408182df0121002e01d8013006247840cf8019001601449e9801f19210066009803b001e00cc3828ec300323a7a01dc033003600b400980631d8a334c2fa8f42806701b424e850b00da00c400981cb005a00ec8f892fb23c2025c24c80f5006600fc0078f3f1e52023c784403f802600c47628cd304463d0a01dc031006b47c401896a723c2006c013403380a63342016c02d00624fac819801b00da4bec82f803123c2009c24c936b018500b601893eb2a86006c01891e10032009e009906120c6409408e90148033118428584e7003600c48f080130396025c164952320c60bd473e90151902046c16f8018802b05740ab8e9280273d74009803100da47dc00a802d008e4eb409092fb26363b0c86c8ffd0936589c7a0833b006a45a42638026805b004c0c3801520c200c403691f70d8a47c4a7d91dd005a3bec8128fb31cfa40cc82e80350676132c013402d806253ec33791f7012e05b49d382f5202a409473e82df02c625b200ac03320bd004e0c380311eba004c016803f002a15fc01d8c80802b3d740098015005a00fc019803100da142c03f8c9921ae548c24c97a5054643240c08192807f0b7c17e863d003601fc04b93331026228417a8946805b0054009803100da3d7428185010082085c9998813103249fc42f890501be0a8c04991ef030a3f4200ac013006201b47ae978911e646a4999802d002a00fc281850100830154bb58153199900febc488f323524ccc018806d23ee142c03f94052f7a00fc26384e72bfe038201fc03f2c4e329201fc4992ba2439a016c0132f1223cc453891511f2471c3ab82df0c7a00c40368f5d00fe01142f4931b027a00b402a850300910056036803100fe010463797bd2ed6140c77640138c7a00c40368f5d23ee00cc03f8013007e40943ab901523c23fec73684990da6058c7f391dd08ba3fe42808015092e5d247ef403fa8da54ec7e2401380623d74009803f204a51b40909082807f3d7400982050c7a00c403691f70c8a142c03f83a10eae012c02784c709ce116490180f107c204f401f84970a06140402ac49b1e7900fe22e8951067600fa027c63d006201b47ae91f70066013c0a896272202420c74f84990da6439c8ee845d037a43fa027d6271e3d012e26a8030802718f401891f700fe012c81287570212004c07485010a0608c40a98ebe809700c4a369014806701b402580550066013c280849b1f1d013e0258055006601fc322806108fe3df42f1868b08ba17e4018806d0a16025c243886f18c20b7c01e80ec8067015c018806d00fe11fc0c384870936013c65290ff259a04f40c280332179013e018806d030e126c31e807f008e4794236931b05461664ae388f32f7a575c120404b830e0154830804b08fe40ca025c5e308e63d74036803126d2011c33785f90a16025c8fb857f0366479417a82a3202a1a5c16f8375173e1b2432f866126322e8464c875519a9010624c8fe6807f1264753403da3ee02847b540338bc6140431e868b0eae5ef430d88c91136240428e867f08ed00c60028d5c804f06b43538206802b140422d863d004d004e22d94030029003e018800f002600c6281863d01020934005883927a500be981815b119100b68d4807f0a02572428e800f0a7e027a013d3e528c9007e8d193fa8027004c9a440198206132c52f401585665be2002c06d000a126c00a4005830e01b4016802f00320014ae8929b0936131cb33951d1df6416c82e9065029e140c0d685570a364fcc0134005800a40ca00cc02f000a19bc00c8069009640ca00cd05f000a40cc24c80191f6600c40174019805a574426e84e3005e4c6424c929b00321b342dd849b096a572c2c280fd27ce0a0c3c9835908761cd43af4019840a0102002c033003204940368005276a045c24d8140800b3d740029613003e04ac8204005803e01b40028ec1093211fc753401f805e01b400c866f000a01a473e802f024a00f47f991bb2ae6013c7ae80330119006603680330cde00bc00f803f00d2126c82d801920b900fe0958054803f001473e80551eba00bc7f9801f2df600fc23f8f3e807f118499881b7127202c4017866f012e017c8f19621007e0e7202ac117208100be03690150036418c02a806500ce3ecc153939f0d6a20148d49041094200ba033c065005a126402a80771df6410435a82a30152560a032c055005a01947ae961300ce41047d980eb0255019e016811105be4e7c40291a911025832032c18700aa4054830803300c9015602a818680c7006c882406180363e5202ad01500da0154819849926d64e5c7d9939f2f562014091912a80ab40cc98c859907224182026c01b1d89009e280952c802b320400a802d00aa009c94d805121fe4ad440291a9231e4dcc0ce95fd1e3d009e02a804d030e418495a88052352014482e93b9101a23ec013840900da416c80a8f5d2832599c8324055a0ba005401680552536) (q (ReplayFast.packedGroup 6 0x14003800d001e00042fc80092a9a002c81980d709364352006c0152029002e00d9063001600c40099437054647dc29a809701f202ac0068011001e000c00280190012001c01a954d217a00b47894013801600c48fb800d002214d4007801b0006458c7c6825d0d220b7c10b88191fee217cb5392e721a500460058003000a025c06a8031031a0044099802305760022008c0310016001400180d5001a14d400d809723ee028401e80f9214e1ffc78480191036141c0089082801b002c0018005001a0354018818d002602849668c90802700c40018005012e04cc01191e100110036006800b0036000c01891f72536332c8b18f8d2a464b340d382a3031600d4869400d80da002c018800f0036000c8fb800d259a12640c6818b224e458c7c680fb21a50036018800b0a6a003c00d8003012e332c6528cd3001a03e402c81a0801700c400580172a36007c0108019194a00c4036800b0042006400f8017019a004c84140198006001404b800925f60002009c0210032007c03680130016005c04c8027003a42f2010c01f00da004c0058017013200c4066951b0032006c88290a719a6436c02392b7003a3e5200fc031001601b40098579002e0264230820c803b108c0aa803880230044007401780da002c00985790062005c00086cf0969005e036801b1e8600dc283800b0062006400d812d00c2481498280630902334a00ac0310036000c002809723c20092009c03100da002c00a80cd002e51bc8f08019001e006c0018005012e4094004801302aa3d0c8bc833b056622ec43d82f0802f005c007801b2d5a005c308803100160054a378019003a116c0198f74802b000c0028097030e001c0078187003a002c01881a7003e005401081152a9a400200fc1a7030e005c00580310032000c00280972152157c00f92cd192209d4004805d2a9a0a2a00fc00f003a00640c3863d08b659f4005803102f63c2200ec029003a002c018801b003e004caa680290006001404b8001000e4bec8418021834e003c01080150bf500a600f80310036478400940258012418a00fc01b20c6007c00540218fb200aa00ec017001601b401885350036025c00e9523259a1264a8d83db027a070430880251f0a422c0798021223d009600b800b0062006c012917900c2050c853401d802e006400d8cd322f2018409b90a6802f002c018801b240a0074882801d002e01b400d8499090244ba00ec1cb004d005e0058031260a072c006c01b0006001404b800719a5002e005801b0006001404b800722c5002e018806d0006072c017800b002e0034665849901de449c23f90fc802f006c001801719950036001915e801700bc036800b0daa00c400c801d0019002e0368031005e478400c80030016014401481030ffe2054401806b003a00349e186d30abe401c1359180803b04f40aa873b0125002e0368031005e069c0e58019001e006c001800b003a1b4c00b8cdd0f0a1a34b9b80ce803b0064018806d005e0074005d1e10396003c00d8003200a460c66d8533002e438c8bf869f0015007600e95230a660a8c001906f001e157c3c2868d2e8e409200ec031005e478400c800f000633746388cd9003a1a342d08c5d10fe041201cc1a702064ba43ff402f8036000c8b180310032003c00d8003213e1a441b382df103200bc42f8f3b25ce434c01c93eb042e004a01cc0390006320a01cc0310032000c0bb8039102620cc09f403980060d9c80b4035884600aa019cedd02324d72017c0a7035500660018ebd000a341c026801923c204e4aa6802f001e3a7c0008e5f1d163a4c2fc80d68033006c00c8ec4805f4bec000804c805b141c04a402b801e0b7cbc3400f8056003c1028003000a025c00481868057000c82d4027812e000c0028006802b0d9c16f80148033025c0018018803f000c04b820500330014004400f801e0fec01840018006001404b8001000d005634d881711ae206448287850abe069c42593128027000c00280971fee00247ff400f8006001404b8ff70012006c7ff400d80a2040c4af93c28017168443f4003830e004c0e5803100da142c00581250006028400692cd0a66065a006c00b0026003c006850b0062002c09280130396000c03680a106563b0c35f945519a1003628580310016049400981cb000601b402186cd0782126c2c284b480074054009800d0846002c16f81250cde025c001400d8062004c0058503033e4fec4098833268e007c0058013001e4182005c00d202a00540058013039600c4036850b014251cc9b4811b09ce009c00c8e6d18de3f7c081889912b5009e28584e70026072c08d8e5318b63c7c081823112b5006600a803100da0284285936909ce51cc36682c300165ccc8128019004e32944f38c4e804f01b401880a1002602240098051001601b401880a105861b34b998019274e04f40e5947302364fa44ac833b09363afa00cd517068e0de419b4015801a002c00981cb006201b42858019004e3ff485280a12e663b0c00a9025067600ac374811b12a62564078807d020100ae3378013039600c4036850b093203bc00b912d2df6440a013d0150c7a004c0189733204a05a4017905c803300340058013039600c4036850b1dda3c247a080a10656394c78f82312c0a02bc44a850111f63cf402d81c51e89003677d800d0016) (ReplayFast.packedGroup 0 0x36849f1bfa000c82d806d0062061c00c80970006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30878 : (runProg 6 (evenMask 217) (s30878,get4 s30878 0) p30878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h85 h102 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s30878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R (R Z7551 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u65 Z872 65),(R (R Z4845 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1571 27),Z5815,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2651,(R (R Z7102 u21 21) u85 85),Z2651,Z2651⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3613,Z7643,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1025,Z5083,Z1025,Z1025⟩,⟨(R u36 Z1822 36),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2829 u39 39),(R (R Z7223 u21 21) u85 85),(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z570,Z3820,(R (R Z7750 u44 44) u108 108),Z570⟩,⟨Z1203,Z5214,Z1203,Z1203⟩,⟨(R u37 Z2278 37),Z6906,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2949 57),(R (R Z7328 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z709,(R (R Z4767 u8 8) u72 72),Z7839,Z709⟩,⟨(R u91 Z1425 91),Z5487,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2482 u108 108),Z6989,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3210,Z7449,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,(R (R Z7578 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z913,(R (R Z4874 u8 8) u72 72),Z913,Z913⟩,⟨Z1618,Z5861,Z1618,Z1618⟩,⟨(R u36 Z2667 36),(R (R Z7138 u44 44) u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z343,Z3661,(R (R Z7668 u44 44) u108 108),Z343⟩,⟨Z1041,Z5106,Z1041,Z1041⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6839,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨Z2871,Z7252,Z2871,Z2871⟩⟩,⟨⟨(R Z616 u108 108),Z3862,(R (R Z7769 u44 44) u108 108),(R Z616 u108 108)⟩,⟨Z1232,Z5331,Z1232,Z1232⟩,⟨(R Z2355 u38 38),Z6927,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3052,Z7356,Z3052,Z3052⟩⟩,⟨⟨Z728,(R (R Z4786 u8 8) u72 72),Z728,Z728⟩,⟨Z1500,Z5579,Z1500,Z1500⟩,⟨Z2554,Z7010,Z2554,Z2554⟩,⟨Z3264,Z7481,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3470,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u65 Z65 65)⟩,⟨Z934,(R (R Z4893 u8 8) u72 72),Z934,Z934⟩,⟨Z1646,(R (R Z6735 u21 21) u85 85),Z1646,Z1646⟩,⟨(R u37 Z2708 37),Z7165,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z478,Z3719,Z7693,Z478⟩,⟨Z1136,Z5141,Z1136,Z1136⟩,⟨(R u121 Z2100 121),Z6857,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2894,(R (R Z7274 u44 44) u108 108),Z2894,Z2894⟩⟩,⟨⟨Z673,Z3886,(R (R Z7797 u44 44) u108 108),Z673⟩,⟨Z1347,Z5408,Z1347,Z1347⟩,⟨Z2398,(R (R Z6946 u21 21) u85 85),Z2398,Z2398⟩,⟨(R u57 Z3117 57),(R (R Z7380 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z772,(R (R Z4806 u8 8) u72 72),Z772,Z772⟩,⟨Z1518,Z5674,Z1518,Z1518⟩,⟨Z2578,Z7030,Z2578,Z2578⟩,⟨Z3280,Z7503,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3551,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u65 Z129 65)⟩,⟨Z989,Z4984,Z989,Z989⟩,⟨Z1712,(R (R Z6786 u44 44) u108 108),Z1712,Z1712⟩,⟨Z2794,Z7196,Z2794,Z2794⟩⟩,⟨⟨Z510,Z3763,Z7720,Z510⟩,⟨Z1167,Z5178,Z1167,Z1167⟩,⟨Z2161,Z6876,Z2161,Z2161⟩,⟨(R u57 Z2915 57),Z7302,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z689,(R (R Z4747 u8 8) u72 72),(R (R Z7820 u44 44) u108 108),Z689⟩,⟨(R u91 Z1388 91),Z5439,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2449,(R (R Z6966 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3187,(R (R Z7418 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z807,(R (R Z4825 u8 8) u72 72),Z807,Z807⟩,⟨Z1544,Z5737,Z1544,Z1544⟩,⟨Z2594,Z7072,Z2594,Z2594⟩,⟨Z3303,Z7525,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z7562,(R u1 Z8 1)⟩,⟨Z887,(R (R Z4850 u8 8) u72 72),Z887,Z887⟩,⟨(R u91 Z1585 91),Z5847,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u36 Z2655 36),(R (R Z7111 u44 44) u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3619,Z7648,(R (R Z271 u8 8) u38 38)⟩,⟨Z1029,Z5087,Z1029,Z1029⟩,⟨(R u36 Z1830 36),(R (R Z6815 u21 21) u85 85),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2859,Z7230,Z2859,Z2859⟩⟩,⟨⟨(R Z590 u44 44),Z3826,Z7754,(R Z590 u44 44)⟩,⟨Z1210,Z5261,Z1210,Z1210⟩,⟨Z2299,Z6911,Z2299,Z2299⟩,⟨(R u57 Z2954 57),(R (R Z7336 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z713,(R (R Z4772 u8 8) u72 72),Z7850,Z713⟩,⟨(R u91 Z1429 91),Z5493,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2486 u108 108),(R (R Z6994 u44 44) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨(R Z3234 u59 59),Z7463,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R (R Z7584 u21 21) u85 85),(R u1 Z37 1)⟩,⟨Z920,(R (R Z4881 u8 8) u72 72),Z920,Z920⟩,⟨Z1626,Z5866,Z1626,Z1626⟩,⟨Z2682,Z7144,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z415 1),Z3668,(R (R Z7672 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1108,Z5112,Z1108,Z1108⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6843,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨Z2875,Z7259,Z2875,Z2875⟩⟩,⟨⟨Z624,Z3868,(R (R Z7777 u44 44) u108 108),Z624⟩,⟨Z1242,Z5366,Z1242,Z1242⟩,⟨Z2374,Z6932,Z2374,Z2374⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7363 u44 44) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z735,(R (R Z4793 u8 8) u72 72),Z735,Z735⟩,⟨Z1505,Z5584,Z1505,Z1505⟩,⟨Z2560,(R (R Z7016 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3268,(R (R Z7489 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R (R Z7602 u21 21) u85 85),(R u65 Z69 65)⟩,⟨(R u27 Z945 27),(R (R Z4897 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1650,(R (R Z6751 u21 21) u85 85),Z1650,Z1650⟩,⟨Z2758,Z7172,Z2758,Z2758⟩⟩,⟨⟨Z484,Z3742,(R (R Z7698 u44 44) u108 108),Z484⟩,⟨Z1140,Z5161,Z1140,Z1140⟩,⟨Z2126,Z6861,Z2126,Z2126⟩,⟨Z2899,Z7279,Z2899,Z2899⟩⟩,⟨⟨Z677,(R (R Z4021 u8 8) u72 72),(R (R Z7801 u44 44) u108 108),Z677⟩,⟨(R Z1355 u89 89),Z5412,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2406 u39 39),Z6953,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨(R u121 Z3138 121),Z7384,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z776,(R (R Z4811 u8 8) u72 72),Z776,Z776⟩,⟨Z1526,Z5678,Z1526,Z1526⟩,⟨Z2582,Z7036,Z2582,Z2582⟩,⟨Z3284,Z7509,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3572,(R (R Z7619 u21 21) u85 85),(R u36 Z161 36)⟩,⟨Z1002,Z5064,Z1002,Z1002⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6795,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R (R Z2803 u102 102) u117 117),Z7205,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨(R u27 Z522 27),Z3786,Z7735,(R u27 Z522 27)⟩,⟨(R Z1174 u21 21),Z5182,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2166 u108 108),Z6883,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2926 57),Z7309,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z695,(R (R Z4752 u8 8) u72 72),(R (R Z7824 u44 44) u108 108),Z695⟩,⟨(R u27 Z1395 27),Z5450,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2458 u44 44),(R (R Z6970 u21 21) u85 85),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3196,Z7426,Z3196,Z3196⟩⟩,⟨⟨Z815,(R (R Z4831 u8 8) u72 72),Z815,Z815⟩,⟨Z1549,Z5750,Z1549,Z1549⟩,⟨(R Z2619 u59 59),Z7086,(R Z2619 u59 59),(R Z2619 u59 59)⟩,⟨Z3309,Z7533,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R (R Z7569 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z898,(R (R Z4854 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1592 91),Z5851,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u36 Z2659 36),Z7119,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3635,Z7655,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1033,Z5095,Z1033,Z1033⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R Z6822 u44 44) u108 108),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2863,Z7238,Z2863,Z2863⟩⟩,⟨⟨Z602,Z3833,Z7758,Z602⟩,⟨(R Z1222 u8 8),Z5305,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2341,Z6917,Z2341,Z2341⟩,⟨(R u121 Z2975 121),Z7343,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z717,(R (R Z4777 u8 8) u72 72),Z717,Z717⟩,⟨(R (R Z1472 u21 21) u25 25),Z5503,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R u121 Z2516 121),Z6998,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3240,(R (R Z7470 u44 44) u108 108),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3441,(R (R Z7589 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z926,(R (R Z4885 u8 8) u72 72),Z926,Z926⟩,⟨Z1631,Z5871,Z1631,Z1631⟩,⟨Z2691,(R (R Z7153 u44 44) u108 108),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z437 65),Z3692,Z7676,(R u65 Z437 65)⟩,⟨Z1112,Z5129,Z1112,Z1112⟩,⟨(R u36 Z2028 36),Z6848,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2879,(R (R Z7265 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨Z643,Z3876,(R (R Z7781 u44 44) u108 108),Z643⟩,⟨(R Z1250 u72 72),Z5389,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2380 u102 102) u109 109),Z6936,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨(R Z3100 u123 123),(R (R Z7370 u44 44) u108 108),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z744,(R (R Z4797 u8 8) u72 72),Z744,Z744⟩,⟨Z1509,Z5596,Z1509,Z1509⟩,⟨Z2565,(R (R Z7020 u44 44) u108 108),Z2565,Z2565⟩,⟨Z3272,(R (R Z7493 u21 21) u85 85),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3510,(R (R Z7606 u21 21) u85 85),(R u1 Z89 1)⟩,⟨(R u91 Z970 91),(R (R Z4901 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1654,Z6758,Z1654,Z1654⟩,⟨Z2771,Z7180,Z2771,Z2771⟩⟩,⟨⟨Z497,Z3749,(R (R Z7705 u44 44) u108 108),Z497⟩,⟨(R Z1144 u85 85),Z5165,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2139 u44 44),(R (R Z6866 u44 44) u108 108),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2903,Z7289,Z2903,Z2903⟩⟩,⟨⟨Z681,Z4463,Z7807,Z681⟩,⟨(R u27 Z1363 27),Z5416,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2431 u109 109),Z6957,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3172,Z7393,Z3172,Z3172⟩⟩,⟨⟨Z784,(R (R Z4815 u8 8) u72 72),Z784,Z784⟩,⟨Z1533,Z5703,Z1533,Z1533⟩,⟨Z2586,Z7044,Z2586,Z2586⟩,⟨Z3291,(R (R Z7515 u44 44) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3579,(R (R Z7623 u21 21) u85 85),(R Z188 u72 72)⟩,⟨Z1013,Z5069,Z1013,Z1013⟩,⟨(R (R Z1763 u97 97) u102 102),Z6800,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2808,Z7214,Z2808,Z2808⟩⟩,⟨⟨(R u91 Z546 91),Z3792,Z7740,(R u91 Z546 91)⟩,⟨Z1184,Z5187,Z1184,Z1184⟩,⟨(R (R Z2194 u44 44) u59 59),Z6891,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2933 121),Z7318,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z701,(R (R Z4756 u8 8) u72 72),(R (R Z7828 u44 44) u108 108),Z701⟩,⟨(R u27 Z1399 27),Z5462,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2465,Z6978,Z2465,Z2465⟩,⟨Z3201,Z7431,Z3201,Z3201⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4835 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1554 27),Z5797,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2642 u123 123),Z7093,(R Z2642 u123 123),(R Z2642 u123 123)⟩,⟨Z3314,Z7538,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R (R Z7573 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z906,(R (R Z4858 u8 8) u72 72),Z906,Z906⟩,⟨Z1603,Z5855,Z1603,Z1603⟩,⟨(R u36 Z2663 36),Z7129,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3642,Z7662,(R (R Z322 u8 8) u39 39)⟩,⟨Z1037,Z5099,Z1037,Z1037⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R Z6832 u44 44) u108 108),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨Z2867,Z7245,Z2867,Z2867⟩⟩,⟨⟨Z612,Z3858,Z7764,Z612⟩,⟨(R Z1227 u8 8),Z5320,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2350 u38 38),Z6922,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2979 121),Z7351,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z722,(R (R Z4782 u8 8) u72 72),Z722,Z722⟩,⟨Z1483,Z5538,Z1483,Z1483⟩,⟨Z2541,Z7004,Z2541,Z2541⟩,⟨(R Z3259 u123 123),Z7475,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3449,(R (R Z7593 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z930,(R (R Z4889 u8 8) u72 72),Z930,Z930⟩,⟨Z1640,(R (R Z6724 u44 44) u108 108),Z1640,Z1640⟩,⟨(R Z2698 u100 100),(R (R Z7157 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z455 u89 89),Z3708,Z7683,(R Z455 u89 89)⟩,⟨Z1132,Z5134,Z1132,Z1132⟩,⟨(R u57 Z2070 57),Z6852,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2887,Z7269,Z2887,Z2887⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3881,Z7792,(R (R Z669 u69 69) u109 109)⟩,⟨Z1307,Z5402,Z1307,Z1307⟩,⟨Z2386,Z6940,Z2386,Z2386⟩,⟨Z3105,Z7374,Z3105,Z3105⟩⟩,⟨⟨Z754,(R (R Z4801 u8 8) u72 72),Z754,Z754⟩,⟨Z1513,Z5643,Z1513,Z1513⟩,⟨Z2571,Z7024,Z2571,Z2571⟩,⟨Z3276,(R (R Z7497 u21 21) u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3543,(R (R Z7611 u21 21) u85 85),(R u65 Z115 65)⟩,⟨(R u91 Z979 91),Z4914,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1658,Z6770,Z1658,Z1658⟩,⟨(R Z2778 u38 38),Z7188,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z504,Z3756,(R (R Z7715 u44 44) u108 108),Z504⟩,⟨Z1148,Z5174,Z1148,Z1148⟩,⟨Z2148,Z6870,Z2148,Z2148⟩,⟨Z2907,Z7296,Z2907,Z2907⟩⟩,⟨⟨Z685,(R (R Z4738 u8 8) u72 72),Z7813,Z685⟩,⟨(R u91 Z1379 91),Z5424,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2439,(R (R Z6962 u21 21) u85 85),Z2439,Z2439⟩,⟨Z3179,Z7405,Z3179,Z3179⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4821 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1539,Z5732,Z1539,Z1539⟩,⟨Z2590,Z7059,Z2590,Z2590⟩,⟨Z3299,Z7520,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3596,(R (R Z7628 u21 21) u85 85),(R (R Z192 u72 72) u100 100)⟩,⟨Z1018,Z5076,Z1018,Z1018⟩,⟨Z1811,(R (R Z6806 u21 21) u85 85),Z1811,Z1811⟩,⟨Z2815,(R (R Z7218 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z555 91),Z3814,Z7744,(R u91 Z555 91)⟩,⟨Z1199,Z5191,Z1199,Z1199⟩,⟨(R (R Z2219 u108 108) u123 123),Z6900,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7324 u21 21) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z705,(R (R Z4762 u8 8) u72 72),(R (R Z7832 u44 44) u108 108),Z705⟩,⟨(R u91 Z1421 91),Z5479,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2475,Z6983,Z2475,Z2475⟩,⟨Z3206,Z7440,Z3206,Z3206⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4840 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1564 27),Z5811,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2647,(R (R Z7098 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3319,(R (R Z7547 u44 44) u108 108),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,Z7554,(R u1 Z5 1)⟩,⟨(R (R Z878 u85 85) u89 89),(R (R Z4846 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1572 27),Z5816,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2652,(R (R Z7103 u21 21) u85 85),Z2652,Z2652⟩⟩,⟨⟨Z247,Z3614,(R (R Z7645 u44 44) u108 108),Z247⟩,⟨Z1026,Z5084,Z1026,Z1026⟩,⟨(R u36 Z1824 36),(R (R Z6812 u21 21) u85 85),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2830 u39 39),(R (R Z7225 u21 21) u85 85),(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨Z576,Z3823,(R (R Z7751 u44 44) u108 108),Z576⟩,⟨Z1205,Z5215,Z1205,Z1205⟩,⟨(R u37 Z2285 37),Z6907,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2950 57),(R (R Z7330 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z710,(R (R Z4768 u8 8) u72 72),Z7842,Z710⟩,⟨(R u91 Z1426 91),Z5490,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2483 u108 108),Z6990,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3211,Z7450,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3417,(R (R Z7579 u21 21) u85 85),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z914,(R (R Z4876 u8 8) u72 72),Z914,Z914⟩,⟨Z1620,Z5863,Z1620,Z1620⟩,⟨Z2675,Z7139,Z2675,Z2675⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3663,(R (R Z7669 u44 44) u108 108),(R (R Z347 u69 69) u72 72)⟩,⟨Z1095,Z5108,Z1095,Z1095⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6840,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨Z2872,Z7253,Z2872,Z2872⟩⟩,⟨⟨(R Z617 u108 108),Z3863,Z7771,(R Z617 u108 108)⟩,⟨Z1236,Z5338,Z1236,Z1236⟩,⟨Z2367,Z6928,Z2367,Z2367⟩,⟨(R (R Z3073 u44 44) u59 59),Z7357,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨Z729,(R (R Z4787 u8 8) u72 72),Z729,Z729⟩,⟨Z1501,Z5581,Z1501,Z1501⟩,⟨Z2557,Z7012,Z2557,Z2557⟩,⟨Z3265,Z7482,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R (R Z7599 u21 21) u85 85),(R u65 Z66 65)⟩,⟨Z935,(R (R Z4894 u8 8) u72 72),Z935,Z935⟩,⟨Z1647,(R (R Z6741 u44 44) u108 108),Z1647,Z1647⟩,⟨(R u37 Z2712 37),Z7167,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z480,Z3722,Z7694,Z480⟩,⟨Z1137,Z5144,Z1137,Z1137⟩,⟨(R u121 Z2106 121),Z6858,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2896,(R (R Z7275 u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨Z674,Z3890,(R (R Z7798 u44 44) u108 108),Z674⟩,⟨Z1350,Z5409,Z1350,Z1350⟩,⟨Z2401,Z6948,Z2401,Z2401⟩,⟨(R u57 Z3118 57),(R (R Z7381 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z773,(R (R Z4807 u8 8) u72 72),Z773,Z773⟩,⟨Z1519,Z5675,Z1519,Z1519⟩,⟨Z2579,Z7031,Z2579,Z2579⟩,⟨Z3281,Z7504,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u65 Z130 65)⟩,⟨Z990,Z4995,Z990,Z990⟩,⟨(R u36 Z1726 36),Z6791,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2797,Z7198,Z2797,Z2797⟩⟩,⟨⟨Z511,Z3776,Z7721,Z511⟩,⟨Z1168,Z5179,Z1168,Z1168⟩,⟨Z2163,Z6878,Z2163,Z2163⟩,⟨(R u57 Z2916 57),Z7303,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z690,(R (R Z4749 u8 8) u72 72),(R (R Z7821 u44 44) u108 108),Z690⟩,⟨(R u91 Z1390 91),Z5441,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2450,(R (R Z6967 u21 21) u85 85),Z2450,Z2450⟩,⟨Z3192,(R (R Z7419 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z809,(R (R Z4826 u8 8) u72 72),Z809,Z809⟩,⟨Z1545,Z5747,Z1545,Z1545⟩,⟨Z2600,(R (R Z7075 u44 44) u108 108),Z2600,Z2600⟩,⟨Z3305,Z7526,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3376,Z7563,(R u1 Z9 1)⟩,⟨Z892,(R (R Z4851 u8 8) u72 72),Z892,Z892⟩,⟨(R u91 Z1586 91),Z5848,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,Z7114,Z2656,Z2656⟩⟩,⟨⟨(R Z272 u38 38),Z3620,Z7650,(R Z272 u38 38)⟩,⟨Z1030,Z5088,Z1030,Z1030⟩,⟨(R u36 Z1831 36),(R (R Z6816 u21 21) u85 85),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2860,(R (R Z7231 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z592,Z3828,Z7755,Z592⟩,⟨Z1212,Z5281,Z1212,Z1212⟩,⟨Z2329,Z6912,Z2329,Z2329⟩,⟨(R u57 Z2955 57),Z7337,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z714,(R (R Z4773 u8 8) u72 72),Z7851,Z714⟩,⟨(R u91 Z1430 91),Z5494,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2487 u108 108),Z6995,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R Z3236 u59 59),Z7467,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R (R Z7585 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z922,(R (R Z4882 u8 8) u72 72),Z922,Z922⟩,⟨Z1627,Z5868,Z1627,Z1627⟩,⟨Z2684,(R (R Z7145 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z417 1),Z3670,Z7673,(R u1 Z417 1)⟩,⟨Z1109,Z5113,Z1109,Z1109⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6844,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨Z2876,Z7262,Z2876,Z2876⟩⟩,⟨⟨Z639,Z3873,(R (R Z7778 u44 44) u108 108),Z639⟩,⟨Z1245,Z5385,Z1245,Z1245⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z6933 u21 21) u85 85),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨(R (R Z3077 u44 44) u59 59),Z7364,(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨Z737,(R (R Z4794 u8 8) u72 72),Z737,Z737⟩,⟨Z1506,Z5586,Z1506,Z1506⟩,⟨Z2562,(R (R Z7017 u44 44) u108 108),Z2562,Z2562⟩,⟨Z3269,(R (R Z7490 u21 21) u85 85),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R (R Z7603 u21 21) u85 85),(R u65 Z70 65)⟩,⟨(R u27 Z954 27),(R (R Z4898 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1651,Z6754,Z1651,Z1651⟩,⟨Z2764,Z7174,Z2764,Z2764⟩⟩,⟨⟨Z485,Z3743,Z7699,Z485⟩,⟨Z1141,Z5162,Z1141,Z1141⟩,⟨Z2135,(R (R Z6863 u44 44) u108 108),Z2135,Z2135⟩,⟨Z2900,Z7280,Z2900,Z2900⟩⟩,⟨⟨Z678,(R (R Z4033 u8 8) u72 72),(R (R Z7802 u44 44) u108 108),Z678⟩,⟨(R Z1356 u89 89),Z5413,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2407 u39 39),Z6954,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R u121 Z3144 121),Z7386,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z777,(R (R Z4812 u8 8) u72 72),Z777,Z777⟩,⟨Z1527,Z5693,Z1527,Z1527⟩,⟨Z2583,Z7039,Z2583,Z2583⟩,⟨Z3285,Z7510,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3575,(R (R Z7620 u21 21) u85 85),(R Z162 u8 8)⟩,⟨Z1005,Z5065,Z1005,Z1005⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6796,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R (R Z2804 u102 102) u117 117),Z7206,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R u27 Z531 27),Z3787,Z7736,(R u27 Z531 27)⟩,⟨Z1180,Z5183,Z1180,Z1180⟩,⟨(R Z2167 u108 108),Z6887,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7311,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z698,(R (R Z4753 u8 8) u72 72),(R (R Z7825 u44 44) u108 108),Z698⟩,⟨(R u27 Z1396 27),Z5451,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2461 u44 44),Z6972,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3198,(R (R Z7427 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z816,(R (R Z4832 u8 8) u72 72),Z816,Z816⟩,⟨Z1550,Z5751,Z1550,Z1550⟩,⟨Z2623,(R (R Z7088 u44 44) u108 108),Z2623,Z2623⟩,⟨Z3310,Z7534,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R (R Z7570 u21 21) u85 85),(R u1 Z16 1)⟩,⟨Z899,(R (R Z4855 u8 8) u72 72),Z899,Z899⟩,⟨(R u91 Z1596 91),Z5852,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2660,(R (R Z7121 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3637,Z7658,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1034,Z5096,Z1034,Z1034⟩,⟨(R (R u36 Z1842 36) u44 44),Z6827,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2864,(R (R Z7241 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z603,Z3835,Z7759,Z603⟩,⟨(R Z1224 u8 8),Z5308,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2342,Z6918,Z2342,Z2342⟩,⟨(R u121 Z2976 121),(R (R Z7346 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z718,(R (R Z4779 u8 8) u72 72),Z718,Z718⟩,⟨(R (R Z1473 u21 21) u25 25),Z5506,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨(R u121 Z2523 121),Z6999,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3241,(R (R Z7471 u44 44) u108 108),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3443,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u1 Z42 1)⟩,⟨Z927,(R (R Z4886 u8 8) u72 72),Z927,Z927⟩,⟨Z1634,(R (R Z6718 u21 21) u85 85),Z1634,Z1634⟩,⟨(R Z2694 u100 100),(R (R Z7154 u44 44) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z441 65),Z3694,Z7678,(R u65 Z441 65)⟩,⟨Z1113,Z5131,Z1113,Z1113⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R Z6849 u44 44) u108 108),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2881,Z7266,Z2881,Z2881⟩⟩,⟨⟨(R Z665 u69 69),Z3877,Z7785,(R Z665 u69 69)⟩,⟨(R Z1251 u72 72),Z5399,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2381 u102 102),Z6937,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R (R Z3101 u108 108) u123 123),Z7371,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z751,(R (R Z4798 u8 8) u72 72),Z751,Z751⟩,⟨Z1510,Z5601,Z1510,Z1510⟩,⟨Z2567,(R (R Z7021 u44 44) u108 108),Z2567,Z2567⟩,⟨Z3273,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3512,(R (R Z7607 u21 21) u85 85),(R u1 Z99 1)⟩,⟨(R u91 Z971 91),(R (R Z4902 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1655,Z6760,Z1655,Z1655⟩,⟨(R Z2774 u38 38),(R (R Z7181 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z498,Z3750,(R (R Z7712 u44 44) u108 108),Z498⟩,⟨(R Z1145 u85 85),Z5168,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2140 u44 44),(R (R Z6867 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2904,Z7290,Z2904,Z2904⟩⟩,⟨⟨Z682,(R (R Z4733 u8 8) u72 72),Z7808,Z682⟩,⟨(R u27 Z1365 27),Z5417,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2435,(R (R Z6959 u21 21) u85 85),Z2435,Z2435⟩,⟨Z3173,Z7399,Z3173,Z3173⟩⟩,⟨⟨Z789,(R (R Z4817 u8 8) u72 72),Z789,Z789⟩,⟨Z1535,Z5704,Z1535,Z1535⟩,⟨Z2587,(R (R Z7046 u44 44) u108 108),Z2587,Z2587⟩,⟨Z3293,Z7516,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3589,(R (R Z7624 u21 21) u85 85),(R (R Z189 u72 72) u100 100)⟩,⟨Z1014,Z5071,Z1014,Z1014⟩,⟨Z1765,Z6801,Z1765,Z1765⟩,⟨Z2810,(R (R Z7215 u21 21) u85 85),Z2810,Z2810⟩⟩,⟨⟨(R u91 Z548 91),Z3810,(R (R Z7741 u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R Z1196 u85 85),Z5188,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z6894 u44 44) u108 108),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2939 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z702,(R (R Z4757 u8 8) u72 72),(R (R Z7829 u44 44) u108 108),Z702⟩,⟨(R u27 Z1401 27),Z5474,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2469,Z6979,Z2469,Z2469⟩,⟨Z3203,Z7432,Z3203,Z3203⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4836 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1558 27),Z5805,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2644 u123 123),(R (R Z7095 u21 21) u85 85),(R Z2644 u123 123),(R Z2644 u123 123)⟩,⟨Z3315,(R (R Z7539 u44 44) u108 108),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R (R Z7574 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z908,(R (R Z4869 u8 8) u72 72),Z908,Z908⟩,⟨Z1606,Z5856,Z1606,Z1606⟩,⟨(R u36 Z2664 36),(R (R Z7130 u44 44) u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3644,Z7663,(R (R Z323 u8 8) u39 39)⟩,⟨Z1038,Z5100,Z1038,Z1038⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6833,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨Z2868,Z7248,Z2868,Z2868⟩⟩,⟨⟨(R Z613 u108 108),Z3859,Z7765,(R Z613 u108 108)⟩,⟨Z1228,Z5321,Z1228,Z1228⟩,⟨(R Z2351 u38 38),Z6924,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2980 121),Z7353,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z723,(R (R Z4783 u8 8) u72 72),Z723,Z723⟩,⟨(R (R Z1494 u85 85) u89 89),Z5555,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2547,Z7006,Z2547,Z2547⟩,⟨(R Z3260 u123 123),Z7476,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R (R Z7595 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z931,(R (R Z4890 u8 8) u72 72),Z931,Z931⟩,⟨Z1641,Z6726,Z1641,Z1641⟩,⟨(R Z2699 u100 100),Z7158,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z459,Z3710,Z7688,Z459⟩,⟨Z1133,Z5135,Z1133,Z1133⟩,⟨(R u57 Z2083 57),Z6854,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2889,Z7271,Z2889,Z2889⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z3882,Z7794,(R (R Z670 u69 69) u109 109)⟩,⟨Z1324,Z5403,Z1324,Z1324⟩,⟨Z2388,Z6942,Z2388,Z2388⟩,⟨(R u57 Z3106 57),(R (R Z7377 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z758,(R (R Z4802 u8 8) u72 72),Z758,Z758⟩,⟨Z1514,Z5649,Z1514,Z1514⟩,⟨Z2573,Z7025,Z2573,Z2573⟩,⟨Z3277,(R (R Z7498 u21 21) u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u65 Z116 65)⟩,⟨(R u91 Z980 91),Z4945,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6772 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2779 u38 38),Z7190,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z506,Z3757,(R (R Z7716 u44 44) u108 108),Z506⟩,⟨Z1154,Z5175,Z1154,Z1154⟩,⟨Z2150,Z6872,Z2150,Z2150⟩,⟨Z2908,Z7297,Z2908,Z2908⟩⟩,⟨⟨Z686,(R (R Z4742 u8 8) u72 72),Z7814,Z686⟩,⟨(R u91 Z1380 91),Z5431,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2443,(R (R Z6963 u21 21) u85 85),Z2443,Z2443⟩,⟨Z3180,(R (R Z7413 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4822 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1540,Z5734,Z1540,Z1540⟩,⟨Z2591,(R (R Z7061 u44 44) u108 108),Z2591,Z2591⟩,⟨Z3300,Z7522,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3598,(R (R Z7629 u21 21) u85 85),(R (R Z193 u72 72) u100 100)⟩,⟨Z1019,Z5079,Z1019,Z1019⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z6807 u21 21) u85 85),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2821,(R (R Z7219 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z558 91),Z3816,Z7747,(R u91 Z558 91)⟩,⟨(R Z1200 u85 85),Z5192,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6901,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2946,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z706,(R (R Z4764 u8 8) u72 72),Z7833,Z706⟩,⟨(R u91 Z1422 91),Z5480,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2476,(R (R Z6985 u44 44) u108 108),Z2476,Z2476⟩,⟨Z3207,Z7442,Z3207,Z3207⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4842 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1565 27),Z5812,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2648,(R (R Z7099 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3337,(R (R Z7548 u44 44) u108 108),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,Z7555,(R u1 Z6 1)⟩,⟨Z883,(R (R Z4847 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1580 91),Z5840,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u36 Z2653 36),(R (R Z7106 u21 21) u85 85),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3615,Z7646,(R (R Z269 u8 8) u38 38)⟩,⟨Z1027,Z5085,Z1027,Z1027⟩,⟨(R u36 Z1825 36),(R (R Z6813 u21 21) u85 85),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2831 u39 39),(R (R Z7226 u21 21) u85 85),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R Z588 u44 44),Z3824,(R (R Z7752 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1206,Z5221,Z1206,Z1206⟩,⟨(R u37 Z2287 37),Z6909,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2951 57),Z7333,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z711,(R (R Z4769 u8 8) u72 72),Z7844,Z711⟩,⟨(R u91 Z1427 91),Z5491,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2484 u108 108),Z6992,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3219,Z7451,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z35,Z3418,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z35⟩,⟨Z916,(R (R Z4877 u8 8) u72 72),Z916,Z916⟩,⟨Z1621,Z5864,Z1621,Z1621⟩,⟨Z2677,Z7140,Z2677,Z2677⟩⟩,⟨⟨Z406,Z3665,(R (R Z7670 u44 44) u108 108),Z406⟩,⟨Z1106,Z5109,Z1106,Z1106⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z6841 u44 44) u108 108),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2873,Z7255,Z2873,Z2873⟩⟩,⟨⟨Z618,Z3864,Z7772,Z618⟩,⟨Z1238,Z5354,Z1238,Z1238⟩,⟨Z2368,Z6929,Z2368,Z2368⟩,⟨(R Z3074 u59 59),Z7358,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z732,(R (R Z4788 u8 8) u72 72),Z732,Z732⟩,⟨Z1502,Z5582,Z1502,Z1502⟩,⟨Z2558,Z7014,Z2558,Z2558⟩,⟨Z3266,Z7484,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3475,(R (R Z7600 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z936,(R (R Z4895 u8 8) u72 72),Z936,Z936⟩,⟨Z1648,Z6743,Z1648,Z1648⟩,⟨Z2753,Z7168,Z2753,Z2753⟩⟩,⟨⟨Z481,Z3724,Z7695,Z481⟩,⟨Z1138,Z5158,Z1138,Z1138⟩,⟨(R (R Z2112 u97 97) u109 109),Z6859,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z2897,(R (R Z7276 u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨Z675,Z3891,(R (R Z7799 u44 44) u108 108),Z675⟩,⟨Z1353,Z5410,Z1353,Z1353⟩,⟨(R Z2403 u39 39),Z6949,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R u57 Z3123 57),(R (R Z7382 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z774,(R (R Z4809 u8 8) u72 72),Z774,Z774⟩,⟨Z1520,Z5676,Z1520,Z1520⟩,⟨Z2580,Z7032,Z2580,Z2580⟩,⟨Z3282,(R (R Z7505 u44 44) u108 108),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z139,Z3568,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z139⟩,⟨Z1000,Z5058,Z1000,Z1000⟩,⟨(R Z1737 u38 38),Z6792,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2800 u102 102) u117 117),Z7199,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨Z512,Z3780,Z7728,Z512⟩,⟨(R Z1170 u21 21),Z5180,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2164 u108 108),Z6879,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2917 57),Z7304,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z691,(R (R Z4750 u8 8) u72 72),(R (R Z7822 u44 44) u108 108),Z691⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5443,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2451,(R (R Z6968 u21 21) u85 85),Z2451,Z2451⟩,⟨Z3194,(R (R Z7421 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z810,(R (R Z4827 u8 8) u72 72),Z810,Z810⟩,⟨Z1546,Z5748,Z1546,Z1546⟩,⟨(R Z2616 u59 59),Z7080,(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3306,Z7529,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3378,(R (R Z7567 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z894,(R (R Z4852 u8 8) u72 72),Z894,Z894⟩,⟨(R u91 Z1590 91),Z5849,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u36 Z2657 36),Z7116,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3632,(R (R Z7653 u44 44) u108 108),(R (R Z294 u69 69) u72 72)⟩,⟨Z1031,Z5090,Z1031,Z1031⟩,⟨(R u36 Z1834 36),(R (R Z6817 u21 21) u85 85),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2861,Z7232,Z2861,Z2861⟩⟩,⟨⟨Z593,Z3829,Z7756,Z593⟩,⟨Z1214,Z5282,Z1214,Z1214⟩,⟨Z2332,Z6913,Z2332,Z2332⟩,⟨(R u121 Z2973 121),Z7339,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z715,(R (R Z4775 u8 8) u72 72),Z715,Z715⟩,⟨(R (R Z1469 u21 21) u25 25),Z5496,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u57 Z2490 57),Z6996,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3237 u59 59),(R (R Z7468 u44 44) u108 108),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R (R Z7586 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z924,(R (R Z4883 u8 8) u72 72),Z924,Z924⟩,⟨Z1628,Z5869,Z1628,Z1628⟩,⟨Z2686,Z7147,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z424 1),Z3689,Z7674,(R u1 Z424 1)⟩,⟨Z1110,Z5120,Z1110,Z1110⟩,⟨(R u103 Z2009 103),Z6846,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2877,Z7263,Z2877,Z2877⟩⟩,⟨⟨Z640,Z3874,(R (R Z7779 u44 44) u108 108),Z640⟩,⟨(R Z1248 u72 72),Z5386,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2377 u102 102) u109 109),Z6934,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3089,Z7367,Z3089,Z3089⟩⟩,⟨⟨Z739,(R (R Z4795 u8 8) u72 72),Z739,Z739⟩,⟨Z1507,Z5587,Z1507,Z1507⟩,⟨Z2563,(R (R Z7018 u44 44) u108 108),Z2563,Z2563⟩,⟨Z3270,(R (R Z7491 u21 21) u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R (R Z7604 u21 21) u85 85),(R u65 Z71 65)⟩,⟨(R u91 Z964 91),(R (R Z4899 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1652,Z6755,Z1652,Z1652⟩,⟨Z2766,Z7177,Z2766,Z2766⟩⟩,⟨⟨Z488,Z3745,Z7701,Z488⟩,⟨(R Z1142 u85 85),Z5163,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2137,(R (R Z6864 u44 44) u108 108),Z2137,Z2137⟩,⟨Z2901,Z7281,Z2901,Z2901⟩⟩,⟨⟨Z679,(R (R Z4035 u8 8) u72 72),Z7803,Z679⟩,⟨(R Z1357 u89 89),Z5414,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2414,Z6955,Z2414,Z2414⟩,⟨(R (R Z3155 u109 109) u117 117),Z7388,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z781,(R (R Z4813 u8 8) u72 72),Z781,Z781⟩,⟨Z1530,Z5696,Z1530,Z1530⟩,⟨Z2584,(R (R Z7040 u21 21) u85 85),Z2584,Z2584⟩,⟨Z3286,Z7512,Z3286,Z3286⟩⟩⟩,⟨⟨⟨Z175,Z3577,(R (R Z7621 u21 21) u85 85),Z175⟩,⟨Z1008,Z5066,Z1008,Z1008⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6797,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R Z2805 u102 102),(R (R Z7208 u44 44) u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u91 Z541 91),Z3789,Z7737,(R u91 Z541 91)⟩,⟨Z1181,Z5184,Z1181,Z1181⟩,⟨(R Z2169 u108 108),(R (R Z6888 u21 21) u85 85),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7313 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z699,(R (R Z4754 u8 8) u72 72),(R (R Z7826 u44 44) u108 108),Z699⟩,⟨(R u27 Z1397 27),Z5452,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2463,(R (R Z6975 u44 44) u108 108),Z2463,Z2463⟩,⟨Z3199,Z7428,Z3199,Z3199⟩⟩,⟨⟨Z819,(R (R Z4833 u8 8) u72 72),Z819,Z819⟩,⟨Z1552,Z5752,Z1552,Z1552⟩,⟨Z2630,Z7089,Z2630,Z2630⟩,⟨Z3311,Z7536,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u1 Z18 1)⟩,⟨Z904,(R (R Z4856 u8 8) u72 72),Z904,Z904⟩,⟨(R u91 Z1597 91),Z5853,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u36 Z2661 36),Z7124,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3639,(R (R Z7660 u44 44) u108 108),(R (R Z298 u69 69) u102 102)⟩,⟨Z1035,Z5097,Z1035,Z1035⟩,⟨(R u37 Z1885 37),Z6829,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2865,Z7242,Z2865,Z2865⟩⟩,⟨⟨Z605,Z3840,Z7761,Z605⟩,⟨(R Z1225 u8 8),Z5312,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2345,(R (R Z6919 u21 21) u85 85),Z2345,Z2345⟩,⟨(R u121 Z2977 121),Z7347,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z719,(R (R Z4780 u8 8) u72 72),Z719,Z719⟩,⟨Z1476,Z5508,Z1476,Z1476⟩,⟨(R u121 Z2529 121),Z7000,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3246,(R (R Z7472 u44 44) u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3445,(R (R Z7591 u21 21) u85 85),(R u1 Z43 1)⟩,⟨Z928,(R (R Z4887 u8 8) u72 72),Z928,Z928⟩,⟨Z1635,Z6721,Z1635,Z1635⟩,⟨(R Z2696 u100 100),(R (R Z7155 u44 44) u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z443 65),Z3696,Z7680,(R u65 Z443 65)⟩,⟨Z1114,Z5132,Z1114,Z1114⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),Z6850,(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,⟨Z2884,Z7267,Z2884,Z2884⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3879,Z7786,(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1252 u72 72),Z5400,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2382,Z6938,Z2382,Z2382⟩,⟨(R (R Z3102 u108 108) u123 123),Z7372,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z752,(R (R Z4799 u8 8) u72 72),Z752,Z752⟩,⟨Z1511,Z5604,Z1511,Z1511⟩,⟨Z2568,Z7022,Z2568,Z2568⟩,⟨Z3274,(R (R Z7495 u21 21) u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,(R (R Z7608 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R u91 Z973 91),(R (R Z4903 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1656,Z6762,Z1656,Z1656⟩,⟨(R Z2776 u38 38),Z7182,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z499,Z3752,(R (R Z7713 u44 44) u108 108),Z499⟩,⟨(R Z1146 u85 85),Z5171,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2141 u44 44),(R (R Z6868 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2905,Z7293,Z2905,Z2905⟩⟩,⟨⟨Z683,(R (R Z4734 u8 8) u72 72),Z7811,Z683⟩,⟨(R u27 Z1372 27),Z5418,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2437,(R (R Z6960 u21 21) u85 85),Z2437,Z2437⟩,⟨Z3174,Z7400,Z3174,Z3174⟩⟩,⟨⟨Z796,(R (R Z4819 u8 8) u72 72),Z796,Z796⟩,⟨Z1537,Z5705,Z1537,Z1537⟩,⟨Z2588,(R (R Z7055 u21 21) u85 85),Z2588,Z2588⟩,⟨Z3294,Z7518,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3591,(R (R Z7625 u21 21) u85 85),(R (R Z190 u72 72) u100 100)⟩,⟨Z1015,Z5072,Z1015,Z1015⟩,⟨(R u36 Z1773 36),Z6804,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2811,(R (R Z7216 u21 21) u85 85),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z550 91),Z3811,Z7742,(R u91 Z550 91)⟩,⟨(R Z1197 u85 85),Z5189,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2211,Z6895,Z2211,Z2211⟩,⟨(R u121 Z2940 121),(R (R Z7322 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z703,(R (R Z4759 u8 8) u72 72),(R (R Z7830 u44 44) u108 108),Z703⟩,⟨(R u27 Z1403 27),Z5477,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2470,Z6980,Z2470,Z2470⟩,⟨Z3204,(R (R Z7437 u44 44) u108 108),Z3204,Z3204⟩⟩,⟨⟨Z826,(R (R Z4837 u8 8) u72 72),Z826,Z826⟩,⟨(R u27 Z1559 27),Z5807,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2645 u123 123),(R (R Z7096 u21 21) u85 85),(R Z2645 u123 123),(R Z2645 u123 123)⟩,⟨Z3316,Z7541,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R (R Z7575 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z909,(R (R Z4870 u8 8) u72 72),Z909,Z909⟩,⟨Z1608,Z5857,Z1608,Z1608⟩,⟨Z2665,Z7132,Z2665,Z2665⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3652,Z7665,(R (R Z324 u8 8) u39 39)⟩,⟨Z1039,Z5101,Z1039,Z1039⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6835,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨Z2869,Z7249,Z2869,Z2869⟩⟩,⟨⟨(R Z614 u108 108),Z3860,Z7767,(R Z614 u108 108)⟩,⟨Z1229,Z5322,Z1229,Z1229⟩,⟨(R Z2353 u38 38),(R (R Z6925 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2981 121),Z7354,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z724,(R (R Z4784 u8 8) u72 72),Z724,Z724⟩,⟨(R (R Z1495 u85 85) u89 89),Z5556,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2548,Z7008,Z2548,Z2548⟩,⟨(R Z3262 u123 123),Z7477,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R (R Z7596 u21 21) u85 85),(R u65 Z63 65)⟩,⟨Z932,(R (R Z4891 u8 8) u72 72),Z932,Z932⟩,⟨Z1642,Z6727,Z1642,Z1642⟩,⟨(R u37 Z2703 37),Z7159,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z471,Z3713,(R (R Z7690 u44 44) u108 108),Z471⟩,⟨Z1134,Z5136,Z1134,Z1134⟩,⟨Z2086,Z6855,Z2086,Z2086⟩,⟨Z2890,(R (R Z7272 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨Z671,Z3883,Z7795,Z671⟩,⟨(R Z1330 u25 25),Z5404,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2389,Z6943,Z2389,Z2389⟩,⟨(R u57 Z3111 57),(R (R Z7378 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z765,(R (R Z4804 u8 8) u72 72),Z765,Z765⟩,⟨Z1515,Z5659,Z1515,Z1515⟩,⟨Z2574,Z7027,Z2574,Z2574⟩,⟨Z3278,(R (R Z7499 u21 21) u85 85),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u65 Z117 65)⟩,⟨(R u91 Z982 91),Z4962,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6773,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2790,Z7191,Z2790,Z2790⟩⟩,⟨⟨Z507,Z3759,(R (R Z7717 u44 44) u108 108),Z507⟩,⟨Z1156,Z5176,Z1156,Z1156⟩,⟨Z2152,Z6873,Z2152,Z2152⟩,⟨Z2909,(R (R Z7300 u44 44) u108 108),Z2909,Z2909⟩⟩,⟨⟨Z687,(R (R Z4744 u8 8) u72 72),(R (R Z7818 u44 44) u108 108),Z687⟩,⟨(R u91 Z1381 91),Z5432,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2444,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z2444,Z2444⟩,⟨Z3181,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),Z3181,Z3181⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4823 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1541,Z5735,Z1541,Z1541⟩,⟨Z2592,Z7064,Z2592,Z2592⟩,⟨Z3301,Z7523,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3603,(R (R Z7636 u44 44) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1021,Z5081,Z1021,Z1021⟩,⟨(R u36 Z1819 36),(R (R Z6808 u21 21) u85 85),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2824,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z560,Z3817,(R (R Z7748 u44 44) u108 108),Z560⟩,⟨Z1201,Z5199,Z1201,Z1201⟩,⟨(R (R Z2221 u108 108) u123 123),Z6902,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u57 Z2947 57),(R (R Z7326 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z707,(R (R Z4765 u8 8) u72 72),Z7836,Z707⟩,⟨(R u91 Z1423 91),Z5481,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2477,Z6986,Z2477,Z2477⟩,⟨Z3208,(R (R Z7446 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4843 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),Z5813,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2649,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2649,Z2649⟩,⟨Z3339,(R (R Z7549 u44 44) u108 108),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3373,Z7556,(R u1 Z7 1)⟩,⟨Z885,(R (R Z4848 u8 8) u72 72),Z885,Z885⟩,⟨(R u91 Z1584 91),Z5841,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2654,Z7108,Z2654,Z2654⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3616,Z7647,(R (R Z270 u8 8) u38 38)⟩,⟨Z1028,Z5086,Z1028,Z1028⟩,⟨(R u36 Z1828 36),(R (R Z6814 u21 21) u85 85),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2854 u117 117),Z7228,(R Z2854 u117 117),(R Z2854 u117 117)⟩⟩,⟨⟨(R Z589 u44 44),Z3825,(R (R Z7753 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1208,Z5233,Z1208,Z1208⟩,⟨(R u37 Z2291 37),(R (R Z6910 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2952 57),Z7335,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z712,(R (R Z4770 u8 8) u72 72),Z7849,Z712⟩,⟨(R u91 Z1428 91),Z5492,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2485,Z6993,Z2485,Z2485⟩,⟨(R Z3233 u59 59),Z7462,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,(R (R Z7582 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z918,(R (R Z4879 u8 8) u72 72),Z918,Z918⟩,⟨Z1622,Z5865,Z1622,Z1622⟩,⟨Z2680,Z7143,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z411 1),Z3666,(R (R Z7671 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1107,Z5111,Z1107,Z1107⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6842,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨Z2874,(R (R Z7258 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨Z621,Z3866,(R (R Z7776 u44 44) u108 108),Z621⟩,⟨Z1240,Z5361,Z1240,Z1240⟩,⟨Z2371,Z6930,Z2371,Z2371⟩,⟨(R (R Z3075 u44 44) u59 59),Z7360,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z733,(R (R Z4792 u8 8) u72 72),Z733,Z733⟩,⟨Z1504,Z5583,Z1504,Z1504⟩,⟨Z2559,Z7015,Z2559,Z2559⟩,⟨Z3267,Z7485,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R (R Z7601 u21 21) u85 85),(R u65 Z68 65)⟩,⟨(R u27 Z941 27),(R (R Z4896 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1649,Z6746,Z1649,Z1649⟩,⟨Z2755,Z7169,Z2755,Z2755⟩⟩,⟨⟨Z482,Z3739,Z7696,Z482⟩,⟨Z1139,Z5159,Z1139,Z1139⟩,⟨Z2117,Z6860,Z2117,Z2117⟩,⟨Z2898,(R (R Z7277 u44 44) u108 108),Z2898,Z2898⟩⟩,⟨⟨Z676,(R (R Z3995 u8 8) u72 72),(R (R Z7800 u44 44) u108 108),Z676⟩,⟨(R Z1354 u89 89),Z5411,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2404 u39 39),(R (R Z6952 u44 44) u108 108),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R u121 Z3132 121),Z7383,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z775,(R (R Z4810 u8 8) u72 72),Z775,Z775⟩,⟨Z1522,Z5677,Z1522,Z1522⟩,⟨Z2581,Z7033,Z2581,Z2581⟩,⟨Z3283,Z7506,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z141,Z3569,(R (R Z7618 u21 21) u85 85),Z141⟩,⟨Z1001,Z5061,Z1001,Z1001⟩,⟨Z1758,(R (R Z6793 u21 21) u85 85),Z1758,Z1758⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R Z7202 u21 21) u85 85),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨(R u27 Z518 27),Z3784,(R (R Z7734 u44 44) u108 108),(R u27 Z518 27)⟩,⟨Z1173,Z5181,Z1173,Z1173⟩,⟨(R Z2165 u108 108),Z6880,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2923 57),(R (R Z7307 u21 21) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z694,(R (R Z4751 u8 8) u72 72),(R (R Z7823 u44 44) u108 108),Z694⟩,⟨Z1394,Z5445,Z1394,Z1394⟩,⟨Z2455,(R (R Z6969 u21 21) u85 85),Z2455,Z2455⟩,⟨Z3195,Z7424,Z3195,Z3195⟩⟩,⟨⟨Z813,(R (R Z4829 u8 8) u72 72),Z813,Z813⟩,⟨Z1547,Z5749,Z1547,Z1547⟩,⟨(R Z2618 u59 59),(R (R Z7082 u21 21) u85 85),(R Z2618 u59 59),(R Z2618 u59 59)⟩,⟨Z3308,(R (R Z7532 u44 44) u108 108),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R (R Z7568 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z896,(R (R Z4853 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1591 91),Z5850,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2658,Z7118,Z2658,Z2658⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3633,Z7654,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1032,Z5093,Z1032,Z1032⟩,⟨(R u36 Z1837 36),Z6819,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2862,Z7236,Z2862,Z2862⟩⟩,⟨⟨Z596,Z3830,Z7757,Z596⟩,⟨Z1219,Z5283,Z1219,Z1219⟩,⟨Z2339,Z6915,Z2339,Z2339⟩,⟨(R u121 Z2974 121),Z7341,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z716,(R (R Z4776 u8 8) u72 72),Z716,Z716⟩,⟨(R Z1470 u25 25),Z5500,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u57 Z2499 57),Z6997,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3239,(R (R Z7469 u44 44) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R (R Z7588 u21 21) u85 85),(R u1 Z40 1)⟩,⟨Z925,(R (R Z4884 u8 8) u72 72),Z925,Z925⟩,⟨Z1629,Z5870,Z1629,Z1629⟩,⟨Z2688,(R (R Z7152 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z434 65),Z3690,Z7675,(R u65 Z434 65)⟩,⟨Z1111,Z5123,Z1111,Z1111⟩,⟨Z2011,Z6847,Z2011,Z2011⟩,⟨Z2878,Z7264,Z2878,Z2878⟩⟩,⟨⟨Z642,Z3875,(R (R Z7780 u44 44) u108 108),Z642⟩,⟨Z1249,Z5388,Z1249,Z1249⟩,⟨(R (R Z2379 u102 102) u109 109),Z6935,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨(R (R Z3099 u108 108) u123 123),Z7368,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z742,(R (R Z4796 u8 8) u72 72),Z742,Z742⟩,⟨Z1508,Z5594,Z1508,Z1508⟩,⟨Z2564,(R (R Z7019 u44 44) u108 108),Z2564,Z2564⟩,⟨Z3271,(R (R Z7492 u21 21) u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z88,Z3508,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z88⟩,⟨(R u91 Z967 91),(R (R Z4900 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1653,(R (R Z6757 u44 44) u108 108),Z1653,Z1653⟩,⟨Z2768,Z7178,Z2768,Z2768⟩⟩,⟨⟨Z492,Z3746,Z7703,Z492⟩,⟨(R Z1143 u85 85),Z5164,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2138 u44 44),(R (R Z6865 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2902,Z7288,Z2902,Z2902⟩⟩,⟨⟨Z680,Z4107,Z7804,Z680⟩,⟨(R Z1358 u89 89),Z5415,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2418,Z6956,Z2418,Z2418⟩,⟨Z3158,Z7390,Z3158,Z3158⟩⟩,⟨⟨Z783,(R (R Z4814 u8 8) u72 72),Z783,Z783⟩,⟨Z1531,Z5700,Z1531,Z1531⟩,⟨Z2585,Z7043,Z2585,Z2585⟩,⟨Z3288,Z7513,Z3288,Z3288⟩⟩⟩,⟨⟨⟨Z181,Z3578,(R (R Z7622 u21 21) u85 85),Z181⟩,⟨Z1011,Z5067,Z1011,Z1011⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6799 u44 44) u108 108),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2806,Z7213,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z544 91),Z3791,Z7739,(R u91 Z544 91)⟩,⟨Z1183,Z5185,Z1183,Z1183⟩,⟨Z2170,Z6890,Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z7314,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z700,(R (R Z4755 u8 8) u72 72),(R (R Z7827 u44 44) u108 108),Z700⟩,⟨(R u27 Z1398 27),Z5457,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2464,Z6976,Z2464,Z2464⟩,⟨Z3200,Z7429,Z3200,Z3200⟩⟩,⟨⟨Z822,(R (R Z4834 u8 8) u72 72),Z822,Z822⟩,⟨Z1553,Z5796,Z1553,Z1553⟩,⟨(R Z2641 u123 123),Z7090,(R Z2641 u123 123),(R Z2641 u123 123)⟩,⟨Z3312,Z7537,Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R (R Z7572 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z905,(R (R Z4857 u8 8) u72 72),Z905,Z905⟩,⟨(R u91 Z1598 91),Z5854,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,Z7126,Z2662,Z2662⟩⟩,⟨⟨Z300,Z3641,Z7661,Z300⟩,⟨Z1036,Z5098,Z1036,Z1036⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z6830,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨Z2866,Z7244,Z2866,Z2866⟩⟩,⟨⟨Z608,Z3854,Z7763,Z608⟩,⟨(R Z1226 u8 8),Z5318,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2348,Z6921,Z2348,Z2348⟩,⟨(R u121 Z2978 121),Z7349,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z720,(R (R Z4781 u8 8) u72 72),Z720,Z720⟩,⟨Z1477,Z5530,Z1477,Z1477⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7002 u44 44) u108 108),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨(R Z3258 u123 123),Z7474,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3446,(R (R Z7592 u21 21) u85 85),(R u1 Z44 1)⟩,⟨Z929,(R (R Z4888 u8 8) u72 72),Z929,Z929⟩,⟨Z1636,Z6723,Z1636,Z1636⟩,⟨(R Z2697 u100 100),(R (R Z7156 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z450 65),Z3703,Z7682,(R u65 Z450 65)⟩,⟨Z1115,Z5133,Z1115,Z1115⟩,⟨(R u57 Z2067 57),Z6851,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2886,Z7268,Z2886,Z2886⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3880,Z7791,(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1253 u72 72),Z5401,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2385,(R (R Z6939 u44 44) u108 108),Z2385,Z2385⟩,⟨(R (R Z3103 u108 108) u123 123),Z7373,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z753,(R (R Z4800 u8 8) u72 72),Z753,Z753⟩,⟨Z1512,Z5606,Z1512,Z1512⟩,⟨Z2570,Z7023,Z2570,Z2570⟩,⟨Z3275,(R (R Z7496 u21 21) u85 85),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R (R Z7610 u21 21) u85 85),(R u1 Z101 1)⟩,⟨(R u91 Z977 91),Z4908,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1657,Z6765,Z1657,Z1657⟩,⟨(R Z2777 u38 38),Z7183,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z501,Z3754,(R (R Z7714 u44 44) u108 108),Z501⟩,⟨Z1147,Z5172,Z1147,Z1147⟩,⟨(R Z2143 u44 44),Z6869,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2906,(R (R Z7294 u21 21) u85 85),Z2906,Z2906⟩⟩,⟨⟨Z684,(R (R Z4737 u8 8) u72 72),Z7812,Z684⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5423,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2438,(R (R Z6961 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3178,(R (R Z7404 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4820 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1538,Z5707,Z1538,Z1538⟩,⟨Z2589,Z7058,Z2589,Z2589⟩,⟨Z3296,Z7519,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3593,(R (R Z7627 u21 21) u85 85),(R Z191 u100 100)⟩,⟨Z1016,Z5073,Z1016,Z1016⟩,⟨(R Z1791 u39 39),Z6805,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2813,(R (R Z7217 u21 21) u85 85),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z554 91),Z3813,Z7743,(R u91 Z554 91)⟩,⟨(R Z1198 u85 85),Z5190,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6899,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u121 Z2942 121),(R (R Z7323 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z704,(R (R Z4761 u8 8) u72 72),(R (R Z7831 u44 44) u108 108),Z704⟩,⟨(R u27 Z1404 27),Z5478,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2471,Z6982,Z2471,Z2471⟩,⟨Z3205,Z7438,Z3205,Z3205⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4838 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1560 27),Z5808,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2646 u123 123),(R (R Z7097 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨Z3317,(R (R Z7546 u44 44) u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R (R Z7576 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z911,(R (R Z4872 u8 8) u72 72),Z911,Z911⟩,⟨Z1615,Z5860,Z1615,Z1615⟩,⟨(R u36 Z2666 36),Z7135,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z326 u39 39),Z3658,(R (R Z7667 u44 44) u108 108),(R Z326 u39 39)⟩,⟨Z1040,Z5103,Z1040,Z1040⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6837,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨Z2870,(R (R Z7250 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R Z615 u108 108),Z3861,Z7768,(R Z615 u108 108)⟩,⟨Z1231,Z5323,Z1231,Z1231⟩,⟨(R Z2354 u38 38),Z6926,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7355 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z726,(R (R Z4785 u8 8) u72 72),Z726,Z726⟩,⟨(R (R Z1498 u85 85) u89 89),Z5577,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2553,(R (R Z7009 u44 44) u108 108),Z2553,Z2553⟩,⟨(R Z3263 u123 123),Z7478,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R (R Z7597 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z933,(R (R Z4892 u8 8) u72 72),Z933,Z933⟩,⟨Z1644,Z6729,Z1644,Z1644⟩,⟨(R u37 Z2706 37),Z7161,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z475,Z3716,Z7691,Z475⟩,⟨Z1135,Z5137,Z1135,Z1135⟩,⟨(R u121 Z2093 121),(R (R Z6856 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2892,(R (R Z7273 u44 44) u108 108),Z2892,Z2892⟩⟩,⟨⟨Z672,Z3884,Z7796,Z672⟩,⟨(R Z1331 u25 25),Z5405,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2392,Z6944,Z2392,Z2392⟩,⟨(R u57 Z3112 57),(R (R Z7379 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z771,(R (R Z4805 u8 8) u72 72),Z771,Z771⟩,⟨Z1517,Z5661,Z1517,Z1517⟩,⟨Z2577,Z7029,Z2577,Z2577⟩,⟨Z3279,Z7502,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u65 Z118 65)⟩,⟨Z985,Z4970,Z985,Z985⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6774,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2792,(R (R Z7195 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨Z508,Z3762,Z7719,Z508⟩,⟨Z1158,Z5177,Z1158,Z1158⟩,⟨Z2160,Z6874,Z2160,Z2160⟩,⟨Z2910,Z7301,Z2910,Z2910⟩⟩,⟨⟨Z688,(R (R Z4745 u8 8) u72 72),(R (R Z7819 u44 44) u108 108),Z688⟩,⟨(R u91 Z1387 91),Z5436,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2445,(R (R Z6965 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3186,(R (R Z7417 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4824 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1542,Z5736,Z1542,Z1542⟩,⟨Z2593,Z7066,Z2593,Z2593⟩,⟨Z3302,(R (R Z7524 u44 44) u108 108),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3604,Z7640,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1022,Z5082,Z1022,Z1022⟩,⟨(R u36 Z1821 36),(R (R Z6810 u21 21) u85 85),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2827 u39 39),(R (R Z7222 u21 21) u85 85),(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨Z565,Z3818,(R (R Z7749 u44 44) u108 108),Z565⟩,⟨Z1202,Z5208,Z1202,Z1202⟩,⟨(R Z2222 u123 123),(R (R Z6904 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2948 57),(R (R Z7327 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z708,(R (R Z4766 u8 8) u72 72),Z7838,Z708⟩,⟨(R u91 Z1424 91),Z5484,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2481,Z6988,Z2481,Z2481⟩,⟨Z3209,Z7448,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4844 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1570 27),Z5814,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u36 Z2650 36),(R (R Z7101 u21 21) u85 85),(R u36 Z2650 36),(R u36 Z2650 36)⟩,⟨Z3341,(R (R Z7550 u44 44) u108 108),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30878 ok30878)
