import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s26032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 6912598055) (lf 94568603549726) (lf 6912598055) (lf 6912598055)) (node (lf 1925327) (lf 1117018059967430756) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332567638062) (lf 122059750096976) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 122891) (lf 810731505138958360) (lf 122891) (lf 122891)) (node (lf 131404458762415) (lf 125358553464916) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653364884) (lf 87970325725196) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712114361)) (node (node (lf 10330428896601853558792) (lf 1116999921649516590) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 1116994970222805020) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 6936696429023057936404) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808609)) (node (node (lf 122606352326799) (lf 1135023663659057236) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575599) (lf 9298194933431208296488) (lf 12953575599) (lf 12953575599)) (node (lf 130857387704486) (lf 1310752) (lf 130857387704486) (lf 130857387704486)) (lf 3178785))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 117659019165736) (lf 3825541157) (lf 3825541157)) (node (lf 6376005711) (lf 8117233999950018412552) (lf 6376005711) (lf 6376005711)) (node (lf 7584211025) (lf 130853695766576) (lf 7584211025) (lf 7584211025))) (node (node (lf 9961448981879698046982) (lf 107214463729692) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11216124826914795126824) (lf 136354743648356) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711950549) (lf 8117360102938608271372) (lf 16711950549) (lf 16711950549)) (lf 9372081034554964132026)) (node (node (lf 12416393353) (lf 1144021519816441908) (lf 12416393353) (lf 12416393353)) (node (lf 137451571470490) (lf 1117009263874179100) (lf 137451571470490) (lf 137451571470490)) (node (lf 53332689952801) (lf 7674638249566820237332) (lf 53332689952801) (lf 53332689952801)) (lf 116061638510497148122693696)) (node (node (lf 35736342749213) (lf 1135030264486920288) (lf 35736342749213) (lf 35736342749213)) (node (lf 96718788228421268288241712) (lf 9371909854331165917228) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121000009) (lf 8191291205416773091360) (lf 8121000009) (lf 8121000009)) (lf 3473719))) (node (node (node (lf 11074117765) (lf 1138716) (lf 11074117765) (lf 11074117765)) (node (lf 828759099802157192) (lf 136350985551916) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1712209) (lf 96766150443016) (lf 1712209) (lf 1712209)) (node (lf 1007699) (lf 129757136912476) (lf 1007699) (lf 1007699))) (node (node (lf 945840594210685075) (lf 810734803673841694) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11363716799950966136852) (lf 1035911484695953432) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6241869907) (lf 81373390077966) (lf 6241869907) (lf 6241869907)) (lf 141304224719069)) (node (node (lf 51129505521691) (lf 954870336271843392) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221912093) (lf 1144040757645852700) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101305041) (lf 6936696432321592819738) (lf 15101305041) (lf 15101305041)) (lf 3416479)) (node (node (lf 123156108132504) (lf 136352529055856) (lf 123156108132504) (lf 123156108132504)) (node (lf 141300197630113) (lf 8412670162993851039802) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040943843) (lf 114360215797796) (lf 16040943843) (lf 16040943843)) (lf 3162443))) (node (node (node (lf 9740205143286557491204) (lf 15033524320) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812916909) (lf 138550948364346) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 5903624713299868942348) (lf 14430134419) (lf 14430134419)) (lf 7852564565)) (node (node (lf 954862087049461892) (lf 1026927928699289640) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515687) (lf 1116985074618007580) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 114358739402766) (lf 68725718556701) (lf 68725718556701)) (lf 14093889002893577273406)) (node (node (lf 51131384569869) (lf 963880280748900424) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971885) (lf 7084387486198430908456) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 8191147086930162090010) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 99517413531813) (lf 11274616860) (lf 99517413531813) (lf 99517413531813)) (node (lf 598025) (lf 1035937872975020104) (lf 598025) (lf 598025)) (node (lf 139104127590605) (lf 130853695766576) (lf 139104127590605) (lf 139104127590605)) (lf 3408215)))) (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 117658348077086) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 1144040757645934694) (lf 1925339) (lf 1925339)) (node (lf 140203773255855) (lf 129757136912476) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1269899) (lf 1008889888743620632) (lf 1269899) (lf 1269899)) (node (lf 855780697969049742) (lf 125358687682646) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967038103) (lf 90169349013516) (lf 14967038103) (lf 14967038103)) (lf 8389615675)) (node (node (lf 88520954929289) (lf 900818890849321012) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711688377) (lf 1116998268757737500) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 8707583860102396117012) (lf 140202699579551) (lf 140202699579551)) (lf 70927023611969)) (node (node (lf 122606218076303) (lf 1008923973604081750) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 9372062974519473537064) (lf 12819325087) (lf 12819325087)) (node (lf 8121016421) (lf 129753110380576) (lf 8121016421) (lf 8121016421)) (lf 3457321))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 11275206696) (lf 97318121824421) (lf 97318121824421)) (node (lf 909391) (lf 8191047997842755108872) (lf 909391) (lf 909391)) (node (lf 62129856716849) (lf 8781641067768174051376) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 783713206178758790) (lf 109964249595932) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 138553901154406) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711852185) (lf 120955675049996) (lf 16711852185) (lf 16711852185)) (lf 70926889492541)) (node (node (lf 85232590831888008332066826) (lf 954870335869190202) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738222026797) (lf 1026943867054456860) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313249) (lf 120956211920916) (lf 70925010313249) (lf 70925010313249)) (lf 141304358969569)) (node (node (lf 35736342732825) (lf 125353654616164) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744829) (lf 1026915280557473836) (lf 141300197744829) (lf 141300197744829)) (node (lf 8121098281) (lf 103365099356196) (lf 8121098281) (lf 8121098281)) (lf 3440955))) (node (node (node (lf 73735) (lf 13087604776) (lf 73735) (lf 73735)) (node (lf 59926672416805) (lf 123156980039726) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513271053890756686) (lf 8117414143935113560072) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007251) (lf 130856782774366) (lf 2007251) (lf 2007251))) (node (node (lf 46732801155093) (lf 954870333990141982) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 1008893184392282140) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853203) (lf 6493947546356924235790) (lf 14832853203) (lf 14832853203)) (lf 141304224522429)) (node (node (lf 33537051025421) (lf 1026926277485690944) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 1135043453861691420) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890896033) (lf 8707583863400931000346) (lf 123709890896033) (lf 123709890896033)) (lf 3211529)) (node (node (lf 123158188531864) (lf 1135043458626453624) (lf 123158188531864) (lf 123158188531864)) (node (lf 9445602264933595480224) (lf 9150611983537613340730) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129722712109) (lf 130852890460196) (lf 62129722712109) (lf 62129722712109)) (lf 3293515))) (node (node (node (lf 92919001325703) (lf 15436177510) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531287651155091538) (lf 8191020978444014092300) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16712114405)) (node (node (lf 5838725143) (lf 1135014319756378152) (lf 5838725143) (lf 5838725143)) (node (lf 1368215) (lf 864785690750451740) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344076) (lf 130851414065166) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 140203773386943)) (node (node (lf 18144022421519) (lf 109960491827272) (lf 18144022421519) (lf 18144022421519)) (node (lf 1135012671898730668) (lf 8412616109902717845544) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 134706081079461) (lf 122056126218266) (lf 134706081079461) (lf 134706081079461)) (lf 3195157)) (node (node (lf 99517413499013) (lf 12482723868) (lf 99517413499013) (lf 99517413499013)) (node (lf 745551) (lf 1026937270790029396) (lf 745551) (lf 745551)) (node (lf 1067481769849749676) (lf 120958896275516) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3195229)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 136350046027806) (lf 15503581351) (lf 15503581351)) (node (lf 14832771277) (lf 76974940848136) (lf 14832771277) (lf 14832771277)) (node (lf 1144045712696787118) (lf 130856782774366) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1206988891270258698) (lf 1116976279800709144) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8781505959783715618958) (lf 125359358771296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150809) (lf 1146892) (lf 14430150809) (lf 14430150809)) (lf 16980599019)) (node (node (lf 101715631349909) (lf 1035926879670681652) (lf 101715631349909) (lf 101715631349909)) (node (lf 1414197357364871227) (lf 1008916274136809500) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 9371954918371161129118) (lf 8117306064141126238228) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889525345)) (node (node (lf 7010483411371519295630) (lf 1135024763170685014) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325151) (lf 9297969755648862617644) (lf 17114325151) (lf 17114325151)) (node (lf 7584145481) (lf 8117414157129253093408) (lf 7584145481) (lf 7584145481)) (lf 3178801))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 102266124582956) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731087) (lf 6936714436824497684488) (lf 7449731087) (lf 7449731087)) (node (lf 70926084186193) (lf 140750105870396) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7600842271574514024582) (lf 9329049628) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318457409704) (lf 138555109113976) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711753881) (lf 140746884644876) (lf 16711753881) (lf 16711753881)) (lf 114852675792889672658419772)) (node (node (lf 837756402512576650) (lf 102263910432826) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064504349) (lf 1144037459110920220) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 140747421515796) (lf 141302345490653) (lf 141302345490653)) (lf 141304224751809)) (node (node (lf 10625756967207516225564) (lf 1135032459752079460) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557171377) (lf 1135001672419770412) (lf 106115557171377) (lf 106115557171377)) (node (lf 13282196226605524254760) (lf 122056797306916) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 138550545711156) (lf 33538124849165) (lf 33538124849165)) (node (lf 1008921229322191048) (lf 129751499767816) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 137455329886418) (lf 140753461313646) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 83418980840616371656237060) (lf 86870747643934) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 837761893560287260) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846151899) (lf 87970459942926) (lf 16846151899) (lf 16846151899)) (lf 139104127525053)) (node (node (lf 33537319477269) (lf 107215269527616) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557187765) (lf 7822176178857304195102) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821409) (lf 103364428267546) (lf 17248821409) (lf 17248821409)) (lf 3178765)) (node (node (lf 29140078370853) (lf 1144052856904466556) (lf 29140078370853) (lf 29140078370853)) (node (lf 1859779) (lf 9298167925027583557696) (lf 1859779) (lf 1859779)) (node (lf 13429788193594314408036) (lf 8781641061171104284708) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244369))) (node (node (node (lf 110512261243017) (lf 16644137080) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025420) (lf 123158724870216) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1531287651155091476) (lf 6493947545257412608012) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 16980549845)) (node (node (lf 10671546515) (lf 107213927350316) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 900815587817930780) (lf 3825639465) (lf 3825639465)) (node (lf 1135028616763703500) (lf 6936669407425293664276) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 1153061708313116862)) (node (node (lf 86441664369572614550798358) (lf 1144024265844047944) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592303) (lf 9150593959243499175976) (lf 4362592303) (lf 4362592303)) (node (lf 134155788370084) (lf 8117504225823265783834) (lf 134155788370084) (lf 134155788370084)) (lf 3408153)) (node (node (lf 8412526040113757855906) (lf 14362001436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1486246157188972554) (lf 1117015860944175200) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 1957999) (lf 140750105870396) (lf 1957999) (lf 1957999)) (lf 3162463)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 95668786282536) (lf 2751782921) (lf 2751782921)) (node (lf 14832738445) (lf 5682263782215928414216) (lf 14832738445) (lf 14832738445)) (node (lf 70926084202605) (lf 114361021104176) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 918828891447050372) (lf 92368305192988) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446959) (lf 138553498501216) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711868617) (lf 129751768203276) (lf 16711868617) (lf 16711868617)) (lf 17114816731)) (node (node (lf 12416393365) (lf 1116999922052169780) (lf 12416393365) (lf 12416393365)) (node (lf 138001394393243) (lf 1117002666804314140) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690051153) (lf 122055723565076) (lf 53332690051153) (lf 53332690051153)) (lf 70926621089857)) (node (node (lf 8191210140627843072142) (lf 123158389456992) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862567473) (lf 8412616112101741101100) (lf 70922862567473) (lf 70922862567473)) (node (lf 6912811049) (lf 129753110380576) (lf 6912811049) (lf 6912811049)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3277185) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802173604) (lf 117659287601196) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 16040845519) (lf 1114120) (lf 16040845519) (lf 16040845519)) (node (lf 8657969201) (lf 129756331606096) (lf 8657969201) (lf 8657969201))) (node (node (lf 10403094675) (lf 138547794247708) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 8486258962213521129496) (lf 1482805) (lf 1482805)) (node (lf 1117015867253129368) (lf 9445795892225754628108) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224768189)) (node (node (lf 8043618172539877081226) (lf 1144016569262653498) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860061) (lf 1135032458745249820) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321377) (lf 9445723839029763080212) (lf 15101321377) (lf 15101321377)) (lf 1157564759124410560)) (node (node (lf 123705863954585) (lf 1117019164512288870) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197728417) (lf 7084387492795500675124) (lf 141300197728417) (lf 141300197728417)) (node (lf 13355992209000642732130) (lf 8117360116132747804708) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3211591))) (node (node (node (lf 747680011046158471) (lf 13087801408) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 103915728511141) (lf 123157785346106) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329734856) (lf 9445723832432693313544) (lf 123159329734856) (lf 123159329734856)) (node (lf 8121131093) (lf 9445804943405474496604) (lf 8121131093) (lf 8121131093))) (node (node (lf 810731505810817156) (lf 1134993976845107230) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296204436) (lf 1008898681950502940) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810525) (lf 96766553096206) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212)) (node (node (lf 51131384602653) (lf 1135014321366990912) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021037) (lf 8265006123018195828766) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772459235) (lf 122056126218266) (lf 15772459235) (lf 15772459235)) (lf 3293453)) (node (node (lf 88255274414894044227608580) (lf 95667712540696) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1468229559387799558) (lf 9298276011418640646208) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 13429788193594314358828) (lf 1441840) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3375445))) (node (node (node (lf 7379454317793297612932) (lf 17046790270) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567662002214) (lf 136352864600136) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 8117261023746805940236) (lf 16443482325) (lf 16443482325)) (lf 16443416757)) (node (node (lf 1253401) (lf 954858787842981934) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 1135006070465789980) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 8191048004439824875540) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841393)) (node (node (lf 122606352326811) (lf 1035944471856726100) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341883) (lf 1026913081534218280) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 9445723842328297963546) (lf 843875) (lf 843875)) (lf 3244315)) (node (node (lf 8412526040113757855876) (lf 16643981340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925325) (lf 1035953266137808996) (lf 1925325) (lf 1925325)) (node (lf 69826438324271) (lf 1933420) (lf 69826438324271) (lf 69826438324271)) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 95668115193886) (lf 11342766243) (lf 11342766243)) (node (lf 1695883) (lf 1144039658134306916) (lf 1695883) (lf 1695883)) (node (lf 110621361578709332299202606) (lf 129756331606096) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 221195) (lf 864774700667502616) (lf 221195) (lf 221195)) (node (lf 131403519221903) (lf 136353669906516) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 7674566187574735667212) (lf 1761367) (lf 1761367)) (lf 17249018041)) (node (node (lf 10330428900450345598984) (lf 878304193998700596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622837) (lf 1135009369000722460) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 87970862596116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023808577)) (node (node (lf 87421577519247) (lf 1135023667417153620) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 9371981909726180720680) (lf 12953575583) (lf 12953575583)) (node (lf 15503999142) (lf 114359947362336) (lf 15503999142) (lf 15503999142)) (lf 3211553))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 123156577386536) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 8191020976244990836744) (lf 7449747535) (lf 7449747535)) (node (lf 7584210993) (lf 140749300564016) (lf 7584210993) (lf 7584210993))) (node (node (lf 9961593097067773902854) (lf 105562444922908) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11216124835161333678124) (lf 138553766936676) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101239449) (lf 103363488743436) (lf 15101239449) (lf 15101239449)) (lf 2072701)) (node (node (lf 6789122479188201341064) (lf 878307492936286266) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 137451705688218) (lf 1008923970718318620) (lf 137451705688218) (lf 137451705688218)) (node (lf 70925010329633) (lf 103364025614356) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002361)) (node (node (lf 53328528793629) (lf 1144037459983581280) (lf 53328528793629) (lf 53328528793629)) (node (lf 96718788228421268288241696) (lf 9298167914032467279916) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8120999977) (lf 8191345248612301635616) (lf 8120999977) (lf 8120999977)) (lf 3522871))) (node (node (node (lf 11074183301) (lf 1597468) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 138550008840236) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771784) (lf 8117360100739585015816) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1666398940121808978) (lf 130856648556636) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 1220629) (lf 878300893987373086) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741415444) (lf 756691601501437980) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6241869851) (lf 8117234003248553295886) (lf 6241869851) (lf 6241869851)) (lf 141304224719037)) (node (node (lf 15944730714125) (lf 963875882702389312) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 136347495825436) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821469) (lf 87971265249306) (lf 17248821469) (lf 17248821469)) (lf 3514795)) (node (node (lf 1008911880453079192) (lf 138551552344176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7121298999747529801888) (lf 8486457139288823463994) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846282987) (lf 120957285662756) (lf 16846282987) (lf 16846282987)) (lf 3195211))) (node (node (node (lf 9740205152082650513412) (lf 15033983072) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304007577741) (lf 109964048269376) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 6936642381429482881036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852564533)) (node (node (lf 954862087250813060) (lf 1035935127954047016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1515671) (lf 1134999473395925020) (lf 1515671) (lf 1515671)) (node (lf 12839366271999406669852) (lf 120955809267726) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358985951)) (node (node (lf 1302559) (lf 1008916277022687304) (lf 1302559) (lf 1302559)) (node (lf 864795044787683500) (lf 7822257249148155150376) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 59930162520101) (lf 103364428267546) (lf 59930162520101) (lf 59930162520101)) (lf 3260687)) (node (node (lf 125905692598437) (lf 11543085084) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416009) (lf 9150620998433449492552) (lf 5436416009) (lf 5436416009)) (node (lf 139104127590573) (lf 140749300564016) (lf 139104127590573) (lf 139104127590573)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 123155906297886) (lf 11745419427) (lf 11745419427)) (node (lf 1794187) (lf 1135043453861691504) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983758) (lf 130856648556636) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1155085) (lf 1026904287253135384) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 136353804124246) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122060220809366) (lf 8117306059743079727116) (lf 122060220809366) (lf 122060220809366)) (lf 8523833403)) (node (node (lf 10805780631) (lf 963869285632622644) (lf 10805780631) (lf 10805780631)) (node (lf 12416524441) (lf 1135012667535654940) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194702) (lf 90169885884436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590897)) (node (node (lf 122608365592731) (lf 1026938372113596502) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325179) (lf 9372080988917983051816) (lf 17114325179) (lf 17114325179)) (node (lf 6913040457) (lf 130852622024736) (lf 6913040457) (lf 6913040457)) (lf 3408175))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 136350717116456) (lf 92919941079177) (lf 92919941079177)) (node (lf 647183) (lf 9445426594857286320136) (lf 647183) (lf 647183)) (node (lf 8657969261) (lf 8781650074967428808752) (lf 8657969261) (lf 8657969261))) (node (node (lf 927828394254614662) (lf 116557561364508) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751783081) (lf 16643981424) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950537) (lf 122055186694156) (lf 16711950537) (lf 16711950537)) (lf 70926889361469)) (node (node (lf 85232590957988797898440714) (lf 963872584167505978) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026781) (lf 123152819290140) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010214945) (lf 122055723565076) (lf 70925010214945) (lf 70925010214945)) (lf 141304358969537)) (node (node (lf 53328528777241) (lf 125357412712548) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691323553) (lf 9150611975841031946284) (lf 106115691323553) (lf 106115691323553)) (node (lf 7583899689) (lf 1343524) (lf 7583899689) (lf 7583899689)) (lf 3522875))) (node (node (node (lf 1543626759) (lf 11543863340) (lf 1543626759) (lf 1543626759)) (node (lf 33538393350157) (lf 102266661453876) (lf 33538393350157) (lf 33538393350157)) (node (lf 1513271053890756680) (lf 114358336749576) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056419) (lf 140752387571806) (lf 2056419) (lf 2056419))) (node (node (lf 46732801187861) (lf 963857191004717086) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 1116979577059786780) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846135515) (lf 84671925010446) (lf 16846135515) (lf 16846135515)) (lf 139104664527069)) (node (node (lf 51129237069837) (lf 1026927930309902400) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 1144050653250650140) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474209) (lf 6936714446720102334490) (lf 141302345474209) (lf 141302345474209)) (lf 3227913)) (node (node (lf 11208532131) (lf 1144050654123114616) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933327044768) (lf 9298194943326812946490) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 68727060930661) (lf 140748495257636) (lf 68727060930661) (lf 68727060930661)) (lf 3342667))) (node (node (node (lf 110511187370119) (lf 15436636262) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884109) (lf 138551351017536) (lf 130304812884109) (lf 130304812884109)) (node (lf 1531274456545771540) (lf 9445399575458545303564) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 16712114389)) (node (node (lf 10268893331) (lf 878307491996762156) (lf 10268893331) (lf 10268893331)) (node (lf 104465954029718) (lf 900814488306286620) (lf 104465954029718) (lf 104465954029718)) (node (lf 1008927827197329612) (lf 140747018862606) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 1153061709118554334)) (node (node (lf 34636831121423) (lf 109964249923656) (lf 34636831121423) (lf 34636831121423)) (node (lf 1135011022429913260) (lf 8486403086197690269736) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134156258156770) (lf 129752707727386) (lf 134156258156770) (lf 134156258156770)) (lf 3227925)) (node (node (lf 125906229502117) (lf 12885426204) (lf 125906229502117) (lf 125906229502117)) (node (lf 876623) (lf 9298185950421209350228) (lf 876623) (lf 876623)) (node (lf 1135037413930401964) (lf 122058407919676) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 138549069316126) (lf 15503515783) (lf 15503515783)) (node (lf 15906513101) (lf 5460875831733246869512) (lf 15906513101) (lf 15906513101)) (node (lf 1144045712428351662) (lf 140752387571806) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9887652997285959254020) (lf 1116999920173121560) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 126458870415456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101255881) (lf 114358605185036) (lf 15101255881) (lf 15101255881)) (lf 16980599003)) (node (node (lf 10805780629) (lf 98965375549492) (lf 10805780629) (lf 10805780629)) (node (lf 11585104751533025091610) (lf 1026930672914726940) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9371954918370892693662) (lf 96766955749396) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889525313)) (node (node (lf 8191075032088930599054) (lf 1144031962425442390) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 7084387488397454164012) (lf 1581121) (lf 1581121)) (node (lf 7584145449) (lf 114359947362336) (lf 7584145449) (lf 7584145449)) (lf 3211569))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 101716168319113) (lf 105564659515436) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966989007) (lf 90169080578056) (lf 14966989007) (lf 14966989007)) (node (lf 70926084186161) (lf 8781641074365243818044) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1204243) (lf 13087146012) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 139654620758136) (lf 105564995961004) (lf 105564995961004)) (node (lf 1117015867253227720) (lf 8191345237617185357836) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 114852675792889672658288700)) (node (node (lf 981871590588432522) (lf 107214866874426) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 68723570860085) (lf 1035953265466703900) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212065) (lf 8191291198819703324692) (lf 123710025212065) (lf 123710025212065)) (lf 141304224555201)) (node (node (lf 10625756967207516225560) (lf 126453166243942) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557171361) (lf 9372062976718496792620) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 129753378816036) (lf 1925227) (lf 1925227)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 12483387450) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 105565599039546) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912791199944) (lf 130851011411976) (lf 114912791199944) (lf 114912791199944)) (node (lf 2007157) (lf 8781650092559614853200) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 107212987826206) (lf 99516071190675) (lf 99516071190675)) (node (lf 846777897163456660) (lf 900812289282998300) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14967070875) (lf 8117288046444081840142) (lf 14967070875) (lf 14967070875)) (lf 9445872513900345131228)) (node (node (lf 51129505521685) (lf 1116998270033264704) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557187757) (lf 7895981169550786134046) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345375905) (lf 1261594) (lf 141302345375905) (lf 141302345375905)) (lf 3195149)) (node (node (lf 55528894308389) (lf 10200776728) (lf 55528894308389) (lf 55528894308389)) (node (lf 1468229559387799624) (lf 9371954901322555981888) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 13429734148749317144620) (lf 9445723847825856102436) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260753))) (node (node (node (lf 756688309476966532) (lf 16644595832) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877763625100) (lf 125357748158536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832804051) (lf 6936669403027247153164) (lf 14832804051) (lf 14832804051)) (lf 16980549813)) (node (node (lf 14429642899) (lf 1116999921515298860) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 837768490630152220) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232471756) (lf 84672327663636) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1148555359906676926)) (node (node (lf 88521357615255) (lf 963886877818667092) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592287) (lf 9298167911833444024360) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820260004) (lf 8191291202118238208026) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490073)) (node (node (lf 8412490009117514285188) (lf 15033171996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695949) (lf 1135030259722092640) (lf 1695949) (lf 1695949)) (node (lf 62129856929895) (lf 1704016) (lf 62129856929895) (lf 62129856929895)) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 102265856147496) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480269) (lf 6051198663690790535176) (lf 15906480269) (lf 15906480269)) (node (lf 62129856946257) (lf 120958090969136) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112161729912970) (lf 107213658325020) (lf 112161729912970) (lf 112161729912970)) (node (lf 35737416605737) (lf 139653010145376) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430052505) (lf 130851279847436) (lf 14430052505) (lf 14430052505)) (lf 17114816699)) (node (node (lf 101715631349897) (lf 1135006071473012788) (lf 101715631349897) (lf 101715631349897)) (node (lf 104466222637210) (lf 1135017065582231580) (lf 104466222637210) (lf 104466222637210)) (node (lf 70925010329693) (lf 129752305074196) (lf 70925010329693) (lf 70925010329693)) (lf 70926620958785)) (node (node (lf 8191210140077751713934) (lf 1117015862219309152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862567457) (lf 900814490990870572) (lf 70922862567457) (lf 70922862567457)) (node (lf 8121098341) (lf 130852622024736) (lf 8121098341) (lf 8121098341)) (lf 3506485))) (node (node (node (lf 10000343173) (lf 3309953) (lf 10000343173) (lf 10000343173)) (node (lf 792726454291169416) (lf 123156845821996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972559) (lf 114358336749576) (lf 14966972559) (lf 14966972559)) (node (lf 7583965233) (lf 130855843250256) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161191059) (lf 138551552344092) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 756688307798474776) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867118911640) (lf 5682263785514463297550) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 139105067180253)) (node (node (lf 18143888236565) (lf 1144021520219095098) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738221977645) (lf 126451354222620) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490641) (lf 8781650059574266019860) (lf 141302345490641) (lf 141302345490641)) (lf 1157564758855778496)) (node (node (lf 123708011454623) (lf 1135033563021803622) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 9297996781644673400884) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040960235) (lf 8191147092427720228900) (lf 16040960235) (lf 16040960235)) (lf 3227975))) (node (node (node (lf 1122313) (lf 13422911560) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 125356808634426) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 5460875833932270125068) (lf 5839167571) (lf 5839167571)) (lf 8121131061)) (node (node (lf 954846693886673028) (lf 1144001176099864606) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516153) (lf 1026913080728420380) (lf 516153) (lf 516153)) (node (lf 68725987057749) (lf 8191147080333092323342) (lf 68725987057749) (lf 68725987057749)) (lf 9445872510601273245884)) (node (node (lf 33537050976269) (lf 1144019867797536832) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557138605) (lf 9150539910550412492830) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772475619) (lf 130852219371546) (lf 15772475619) (lf 15772475619)) (lf 3326221)) (node (node (lf 99517145063587) (lf 105563317338136) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646665) (lf 8486529204579442917448) (lf 1646665) (lf 1646665)) (node (lf 139104127639781) (lf 120958090969136) (lf 139104127639781) (lf 139104127639781)) (lf 3391829))) (node (node (node (lf 900812294652502150) (lf 17047249022) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318524477583) (lf 138551887888456) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832803989) (lf 8191048000041778364428) (lf 14832803989) (lf 14832803989)) (lf 9298276040562678857908)) (node (node (lf 18143619751945) (lf 963865987097739310) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639529) (lf 864793387331960860) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 8781343814799604269076) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841377)) (node (node (lf 88521357582479) (lf 116557561593940) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228243487) (lf 9150611973642008690728) (lf 4228243487) (lf 4228243487)) (node (lf 909415) (lf 90170691190816) (lf 909415) (lf 909415)) (lf 3277083)) (node (node (lf 1368103) (lf 16912449564) (lf 1368103) (lf 1368103)) (node (lf 1679499) (lf 9150621013826612281444) (lf 1679499) (lf 1679499)) (node (lf 69826438291503) (lf 1949806) (lf 69826438291503) (lf 69826438291503)) (lf 3309929))))) (node (node (node (node (node (lf 286725) (lf 3260781) (lf 286725) (lf 286725)) (node (lf 11745435815) (lf 102265185058846) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 9298276031209849946212) (lf 1794243) (lf 1794243)) (node (lf 140203773485231) (lf 130855843250256) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155211) (lf 900803497686532120) (lf 1155211) (lf 1155211)) (node (lf 131403384938639) (lf 138552693194836) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540282755446358038) (lf 8117288045344570212364) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 140754200461496)) (node (node (lf 88520954929301) (lf 864790093830291508) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526441) (lf 1008911876090232860) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862875) (lf 8117288049742616723476) (lf 140202833862875) (lf 140202833862875)) (lf 70927023743073)) (node (node (lf 122606218076311) (lf 1144030862913814612) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114341567) (lf 1116985074618597416) (lf 17114341567) (lf 17114341567)) (node (lf 15973802150) (lf 120957017227296) (lf 15973802150) (lf 15973802150)) (lf 3277089))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 3288670217) (lf 125355600674856) (lf 3288670217) (lf 3288670217)) (node (lf 5436465167) (lf 6493947543058389352456) (lf 5436465167) (lf 5436465167)) (node (lf 70926084202577) (lf 8781587024572645507120) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 9961593105863866925062) (lf 107215269134364) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124835161333661736) (lf 15435956326) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16711852233) (lf 8117414146134136815628) (lf 16711852233) (lf 16711852233)) (lf 68727732019293)) (node (node (lf 1269787) (lf 900822189384204346) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1117010363385823260) (lf 1548349) (lf 1548349)) (node (lf 70925010313297) (lf 8117414150532183326740) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002337)) (node (node (lf 35736342749209) (lf 1144037463741677664) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691421873) (lf 9371954890327439704108) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778593321) (lf 8707854082677108604960) (lf 6778593321) (lf 6778593321)) (lf 3359035))) (node (node (node (lf 1105927) (lf 10604339230) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 139649520484396) (lf 33538393350181) (lf 33538393350181)) (node (lf 1513262256791076936) (lf 8781442887394336833544) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056437) (lf 140752253354076) (lf 2056437) (lf 2056437))) (node (node (lf 29139004497941) (lf 864777999202385950) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 864777994168942620) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087579) (lf 8781316789903305113614) (lf 6376087579) (lf 6376087579)) (lf 141304224653533)) (node (node (lf 33537051025429) (lf 1008911878976176192) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 138546787516444) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101304993) (lf 7674566195271317061658) (lf 15101304993) (lf 15101304993)) (lf 3383707)) (node (node (lf 123158188531870) (lf 139651063988336) (lf 123158188531870) (lf 123158188531870)) (node (lf 9445602264933595545776) (lf 9150539925943575281722) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1126030764565946594) (lf 122056797306916) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3244363))) (node (node (node (lf 9740205152083657170950) (lf 15301959780) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915460010125) (lf 123158187999296) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 81373255860236) (lf 1744981) (lf 1744981)) (lf 7852433461)) (node (node (lf 2080579607) (lf 107213658914856) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 810742494416699420) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861148) (lf 122055320911886) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358887647)) (node (node (lf 18144022454287) (lf 1026930675532202056) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808194401697964) (lf 9297996775047603634216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7315693605) (lf 8117414153830718210074) (lf 7315693605) (lf 7315693605)) (lf 3293455)) (node (node (lf 99517145063557) (lf 11677319196) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027399305) (lf 1117002666804641864) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930598604) (lf 1540156) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539287)))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 125354929586206) (lf 15503515811) (lf 15503515811)) (node (lf 1925259) (lf 1144050653250650224) (lf 1925259) (lf 1925259)) (node (lf 1144045712696983726) (lf 140752253354076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1206980094170578948) (lf 1035911486507892760) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071953480082833550) (lf 138552827412566) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150857) (lf 96766418878476) (lf 14430150857) (lf 14430150857)) (lf 8255266875)) (node (node (lf 10268893321) (lf 1008905281906409524) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 1144019866924613660) (lf 16711622825) (lf 16711622825)) (node (lf 8265145767599913156766) (lf 6493992585651732906004) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590881)) (node (node (lf 122606218043535) (lf 1035945571368353878) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 6862999537914772619308) (lf 12819226783) (lf 12819226783)) (node (lf 6913040425) (lf 96767761055776) (lf 6913040425) (lf 6913040425)) (lf 3440943))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 138549740404776) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449862223) (lf 87970057289736) (lf 7449862223) (lf 7449862223)) (node (lf 7584194641) (lf 120958896275516) (lf 7584194641) (lf 7584194641))) (node (node (lf 927837190347636870) (lf 116561319460892) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 106114751766697) (lf 16912449648) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101141145) (lf 129751768203276) (lf 15101141145) (lf 15101141145)) (lf 68727329366109)) (node (node (lf 102815008776339) (lf 1008908580441292858) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311931) (lf 1117015860944044060) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321437) (lf 129752305074196) (lf 15101321437) (lf 15101321437)) (lf 141304358772929)) (node (node (lf 53330676293657) (lf 1117018061242564708) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744817) (lf 9298185928430976794668) (lf 141300197744817) (lf 141300197744817)) (node (lf 8120770601) (lf 114360215797796) (lf 8120770601) (lf 8120770601)) (lf 3326269))) (node (node (node (lf 122887) (lf 13087637548) (lf 122887) (lf 122887)) (node (lf 59927477755949) (lf 105565196386356) (lf 59927477755949) (lf 59927477755949)) (node (lf 123709085556937) (lf 120955406614536) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056403) (lf 130857722298476) (lf 2056403) (lf 2056403))) (node (node (lf 83417800140907063963435012) (lf 1008893187278503966) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460773) (lf 1144001175226662940) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853147) (lf 8117261024846317568014) (lf 14832853147) (lf 14832853147)) (lf 139104664527037)) (node (node (lf 51131384569883) (lf 1035935129564659776) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 1144052852273938460) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821457) (lf 90170288537626) (lf 17248821457) (lf 17248821457)) (lf 3260681)) (node (node (lf 15235063971) (lf 1144050657881211000) (lf 15235063971) (lf 15235063971)) (node (lf 9445602263833815416992) (lf 1008911877164236864) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 68727060930605) (lf 8191345250811324891172) (lf 68727060930605) (lf 68727060930605)) (lf 3178833))) (node (node (node (lf 92919001325701) (lf 1138800) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877965025444) (lf 139650862661696) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12544308438262509879316) (lf 5903651734897633214476) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16712114357)) (node (node (lf 10671562903) (lf 1026927928967725100) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 94565516541980) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 5903651739295679725588) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1153061709118554302)) (node (node (lf 52229017165839) (lf 1117002668079775816) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135012671898681516) (lf 900812291967615016) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1099008066820260004) (lf 130852219371546) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277077)) (node (node (lf 125906229436549) (lf 13422362652) (lf 125906229436549) (lf 125906229436549)) (node (lf 647179) (lf 1026943867859796064) (lf 647179) (lf 647179)) (node (lf 9298226494919463764140) (lf 129754989428796) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293533)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 139648580960286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027432077) (lf 78074452492296) (lf 14027432077) (lf 14027432077)) (node (lf 9372022478413690945710) (lf 140753461313646) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 94567463469188) (lf 1134990678310223896) (lf 94567463469188) (lf 94567463469188)) (node (lf 1450033) (lf 15033303136) (lf 1450033) (lf 1450033)) (node (lf 16711950551) (lf 120955675049996) (lf 16711950551) (lf 16711950551)) (lf 16980598971)) (node (node (lf 101715094446217) (lf 107214464221236) (lf 101715094446217) (lf 101715094446217)) (node (lf 1414197357230645274) (lf 1035937872303685660) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 9371950412022486253726) (lf 1212436) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889394241)) (node (node (lf 8191210140627843104918) (lf 1026943869671735392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862583841) (lf 9297996777246626889772) (lf 70922862583841) (lf 70922862583841)) (node (lf 8121016393) (lf 120957017227296) (lf 8121016393) (lf 8121016393)) (lf 3309873))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 101716705222793) (lf 109962706092076) (lf 101716705222793) (lf 101716705222793)) (node (lf 16040730831) (lf 8117306057544056471560) (lf 16040730831) (lf 16040730831)) (node (lf 62129722499121) (lf 120960238452816) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812111379) (lf 136348770959388) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961000) (lf 139654889193596) (lf 105564995961000) (lf 105564995961000)) (node (lf 1008923978503880856) (lf 8707854071681992327180) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 114852565098911132447113276)) (node (node (lf 981886983952621706) (lf 1116994971498381370) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 33539064438813) (lf 125351842578460) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321425) (lf 8707854076080038838292) (lf 15101321425) (lf 15101321425)) (lf 141303956119745)) (node (node (lf 10625756967207516209176) (lf 126456924340326) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557105825) (lf 9372080991117006307372) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449976939) (lf 140748495257636) (lf 7449976939) (lf 7449976939)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 13087752250) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 109963645616186) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329751244) (lf 140746616209416) (lf 123159329751244) (lf 123159329751244)) (node (lf 8389599349) (lf 8781650099156684619868) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516071190661) (lf 1116979578335592478) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098981675520925860) (lf 954855485616750620) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14698569883) (lf 90169483231246) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131196)) (node (node (lf 33537319477261) (lf 1116999922857476160) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472891) (lf 8264916051025648255006) (lf 139101174472891) (lf 139101174472891)) (node (lf 9445746397716005126304) (lf 114359544709146) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244301)) (node (node (lf 88255274414894044227608610) (lf 92369177608216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1468220762757857286) (lf 1116998268758130752) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 13429788193594314407980) (lf 9445795905419894161444) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293521))) (node (node (node (lf 900803497552822404) (lf 16912572540) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 84671790792716) (lf 14295916693) (lf 14295916693)) (lf 16443547861)) (node (node (lf 10671546503) (lf 1144008872681259052) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 864790088797028380) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 7674539170375017906196) (lf 1826911) (lf 1826911)) (lf 2105473)) (node (node (lf 88521357615247) (lf 1008922874092453972) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523358271) (lf 9371954888128416448552) (lf 8523358271) (lf 8523358271)) (node (lf 134156258156708) (lf 8191345245313766752282) (lf 134156258156708) (lf 134156258156708)) (lf 3162395)) (node (node (lf 8412526037914533249156) (lf 15301640220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679555) (lf 1144037459111051360) (lf 1679555) (lf 1679555)) (node (lf 62129856897071) (lf 1802332) (lf 62129856897071) (lf 62129856897071)) (lf 3277151)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 105564391079976) (lf 3288670245) (lf 3288670245)) (node (lf 1062970472298815628) (lf 81372987424776) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 62129856946225) (lf 122057602613296) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891447050372) (lf 94567328481308) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695672361) (lf 126459138850916) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711868569) (lf 140746884644876) (lf 16711868569) (lf 16711868569)) (lf 16846250171)) (node (node (lf 10805780617) (lf 1135014320561684532) (lf 10805780617) (lf 10805780617)) (node (lf 137451705696443) (lf 1026937269984591900) (lf 137451705696443) (lf 137451705696443)) (node (lf 53332690051105) (lf 130851816718356) (lf 53332690051105) (lf 53332690051105)) (lf 70926084087873)) (node (node (lf 1318945) (lf 1117015865977405536) (lf 1318945) (lf 1318945)) (node (lf 35737953509409) (lf 9150485875051465343020) (lf 35737953509409) (lf 35737953509409)) (node (lf 7584129097) (lf 140748226822176) (lf 7584129097) (lf 7584129097)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 10201686040) (lf 11074084997) (lf 11074084997)) (node (lf 828755251310133384) (lf 125355869110316) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040714383) (lf 120955406614536) (lf 16040714383) (lf 16040714383)) (node (lf 70926083956785) (lf 140751448047696) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10403111059) (lf 139647305891868) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 8486529178191163850776) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 5903624714399380570126) (lf 1794139) (lf 1794139)) (lf 139105067180221)) (node (node (lf 18143888236557) (lf 900825487919087680) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221977629) (lf 1117019159478976540) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025113761) (lf 9445795896623801139220) (lf 123710025113761) (lf 123710025113761)) (lf 1157563659344150720)) (node (node (lf 123708011454617) (lf 1144040762276560998) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695665) (lf 9298023803242437673012) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906726115) (lf 8117414159328276348964) (lf 15906726115) (lf 15906726115)) (lf 3293511))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577765) (lf 12483166266) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 78074720927756) (lf 6107619411) (lf 6107619411)) (lf 8389566565)) (node (node (lf 954862087250813074) (lf 1144021518340046878) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1396149973103722518) (lf 1035920280117379100) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 53332555767837) (lf 103363622961166) (lf 53332555767837) (lf 53332555767837)) (lf 2089087)) (node (node (lf 51129237020685) (lf 1144021520621748288) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472885) (lf 8412490009113151242280) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007331) (lf 96767358402586) (lf 15504007331) (lf 15504007331)) (lf 3162383)) (node (node (lf 99517413499043) (lf 138548666662936) (lf 99517413499043) (lf 99517413499043)) (node (lf 663625) (lf 1026930673720262728) (lf 663625) (lf 663625)) (node (lf 130307900350637) (lf 122057602613296) (lf 130307900350637) (lf 130307900350637)) (lf 3424597))) (node (node (node (lf 900812294652502148) (lf 107212584484888) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403519221927) (lf 139651399532616) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443416725) (lf 87970325725196) (lf 16443416725) (lf 16443416725)) (lf 2039929)) (node (node (lf 31338296188949) (lf 95666840666158) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953526453) (lf 900822184887795740) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 87970862596116) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841345)) (node (node (lf 122606352326807) (lf 1117009265149542484) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341855) (lf 1035920280788975656) (lf 8523341855) (lf 8523341855)) (node (lf 843815) (lf 8117306070738196004896) (lf 843815) (lf 843815)) (lf 3408159)) (node (node (lf 3154452519) (lf 17046683676) (lf 3154452519) (lf 3154452519)) (node (lf 1695939) (lf 9298194966416557129828) (lf 1695939) (lf 1695939)) (node (lf 110621361578709332567834702) (lf 2097280) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3391851))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 109961766567966) (lf 11342766215) (lf 11342766215)) (node (lf 1925315) (lf 1117019159479058534) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 122060555403356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171595) (lf 963853892469833752) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 123159664394326) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967038163) (lf 9445453618654073847820) (lf 14967038163) (lf 14967038163)) (lf 8523849851)) (node (node (lf 10268893333) (lf 878307492533633076) (lf 10268893333) (lf 10268893333)) (node (lf 12953526425) (lf 105560632983580) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 8191075026037589147668) (lf 140202833862815) (lf 140202833862815)) (lf 70927023743041)) (node (node (lf 105014032031887) (lf 1144030866671910996) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325103) (lf 9298275998224501112872) (lf 12819325103) (lf 12819325103)) (node (lf 7584145509) (lf 122056528871456) (lf 7584145509) (lf 7584145509)) (lf 3195173))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 126455112319016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 778319) (lf 84671522357256) (lf 778319) (lf 778319)) (node (lf 70926084202545) (lf 8707854091473201627184) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 9961593105864873598986) (lf 109960491499548) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318524526761) (lf 136354877866086) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295834777) (lf 114358605185036) (lf 14295834777) (lf 14295834777)) (lf 70926889492573)) (node (node (lf 32437673631771) (lf 954865384912748602) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026805) (lf 1144031961552699420) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555735073) (lf 114359142055956) (lf 53332555735073) (lf 53332555735073)) (lf 141304359002305)) (node (node (lf 53330676293663) (lf 1035953271707844708) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421857) (lf 8486529189186280128556) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121098313) (lf 96768029491236) (lf 8121098313) (lf 8121098313)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 11275427880) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 105564793733166) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052884099144) (lf 103363220307976) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007267) (lf 129757271130206) (lf 2007267) (lf 2007267))) (node (node (lf 46731190542357) (lf 954849991749959710) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859493557) (lf 963857187447488540) (lf 134702859493557) (lf 134702859493557)) (node (lf 14967087323) (lf 84671925010446) (lf 14967087323) (lf 14967087323)) (lf 141304224653501)) (node (node (lf 51129237069845) (lf 1008913531800387648) (lf 51129237069845) (lf 51129237069845)) (node (lf 33538661785629) (lf 139646433361948) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345474257) (lf 8117288053041151606810) (lf 141302345474257) (lf 141302345474257)) (lf 3178761)) (node (node (lf 1008911880453079192) (lf 1135043454868357240) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545760) (lf 8486529196882861523002) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613)) (lf 3260747))) (node (node (node (lf 9740205152083657170948) (lf 15302418532) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304812884133) (lf 12885819456) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132995624981) (lf 8117234002149041668108) (lf 51132995624981) (lf 51132995624981)) (lf 16980582645)) (node (node (lf 5838675991) (lf 1116999921246863400) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 837764092583575580) (lf 1564823) (lf 1564823)) (node (lf 139103322218709) (lf 129751902421006) (lf 139103322218709) (lf 139103322218709)) (lf 140204578824415)) (node (node (lf 52229017165851) (lf 1035937874786959432) (lf 52229017165851) (lf 52229017165851)) (node (lf 1135012671898730676) (lf 9298023796645367906344) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 130307497681061) (lf 120956614574106) (lf 130307497681061) (lf 130307497681061)) (lf 3326223)) (node (node (lf 125906229469349) (lf 12080021532) (lf 125906229469349) (lf 125906229469349)) (node (lf 13960290440) (lf 8412724220483030745172) (lf 13960290440) (lf 13960290440)) (node (lf 1135037413930598572) (lf 114361826410556) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 10604118046) (lf 11745419399) (lf 11745419399)) (node (lf 8634058124478226382986) (lf 1144052852273938544) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1076488969238724782) (lf 129757271130206) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1206988890263601156) (lf 83572212760600) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176731410574) (lf 139652339056726) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16711868629) (lf 103363488743436) (lf 16711868629) (lf 16711868629)) (lf 17114833147)) (node (node (lf 88520954912905) (lf 1026919680415924276) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 954873077803057180) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194654) (lf 90169885884436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590849)) (node (node (lf 122608365592719) (lf 117657073221718) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 8121098343) (lf 103364830920736) (lf 8121098343) (lf 8121098343)) (lf 3457327))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222821) (lf 139649252048936) (lf 101716705222821) (lf 101716705222821)) (node (lf 6375989263) (lf 90169080578056) (lf 6375989263) (lf 6375989263)) (node (lf 7584194609) (lf 130854501072956) (lf 7584194609) (lf 7584194609))) (node (node (lf 927837191354310794) (lf 125357412614172) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 864788446912544936) (lf 17046683760) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711950489) (lf 130851279847436) (lf 16711950489) (lf 16711950489)) (lf 68726792364093)) (node (node (lf 120409073901723) (lf 1026927929907249210) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064504365) (lf 1135030259721961500) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212113) (lf 130851816718356) (lf 123710025212113) (lf 123710025212113)) (lf 141304224751841)) (node (node (lf 10625756950164884652056) (lf 1117018065000661092) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197744801) (lf 9150620983040286703660) (lf 141300197744801) (lf 141300197744801)) (node (lf 13282160192310947151912) (lf 120957285662756) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 11678081070) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 109963242962996) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322191048) (lf 122054918258696) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 140753327095916) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840614172431630340) (lf 1035914785042776094) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 774711497837576220) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967070931) (lf 6936696425724523053070) (lf 14967070931) (lf 14967070931)) (lf 139104664395965)) (node (node (lf 18143888187405) (lf 105562445316160) (lf 18143888187405) (lf 18143888187405)) (node (lf 95509714830349899516968988) (lf 7084306415907579953182) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101206689) (lf 96767358402586) (lf 15101206689) (lf 15101206689)) (lf 3326217)) (node (node (lf 1351717) (lf 1144052853146370172) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9150593972437638709312) (lf 1728707) (lf 1728707)) (node (lf 68726792429613) (lf 8707854084876131860516) (lf 68726792429613) (lf 68726792429613)) (lf 3211601))) (node (node (node (lf 110511187370117) (lf 1597552) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062946280693858444) (lf 117661166649416) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531287650685304852) (lf 84671790792716) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 16980549861)) (node (node (lf 14429659287) (lf 1035935128222482476) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 1135001672419213340) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520908) (lf 84672327663636) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 1153061709118423230)) (node (node (lf 52228882915343) (lf 1135017066589290568) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 9150485872852442087464) (lf 4362592315) (lf 4362592315)) (node (lf 129757741858980) (lf 140747824168986) (lf 129757741858980) (lf 129757741858980)) (lf 3375385)) (node (node (lf 6641602578041397330052) (lf 14227767324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876635) (lf 9298185957018279116896) (lf 876635) (lf 876635)) (node (lf 1135037413527748780) (lf 130854501072956) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3342685)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 94569274638376) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 78074452492296) (lf 15906611405) (lf 15906611405)) (node (lf 7584211053) (lf 103365904662576) (lf 7584211053) (lf 7584211053))) (node (node (lf 112159649513604) (lf 1135014318682636312) (lf 112159649513604) (lf 112159649513604)) (node (lf 26941189365801) (lf 136354475212896) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101255833) (lf 122055186694156) (lf 15101255833) (lf 15101255833)) (lf 17114816747)) (node (node (lf 10268876937) (lf 1116991672963498036) (lf 10268876937) (lf 10268876937)) (node (lf 105016045559963) (lf 109958679560220) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 120956211920916) (lf 1843297) (lf 1843297)) (lf 70926621089889)) (node (node (lf 8191210140627843104910) (lf 123154631360608) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221944865) (lf 9298023798844391161900) (lf 35738221944865) (lf 35738221944865)) (node (lf 8121016361) (lf 122056528871456) (lf 8121016361) (lf 8121016361)) (lf 3375413))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 6789194545579406164104) (lf 116559775957036) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448463) (lf 8781388844198808289288) (lf 14027448463) (lf 14027448463)) (node (lf 8657969233) (lf 122059750096976) (lf 8657969233) (lf 8657969233))) (node (node (lf 10134659219) (lf 136352529055772) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944616) (lf 8412471985918548705304) (lf 105564995944616) (lf 105564995944616)) (node (lf 1117015867253227672) (lf 9445723834631716569100) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224768221)) (node (node (lf 981886983751221386) (lf 1116999922454822970) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860077) (lf 1117018059967332380) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821471) (lf 8781641052375011262484) (lf 17248821471) (lf 17248821471)) (lf 1157564759124410592)) (node (node (lf 106113677910169) (lf 1117019160754192486) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197728433) (lf 8265006131814288850990) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315742819) (lf 96768029491236) (lf 7315742819) (lf 7315742819)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 12886040640) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 117660227125306) (lf 59927477723149) (lf 59927477723149)) (node (lf 123159329751240) (lf 8781641045777941495816) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121131109) (lf 9445732885811436437596) (lf 8121131109) (lf 8121131109))) (node (node (lf 117110136316053) (lf 1116999920575774750) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098981675520925844) (lf 963862685005709340) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16846119067) (lf 1163278) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345000124)) (node (node (lf 51129505521677) (lf 1135012668542779456) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021045) (lf 9371720695450234617886) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504023779) (lf 120956614574106) (lf 15504023779) (lf 15504023779)) (lf 3260685)) (node (node (lf 88255274414891845003001860) (lf 94568200896536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1468229558850879494) (lf 1135012667536048192) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 13429788191944845590572) (lf 103365904662576) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342673))) (node (node (node (lf 900812293645844612) (lf 16913031292) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060943) (lf 13422690376) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510330785941) (lf 7674539165976971395084) (lf 121510330785941) (lf 121510330785941)) (lf 16443547829)) (node (node (lf 14429708439) (lf 1144021519279570988) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 98963563118620) (lf 8120705081) (lf 8120705081)) (node (lf 53332690034775) (lf 8117261028144852451348) (lf 53332690034775) (lf 53332690034775)) (lf 70927023841401)) (node (node (lf 105014166282395) (lf 1026937272601968724) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341791) (lf 8486529186987256873000) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 8707854079378573721626) (lf 1892455) (lf 1892455)) (lf 3195163)) (node (node (lf 8412526040113556504708) (lf 917532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794253) (lf 9298276029010826690656) (lf 1794253) (lf 1794253)) (node (lf 69826572574767) (lf 1818718) (lf 69826572574767) (lf 69826572574767)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 109962437656616) (lf 31338833158153) (lf 31338833158153)) (node (lf 663631) (lf 81372987424776) (lf 663631) (lf 663631)) (node (lf 8657969263) (lf 129754184122416) (lf 8657969263) (lf 8657969263))) (node (node (lf 1171471) (lf 107213926793244) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 15301738596) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101239497) (lf 96766418878476) (lf 15101239497) (lf 15101239497)) (lf 16846119099)) (node (node (lf 12416458905) (lf 1144013270727770164) (lf 12416458905) (lf 12416458905)) (node (lf 1126004373065261210) (lf 1035944469373550620) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 70925010329681) (lf 96766955749396) (lf 70925010329681) (lf 70925010329681)) (lf 116061638510497148659695712)) (node (node (lf 18144022470681) (lf 1135030260728823904) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862469153) (lf 8265105209906579554348) (lf 70922862469153) (lf 70922862469153)) (node (lf 7584129065) (lf 8117504229121800667168) (lf 7584129065) (lf 7584129065)) (lf 3424567))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (node (lf 828759099802173576) (lf 11543642156) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1071978771065200782) (lf 130851011411976) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 958547) (lf 122060555403356) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 139651063988252) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966136868) (lf 1026904285441196056) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6376104027) (lf 81373390077966) (lf 6376104027) (lf 6376104027)) (lf 139105067049149)) (node (node (lf 33537319477275) (lf 954868683447631936) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311925) (lf 1135033558256893980) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490593) (lf 87971265249306) (lf 141302345490593) (lf 141302345490593)) (lf 3318163)) (node (node (lf 105563922088088) (lf 136348770959472) (lf 105563922088088) (lf 105563922088088)) (node (lf 141300197695649) (lf 9298023806540972556346) (lf 141300197695649) (lf 141300197695649)) (node (lf 16846266603) (lf 8781496945983028166692) (lf 16846266603) (lf 16846266603)) (lf 3342663))) (node (node (node (lf 9740061028098481635332) (lf 14228676692) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915728511117) (lf 136351925076026) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 5682263784414951669772) (lf 14295916691) (lf 14295916691)) (lf 8389566549)) (node (node (lf 7822230218758660702340) (lf 878307491728326696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 92366493253660) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 8117414147233648443406) (lf 68725987057693) (lf 68725987057693)) (lf 70927023726687)) (node (node (lf 51131384569877) (lf 954873081494143048) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472877) (lf 7084360464600666636328) (lf 139101174472877) (lf 139101174472877)) (node (lf 8634112179769926238370) (lf 8117360110635189665818) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211535)) (node (node (lf 125906229436579) (lf 10603446300) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416009) (lf 9150611991234194735176) (lf 5436416009) (lf 5436416009)) (node (lf 139104127639725) (lf 129754184122416) (lf 139104127639725) (lf 139104127639725)) (lf 3359063))) (node (node (node (lf 106507) (lf 774702708119928856) (lf 106507) (lf 106507)) (node (lf 105015240155279) (lf 123159530176596) (lf 105015240155279) (lf 105015240155279)) (node (lf 134705007206549) (lf 6936696424625011425292) (lf 134705007206549) (lf 134705007206549)) (lf 1693423836756607032)) (node (node (lf 10330428900450345598996) (lf 107214061568046) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416622761) (lf 102262098051100) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 6493974571253223391252) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808625)) (node (node (lf 105014166282383) (lf 1117009268907638868) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575611) (lf 9150620980841263448104) (lf 12953575611) (lf 12953575611)) (node (lf 15973802210) (lf 103364830920736) (lf 15973802210) (lf 15973802210)) (lf 3440927)) (node (node (lf 6912548903) (lf 92369580261406) (lf 6912548903) (lf 6912548903)) (node (lf 1794255) (lf 9371981942711529554020) (lf 1794255) (lf 1794255)) (node (lf 110620845065368920025317422) (lf 120960238452816) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539307))))))
set_option maxRecDepth 524288 in
private def p26032 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc3c184884705e2125443f82e105be0bc404480e70aea25d40ff81a50ee61c2408189850ede1a3c3a283230f3a249c1b782dc8aeb039c044845b0cca0324080876f0ee21d143a087df0f321f6c73482c108da0c94193851b063624b224ac93f128a220c22d86650192039c080876f0ee21d143a087df0fb639a428d846c86eb0dcc3b8428f8612211c14784a106ea16641708494896b155c2c144958b5626cc2c185570b4a26a21bac93d12c61c744b4428f83a2120c00a800d061e01e418488470572007406f84b5051e20f21b9c82d0f310a3e17082df05e2039c147895f127e01740ff81a502061dbc3a2879d05ba0dd41b78373130a249c4638507091f1a6c37741a585c60b7c0448087033a06940c888c683ff07fc0fe897911f21614303897b0e0e2612147c0c91d9e216a10cc2f10446086474082c283a3211c00e8015001a0a3c342830f0606074425084950956037c4b9890b110e258403c88ce83a30a3c342830903a212642ba41d1851e1a140e8830f0612211c00a800d00f21d0c24785748e871a14181830f003a003406f8743121a25d444488cf12c51d0e342830f096a0c0c18482e305be022404387430f362414440870901ca247c75f88c08f37003400e868506060c3c06f83090f3624fc441893d119f0324767479b801a00743428303061e037c17182df0112021c38e8709125603943cd88c71d7e26123cdc0e501921e6c76789708f371a3c377850911a11d0e00e800d01be102c1fd8089010e3ae427480e50e861dcc064879b12ae2364384819b0a12273a3cdc71509b61e6c49e477393021c5449f474392361c54482428f908e19a4336828f1216243c24c85a512110a3e00f866d001a19a40fa866b0cce211c20583fb003a00543a18499092a127403c84e901be0a3c3b9888d92ee16944af47738ee6074c44589b112ca032426d879b80ba30823b9c7731116169444247738192344460d84db00ba25ba3a1c667108e26443a189890e22263a3a1c6691316074c3358973003e19b400681f5003a005425784ab01be221c03c89610192017460d41d18612074424784a10aeb250c4c4871d131d07462ba830903a225cc49f849512ea1c744bd457586060c24482890b092a2434176c71d1225074618482e105be211c043857505da250c46781d103fa23ec1498607131e1c1c4c942ed908e0c2424c82ed127a16ac4a742ed908e15d417082ed0c96160a2bac575003a0034181830f01be0b8c16f8089010e24940cd888c85db0b7c0448323092a24ac064866505da23f43a189a30e0e265a3a1c709035a24e407f83270ee60b043a1879a91fb0b7c0448323001a0054187849900f212541818681108e007c37686ef0c0e121c328855703ea0a3c38e893111fa07f40e8492b861e0c244418887092a21fe444871d111d15d60ff857503a221fc467c2df011224ac191869b0d2a264c37e8990911b0054006888d131a233c064849900f2259c02e8c18924b00740068303061e037c00a8925111a2634064849900f2259c767c05d183d24960ff857503a221fc17182df0816100c044808712560c8c34d850b0a2a14e40c8487f85be022424c84950b32258c492870906461a6c4b845758612250c24c859912790746332830f0d020c24176836f064e0b743ce87450f2e0b0415f80c9039e07440e9888710fe222c24a8eb90bc615d273fc0ff05ba39fc3b74ecd8cce1a12765cec70ddd3b260ab8cec91eb022445e88db11ea24e409383351aa13b1e20584030112021c010801f002a003428680eb036e0642611c67705b1306604480871826308c0b78c18851f22244ca890d12c6074c1474ec58d1e1b4c13086d69337254c38e899a9d8733b40ab8c5e9d83271c630814118cd271e0a5813d1a0924d64e38ea912693afe284819a9d7b1a6c3284ebb810a007c00681f503e60d841384eb99112225438a88829d6f387c3538e1a9b4f045c03c4c8d9b4e377c12a8c8c9d6b095c6eb4e618d363982759c8350fbd3ac634786ec851f0174619428d851a0b941474eaf8a8a3ab608981c89d57072c10a476d901e1db236dc4cd02651b6636d86450db13aa634a83208adb192c2b647b185ba39fc3d8456f841a15742c043cd8ade191c2ba43c9879a0b7c1e44ea785be0b9411e4c0d97aa302c37e8c0c8ceb19d42b54ea58e5a3a8e1c286ee9d430c2c11f4e9f808239b274cc0851d311fee1de83ad05d51cfe39f87fa84d30214134841b0082026274ec2e507893a6e20c8e99807e025a74bc25b01311e3e40a878e848308242c2423b84760b8412040eb81da03ac286840b00513a5604380ac9d270a843c9c753104e1e4a748c3e11d0939b60428e6c9d1f1d5c3f5c80f0fd53a362dd840e9d1716ec2f44e8984ee0292743c4d3081d023e03f808e9d0b012403140a5810202923dbc8250f6d3a0e30e85d29d030b743cb8e7f906a1e7273ec23100ed39ee02680a49cf3104c73bc43508a5399e1c8868f1ccd39d63a88e73904a1d72084c10905d51dd641287749ce31ddc413875e9cdf201c3fb87589cdb105404c4e6b886e02b222cc5650ba5115e22b83f308b139a622d84849ccf141c39286ee9ccb10e43094e6384120baa730c38b06450c7e1c5869b063d397e72f8c070b3e2dfa72fc5870b1a2e1272ec5870b162f9272dc2090b0112ee24580ef0975) (q (ReplayFast.packedGroup 6 0xdf639a872d0dea2414422887910da21c446a837d0d0e19543708833106e20d441688290f4e212c0e9884110a60ce4484c1270625212e19286b30d62173442583531082214c0a08312920b06740448087032614dc0ce874510b6215a45ec2e305be064242dc089010e22f23a2c19d120a378c37e885b0e8a21e242dc85b1089241642d819d0112021c4228537032523f609e8141194123ee41a883290b70e4c42d48f9908a23d6044808711aa35840b28cda91ab0224043816702da3322468c4c502de04a2173c2e70795231605a8128917b0e0c1e582e303212246094888b8eea1d42442c38d0512220e17481908f671eec40c8760834f1ecc3da883081d706740448021003e003400a8403010e069c0c98509072206440758861035a20f20d3c845034e2182440c11700e91e9641a87a490b7058c40fc841103e2112423c14b19e51e760b78d428f1308242c1437586ea21b21cac01d001a044c06d4375872a040c206840307f6021c3b98375094219c427387890f391e6e1c088d08f131a3c1c286d70da62344758835f11090dd60818773060a0e5400e800d06ea1a3c1c28ea50a5a14e41e3835d01c21dc615f884086eb040c3b98305072a10341fd8089003a003444683750ce60d743ef879b1d520b5406d81e1095a06f42f483c9078e1b5411483830c96160c47a86ff11f10dd642d8089010e007400680e106ea151429681930f121bfc423877111b51e260448087032625f448b88d501961dc21bac01d001a038442d840d0806021c15f8539037a06ec440897d06ea23541d3878911a21842440c1bb037a153c29c801d001a038420684030dfe261442388db0c6e18e43c48d21055618423cec79d10e1216e45a86ff11791e6e337830506ba079c16a47999a06319409e8cf28f1302243cc8771033a153c3cd878919ea189467d478982de1e223cdcd3b0c4a34ca3ccc0c7019622023c4c087010a32f462d85450296330a3b9c789072a040c44689530dfe256c3b9866f0b3625223b9ce67118a1a3c44689530f320b7c18586ef110614b429c87730b4e1e6c24f893c8f3322344a987990b4e24f23ccc49f095a220c3cc852d0a721e6c3b94799893e008400e840b0926118c256868f081a0fec377888b05ca19442ab88fd0a8a1e623c4c3950206102c010801d0e32216c347888d11f6127c256849308c62244377888b05ca0e4446a878911b3191c2c148918a5a14e43cd88d88f132234448897d0d1e10341fd801d001a1bbc44582df05ca19442ab88fd0a8a22d406d878891fb1a3c36b88fd0da523ee44688f9041223ea47ec5e904ce3b1411c48fb91f225b425a859d135923e64b68591136d236615f88b491171a3c20684031115216e3838719020622344e543958206216c446839491a30814155828890b7040c182886d1d9a216c43848cf87ca1142463c4730ca123061c183ca914708141494895891612da447c47b09d522361868ecc91171bbc4118889871e183a1cac889132e0e544df48899336222438b894491131c6438d8996910f0c3434248858c1e17a443fc2090969216e38b8860908f247c06589848587057c63c42bf857e0b0a411c68f0dd5207e0d088568ee302240428771103e31a409e8cf8903f0224043816d02ce32ea40ac82d0fb50afe0618089010a0afc04480851029205e0a38d42902b053c09d815318f11f7e1ae82fd0ce60b5a3cec6ff10f11e6e00e800d01b51e6600e800d01b602240438193114624fc44188c50f13067c06387708ee7022404288a3033e0afc16147718112021c65e8d0702de33b23a2c089010e1d0e28381928207040c43685a9108d1d06410881e8ccb155c2bf46438cde1b5a303c1271aa1074e04481d28aeb1e2440a8822872b1c6c4a7437386e620720cbc3830321064e0c982e7032d0afe15f815d05db051c63642c38112021417682c286eb22d448b808906ea0d2c198893486eb22d448b8089010a0074006889101b20314631836f99e2052c69242f18ce61b5a161c089010a0b0a176cec11d850b0e7608cf6857f02240428c851a0a050c6a342198a8213aa0ffc5570ad5074e1bf831a820721c4081884703a6074448681ff0d0a0c24176890483ff199c48d87111225074e0e884ab1212166448881d30b4a243a0e9c669096a0b8434241d18cda0c0c3424103908e007c00e8015001a0ae408186850cd219ac0fa81d1095e12ac06f8079111a074c44588cf12c9074e0e985a5043222120e8c01f0572003408186850cd207d43358667108e0afc0e889810e2225ea0e8c84703a2040c34286530cd2199c335801f057200340fa82bf03fe191416189b10e2226a2161c3fb081613a424185a5058612c44b786fb12e20e1476542c383a60bc415c801d001a037c16188950e22223a161c0e701920b0c68887970a361d141b742bf801a0ae400e8975132a074c2d289630962037c44482198192343a0ffc2f103fe0dd44ba8995133e074c19f82bf0f321d043b885a512c612c475c80e7019203fc080839504310dd60ff82f10e2a1dcc4d881d306ea3ae425885a512dd0dd607380c9035a0b0c1ba80fe851f20b43b841ff87f6102c274893f128a25244ab81d309b6370a081c28f095607fc08144958e8a205c321436f8fbe39a20ffc05b08060fec22a83e6834b102c1fd84ea8207074414784a50956) (ReplayFast.packedGroup 6 0x28a699cc8300e5348612788d49a230a0c683c43d015d2e1e02380a496e702e406d49c78d360e2c18e49b384ee33e24bdc16f104a256e00380a29227008c06c48d1845a08d417548918776256a403c07f100d20ee01988909073107c5c3482d883e2dca03ec41f00f920ae21c891e904f10e4498453f887214fa412c08311a120860a189c69033021474b412b810604aa407c5891cb904a60418128814f020405340a181020282051c0810145023603f808c812301fc048409380fe024a405c41f13651f7621d897a8f6b10e448947ab8f6a1eaa3cfc8210f3d1ebe41087dc8f5b1ebc3d647678f5e1d9a3e1c8270f851e1e41387868f8f20b43e347ff905a20aa3d3c82d0f4d1fde3fb883a8ffb203c41c47bb90321eea3d0c8250f411fc6412880a8f9320943f845b98ffe16e23e3c7fd0b710fc63e383f08f8b1f141f847c38f860fc23e0c7c907e11e863e083f085bb1e8416e479f8f3e0b7267dc09707ee04ca67cc42b010239ea36dc0890db504d60448134826302240984137811204da09cc089027102a604380a88163021c0584133811204ca231c3cf08c5026e042809a812b021404a455f87a2157a055c087015533d60438e6a8133021404c4097810a025a056c43d015933c621b890499db021474d47f5901e1fd2448c07f028602d44488092936f0bac08882c901b1132e26589b69977043c4b88235045a20f465d81be9217021c4854cdb87e60ffc2754ccd84f63aaa664c08702ea1b6c0e28017017a0eac1dd80a9197b09ec17548118fee2042300c6df0c01212e21d84c70a66212a65dc83d010e0eac15582eb00aa02a260cc10f1831320e1dd8c6c98f7010c0f94c7781021d243af8061014603e40b181c098db01446364c7187560a0415a4b8780fe2e1a636c05305d5306660c80da98d3021420c809698b70b743cf88210f1a09e260dc439098e14cc2864c19802e01ca5c5c085083200e404b4b87805a2e1a3a7c7af0e9d2e1e03e87cf0ea602325b9c3dd088d01f61ef844680f701ec005807c939f10442a3845493971abc2724285809221e20fcc5370e7507c60fc801103e102b60438057050a02b24dfc18305d526de26486509367109c2148e52928726cc0aa89429367320c0a48d448f470b743da87a28eef209c3bb49b188ee19424bdc08709a606244bd49ad935a31fc6398141194926b64d6813d02ae35924d6cd91029635024d4c24f191d266e3a48753904e1d4a4cbc3cf081d265671686a71c6126460168952931f263c0a6815f1975263e6618145199923e604488f8931b251c4ae870112a9262e26384ea930b0164014497d860a07224bdc133002e02aa4bcc9791966053463d4979829205846ba490b82ea242a4bbc6990ddd25ce5c38b730e022e2a4b8c04f007601ca4b7c96f02aa04fc0ac8c7892df25bc0b0814d18d925be64281491a8d25b632585c30b0618524b4c41508a9259e5368a650e0229a24b2c52909c9258e23d84e892c3194449c83d1081d257e08981c092b7047c0e3494580162512447c52d111d255e112805e92a70894748494f81da0e340c84949803207ca4a2c01903dd250e09f8c7690071fa43e747699006209c3e74067904e1da2032c0670002019249fc78503691dae40c876a8fc720843f1493d840a0a2a48bc6e5122d1dce26387729273170c2e08650815f021c0574935872e06c23edc00b003209c40f9428f851e1f6a43ac025081d14fe29f887492631b94308492d8d2a0c72495c3d10ca1249628b84e4918b03e402f43ed8a3613921f4c3ed07d2231248fc53b08a91d6e3d7875a9237013c74a4785901e1e123f4c8270fd123d604388f5001602aa48bc5370a21244e26386e50a621442488c6710da923f604288fc921f0564272490d8112242e05c86da920b021c47ec04f015523e605c84d3026523d620c8087012d2356016808e910b0fec1f980aa90f300b4031477b901e1dea43ac6e50a211ae635c86c30ca121c6429808e90db096415748698d5e095c0b085d51cde024242dc5d50fdb144c3f64857875e0efc17548539cde1752427c683096d1e563fb879490970604286409d803a003c20d809c908b01fc019814f011920f60bd817f05d5201e01980931cde174a289c7f7100d143e28983ff0a1d20d620084090a19123e1c5848e903f0c0416b475d8eba20943a347cb85c60b7c0cd47738a6613ba3a5c7cb07e11d160478687888a0df63ad87af0fad065e047875500c6040e40c874a81d71a1c075819d06fa1dcc08180eb033a1c9c0cb874486fb0df4081c10310ea1a1c075819d0e661dce42d88448d0f23d442081a30d0e14b443040eb903e067407584030ee610343088089033a021c40f8193081603ac20188350a1603dc0c882e50b0a067440f80eb0ee621e442788690bf6388241bc82710050dd637a8374906b02240ce8087103e064c08188750a6e0dd46f147738112021c44240eb820603ac43688750e4a1dcc6f140eb81d6215a0cbc40b0112100c04385110a1612240cb48338816100c76383850a151d160ce8089010e064c47c410382061a8c1bec40b07f62104277868682071d1442b8833020621040cf883c82072414205883311ea100c1be819d02060f2c1c28515892e1452081c37d1bc60c140814833920a21121bec74506fa215a343c089010a23f463881571abd))) (q (q (ReplayFast.packedGroup 6 0x18ec41650198b6a108c3d050178c6a112276dc0471db61d4280ac1630a19256e4ad8128a027052c261812889e701341eb44ed89da0fdc2795011882a025a7adc13b1eb5403e20a8452a01b03d40768074a01701d403b82051979402601c8f68a00f10dc22850058dbe140a801c25f0135204e3ad8812a0030c2c11e485390a6024a7ffc04d07a93b862618ee09ffb15441dc81c89ff705d40554ff988363a627fbc115058b0b1406c4ff58eb21d94047800101453fce019815d01193fc602483d49da700e4769891a9ed3106c7b445ef83a207ba2f3c5e707f217ba349c4d30269082e014820b05d51a463488693081d3fbe005801903ed3fb6143817f015d3fae20c84ea9cdf00d42b28e6e9fd310442a484549fcf197c27086b29fcb36543538d989fc73f8c5b78b6b0b122da27f1cfe30b46165c5ed4fe397c616345ef4fe1884a111c3eb80a49fbf16ec2f54fdd8d1e1bba7edc413089d0fb625f83ec9efb02040b784c51efa028a7ecc4c70872103a7ebc03504aa023a7eac43d0c1d3f4e2118621088d3f463eb8cf89f9f14642214e658dca39927e6c0491cf618847e645af8b5e1cfc3de4fcd9f3601f27e5c1571f323e7a7c9c5431f253f262d986a30bd53f1e2318f149033010440c4835880220d428583910dd93dae7b58e309f8b06040e34fc3881217a27e0c4cd09d53efe20484ea9f7b14c47714fbb807e02627dcc02f1e5d3ede23984791e293ed67d9837d1f3d3ece0168fb182ae02327d7c74f0889042e08f810b05d53b8e21c8ee29f5b3b6c3a34fab82f238c22dec5ef0bd21a442de4f1189a63c427d4c2551bd93e9e21d818101553e960c081c49f470f0415b47d78ece1f5a7d0c7cd1ce634ea7cfc52708893e5e3168f968f8b39ec2da87c49f2f00c4799882d0e9f1d3c3eb4839883e3e5c41c4f9d878207227cac049102b00b440a4f938d8a13a278bc41f005a3e4c78b8f949f371eec3e84f9986fa02327cac0490e921ee47ca4f97809202343a887550f6e040c7cac3d70b260a12737c5d31cde023a7c9c02d1f2320b47c7c37d011d3e3626187c29f173444141883d077608bc1574f89805e012441687d102063cba7c3c033011d3e16017858d1d211e4673987909f0710bc0b680a69f0339cc7b94f7f89a606627bec7670e953dc60c488f89eab19dc7b84e9b9eaa0a9c07689708f833a6c3e04f7b863a1a742074f79822e25c27bbc21705613dd6066818d831a02aa7b9c04d0856028a3e2c7bb0f8926c623f89b0911f131c4474f7183d60b527b7c277014d3db609b8f3502653a262188e888d3709dc67c87610f7639ea1c5c69b07161bb27b5c389026d3da613180989ecf05b428e81ae9ecb012401783e11e5e3d8e3a387b71cf53d8608d8f410ece1fba7afc5ff1ebb20443b24f5b805e011c79787490e8e1ddc73983e89eb3059469d4f55809e03344688f549eaf14b42744f55822a25c2741c5b51d0532f6090810d05d503360558cbd1d2902ce01180b303ea0ae40664f53809e39727a8c18d031e0baa65ec38d19793d3e01e804f1cf9046e28e811a9e9b02e409b4f4b881e04dc34e831c9e93131c2744efb8e921d4c6b049bf83be00a240ac14f1df63cba3f2c05500ae0baa3f0c187137d1e8e22d848508da20543f044c18f461f942428e690982138a76cc4c302ca3b640944f47803207d27a2c9391d0d041e08c810705d51e3e3c78278835f3d040d78f438f0a1d8a6d3c03b1b4d3d062178f4087d305941f480a29e8305b40514f3f817200ec23d811701b53cf61c4831c890f121c2314f3b809a10ac0b2813d1e73028c73a808c9e6f16ec743c0891d0d3cd61c4892c9e67088c7484f31808e0182797c0fb00c13cb61eb87b301453cae01c80969e53106c131809a8edb1db43ab4f27848e023a792c42f02de029a791c1db00513c8606c867901b53c7e0c0843b12093c7621e80ad107a241278dc54b09dd351621e8d449e3310a42bd83d29e2f1d4c0474f158b7e16f62de86509e27036406d867905a93c460bc81329e1f02d40a188249e1b07bc0f9856905ad3c2e1eb8f0984ea15dc3074f078b422b8277ac42f1de93c1605d84629e07008c0f94c7b98f60b5a071c3d70f6633e206ec0e3001e0372780c4d50ca1265e36586bb0996265c3284eff82ea38c277bcef713213bf60a18ed69df7266c0464ef98b7609742f44ef79336235277ac16f014523f621e88fc98e30974638473b8ebe1d4c04846f38e7a1cec34786f29de70e2c34d86f29cf710a473d4ef187e610042f44eef84ea0a82776c0ab00aa0baa767c4311d9d34ce08e807298e300f411882b118e20adc13e81091a65046e25f84e28213046c0844eeb8eb60232774c7b707ad3b9e3dc875301193b96020825b01293b8e372850a9dc302d40a381289dbf0bac76ec0f101ea00a276dce7301453b663bd876301453b5e05a81288c671a9c31985d89dab005c03a4e8788723a1a769c3f3012d3b4614689e49d9f011c74447398de61ce2765c3c1038d3b1e2ce859f00c53b0e2bb8ec189060f6275fc3c105693ae62ea8eab87de139229fc4d30a7d26de02189b69d3720442ff4e9789861e82740c4c3016a04aa73dc57b07ad39ae2ff88110f79397601e823100e5394e3d583109c6302e40994c838756320a6b0c02d011935161418e949a83131441d4d3b808e) (ReplayFast.packedGroup 6 0x152c4bd50038832400a894c41501353fb621e8fec890f133c243488f8832223a29fc1790a7d3a060a38e809f7710647dd5127883242aa863c35d218d40ce1809032a24b10042f55123956629b43878ab49173105c45c5121876a0ada63dcc7b03e1447e0768198a23b10cc87c511b886614f487c5119899a13ba88bc61d0bfd17e62fc850292bf153c4af50058a36401288ac6ef0c21046608c82c4a22705dc304837f03852226444860aa18700f4861511182ee0eac0e2510f8aae396a886c545023a422a842c043210943f621290fca217107c1ef9064a00f10442a090069eaf131c7ab5109862e05dc098510789a604ca882c26b0131440e2978454a203104c2294e5d821e397234dc04d0d3539f601e8e7c9d8315dc760850c983300ec60c50ff8af62a9287ec62d088d43ee09983ff01551f0621687c0a1f3104c22a4c77808e31da87bc0d3005143d621085190889438621090e0a1e7011c7a050f1897e1392877c54108a924ae1e7892aa1db1fa441b84e307de174a875c9750e8d43a6211861b088d3dde13a8f76932300b44c8899b20c1439e307860d0722170c28386eea1cb0f843e24fab89a63eaa84dc22307c600c484d4fa1884a3e847cf50e388323f02870c521088914060b6842f0a3a12fc28050df884a3e7a86ec42f0145436e2198454a1b30f7473d50d787c239ea805c62d10591ace0278d44835f05b40d74613809e33c480590908c1b184c200860c8c1302e4098448989121432302c6050c12103a358c6890d65172e32e86890b961ac2331c663058143560448085135b25bc4d6505989f64162869c67901ae207a868c05b0479433e3a0867ea19b3acc41450cb8a9e1152864c4a901b1431e17e90c58ce60b527d4cda91f52323a4a7c089010e253a82ac65b20a9430e11881f2a1830e3c3784edb870e0c8a40ec3610db11ffe76d8d608f3f1ffc40e41fb83f61e7a85fc6bb20fd42f61c78fdc8dc31b24277468b8d161b8277dc02d008e3bec03150bb85fe19dc0f382d899f70c0c16b499f860619b416a497588563c2a455c8ab133e13844ba49818d8e17aa45cc6d10bd522ae45584dd09be2602455c8ab09b622e2465c4f909fa232a430c86310c200a2442c17519f6025c00b8884a0170e348054881807622023c9c2a50f2602423fcc669110d1e462d08a968a031fe428040a7814e0a8e3c882a2a173055c0484fd19fa220b2793c0351e4d425e2128047044a425a367c6cf0ca142d62638433216942de09e808ca16b14bc28850b3848a41c24abc02f01f6255a858cecf04ee42ba81ec42f207942be3c882a0a15b105474c44498a4e1122855c04104ca026284cc04907be426403e48f58876060447a50a98b1228aa853c30105a542960268e7a9007200c27250a389e2127c277404b809605a405150a1822e01ea7d6cfad00c1252600589489e6700c4799509f88524192735c4291cd6419284eca970b5a288a3fcc7f90ece028a84dc425008e111c84cc74f00c5425e1f184470e9e21e284ac3df00fa1d3c142509387e60262848c04f19e9423e01c8e6c9ec701241f08f631d2142360278235045a20f4054508b876a0722844c25f012905ce05e81730265421e17f82d2926b056449a5085859607ba841c3b906d93a3e7478090a10308c415b507f8ad2159c328507d8a3241ee21084489f870fdc7e148538d5e16d4429507982da2e4a83bc63b089521d604484d7063221d27ffc42b1ffd3c2e0268e730f6e3c2c052507583e607c40e682cd0ca141ce20d826b013541c61cb82a4a0df105440c50458a6a4112836c4c3028204a2835c1590a3a12fc4e54fff8f6e39cc0268fff014641a62419014a0cf1044227c541089d419602483d6a0c714bc2285061849e023a82fc54d08ad417632384809dd7139477587eea0b702fc2314f93882614ec227463f876208bc15b4471882e3e4a235c4710c7e11aa82cc0e91cd1415e26d865f08e14156179867ea0a710547955051805a41421bec033011a0df4815477582921dd2828c047084a3ebe7d78060897712ec259446d88b611b2343c687011918f631e844aa09f03a43d1504d860e0f1a825c637089541264fc904793ea168c4f0487590ea04da7a3c00b1e8d41162198450a087108c31484469e7b04dc79e8132a083008c0fa503f88563ffa81ec16f1a75377e20c809a97c7196433f4b9d89ce19c43694ae987221bc2573ccd50aca339a1a3c41901310826104807686830d041a3833517712b965738b8f15ca0c9c5744b8f95ce0cac1988b8e96df2f8c5b7858f16d52e5e12e8fde9727011c7d68062971b2e6c5cc859b17392b9e5738b8d067a2e4a5cac24b1d6a377a5c8d03d172e2e441938b94a07b40f45c98333171d40f6196833f171940ee076819aa067035c8195039944a16a454f4c4b87ba0f84625497b8d9213b23bac7751ce610bc4bd50378ea61f3c22350358c5e18ec71c50338cf20b62050c04d0141407e2128446a03b407c80e50318b2e2cea817c7a510512f8e2d4859317c540b62c885a70b562dfa815c41f088d40a60238062a04f05240485025828a2b6a811c04301b140860a28de69e4b3c94412ce711049407e80f90210b5616745bd5021a03e2e142d28c00a03f169c2d685a116f1407680e901f17ba168c5f2501f8b3e16a45ef501d96da2dbc2cd8b68a037)) (q (ReplayFast.packedGroup 6 0x47da916c8110bf948ae23d8470a45303b40ca4cd38da24462403c359026d1b3e12a85b50c2e201a364c6c922311afe35f86ce8b8b1b5432385c4999f333c669815519bd2f965b78be517c2165c5b6522793ee27ac38389fc9e6b11ec79a52258da246f2911c0471f713dfe7bf8136a44305e429e81c4a43f09d4159521d88623eb2117c22f04520baa90dc177062e45b24bdc47b12f5486620884cd043311ec10c515b876a0984368836d22b642ec8905217997a01ea90ac20b041e0baa909c54f21f1483e170920ea4230f942a08456a41f0b7c1494e7f85f2011c5c380a303fa39fa906c2610bce1b342de4ccf82ae0584667520b881213c273fc0e506f639fa904c42f1f59262e297898aa40f0ed47565205829634fa0d5c2cb210a008c08b80d88347068c0d58fac9eef3ddc5c3520384624282900c2b1056e0e043fd904ca3ff0bac8f782b523fb0e1430851fb84e60ac2785c42b08723c2a8f7c27d23dd47e61d28c6ca3ef0edc15b51f5829e0df273ec3e51cf947ce0b18f72a1430f9485051f187ca41128f7c28105d547b667c85f509e547ae0aa8157189147a629a84569e6b24348b48f3522e5440e2089102a3cf145c22b50ef882243ba8f2c5371dc5478e02182cb20f2421401181cd0cea03828f0c7b70ea10d3e354839b069d477e0768122a3bb1b744b387030e122a5a8edc7b71fe147661e082b2a35315ec8d451d78c961bba8c7c6a9231d3f1689e827f0a723e9c02b843b02163bb41dd8fc490db0ed443644438a3e110a8eac64d0da53ab62a78eaca3a7152420884ee9f5b011c7d651d1886a432a8e7c4351fd145de8bb90e8a3330b2c8cc51cd82b6058469c51cb87fe0fdc229519d822611ec8ce91bca39302e44db5199a3324212429c61910a54516007914481df14f4077518f8c32463a157c3b504b22e1c13a82aea0f3096483c51c7884a45620bec4a7211503be219817d08aa071c1fb80ef0a1917562da861b0ba9174e2da861b0ba547162a9845690a7058442951c387fa0fd422a48c788f2231a4b2c6a712c9184e01d8612a2df0b2c8b74963882215044b14f49882214bc7a451c1828602328dfc13d1f3126c605c9169228246cc18c89b09ddf085c77750f18a3a43c28dec545237711ec27651b98226151427681c3218e03728dbc11308f6036a8dac2251ec52416027843d120a05ec7f6811d007a45f403941b5873e06d28d9c3d1039a00a20d9c523073e06ca8d8c2110b0946be2a281c09d273a4c83051a9884646a28d6c11722853e3e7c7902aa1f70bf41754db3848e36ca3e0c083098a1f02442d0fb11092e6e1388b9aa35711f416880dea35316d42ff47ed8fda176287dc00b001e05d487d4fcf849a1abc2ec442188423f3a8d3c7271d6146960ba86daa347434c16b867309d946863b485d8a33f0e041e2519da18a03728cdc381051546660119022a32f16d421487a0a32b16d421487c2a2eb0b2c02080dd01c203e40118065042e45d28c9c3850de102ee23a80baa28711ec8a151918d3a0c8205dc0bb090d461e0209186a313020c8c4518f8b6a175275cc24d0d5e056475c518d83ea008c0704ee987ee142a40dc4951035045608a8ee8a31711ec5b951898986406205ec0bd0051461e1328094a0db000c83641f98dca07e28c2c62121fd460e2d18aaaa3032aac8bfc597154945f6119822b05d545ee49c8610a0ab03b41754ee98592408a096c7cd00023ba2078c0f102590dce1b99054a2f310842908442a2e300f41199170a2870b2c06e4139887606248a181389daf04ec76b44e38986138a3d6c7ad1011138e0a084e2a0d71f9c8355177a0321f328bac265210945ce26684f0a2e30b240f7485ba0d61abc42d516f8172408a8b6c4cd0269453e041914e825b0e240968194a2d713bc2768479099545a62668f4ca2cf0e6c0d850a387fe0fcc8514ec984fe02bc1c182b29a8f2084764814f02ba351a764c8211d9233da4dfc1ed137d3c0e0078f02a2cb2a7454f858f1541367e0aa81611b3d063602a818ca2c70554680485d87ce21728b0c3f7081217aa8afc0570199457613f80ae9b2305d409a4d019b2205840ae8d009b2336440ad8d0482ff09fc0bf80a892e3043c4b8515b84c21b442f351599f1e111a8abc2611171046e0ab811aa2ab105c2f2840909d144961f99124a2a7108c3108442a2a310a47f8493188760a0c2dd8930a29f13143d0514d9ea604847ba514b822e25c411a8f758876013c7ba514981e203b481151478156060c0665145925a04da8a1c0170155450605c804305960382780c4d71e0141ee290907aa27f0fdc20485eca27b10ec0c080ae9cd715ec735513b8026009c0f7513987e610042f651378cee0b5289ac6450c9615c2776c83d1dd93f56141843d0b763f546a2861105620acc05780f507220c14731513385620acc182823ca2631fc43e64601885a1802897c57b0c3e1b7c604512d8cde15c2882c3b1056d425e1da82aea0f30b2c0f8485384ae214a7bec42f1ef90fa609d83e89db3050476c4e9781063a5a5c7c42f20f10d061a08b8e907300b441c4fcd87c63f32737c2551cdd21a603f8868a05b18ec84b502784ae409a5cac32517293ad61278eb496df40b45b74ff780763fda78bc3e11e2d3f561418fd48d17106c88244f3885613ca1bcc3790d153e4e2198f92a257) (ReplayFast.packedGroup 6 0x3d2e0448f4a8f8b10a43e240b3801e02ca8e0c697081d20e61ef8838a37f131c7f5488b82c61b6a071c04d0dca10e4308860b04ea15dc071442787be109c26291c111161d4427d91daa35314f448b51a3885e02043d04eed887a02b47f68eeca33f058c0b785111bd53a5e2188e970ea23ec400080031db1463e75a8deca3133eac6b151798062086c03151558d8a458478d43e387c643f28a9c02d19e13ebe20f83df1f5d454621a8454a29f182c4448976a29b0e7c6f8514b8a9a3f6a7b7c4311edd451e35386af1be13b560078ed49b67093c6d94e239c46393c31c8e1e9c4718bc3158e22a28b1ecc81f50699ffe1d42050c3f707e60284834903ea263185c2bd85b5085217fa872c00f002e01da6e7c247049e373a7dccf89051530368988c0d21ca3ee2898c6ff0e0e1be45ec50e58e321c0c3878c0ea1bb0aac182919ea1af013462e50af84aa093c6db4ba7974e2e642ca8baaa13f42bc052509988363caa84bc1531ecd424e0b78ee11ce23dca848c5230dbe282c5748a9a9ec3046c0ab8f610fde000477ec75b1f6117ce26b85f2911700cc77e888b23813c6e3628f1aa11b3abc74d90c7237941ee8b084ee9d7f0a0c75f50638872183a053c61d014d412e219906282f305e436d4eb983121442224c5270c6a11243e787e9106e3ae22aec20d0aba160a80cc1651ee53aae04887590eae144c3f58afb9d56175a572cb4716861c04595434195ca0d0457d8af306522bd257dc33b065e2bea639cca518c6051c6394fb98dee29aa7dbd1dd15353e2674a838d015502f601e81f305fe45f463680bc9f03105c3628fde9eeb052c0464917882a436a230c439122d06d629481b481e7118407980c09ea7133420c854518d213bc88891449e9f10642a08f1f886e1152765c04721b93ace1fb90ca9cdf16ec6fd43eb8c5a00d412a8e6f07d6456274dc1131d3504a63bb81289d3711ec06e4e7d84ba15c273dc399143937062dd84171fb1289e2c785a9144d35061ef8f889a4f00bc678c63b044a4262529c3df1f7129365268a53066629aa669c7cf201532ee7c087508a5714ac8254ba9850610f42dd860e8d0f00cc343413989a604e248dcb0b06662bea188c2db0621244e05a8ed88edf055409e8d628be702e418c81368bab054c65441978baa144c3ea807c81ff00b403f83df009210a40cb808f22b21d443aa87530f6e040c3e7910b22a2018422285f301ce0be43d080ff08ba13dc3b78eb30909216e8c487cc8adf0904332856f03e520ee09e8d668f7b48b43de4813805a0b2c0218049050a018410b80f9122642121dec3bd0e7920166f980931f9a30e23fec39b0d52463c39087fd1009202e18091a28fe31f4403e47c18a861b1420b91551f6e17923d6c41719a51ace3a887b70c27012486b412182a20af412986a9024116be1ef8f948887130c0a089648843020c26183d3809210a4872434f8062088c7b1422d8af6185c1f082230aca16bc84f417f84be44a20bdc093187104861a787ad0bb1033625f8dc4812705ec0498f53023a0332086c2691bf103360bf80931ea6013c090810d019a0fcc40c8c9082ff05fc04580931e9e0f6c1188f79045a3f4c3e78753229a485a116cd81012608c47bc817f01263d3c1ed90e10f9e1d4c4228d1482ff024c0278e7d1be5024e049817b8d6637ea049c093229637dc049817f19da402402788811d363de46f9817b07b60f3401d9089197637e411685b50c36090c04c83f3123609d43e08d4d0aca2a7a116cdf9085216d430d83d3010613148a7822d0f9a10846ca43d39a86359c42d8d62845b186c8bc91970f9905fe0498cbb1922024c309809322963de40bd8d811bee36ac6f98d53006a18848df907a82f708b411a804f0fc2451c084c3ff1c61024e02783d302fe024c01c9093021201ca049c04f07a605fc049909104f633c40bd88d11a4d024e68a9237192215ec35983d31e3e202c6f9862107ba013c78f809304ea02a4846816302ea1fc42218df68fe3090c84b9238888735046a940939e3e37dc04984431d9637f2221c6df088644c4301409382c605d404992391aa644342628efd1bea1dec3e984208127024c6a943d39b560f4c8048df907a615ec80483cd0c2e159476986b304f616145fc43d38fe210dc1e983e5220237e23f8cc911be6188468a87f11b01024e41d814307de024a3f8c3dd23e91b3e8158f9b1cf50f4e1e98423884636aa2e9c3dd06f9108e12a8c9087a7171c1e68423046a3dd41e986cf212209d415388130c2e15945d444239b821b3c30d83d30876246c13a88130aca174c40087f123510f4e30d8423246e0f4c2e9856519120f748ac43d38c36108c40088090a261edc3ad87d5242e41ec640807f07ba40648a9857b09ee0f4a90bcd2b195621146cb4dc1a12209ec13f8d2787ca485a409d2370b6a32246bd8d0f0c2e053c214857b0127024c40985fe8d9f329c6c98dc11a4e15940a786ce8213042413d8ed2a47337941288daaa20b09848825237a46a319401b8c88a46b00d40198d0e9d3742446788437211e09fc74d5093845a08d401c804f02fe423477682a72125063621d818ca25b0f441fa84070bd644b42f4523387de140a918c1431ac9184e1f28612a45f05d40df4ecb823a15447654cf78782152c0e4436f86de05240b08cf68f8315ec3e051f784c2)))) (q (q (q (ReplayFast.packedGroup 6 0x283e5808d99141e339a580cb331b262c046814b33941e352c6608b018c5a174a507c16d1422166c5074acf995632046538c5d21ae4382149c01f06fe0a4c008804321850a4e1bf856103e6072c900801f801a158407883ab036e007c1fa83f7026a2b3c1494ad196662c02161cad10586317c0a68c66858705141614ad182b60dba567c37f060207740f4892d21f6084c106842100510a4e1bf801f07e606dc1d5856106022524055892d056208448f7829292f31bdc5ba433b86762b445718337159d0cee287897906760d3419a8b64966716942d08a2a960329e42d18a1e933f2b4c2d18b1892df2d747f1401f836e0eac006856106fe03c4180892d21f608440e58213056207a400f83fd07fe0834014813508430b5c32480c0803f0dfc2b0892d075643ec10882b103d2084c4cf901c802b056c694400d8ac20dfc8698403002a003400f83fb081610840f9825d203a24b44b787df09e243544cfc1bd08aa34cc1f3496f881a102c1fd840306fe434c18082d10226435427584f10e66413436a82e50c9647fc2c0437fa1a6431c1bf83fb214e102c278811321aa2102476c42102264352210c8b50b4622621bfc30105aa191c863899f226e03c41bf90fb0ff60e144b78b010b0623b42108bc716662fec5fe8bff066a1bdc6f8442188422a82476c8ed1be22da42c690a896d32a9c2d18b810dee2e0a5aecb5d0b1616942d08b7e96bb2d742ca859916f52d765bb85ad17f52c0618082d50c8e267c89b823d0b0601c4512c80f144a2c045fc85a717f52c062ca8591180128965ef8bdb0b1e2f72407c80f14ea16742d08c0692df0c0416a8647133e44dc4b782ad047a01c45c68583174e203c2d08bae92df0c0416a8647133e44dc2c1892c925f24bc5d58b5d0b5a2e62497ca350b4a285a1bfc301214e034c06a90c7133e44dc07890d306fe080c106892c91db23b419b834d15a2168c58048ed91da0cd457185a3169123b65e5858d16c910862cb8a24842b3dfc098420d841a08521bfc2e507fa0fd4202840709e204dc1bf82ab055a398c46885e50c1e3a640898421125e23b445783351f511086210896f10850dfe4968211080e0fd42f2837e9647168c2cd88e4959b239c4e0859f135d0dfe74c91fa81e30c041bf80f1246e0b52496d01f1cbe30048358bfa842b084c10341d3a3d630b2078c37f03a60c04591904d07862b3449689c705d608bc63d82150036084c5b480f096db1abc6f24b6b89c2137c53f4b698a6e1cdc25882b103d62da45b58b7916fa162c5b64b798b1a16945f04b6b96d22de45ee859917f12da65b58b690b2616ac5ed4b6996d62da42c88b7696d7161c2cf859d16d5085663d81d306020dfc18e82eb16460f0c32282d7045e1a7432589c721ee081c10a83fd0c2215fa63dc30106fe0c74175864505ae2c8c1e1822f0d3a192c49690f703a60aa41078c7b040e0fd4593c5eb0ad52bbe12b86af15dd2c8e0db8acda4760dfc5668e3106352b361ff8ac9880a3b9a563cac715922c8c27f8b30959313f427d8b26958f2b2456384f9159909ee02b827b015148ee180837f05ae48de322831c9f0f1dac4f984db13dd1dae4fd8a8509ba2a62059c0331f0e1d543b580b302ba48b60ad8e2c9c7738ec710861b1c3138ee31a861d1c75430e18082d7024619dc86140f186fe43dc0db819901e20f0c02b80930052010c09150f783960baa103c0d521ed080e1038202a413010480850d99ffe1d1a77ec3dd105a3e6c81f47ef9dfa1fba1f6c6a707d93b9e1fb8ee6a02b1b146f844bd810239cc3d080a3097a40527f4c4371fd12e860b692088c4301341ee90d90c422e8273ace751e81485e215903f01c6120c2048ee280fb018c832859300f947d62c98e909f7f16ec0568283175212d405786111cce17927b7c43721f102762dd8419099a098c04e8f6d0bd53a3601c80989cff05b47b74dbf9ce6040c73f88788d9f1884367498983c22622101c203005136f634b86ea9a9733840498e1883b3021c21e8e8c83ab0fe47df400583b200140ea4c31986236e41128c34986308741118c42884337b42b28dbd1a9636fc2108c3095f71fa441b8afaa35f10dc057456d8c8a15b2663c167198d41ae2c98b7aa03f407c8358b790b122df2835c5a30b2e2fe280fc5a90b1e166c5bb4a5d8b5229727d7c59315593dee51685ad14f53c3e29d89169dcf0c6c18e80b909ae3d2a11bc2e505be08da738c41523e1062e2698e311e9a062c8558f7a997b088c77d4bbb805a3b9c2794bb98c22182c1088582974b12fc8cb906a97433e6c80f4b9f9e1e39c481e4b5780923eba5aacfff081225d25a9d087149d268e08e91ae8b97104c8a8447988f23d5a1d0c07b00ee014c65e41a78e260cb41d081a70b95264e817831293130bfc86248db85fe0baa466c383037606621a4c349066e2ee2465c8cb1346262427f88cc9197232c4c984fb11b50cee19d8b9f16aa13fc5d2433b86762d4c27c8b56867713ec27e8ba086530ca41a1833b1775438687087d71e813a16018821b1d09463e112821d186134960ab814f1a492e565ca918e981b1b746064f1b882e3c6a7a9d0031ea533361148ccca357010c8d551b988f646e231fc2590c7d458e1929162a37f14cc8df4e77882a39da7b5c0b91ed5412e208904aa20710cc88151db801631a2104c2130411) (ReplayFast.packedGroup 6 0x19b404b8a0913e627ec26d825b0e1a1bec5a5425b89fa395a0ffcde707be311a035c06b01aa0c0486990fb00b20e0c00f800d01e2285475081ff096212bc24e850f08c62b1c12d82bf1eaa02642ca8415154d0afe56d8b130b562cd212dce0706fe16742d28ade83ff030c86981ff0ac2215c25d84ad09360afc563825b16422b2c5a48b250cc22c0212dc6570b462b545618ae316022b5a0ffc3af05a209a4588825b03fe100e42b84ba84b7096c2014b11895a1cda580c4db209d0ebe8698301226e215c58e8b3915b612ec61884ad075d285608b806a90af215c2d28f0690af2cdc2d68ada80d70c0410388570842429c16b81230082191c3368677133e0fd4035809503c21602035c041010a01ac01481dd0129267e853898f8082025a103d0fb070603c410384090269081e87d838301e2081c1fb813492df28d452085a114791cce5518ab10b4229ea2c8c789144916062c1896e89fb27cc4ef84fd13f912ee4cf8b12875f136c15fcb2d1652168c56c4207961e03c487d8383026a0ffc09883010c120b5c33b866d0c8e133400787df00b2007c00686110bca081c0de83af0782025c1388590840f0f2439b84ad057d016687d8383161e007c00680f1060201640de83c90e6a081c304813505ae0ffc20486470cee12b430882bf8b022892103c059037a108425d8085040e101c1fc82bf0132002c0088b00857f01640de820707f212ec4c78e99214d081e180800d00b206f41e4873309760afc50a8f551622150c1034b118836179215fc059037a12ec15f8a15942a2a3e0208094942b429c06a8094857f003415f898f86023d540068059037a0f2439a81e1095a407215fc5c704d9016687d838301e2263c15f860900b212ee25d8a15027e052463e4a1598de055469f44bb991e354409e8d7e840f081c6f68159029a3522161c2c309ba137c5f542c397ce13845f742079bda369409f8d7680b3434c02c84ed01e243ec1c182bf0c12263c1034059801a263c1e4873121f60e0c15f8b0f00b1081e6f28df502b205346a140598602431404280d51d3202541f983f51eaa26240ee80af203a081c0358058857f263c87d8383003e03c43ef90a70602048c01e880b057e1a4c504809705850afe8538301024600f440582bf05ae19b432490d3142a025c04a83f507ee077409a8421160201ac25d4a15a1a61dac18082d70c92202c24584ff1bd6458c659498fa1f60e0c587801f01e2434c1d781130fbe202c3b5898f026204d400783f7012e345c9168ca8866b09c419a8de8931f202c85382c32412010404b83f3015e263a3b5cb6b0ed5263e68b8a8f142a263c66f4a8fa04235c250acd5714120fdc1f981451be237ac8cf851f141528261f983f70a2113fe27f8a8f142a13e45044a8f89f613f45474b0f870243ea580c301040e00a4853803d02452bf60db8aef87060652107c381041e43ea210c30101a610820c8c1b703212b9644c870b0dee2d1a570c80b05852b760aa81491a852b460e581f286df044c161c2c315a20dbc0ae923095a30b0c639489b8c1204dc0db889b03212b3e2e789fa959b0574691434d87f2482a19ac34d14c20cd4521434d869a0ce451849439286379a27fca9b150e13fc50548b18e6a13b2355c6ab132a37b2355c6ab0d52390244ccb4516921bfc5a645918db237c47228e4f15de32c21e0cae507821c4437c8b3087832d2438b8b2e875b095c6fc437f961e2c6c26d8b10801b03c4869830106fe003433681d1096212bc16b83ad07821fec39884ed01a608bc77288990b2226b409b821511370ffc8af45918b222c5c56988a90b26083458a45918b2222cc56f820d0b322cea2c8c5ab0b22226c1068adc9133435445888a70b562262553c3dd1c6d165658d8afd066e2baa1d5c3ab17ca2dbc2ca85ad16f926164c28aa715ba163c56f4aa78b5240c24c2cae11686164c59e45758bd645847e3419187060642231c50f158e37aa12dc25b0b2a16b456e425b95a6165c58a41eb88c61a84328401f870a43ea006c98506fe007c158800d03d640e412d422785f6089c2ba867e944f034c8d98582941f01ac02c8d070b09261612d801f101e26142d4917e930b289c514480f8702084487d45a78b262a9a1d5cbe516de301c2cc8b8484b703c452f825b075629020c8c2150321100e58c8ae10b322cf21d5c9f9066a379212dc01f001a0dfc18081dd03d6097443289af166e40744968c0104b60834103806b0b06161402c85c1087a47fa12dc00d01e22f2418087df180a0ce46f6862b0c5a37c46f383c107ca048a00fc00d06fe079c550837f0462096c0f382ad03b608a40f2800d153e169c00f8a7284b70dfc0f3800d06020eac7319164801b0dfc006822904b60eac46d429382260b5a12dc00d06fe076c11481e504620c0409180d3055a0aac00f880f1cc609043c4838507a217043088403087a261200fc3010246034c25683e72386007c20184371309007e8e1845507f600a402c8ec911b50036568800d0ac20dfc14981dd055224b4059801f040e083403590fb00b20f9c1c191ae816715845918acc803f007c18082d70c8e1584149892d15a2048c2c182e5012641342bf84ad0fbe1cdc372819900d60f941bf825d03d2077412d824307b6003407c802916022b3c0498561052a37948b18a0f016634aa580c4ad1015)) (q (ReplayFast.packedGroup 6 0xb2c09180711e0643ec1c183a90a1e13fc09885611ae9079651c8a43146228ec0f981e5148a20a427c82d080b300341ae84ad0b2a0b0c24d80bd040e0d6c1a8832506020b9402c806f0796025437a859103d628f451c8a43146e079422d865d105e1ebc234459180de00341ad830105962b44038812280b30b94006835d095a1654161849b017a081c1ad8351064a0c040db83b9022601642058ca908bf093c704440b9472290c5188a4113c628dc51d8a010d121c347f390cd20b101668c3809b05b20fcc1fb86450a1a1bbc02c42c3895a02f4006835d0b2a376a037c30101aa01bc091423784aa3822020c2c3008107ce38686fb176507ae6e78cb50492322a0f2ca431462290432a86b08183102c2028028817b00341ad81e5017a06f41a8830103d6003c01180d3095e12b42a1852d046e117c09a80c10c92193c16c859103e5117e1c188cd01260f2a11bc4cd099203020f5c0bd092e003405e81bd03d60e140f283010e5a0f2c32b88d106b60c0408b84ad08bd07ae00681e5017a06f4103830103d619b416682368caf00341668301040e02f40de81e50cda08de256854306b608dc1d288d1200624bc211c4231bf108de1e582e5047240720f5c00d06ba02f425181e5069a0d6c1a8830103d608dc08b82d8899736cc6464473840643ec1d28238846f192c1e8864f007a41d432b84b3081613c20f5c4cb03d5079600680bd037a0c042568123095e0b2c2a1901d03ca0e947318a2483cb08dc1e540bd801a0d441ae830109da40cc06b80bd024611cc25484a7036e0e9c8b680c1203a076c0f28e6321f60ce419d855f22d502f6006835d09da40cc1ad803d017a16061158ad0817b00341ae84ed206600f406b835b08e612a425380bd0816101426680c10966160205ec00d06ba13b406b84a7095211cc819835b06a213bc1fd83f50cc204dc09a8023070602f2330c3fb007a00341ad80c10cae16064a491b30b01195e1fa83fb096700f40348f2288bf194c16c40f381e6030422f84b28ca700f44a480768bef104c46745ed874e43ea2aac4210819145628a85548bcf20ec6ca45ab80ae0afa2cac76b1f0d15862068421208e13f627e814b028e31aa27eccb7028634e2210c42108c6049c4f9870d13f5118e530870d14b11086505870d142510364fc8a5f024e28421e1c9f3075f1c344fc42bf85ca0afa19acda3196604f46ba42d79902054c63242bf810e082c74a420d80ae02aa068c15d1fe61db40684207801a0d741ad85e681e3117c240405989fe38fa020cb39163a136c594400d8602434c078800d00820b941e181bd036e01641038113214e42ec0f081e5012a08347c380f1001a0c0402082e5078606f40db8059040e044c85d90a703c2079404a820d21a613b415f8421066a0ce419d85ed05ad0cee1fd83f504050ce6206840704050cd644e889f04050b5e5ca83af1942093465642bf81e20034180804105ca0f0c0de81b700b2044c853822b05ae19b432490d3026a1a4c1ff848b09663acc1f3420da1a613b4570876b026a44fc19a420780820c0400682e5040e0f0a02cc301001a010417283c300b2081e08987de80b30c04006804105ca0f0c103805901e2297c0788a1b01e2297202cc20d0602003402082e5078601641e286f5036e0afc270865f06721a2419b882f10521d043d2837906760034180804105ca0f0c0db8a1086f30ddc484433b84b62f8c16d8313024e27fa15fca2d001a0c0402082e50786044c18082d70cee2a8c2d18ab0841b434c5428301001a010417283c3037a434c2768a7f00b20c04006804105ca0f1437a83c3036e03c486984df041a2d6c5e28377024e0ce434483131aca1eac304883105ae194c19b420d80b2137c180800d00820b941e286f5078606dc07890d30caa0afc17d85a30b2e083419b90cf105d083686983011252249c5e08bc30cee083416b433786721ac215fcb5116c60ddc09383390d12264c35842938bee17d45a040598602003402082e507860164103c66d052501668248301001a010417283c30cee0a4a020c00d01e2434c180801f161e43ec1c18059040e01041bc866d03a2127416b87350e6212c408b846309da08fc15f8f550ac20cec2d5833715d90afe11f82bf13c2167c4fb437980b2081c210800d09fa0de22b0cad30b2a2bc457582971bad13f618082391d4201b4034807103ce076c27e85610b4222dc45a80288ac322bc432802889fb229c454802886f30164180837909fa44da1bcc059203a2614180837911b20b5a1bcc561003e0034256873706f1158658790fb00b20c0486287df001a13f432b901d130a0e0c2b0811307921b1433088ed10c9198606a8a0f144d195e08b8ea08ac30164103842100820c0486287df001a13f406a89851d76160c3ed91b289fb079c25a8984897727bc32c89f88153013c0544337968a0cdc57f43af9bae26a46f6437f852e27821bcc11307910b4647d837880d7173c6fc4041808201ac0de82d080d7010400690d3079201ac39888b080d7010402c8419001a0f244cf8fbb06fe434c2a184ed131201aa1bfc0410a2e0b46676880a84b70bec5f1406b965a2cac2d48ad8808301ac18090c504d21b6439880590602431402080951eaa27e44fb859b13e901ae02c90fb0706007c006806b21a627bc1e481bd0602044c85382d70082) (ReplayFast.packedGroup 6 0x2a403b90e50322014c00f850f158e0b641e583811bba0b464f2837f13c5089e1e783f509de12020edc2bf00de076c0068209039e0afc02d80d100de0d6c1ae82268153024c05483ca844f27944f089fb097627e44f989e3052e07f438682268413016418081171845034606880590412079c1e640d1801a0d741ad81bd0946016410482d122c2449485d80d301aa0c44209833b01a243ea188c00d06ba0d6c0de84a300b208241689161224a42ec06980d5095a17ac22980d1067243ea176c2ed027a050c67e42ed9a7e053c677420f8dee28ba104c0590cee0034107855704120b2c2b8420980b2155c0de83011846048c0f684ad0412160a16cc3a507410b461a688b885871be45a542bf80b2045c85d420f80de12b41d541db901e2612037c4af00dd03c664a8ddb048e36ba037c00d01e2035c1ae8595001a03c406980d506a20c0403781da8417179c65441db83b600341ae835b00b219dc07880d701a60b2c24e82bf022613b406a830104160fcc1fd83f70a1a381c27f801f04f6080c158420b86ba19dc1ad85750799076e0ed800d06ba0d6c02c867701e2035c06982cb093a0afc08984ed01aa0c041c0820b010a02241fd88331156253c19a8575119615b439586ee83b7003407880d7093a076c10780c306ba277c4f789fb13e227cc07484fb0cbe1e8a107c00d06ba03c406b859484170e04107820a857f0f441fa85750ae50ae658f84db167d076e006835101e2034c06a830100df0e0c87d819100ae0e0c24e811305ae01bc57e827b0876142c20282be81e30164258800d0602308c07881db024509ee1c2872b079508de0388c810baa3192103cd47058631e4633813b1909076e0f690bb046e0e82078c2d1001901b61278dda80d331d4654814718c9016602c84a900b2035c819800d06b60c0403483b5074a048c16c90fa80d3016481980d708ca081c006835b06a20d74192830101f22a3c13d80690246128c2538491033a06dc1dc806c817b03a427d80f080db0ae403680bd153229845098a8d02e313ec093837701d203c60b8877f0efa1f8c3d384850c820de205ec4df15221e44538406d93ea278c4fd89f913e6173c3868d3d00da32e2034c27b001a0d6c02c903301ae19e405e835d023a128c25386530ee203c403481db007a12cc430884309be21da16cc03d0b0109ee05e820704f60b6422f8dda85b300341ad8059094e25ba13dc00d06b601648198a8f017a32520f9c70d147505060a088171a0505060a0815319e503461c183850752145202cc1f301a2035400680d300b2081c1ad835106ba0c0404a82d905da0b5c63a8cad02822b3c13d42ed801a07cc1ae89f51502138455142d985b2034406a800d06b6025402c8c8085b300340f9835d037a165216bc6091e9a06443f083ff080a16aa0f9c0d101aa003402c80bd06b6025465440d180b202f4006835b0602034409181eb195200341ad835d04f60c040688123001a0d6c0f581f300b20d7416c82d713f50b662e785cd17d2138459a42c385860bb463042c382a6050462f40d1801a0d740de8595001a0ed40f98059017a0b0c64a918701a10b0e00681b700b202f41ad8351058632a20f9c0bd040e00340f981bd05b10b0e04a809b001e0fdc09b82c285b30d742ca8e0883e70164103800d06b60c040918cad03d700e404a40d19bb609246d7407180e207ac694407182ae0574681406d8066034202cc207001a0d6c1ae8393060203e41888517037a01c413d805902460b2c03681571b1209546bd406d93f627d416c85cf006a371a02cc00d06ba0d6c038827b062206f40f98059040e01b408b840313da27d42d089f88807055c0ae8cff049e342216cc9fb13ea02342e78757127e366213dca4313c6138451b406d837a045c0068093074a02f41a8827b001e01b410a8d47080502a61c18381015109ee1d288d1074101c618881bd03e6022c02c80bd001a0d6c1a8835d064a25bc13d89f515422a0452d8aa30caa1a2416c825500e2125c4108a89062a1ea43d7846d03d7053c6c24071817a081c00682cb03d6045c038427b801a0d741ad805903e625bc05e8207081609ec558440b801a0d6c02c81f312de1684006835d14f6173c16c431183e60164006835b12de00341ae8595062107ae0f58db8862307cc02c80bd040e00341a8835d064a3904205831113e9102e2e7873286232a445508a8114b62a8c38686550d120cdc41788290e821e941888be285b302f41038e0884f7173c70441f3801a0c040f9827b02460b461dc81d0858728c44f18a01024e359a13dc00d06ba07cc2578595093a02f4103835b06a2030c165827b147228f45218a31146e28ec22d865d0d12415c6e18e410fb2158c24a427b801a0b2c04580bd040e132c704825500e107ce02c81f2846f0ea40e841f3860219b408b82d9001a0d6c32981d1075245f202cc4b1001a0d74256859500b101be44d81e504f501660068059076a01bc1ad8095076e126c25680bd040e07cc08b83e5195234a47208e451b2a38d40a7862b0ba507ce038800d076a0c0409180d306b60e9405e820706a20d7419290fb012a226c0f2840b046e32520f2c191032a10ec8af4071801a0ed41808123059602f46d74059801a01642f6800d064a0d741a8835b095a126c2ca8059003e079416180bd040e0c04037809503d6))) (q (q (ReplayFast.packedGroup 6 0x18a48ac46cf9ce61edc8f6467987a21b3c471859f0b52269c33c89b88d9f0f442c785930b0e239c33c88e08d9b163c35ec59311cd1ad620383fd0c1e26e415386b18b52238a344c3c705c2160a33cc6690b0110963c488de8697101401288a5069610944ac466d935623842d489ae8cc305941bf465d8b5221ca32cc3f50026025a32bc40707ea098422f465598962172329c225062917be337856a85cf07740f4802885c70b8c17345ed92360c9c19f8b028bcf14d47b745e18b5a3cf22eac41304ba17aa2e7c7f90bdd173623d8417017642fc7ab45ad817e41fa2aad12f195d124624888471a5111be2aa846f02aa05640a88c668b57084425a860a8b4315ec5dd459589a241fa243d07f118e121a2c8c2e50b0622222c0c57104ba15aa060c61d049e030413b80011d2515d673a8844893310cc22b845509323ba20f9c30b03e51556680846f18c2057c6424115a2e2008c08a446f88de34942aa8ca488df340463f445b89a610ec75c428f87060e0405740e788b6039c147846e8ae71cc4109456d860a0ab41e24563a06e02422b0c66b042515763f280b08ab71e64236855b190105060a08d291b2a04ec6b3455b827631d22abc2fd06b60f12108c60b042218422aac15302b2318a2a5c25f211d11fe2ae858307a200a223bc47708fe258210cc41104311456767827708623d7a281c39702aa1e4a27fc247192113e627c8dd889fb13946c044f984ee37ea276c5651b5513962a783e508ad137e8568c90899708546fc44bb87fe11461fb845080b3149402c863289671b1c1658267210507ce10281f289372fc45f9870f1799125e2a586e08287050c6ae442d8dbe10b424ac57b0f7a184a248c15d0286355a239c24722b111b60a18d5288d70b8c16f819888d3176c2f0840e88c70bf418281f488bf10842f5444f8c8a15aa212cf6d1d51108635e86cd125510361f785d08817107c1ef8f9e88071a4448843fb884a028c3eb90de87871fa43e18fc909c90ee625f91a2875714d488e43a98d4e1fb41f643a7849e3a0c40088091ce61d6c744800120c10e9628182750dba18421d0c3dd0d9d086e124821b06250dfe7b987d720150de6344837886bb209481e4129a07a05bc26280b502521d7a1a8c433099e103a1a6c22514310cee19d8b09161a1c04582433b86762d2c3848b2c86771c0c38d8b30867340340cc43378c46089485843359f120652199c4131d150c5602390290eba3a22189c61d21610c4612a88d485f706541c8860d05db184416cc55b0b050b5e3d98612857f10d42098fbf1edd096e02490eb00c5089e2a08f6e84270c2434242098596010c8c641fb871a3b7a0f9c38d20a904063368cfa81cf039c08041e78da241ea0f2c4bf07a5077e73e85e483b716d4218874a836f25d43a8419187ca47a20b8c3e51ced048e29e90da81e7163c43740d7851602ba06ac28b2279034e01691b481a3105485540c184ee10c484f40bd96be2d841998b66815310441f2844e80df29441938a6080b31da480b401f8c1e1bb2006c0c101520344037800d06b60d441ae8301003e048c06a80d701a6025402c83b7074a165416b90fb017a079463c8555196d03c654b8a990dee2a6a05ec301001a0d741a8806f01a2030400f80a90246035406980d70b2a0b2c16b85e706a20d7419280f31082210c239406da24a43e202cc00d06b602a4180801f0246035404a82cb01ae030c06080d100de0d441ae859501e228dc4f18a43146229040b88659066e20bc3d7846a803f0164006835b0602007c8c3809501aa308a00fc00d036e0304068806f00b20c040898c23003e124424d83b906a20d7405e855506ba0d6c1a883b5077242ec05e81710b2a32542ca83250322357c0988135017e01b426b907f1c4d064612781911ef62ac20c8c1910e1a288c2d68a708323297c5418689062a197c81786b482e3290c0f98a40817b1654706401f80b2044c85d800d077206dc0ce80c101a201bc1a8835d064a02f42ca80f31c1a007c54c8ab1151a298450984210411007e0b88a97144629645058a8705f61bdc21083770d1203a454d8313003e07ec3d441718e1a297c545840d04122842079c191078627ea05ec059022642ec00683b9036e067406080d100de0d441ae8325094e05c405e89f90b5a278205ec0bd14b2297c5308a57140a118c26f84fb09fa35e43498e56817b02f44ff85ad142102f6093837701e602f484e40f3944216b454540c18152034403780590cee00341a8835d060213b481980d703be07b409184a7036e0e9c8b680f303ce030411381da82e329545378a71140e05c44f6420986ee02f20f3c1e721f6084c1d540a9823a02a20edc4ef07f626fa0c8c59504b502a6006835d01a20824165805903b602a4192835100de06440f384a709da1bd42ca823704b727bc4f089fb097627e44f486b10f3e096a0edc0590412076c0f681e700ed08566ec824f1921076e180800d01520ea46364191801a0d6c0f540a98322003410482cb057e034402c835b06a20d7454780a907060e140ed80170262081c276849105da143c27f8c9683b72a3c0f682d900ed02a618080a9001a0d6c1048a8f03220b2c02c81ed057e03441a8835d03b6085487282d9894e13b411b41db840e13b425383a083230c04006820900b207b415f80d106b60d440ed8491094e) (ReplayFast.packedGroup 6 0x49e4c380cb1241031e6fe8843003e255435a84e712fe077c1e883cf06ae24dc19581270e6e224c06386bf1a451cde33983d1079e1afc40f41278026009409380da86af19cc34a83570da9049e18086730d6a10141fa8025026e24dc195837905aa358c09388d7037306e42cc8d8f103204f4651437987ea004c1b082cb01320de239ac013004a038420283f50026009409b809700d11ad620283f500260094192899d0d1e24ac338867309d603844bf891909ba198e0658d2886f3108c4794325864a2694381899c864b1c6c38489cc859b0f441e786be855b1c044ae42a9803e216213ec6670d1e1b4a0fbc40707fa02ce1c091fc80d736346ae813b1a3d007e437802504fa007c2028355026e19640ef8dfd1c460ed43158cad1b3235ac09e8842803f07dc6fe874b080e02cc13e81f703be37f41e8801b07fa270c4e0806b05521bdc2b582cd0156271432287890f360e1400f42a99bfa07dc3b480b303be0f444e189c100d61bdc2b589c50c8a1ad20dec507091d01ae03588f0816707dc13e832503be37f420283d1002600941ad835306be04dc3b487370e6a030c06c80e1060e06f433a82a91c460ab405942a99bfa1da448a89c3138224cc4d586f705e6198c4e28797070a1e941e5837905521d0c46947358cb21014034855b23a61af443746cd80d215142ad46898026009406c84a301c107de1848ecd04fa07dc109866b07ea10142788659004a0d4c09b801303a20384034884283ef084c33481d10cb2077c013801303ee108c426406b938601ac4d5455787ea0ff48e184ab08a509f60ef8dfd07ea0f4400983fd0e6a21bc35e91c308a609f43c482ad0956026433688f30b1e23ba13ecdfd03be21bc35e873507a218ac30f8e4d0aae1d0434483c704fa0c242c186cd10d51d061fa91d08e6b077c711886e8d13101c1e883fd0aae1a2430746bd8c5618dc71c466d99220eb61d68de4816702cc33642cd87a2009c00983cd0ad60b340f74069892201a235ac5071d451ac633884808bf717ec4e88709134117ee38a86fd1349117e22f89c90e3626822e7c9cd0dfa27222dec3911d6113e627c8cd68b33166470b839f1b1d16661cc839b1b19165e386894688bf1c3c38a899c884b0b8474e442187a210944a641df8b2e077c6fe840707a20ff443786390c3e3884210877105c20c2434085831256182c4a6868f0e2626ea210cdfd10de165c1e8845f0eb61d74210876d0b321e2405986b5129516664dc859b134d117e0ef8dfd10de18e430f8e210aae18dc70c859707a2117c17083050b061ac44dc4557880e0f441fe859088bf077c6fe8405002600941e583c52022108422f8c9f0ed2155c1a98741037a152409b80d90921165e2cc85bd0d7a37f42cc85bd0b2e15dc0ef840707fa17ec31c858f0b9e25544d788890c1e0c141e2820508be078c11c45fb8b3216f42cb857703be26ac4e08951060a17ec6fe840707ea0ff42f589c303c61bdc89a8239138a0b94102801e8bf7101c1fe84210eda43742d589c50bf623fa2cbc6cd0b2e27022dec7710e6a0c244a8859311bd16666fe877d03a21dc439a86810b7a1dfc2cc85930e2623842f188e88b331dfc4d588e50bc616644e1896b0e2a12ac4cc477f8b0e1634472477d8d6a1af62c4858713811ad61c98dfd0d7a1ad239ac30d0ee11ad61e789c10eb626bc35a875c8d7b0e4c6fe83cf0cfa1c64381875b1356271435ac5e30e6919e6347892a8caf223443945cf8af638822c0c57b195d15c6334857080e712c403941df83be0f442bf840707ea16042f485e50b9e195c4d585890b1a270444688e48caf161c33c858f111a26ba2e7c40707ea077c2c085e90bca0f442bf89b5134e19e42cd888d1371160620383f51bfa077c2c085eb0cae1db46fe81df0b0244b435a80270026173a35acdfd03be0f442bf86b50eba1df435e858f13991af637f86bd055617ec480477d93721bfc4de46bd8dfe1af235acdfd03be0f442bf89c1136a271438189510bf623fc15585968bf717ec6fd458187a215fc2c085e30cd21d6c1568679138226d42cbc59711c9077e35a83fd080e0fd41e881d10ee20b8418686810b0624ac2de860b0d1e077a2dec3f507a20f3c89d85710b791dc620383f51d9a1a1433485e48d6b0ff4203865707ea1ad42bb860f0c161df42c9858f0b0e26bc3b888e68efb0ff435a85770cae101c305860f07ea27042c48597135623943b8c2a70eda3f7a35ac3fd080e195c6fe83f507a21dc435a89b50f12160c05982e105ca08443bf89aa8d6b1dc432b83fd080e37f41fa83d10d6a1e242c180b305c20b94108877d135e1dfe3b685d50eb644d47518123078d1ad61fe840707ea182c35a8fdf0eda3a2a3becdfd0e1616a4470876d11d11dc66fe86570ee218dc6f9477187fa101c6fe83f507a226d43c4858301660b84172821113561db45cb87690eb644d47528539078d1db620383f507a200841fe89970d1e190a3adc75b1386270438789508553006c1fe82a91d291da63b4899d13421c2c4cc473791761cdc45947698ed2270c38b89c88ed31c4438689c08ebb1d74383871913991d764ae86ff12a91d6e3ad89590e1625523adc7190e2627223a5c8730e1621da3a0c8bb0e6f1c2c45b4735a25a1a3c83f473382da3ce2396c24d1be1117e20383f508bd1b863c4886a8c53)) (q (ReplayFast.packedGroup 6 0xbda1a1c40707ea0f441e783fd020219e43288875040e22fa19ecdfd00e619c41554325818e216217bc4dd1a090a6606380730cf20c920fbc1f7004e0094009801b10c20a641558dfd00e60f441e786b88557031c42c80730e1219e443d4299818e216403986c30cce37f438d887283ef01cc20280251eda07dc1b7884283ef26b442141e38ca2101401286950d6e04dc4d6402187a200842bf41a78cce21ca063c01f018e01cc398865d10dd031e0398849018e06e40d3887b10d621bc0f187310531078e0398dfd0dfe195a063c849004207dc063830500e6101c1e8801b07fa1c9c7ee83cb1f4e1e6c17b40c7880e0f441fe82ab05ed01ce43780c700e621ca063c0c70b522122010c4070026008400d83fd004a084423f860a80e701cc063c3d1018e078c43788730b1e1b82063c0c7040a219c19e886f0b0e21aa19ec3d10b05031e1fe8407018e18440d3886f10d6161c43381e30533163c43940c7803e031c395886f10e60a6420383d107fa0bda14cc34b034f0f4472d40c790ee007c19e8407004e004c00d83fd004a2164428886f05320d0c1a481a7018e1ca4307886b238621842fa8e250a4238aa0d3c85110de0a641b8840707a20ff443981a705ef1e2430741a785ee3bcc42a81a710ce443c1a5c58f10d50d2600f83d1079e0d221a1c85110ee007c1e883cf06860d2637286e30ca214dc42c886f0532007c19e840507ea009c009801b004a1cf443080c70cd621ac274885f0bea136c714434390a221644378299003e0ff400d833d080e10141fa8027002600941a4834306962184063860f10d63bcc2fa88551c4a38ac19685191bae125c714434b8aa2007a1a4c33d1b190d1607b848a8663009c009801b004a216443081ad107d078e20383f507a20cc433481e3164d0d0e2a991c2867b007c1a1833d0ca90d0e1e883430f1221ac43782310b1e161c439833110cd0d0e1a1887300e701cc2ab865480e7004c00d8072868721242d4886e80e701cc03b433d8a9a470a198c3d10ae10cae2048834863f0f3c1a8430184c2260216ac343069109ee184827a855b10dc7fd42a98822262a0efc057199906f6333857283730e148d340e38856038a0a0c3ff1d65032e20b9154818f0f443c440c5826e081a00fcdfd03be007c42180c7019605040dc81bd055a0b546fc80c513a21a9c69484a1024d03166fe81bd0552210c0dc81410dfa247418080c5112d0c060638dfd019606f400f84af05ab17ec4ae89590df6251a0dec1bd07a20f3c35f80c70cce06e442181df080a0fd400980250daa1a5409b8097059b0b342368ca3028a31d2166cd2319e6052463241bd818e199c0dc884303be101c1fa83fd0db21b4c43a85331a2906e60a080c7002600940dc40cb818e07440638013004a032c0dcd0c901c1032e00f81b90196241c4ac80c71086077c6fe83d1079e0ab435583671d7a19ac4a084e10cc506e606386670cf1032e06381df080a0fd40098025028206e425484f101c206f442180130282009406381b90952038448e8983019634520dcc1b9018e0504009802501b20ab40ef81bd837a37e2156c40507ea13bc25084f0837b37f43538843068a050400f81df1a52265435a836d046e365412f839f1d6d06e642181410026009406c8897123a03160628d1482830744063c873037a031c15681b9028219cc33c42ad9bfa007c3ad41bd803e37f43ad801f12aa031c33c866f1296168c2c484208373004c01281b90661031e0128843080a06f409b801f1bfa031c4aa895d0dee256432c82cd05aa0ab403442d5803e031c166890712aa37f44ae86f712b20c94009802509ce038418f42cd9bfa007c063865912aa257437b895903720b52063cdfd003e1d7406387031389031e6fe8301003e0c940128843080a06f409b81df07ea004c49b832b018e0b341a5836106f20cf21a5c3cf0e6a19c43448480818f210c0ef8013004a1b6406384e7123203844bf80cb1a4506f600f81df1bfa004c01281bd0eba0c941a583010d2a0d5c5ce80e1028227021a5cdfd003e06f43ae8950864b0c944c641bd803e37f41e883cf1d7a123c0de834b08be25542cb89588697210c0ef840507ea004c01283570ce2038427586d906b202640348f11046d0cf604c8068837b39842028025026e06f409943018b9e1c3c38189d085ab007c6fe86730cf225743808947004a210c20281df06ae04dc36641b983be0d5c421801f1bfa0fd400981b90db20d84165833d0132108c38188ea837321643398679004a101409b83f500261c0c192893b09ce0cac06d8301067a358c30382d50372237219ec6730cf20fd400983610596026421188f68663038423d82ad802600940708671003e077c6fe86d30d121a3c19282ad128d0c7e6fe801f10860c7c4ae8701128e139c4a080cb059a348c198834b12450c7e347840507ea0f441e780250d7e24ac338894109d6032c7338d2302660cc418f8922828337f41e883cf0e060504338848109ce0c9434788c68283210c0ef840507ea004c012833d0db2345409386b5046e02641ac813702811ad64218405004a14cc09b8f11091d14ce6fa81471aa50cf64218dfd080a0fd427582cd0d6a348c1cd833d0656340c49089030a66123a35ac405004a049c7338133063e1ad43038903019624a2303c32b0c0d1ad646180cb1191) (ReplayFast.packedGroup 6 0x65e30d819687af106404291bf08720f5c20187728b473d94674458f98263f34662452b838e2e2c22083e70b1e14ac35b85a28a5714ac3668dd720e6387a366c58f0882071c5c586c387ce1ade0a289ec8d6b14ac6ec458f8a5600fc2c745a3a0063ca46f6458f9a263ca468d42a1883e18d422387d50e7e1e543e7878704920a820f1c29503c514ae01f844f1a4e3452227c1c708472e2c61c42c18f9a14aa129cd29189a00bc6788e1a838f01f46fa411d9a163e5c60e407d823a01f477282c1007242246fc81c71b56094c6f241c79b56113c6f2414798661594628407d823a01f4804803f088233cc613826920e635346b182bd07ce293c1119087143d01f608e841b10320474220900907ce098c01f8f6920e628d4015866b08820f9c61c807d1d0236ac1118de5143e0cbc5a9411d9bb2354c08e866b20361f3c3bb8ee102c6349c0a381c718710476134811c87fb00bc29385a280fb012420f87790ef6040c3dd87d300f9096e2c98446823b3764335811d04b6354c80d87cf0eee3b840b18147038f37e466b842311fa37ea0a3c41f20361f3c17385b30f9a1edc31d869b21263f442798dfb04ea0ff46fb411d8cd6354c12d8dab20361f3c3bb8ee102c6051c74084c308361f543ca87e90c76087408e8d810b1e1b0a08ec03908361a2c04c8243054a0e4c6f2811d065a24940e3425b9a4e30cc80d87d10206096c61c466b807e345222fc04d08bd196e69a9009184100fe676803e8b73147c2dc44ed9e82148473987cd20ed138e71085571c3901968dc87cb233900fe1ee86b700ca00fc1b9c09319ad00fe772803f058311041f383cd14e613b46fc409599ce305c7cb8cd4807f00fc7b440659bea1adc04a8dd9083e18ec80d87d50f2a09a40328cd70cd6461c6c08df908923792032c26920361f4408187cf0fd2107c22083e70582149c6fc84491bca30e4112917500ca119407c84e305e745bc6a942c19b02335c442918713da37940a68d52812b1adc7fc80948543159431d821d20e200142d882a50cb60bcc160839f06e5025635a8dd90c76406c3ea879519ae00fc769809504ea090c15082171ef119ae01f89711da619ac04a46b58d9a1ad46db46cd8882078e1f3823b143e08940f146c39b561afe31d87d50f2a08748598de48697335466c834b182d1ade7fc86b70d7e3b946fc862d20163f443e6809f1e560fcc1fc897509f11afe35b8ff9009a0e846fc862d1fa2006c13a85770d7d1b061248dd88d7f0f3479583f307f22a7c30786b98aca372235bcff908820f9c6fc862d14ed1ad66208f971c3d1a562dd8975087235a2348cdf701c637f2344c173239119e61ef8c4c8b8710e42e1466b84863bba334c6ab1c89198e6238a531a45197670380e31c19196626991e48c2b271c30a45c389a2170c207440b809a314c6b683df08163e8487087d102c6392408184d314a638c469746059ed60baa206c6af081a1812230c46118a1195e8ed8d4487370e5c6f1839b1bad19564028c528c7b1bf455745b98b7245e223cc6cb08f1182e1f789648c0f094c357815915f517d617e82d28983097c0f5446199ce024c70f421f81c6102477185f508c1067e20587cd1ce633e43db910b04020f7c20f8ff10fa2040c3e787e91f4205a40b5804d21c2149c01890291e62087c0cf84c08c0b1abc48745fb81723dac27545f58906058c7f887b31ee5173e07d8ba0872f0e5c8a645b98e9e18f22d1c0fb16ad165e0108ce88b1f09ac74642e781063e32009c01305cd11a600984688807004c201457f80263b720fdc01303f515ce00992148317004c0c542038026080a0ecc01303b115c60098f368aaf004c6e04533802626fa298c0130c091456009869089e3004c7ec44eb80263d2a273c0131e8913860098e86881f004c2074029802600a226ec75319a5136e31a9158835700ec0d544058ea6101223fc0af00aa0e440ca44598c5a116222fc8251de9113e35784208847216c87444218c5a402c2b291a0880f394c2dc44058f9e406a1fec57720c50fd62dd80e285230e3444182908687159410e834286431a7c19043d78092131c3da85311dc6058c24180a30f663fc21a3c25f068d04a60a2812887a313ec7f843cf8f9a1f443db810323ea442a1bcc3850e4e3f721b8c1611b1d0dbe7a8855c86a3131c7de434b806233c21a4c16113950d0e2ec8005067e0a9219ec16f085e052c79c433189ea05b484843258b6a187428a42f7809a10ac76c80031e750aae325844e8533004c4bb91c10ddd096e1ef8e848037107c00d882c83ef460c54f41e3843a30ca0d3c21d186d04b609e873b203103ce215804b1ee633e40b58c5a81c308941118dba81930d3c72640c7a05604b47c7407381c2129c06c4027805a096a012c15504ae0242010c4f919f1007e0ab873280373e6c1eb4013803e004c079801a8027004c039872f10e5006e00980730e4a00844354013818e216401380130036009443080c900e60aac38d81a6819337f403980c90d6e1b0449540c980260fd404b80c8824f09346c440c9818e01cc009802503ee0cc40e4812703c619c436186731e4211bc43e88ad1142032468141e3824e031c0fb81c900e6210c1e883cf0d72078a093c8631bfa031c0fb81c9066201cc0098025064a1c6c19e80db034e1c2403982990cf20d0c45f8987024e))))) (q (q (q (ReplayFast.packedGroup 6 0x36ac1ee8fd30f9e1d4c7e68621023a3c9c6ec41439bae151470f92250f5a050c68f419788722d520bdc3df0e8e040c36787f082d739cc3db83d11ee505a60078f6c828b3b04307411d82f6335a07ec43d0872338c87a8ce4819303f466480c881fb189428f8e48819334c472584271add028e80981630a1d02760a58e1a812b13e40524067883e0f7c016803680b310e40268e730f6e02947b9827502c6183c7618c1a807f1f3c3e887530206235414e8878806f093c26d4005800a019c15e805900ce001420c8441012a00dc402809b04c6393201bc095007e00140338059014636041ee84191e5600dc0648c170b46163a04ac03f000a019c02c80a31b020f7420c8f2b006e032432b8095013a098c08640c9899a106479580fd023a1d847b981630266003c7b48dab0192314208ec1030f764294697922318a503f602684191e5603f412f8347001e00ac36d81631ee61d84081810d18a23cbc696410d8da23f7a07ec09d1bf101662e3805900ce001420c8f2b0882025432b880518a63e5c6e44059800a0f7402c40a380ce001420c8f2b007e11048018f53006e0f7c61981ff184e051460f406787ba019a04cc24d1bc901f680c8d5280cf00145c5809900fa00dc01f8067110a360468f8c411eca3882033c07d00ce336204cc005171601f40338005006e133420c809903b2336204cc07d000a10646208e1f013236044c781968133019c03e8037110a336203ec0050832263c0028b8b0882078a033c04d00fa019c1d08e2080cf00145c5807d00ce00fc22080991b0241cc68f8dd707ce05444f6409980ce00dc00284190ae201f402684cd083e3c6c6f1863701321f3473987b701460294279816304ea15dc09a848f0c190266225851f1c3901f603e869b1bf5020e11281a680fb00145c58067006e001420c857104d201342668df709da01f478d8d8080fb013461c8dab0b7237f2033cdf9000a016601b84cd06fe058c004c133001e31a2002cdf50132020c0338005001236046ec841f0892379413281ea80130f740028067230e00fc03e88851e560fe466b841f009a345402c827509f2376431a801b1bca15dc357815f20c600246fb406780ce02667728004810704340024067807e34546ec8d271871016622080a51fc239cc31886350f9a378c87a80991c7500161ee8004801312fc28c880320f900166fa8005083e002402c80671b02149c7cf87cf0fa2040c799817b182e40242608ae719ce181c66e4067800a020c01b40598012001401b803f00ce360466a809300b1019e4428cd48013001401b841f1b56019c0418d811f3e00246ec80391bf21a2c35f400980123762041c88519ad019e6d58037007e107c22083e704760d2c4428d811f3e1f440818f33183e31040a9821d15a5016668783fd186500262b2852720161f5439f87950f9e20dc31682a10492087431981530842116415285b121da1ab435285b7073a119c40d867e800b00dc01f80051b0200240418e41083603f408e900900b2019c7218f651899047670d869b1c8503f600280091b02020c720841b009a00dc2b890e11c7d033e07d802f1741020e0268037024a0e840678083081640247264083819e013487080370106067c6fc841b0ae2402462740cf883e3e7c3e68e73009a0e8404f8597009a438401b8df9083615c46fb4083809a438401b8dc7083615c46e240679a6e0d3c32d4059809a43841d08dcd0ae23742004c0051b02013401f900b0c5a0dfc87083a10f9e1f347f08efd003605ac0b4883700ce1e1c13a85770afa01640678dc31c8638fc6948083052a0022067c04d0c5a006c2be900b0f9e1e1c03388370fd20dfc0b4816b1dfa3f843e683a121c200fc29380cf052a36ac2b28009081a307c2608d22819f0134316801b0aee3f8413a900b0f9e20dc1d090e11b5637dc6fd8083a0c616cc360845880b3001480587d10206360401f8f972446343a002c04d000a01647948df880b33ca41e6803f0c5a006c0418f29079a37d401f8dab0aca27d468a8c3902be0162041d00b0fa2040c220805b1f2e0f9c6878f8514e501662608de4800b37640418df5009a18b400d857d1dfa402c3ea87950f9e1e1c41b8fe106fe0dec074819d083e36ac124821d0aca0d0c152800500b20bbc3d883a2813314fc70e40838106033c04c8fcd1bc1033e041804d01fa033c1d08c4481fb1a6c7269099187d033e84c8e1e8107033c0414099807e0262067cdf9006e00fc20d85710132347c0178db72136386c70e83cf21e9026631d8d272136343a041cdf9213230e201bc0831aa5002673980370aca09e4079878d01fa0aec11087e303ae002473480ce8107071c295808301321ad408e82bd8832206208ec05b007e18b46a0811c832f00fc3168f971a82343204cc6b5032e020c29581c70832206420c837320161f3c3bb8837007e110460e8c150caa34446a2816300163b5c04c8c2f07de090c22c41978106198429540838a56071c6c086b5032e0af40418cd711ea37da041c083098a45dc6fd42bd98d2002c6a28cd6828b051415e89e7214e0b4c17e85450391065e35a8d81038e106404d8243200619ac5c5852b089e0f5c20187730d46065c6fd44038806110422f43d7889e14ac0e38d81171619ac35a90030806171c20f844107ae117e3618dea880702d422f81451bc9) (q (ReplayFast.packedGroup 6 0xdc68f80330256001420f83dd0c5a08548ac4037802604ac20f8d1500660f7401b4177825603b66c0814f1a29006e31a824f0ac5004e6fc801b02f205dc074804b046209446c08093002604ac07681550c4233720bccdd907ba107c095801302f237941d0824b000218a20bcc04b003646b40bbc0ed0036012c09581439bea055c0a581611b02354c1238de48037004c0d381430456012c2f880930462105c01e812b0882006c0a7846d1b02133469980170db605e40bb843f22b613aa115c0130286024c3108cbe8287069c09580ed1a2a056c0a78d81028604ac019801307ba08aa119c5450f5908ae095841f0c52090c2f8804b007a15bc8c241ab9e2a103a0d3c0ed1a2a04ac0ae8df481db004c00dc12b07ba0e847e980011f31004e00d8df9009608c409580ed002606ac0d382511b0205541158e2e834f012c076801304ba04ac69781a7029e36020d5c0ed0026012c12e812b1c86055c0d38d808213390c0ae8d2e8027012c12e8231025616ec08488b9035609446c080130edd06ae02585bb04ba22e40958c711b0205540a78d228213012c0958c711b02055c0a781ab0212012c0958c7100e106ae12e80930462333c0d58cc28457097411881aa81db37ec02582310456105c77c837301da0f7412882331b01094623d8c188467013487085cd1bed03b6025822b04ba3e0420b8ef906e62e5c35d8c711b020f74026804b21c208cc0768d2a8467013409583dd21c2107c1be8687108a18dc28b8751032e392a115c37304560426026804b18e236042dd83dd21c2042471f843907ea25d41608e44821304ac17b804d0b76437c87083fb0f9a058c34a810912e908ae1b9804b18e204ac0268d810b7608ac69483dd108a15d43a88f0b1c7d08ae6c085bb07ba149c095804d083e437c87086870f9a3c2c69542219f723a520f1c1491ad904560ab815d029636046968fab1ad503d60b0815d029637ac8c48d2280fb092c6f2401b9bf2006c6ec83dd0c76406c3e787cd0ea639cc3db80f51ee6058c03e89a31b0101f67b981630256211403e890d1a2903d6095804b083e03d46c0825104ca088408a8ce912e208cc115883d13450456087812b0096107c08a915900020f5424181e2822b090c12581151e3a3372132c12b06fa056c6f2425180960944912822084a3105c095837d08da39bc04484cd081e37ec21e8cd6844334bc4828cc081eb211407a8de5049605542b140f581ea46b469740f584ce1b4420b8fde81d346b402540138b76105c2708012803737e407a8d81044237641ee804d0256012c31d901b1cde3f4400d87cf0f9a09d42bb87531ce63dcc6fd8df502c603a47f98d531a2a38c4304810f07fe45bc30a4247821e45ba110c0f51b0208066fd804b120a335a07ac0f50c7637620ffcd5d22de375a07ac3dd025640ac3e78753108a345408b8dd907ba40ac3e787531bea04ac02590b90496379407482f281db159c2ab801d090d004e2dd84170112133448680b9081e07647b5819901ea03b48a4916f002614cc7b6913883d71b9c4b641e38a8a46f474d847b0d8a1b2c1648685096d075e7ff874712a5069e025803d046234cc64190808343003c820416b8d4e1c7c39085890342182c2e8404b809604ae0028c90823b1ed41a88163090645147b940f384860f0a074c63b07ba107c0a580e90496158a074c82d0f9e1ddc3a983dd083e052c26182e71eea0004001801b202604ac2bc868d06ee101a02cc5511f39012e6d583dd083e012c79981030fa211143a387b70446425483285770c6e3c5c12880e907d604746ec8dfb1bf22ea466b85bb0a2e25d40b5819707e6075c725404b80b2107c1ee80e9006a0fac08e81a7009a03cc6c090e100963f2c31b8e411c1616ec32e41d7860237aa079c1a701e600d408e83dd03ae37ec0f18e6f03d61a446fb86370a4a14e454a41eb87ba107c28c90f50e8a1f3412192391ce60ed490f8cf883c70f741f58df883af01646fa41a781e6016401a83dd083e069c6c08fcb03ae024c62641d7883e0f7401a8d811f96338a0d3c0f300b20f7401a811d083e0dcc0d38c53189a305c7ea8fc50486313c0e3c5190e89069e20f83dd01d20fac23040f3883e0f746ec80e9806a18ec239405983ae03a4128824300b20a541ee83eb023a37e420b8e6f034e078c6c0804b0c6e17ac8ab901480970f7402690e107d601fc20f882d1fa23bf400d87cd040215e473980f300960b6c0e341e3a21a48e20ebc0e904a2090c02c83dd07d6047414a846106e6069e20b8c47021a314a074c059052a00d41ee83eb023a01fc20f808f22b21d143a886371ce61edc0d38cf91ee640fc279820109f60dec0748579038f09e43c6878b0fc61214320845d0f8e1e820d3c29508c2069c6c08521038e305c6298c551262313a0e3c09319ca33a467584390dca1f042dd85aa834f0dcc60b8c5318aa2ea43e0887f1d7d016608e81a700b236040e383dd009a438401a83eb1f2218ec0eb4059823a069c0e3803507ba0fac20f808f238e1d143a8863b1ce61edc70f8e211cde3dcc81f805909f638720d3c1a71b02071c01a83dd07d6107c7c887450c7614840ebc0eb09c6387a0d3c1a7038f091c6ec41a78a8a0f741f58035083e456431d86371c3e378c3628e211882336478e83bf0d061cf20cfcd5d1a3e310479f8e1a823b) (ReplayFast.packedGroup 6 0x4c095803f005a0f7c20f8d6111aa090c01b8447088a068c6c080cb0c6e37f201bc12b11aa00b402483df0f9a1f44739810319f23dcc43c8061052e07f4072837b05f20b747e6878e802704ac01f804907be107c00980258ea21d543a987b702061f3c832825b10f1004e01f812b000a358446a8037004a19b4121803f07be006c095841f01fe111c222801300ce3604065805319ba33ac0a4851f0455014e02580431faa15bc07e40138a2e006c20b803f07be04ac0258005083e0b3400984cd0e8e13bc3db86c51fe2120c02981051b02027428b802d10960322082c5af02aa348a07fc243007e0f7c00d812b083e1f343e887b7020641942bb801300ce360466b80fd807e006c0958ba912163f340f18e2e80cf105c0aa813d1e6a358a009c03f07be0124095802d00c203e443c82170036012c00282cd00263604033809d99ba056c6604067a34a05d40078023037e0eec7864053899a105c7458b970d761782009c03f0092004c09581550cc500966fc803f0256235412183df0036107c20b86d1021a009408187d1088a145c83d4025807e04ac46a82431ac20f7c00d804b1026009401f8fcd1a5d00de01f812b1ac2006c01b805319b2375c0aa814902b636046ae890b1a3d014e01f812b00fa235201bc03f0256235412183df0036001420f803702061f44222851700a6387c20b81e680a7090c82184cb1cde22e201bc03f0256235400284cb007e04ac46a82431ac20f7c0258813007e006c0958d15004b16bc23682331b01006e6fa803f07be006c095804b00ce014c01b8259013a0094409810302f61f4487e8e4c813b012c033803704b2014c095801b007e0f7c20f802510261d1c08187d1088a43d428b819707c6391a012c12b007e00940ae8d14806f006c01f802507be107c0958fb51b02012c01b902d013900de01f80370049019e095801b007e00940ae83df083e3ed46c0804d01ea146487a90510f9a36fc3e840538256006c01f802502960f7c20f8fb51b02043c02986210211014e095801b007e0094248804b00ce09740ae83df083e014c3e6844521ea145c2928d2b043e34c2033c12b003600fc012816100ce40b46eb4067825600fc012814b07be107c7da8d81021e00da029c7b709e615dc7398f7302c633e413a85bb12ea18341ff8ef1224a1a3c2d68132803737d4095803f07be012c20f8fb51b0200940b0814b02ba006c66e8ccb01d6330200dc12b003600fc012815d00ce0f7c20f8fb51b0200b4024804b000a03f43e88053020603fc43c80610486085c07c866d076a4664917849081fb052c22290f50a2e03d41da8fa5038a05d46b44053803600fc1ef841f02563ed46c0802502c2019c024804b000a1f3c3e887530206235443c8243042e014c141886d0cd9019e01f83df083e04ac7da8d8100ce00940b0814b02ba33740878cc080cf012c00d825d007e0f7c20f812b1f6a36047ea802502c2052c7e68109021e38ba029c03f07be04ac0258109102638ba01fc0131871006e009812b083e006c02980671c36338c7168c4d0cf2092c0ad81550292012401687450c5245646948d811ace145c721803f017205d477f8113222603f4564813080cf04ac00d80530026058462391531bad014e09588390036004c0958c41188e092c04887530f9e004c80d8c408037004c095804b00a6044400d815d02ae052c6c08115020a019c04ec1130139045660f80671a3d006e09580531072006a088ce1b00ce313200dc0130256107c2208c411896006a029c053006e37d4009812b0096001420f81570296360408283df005a043c08a8e470996071a087c3df0256012c20f82670966204c08187d1088a14940758d6e820b010c60b8c27010e05d477f80b922de0ffc8848105022215cc2ae40378026094c095815d006e454c68f40eb822645ba029c01308820f9c62589ec806f004c0958c41183e10147f94025907204aa009c0370256004c02582310b8e03ac01280c71bca05540b081491b02043c72e8251183201ec00b805300a2359c4db849f2221031e12c91e2804b03ac0958013006e012c118841f004a3604087814300f637941ed82570c5a158a012c0c70256004c01280eb002600dc02582310b8e096483c9085039a0dfc33a81652282354a075c12b002600dc0258231007a001406380eb02ee050c6998de5059a005c0ad81611a52222c1bf417782ee03aa0a1c037009608c412c9120804b00946f240eb8256004c31685d31a29031e1b98036813b05840a581fe806f00dc0a1812b00b6030c063809d1bae05840a4819e813b00dc07580c7009604ac0a1810f22de35748d6809c81d736040638013025603ac6eb802589ba0092075c179009a031c00983dd06fe03ac870816302ca005c70e91071ab905e606380130256402c3e78cd90ea6013c07580251bad03ae063812b01d600dc025803d0286055c09e8e1b136235720a1c013083e04ac31683dd000a08542b140e98596408a063c037018e004c095837f02c6402c3e78753028637d448680e91bca409c6a940c782f204ac0098635049e0f74063857b040108ae6658fab19c905e601b814302f20014025812b1b02055409e81a7834e38b479f8d62834f045c8d6916f0415050e01b8179025613640a1804a818f04ac20f80c682f3004c20f812b07ba006a01bc0130256))) (q (q (ReplayFast.packedGroup 6 0x16ac0098fdc890f006c21a84130b76175408685e4890b006c21a90ee804f0894013440b8822102a1ebc9ad13d50d5e208843507ad0ce601d91cb067238c2084c48706ad01e6636810900f104b609683fc88ef314c6978f5b1ad90d5e20884350112133405c890d22d23dac2758319223e11dc24280dd22e6151c1ab42318462031a243c52f082210d40448486874305fc62440e381c6485c20487bf07421442243c5c3090b133404484771f8111e60aa838c87f705941fd431588660c52239c08b02ae082a1d7c16d07190e068f08fb085630ac415b8381075d119e26a84d720fe3f0a230c27706990936126833688bf37ac4298e4a88bb16d488b416b8a5205aa198c6f506610bce20482f2859b0b84166441f883e3f7a22cc41f1df1113e26a905a857f0afc00d43338666006a0ecc41f03b1112e2e5801a889339e400d416b8c5605aa198c5f10661111e2da8c9a86df10ec1b744459d6a2352003c617000d11061468a488623370c6268e4120d20c4221fcc51028e185c5f6443d8f6610c40168f771ec502863af87b901410b3e62082cf18a1109e07c8163005a3eb2210c163121a03fa201c0ff0805107e209801a882f10d400d43fb82da0fea206c6dd02c642d2205c5470d91101e13b89b31eba44c2151cc2d1b32086c6bd41279b3a189c13b8c2d1b3a363c7678599024e0a8a0dcc54923a616f40dc81c4800b00144a14405800a367a201c0051b410ff60028d5487f700146b943f5800a30ea1f9c0051b050fc60028e0487d732c464f839919450f8e1168dc287bf08b46bd424b8b4a092a1eec38f14110e561d891f8870701744e9431589a6103a0cdc225005e0c52004c4cd0011036e2a28eaf08f6044c8468043072a036c0e08b7300460e0c0cd41a983522762052cf5d01490f5e26685fa82d310642668c6902d213ba1eac419010a13c42e1852d0b82231c87143d1806200bc68743cf827a3582051c1cd0335001e261807f0b6a0fc43bd9195101a1ee42bd87c51e3217f400384830dba028a1e1c7530eee41b47d843afa41e15ca18ec69d075d05ee18e869d02f50efe75388a285cf184c17387b88747095c1d1434384ae0d0a1d7c69f081d0dce1b98e30874721a41f7834287431d9c8f942cf849e0b3c04740f381e61d7a1cec6d90be61b4a1c9c6b10ce24752167c37d0eb107f616781fc802b0e4c00a8e2c87270584566438d997602421bfcec70bad0df6408832e86f702441bd813d15ba358a1bdcc8115ba363a1bbc7750ea2409a1b9cf6b223e45ba19ccf6b06710d4626588d4869704ec7924349885e04560168114868f3dac344434382c23a3c1a4433f8aca371219ac54312f50cbe30e85b504ee10c41d380c10b1a17fa196c4311eb10ca66de86eb0d32103a193c0051c0105260a48d60812b011c04a431b800a38f217cc0051bcd05ee0bd831b0112103a13cc2f904f22aac3808aae85f32a6c54b86ff15290bce1ff914e83d710e40f542ef8852125216ec41708f10b6e02180da8497092c28142d58dea1aaa169c5350931076e04081da859b0ba48af42c98cfa2b920c5c0890315066e2bf819a858311d478241ff8c8e192c36b41e383fe29ea059c0b303c50af615e8ce51b2e05946b442bd81fe331c668425b84b60af4389871915610af6534870b14d50aee2678594848b1c4412242a592e61bec3868b888543259c8ee8fb70e362aca14ec9fb13e61c544f54297875e27ea144cbf517e61bf45e642798e2e1c14559426794ce18f4556425384a627d2132c9eb13f21c0c4fe41f783ee099438c8707156509965558703155d096e5568aab0e1e299a0afc15f1be1094e2cd89f884a32c1c57f832715ed091e5868b0b0dee2c22122c7170e3a2f62119c49b04662fdc38c8bd084671c4c388870b179d08ae607870917ad087e2f68af315f20cb457a420f945a083c515420392e625e45b8420187220a620ffca790dee29f20fec47d01b907de5338a690dfe29b20f3c1f70b52167c55041e384220a24308406f949a01bc196833f1495077e6f2814902c2359a0e6c391071a18420afd1cd18d6057c65b41bf837e2e4416a8bbd065e2efa0e3cc0d224506fe1c983291721065e1228de482f71a7c18e417981f6011c84b417787223f720a1c639145104ae0b6815502090456023801e82230cd4055410f8f061e043bb8e7312b5043689a80130dde16aa084c20304710416291916681ff05b43ce40fd806a3cea076c1571df503967ba8fb11a7d032e0028e18819300146ff409d8c9a191424040678a9a4542030c0051c05014e8c085a90b4d012e8c78dd68093005c098403f800a324a01bc00519c100960028dac803700146f9401385ca12d44444005807e004c00d8005006e0f8a00dc4dd00250016095803f00260f7c00d807f0096001420f8d6111aa090c02487490e8e040c3db87d11fe2419422390e9088a120c2bb86310b921f0c27b821500a636040128ce910963922029c13d1bfa37ec6fb86591aa501260958013007e23542e380050cda014c002804b025600fc0098d6111aa0f7c024802d00c203e410a82431026335c1da922f08da3452029c04b025600fc0098d6111aa0f7c024802d00c203e412b82430036360409e80ed0086204c8c58d62804b335c0ef8f8a802700fc01280131bf10096095804907be107c01240138036) (ReplayFast.packedGroup 6 0x3f3c2c583d881fb18bc127815721720e343ac816d0a2637ac1258fce81ef38fc6ca8e2d02da11e203cc171013e001400d843521de028403c82bd03a901960b88005003610d4877806501df05140e9406582e2363404f843521de386c0ab82a9014201e470e8eb5075d008e2a7847b014610440118fc105820192011c1130146450c01140b38f9239cc1dc85b3056101e61f28435022e00ec04480b9027e03dc7fb81a500f1001600280b30036153c21a845507f2115c1ed80a10226422c0b883ad036e30e2059c005004b139400d400582e2001401280b301de075c6fa80fd1b0104261f08c2c81fb3ecc61c40ef800a009405980a3014102ce0b88c4b062e0fcc1fa8537023a00b490b8381019100960508005017605c4045803b022e06441f98061004a107406482f707fa02e405984e7075a2db423e91ab01be0f3413984d50ce62eb2012c17100c2028479f812d04aa0eb4118802480a31a9c2948eaa800b05c4002805101fa10d421581cd03320eb40e187590ea21d542898e7302063dcc084816d1b2a30b425f80ee821301346f58e3f189e0424260837e833336040b884350142027c0cc8e3f189e04247d982f70ea235a407b8974833301340b88f410ebe1d4c61c8fb31be904261f08c4e81fb10ac1f98327019204541fa4051800a05c4050803b022e014407e83e52406428476a82351e2503f617c840507e601841938257075d01460508117007600140b8809f01fa0f940cc90a1110208d402891ef072a0acc121820b013e0af41c640fd87e60c9c06482f71ec20ff42328b72800b05c4050809f01fa00140848357057a022c7b9875f0ea619b41bd410988560be41f9832707ea055421087fe800b022c9088f3f05f208a4002806104ae0e3207ec1710142027c19a80fd062e10d4084821920ce0af417983db0aee0c6e215804d1e590c5e1f38c4b14ee1af418d40fda42208c479f83f3004a03f41fe420b8116082c2399204855336346ae82f71c35074e3a881d283ab3dcc3af875303a7022c6fa84cb217236020e6cd991c8e390408a8c50838723540e98090834b0c5c0e68130816702ec0fe84e6814711ec15440238086153c21a811308f60d5c8de91b703aa069401180b30146070a160c54f02263a6c23d821923720cd40e884c9068a12da0d1c42b07c22e4a0ccc3e5067105c605084df003504fe05c8043059645bc8a0837300e6128c228410d885e05b456281a316b103de2048e311ed6066488f80f703fa0b0449c40ff8476027c0c980ff073605945628b4f027e012a07fc09f032630a46128c2b01fe148c1cf8b588143028400d81ff0142006c21a921302e204342018d2b1a0610bc08a84851a5104360b880a107f634ac6818c6521e604343b08d1f020609a411283d11d210e961f291008423007c6fb41ff8a6a112a086c01b082610d42dd826320de019c0868332836b006c21a85bb03fe121c248845881df0f8426740a1814237e2071c4152195028668a81b502e2038c23380a113223762050c01b0a72022c21c805b0246115c1ed80ef01423fca0dac0e302e200bc233801b036a01c404681d78ea2051621c8211028a10241d241b5808e412c1ed88151b01038e07184670a72324448b801a830b0f840eb40e3830a05c423383e9003614d41ea8d81093203ec1f092231eb6038c3a68d5d1ace35bc3c2815303691266269843909130f841f7d0d924450f561ea8d531b020f847ad43e9830a05c40178467008e320464f80fb044a017c3a487470eee39cc1f484db18e906162338185003607e629a8916830b119c21c8171008e00fc6408535091208dc654842b1226126463a83ef0b66134c0c284db03f21f9c4b28cb0893300fc2448ca901f614d40178439008e244c63a84d3030a136c40087472446017c1ed85a5208a12641fc81f91961136e2698211007d122601f8439098e419c1ed82110e8e488a233cd151bee100c0b8801b08ce12241f084b31bb11226045854f086a10bc0b8845708aa0f6c1fc84890cda06de0db88d489130ed4140c2810389119e201801b0a9e10d422a84151921100e1fd8df702e2011c2ba8d8087f705c46fb801b086a00bc87783fb1cee0f6c2e78d8087f732ac6408179195106160c28488836703ec0b690f31e8606ca0b8c1711871084629a84351ffe0f6c0a241f98dca10e4308821123de1fec34181f8874b0f6c4ba4171803605c41bcc4fd003505c60b88191009a34541a3c5751bed05c60b88c90856310bc0b6851d097e0e947c141458a6a10d482283f707f2051214ac4e51b090516026842b1ce61edc7b98cf902c609d40a2422987f6100a0b9c0b9011209740218467068e05cc11482b0802716ac009829881670de405941ff803610d42dd8487021a0ccc13081ff177216447ee421d852a08ec1e68147184e307c10e902486434644190840e89ab159401244cf885602043d084c18b6625d2213c64923a9052e6ac8e130296130c3538eea87531594188c62b0751085610a88d481431d443db875307f2028478484f281df048c1fc83f70a7a115c1ed91cf086a3134188897501de1d4433688d48503109c0e440ef876a09640778280896700b46908225133640a2071c4350dca14ec071449b8112119c23444998d4e18ac2e8437f805a1abc1bf8868892b098c894428185660adc140822e8923)) (q (ReplayFast.packedGroup 6 0x387c00a8d8d02da10bc0b88e1b098a04f4087847b011e03bc6eb812b1bc5016627e84e50292008473f80590ebd023e2a0812c80b31d4c79380590ea63c9c03e811702da36ac8d6916f1bea0f0c6a940598116024485c813d02aa069c6d54035885e007c01a824f1b0205b47fa8811004209dc06083a70b1a117201acd8d000a016c0a780351c4213141bb85b52346375c74b87511c363f5c8d68db6806b001400a819f1aba388425f811d1ec2147401a8465068636dc8a08dd6803f007c0a4801b00b248646a94059833200840d285b5003605240478c39005a027c08981b502b6481c06d8e2d00b2095c30b866910e1056e0ad801f1a9e006c0ad814902d606d60da815b1bba06d40a481130036069461c802d0042481c02c845e836b13640a481130036153c047815b1872008421885f11bb2481c02c86d9036a05843b581c91be215848c9851b01e106d63ff816312bd06960478df882e7032c7b141719aba347c0b5d2191bb5023e00f8d53187200b40108431002a05ac04787511ce634ec0b18d150036486461c895f02e105ae0ad801b187200b401084310be2005404f816b011a1ffc3a88e73170e069427c8d150036486461c80210be2027c91c817302e106966fb8dd91a2a05b49038d8082d705ac0ad801b029248640cc92071bb1066661c81719bee37d41a48d8082d748e400d80151a2a48640b581611be905ae00d921902b630e401085f1013e37ac6eb8e2d02e60d246c7415b803e006c61c80211d9e1d7c3a98df71aa6052490c88d51e4e37d41a48d81022601f405c80e91b55052600a8d14824b35a490c8e3e803f30e400f903d0ec21eec069c6130041007e00f8c3900421acc0a48dea803f30e400a801f0ea239cc81e8d1901a630e4010801f0ea239cc196903d0036481c6c340d39872008400f87511ce640f47678ddc803f049400d8c39004210c400a809f01a6056c2a0816b02e20ed48458281038a047c1ed903b238a12ec1c8801f054234c20b8c16b02e205f600a8cfc82e30f3c61c416b8036056c2a080d3187200b48dd92070da242dc61c80470042365c6cc85b51ef9034e069815b987200b47ba8df481a7006c06984110a8211ec66d845481a730e4010801501a6347a0a7c0151a25051632983db08ad04fe25f9004825b1b448dd411d9f6200cc3a841158826411200fcecd0952007a07ec0051b1503de2bd8a75153a1674552401f882213a200ac01f002a3602076c3e520bd00ce3e48e73086203b200fc01b000a013407b801f082200cc62991f1022900ce00280331e7635b400f84cd009a006c07e81158aea392207ec5410866122200fc00500663cec6b6804d0856053c00d8e431f62007c79c87590ea21d5c72481630a261fdc3db87eb086614d42698fff0a1a14441ed84830dba0f64219910120be37e40b58e5081ef00cc026842b01fa045407b82110aea38fa07bc01b01fa013421584330a6a17dc6fc88450b6a1d4425e87b701ed0456026801b082247c41a340fd9eca30e207bc4830af60f62079c2dd1e2903be23883ff21dd03b628e84bf02da0ee42fc8f82802b005400d40eb8aca36d200ac54f002a115a073c0051c1500860028dfa802b00841ed80b30a9e0054259819b000a393204ac5b50c2e10b200ac3db0166025400a800501ce388200ac015000a03ac01083db016603b47218e2f1c9a1abc7f982571df61d642898bbb0b2616342ec40ed87b61682075c005002a0f6c05985a107b602cc7218ff3197a3bec3a88dc9042e39cc21582ae802b0f6c05980c302ba11b400a83b505024884218842f000a395204ac3db08220254236815b1f8203ac8e7817d094e38bc0e0857b02c60c6a075c4111f8244646eb80052436102c7588de3094a09e204ac3db016600cc0468753085631da010c02107b6025405980eb069e36aa075c0b304ba10f4852409588620014059809f214a1efc3b3809481cf066c70d857b02ba2eea065c1e70cca014a010c54f000a0f6c0598021223643e40a084011c922e7c6b680cb1c86057477d8cbd1776085c6e4857704ba175402981bd056d032e2a7841322323f0436281b9094a09e47284021800a02cc019809f1c42254c3a38e73004102ce00d84e51871028600283f080f3001461f4065884a466a013d0f105ea197c073402385760cca002c0050046006c21a92128047001400d81ff02e2008c002801b086a104c2dd848500ca028403c844907b6009a050c171000a006c209802300ca00b421a85bb036a452c18083db12ea1d446fa8fb106e20232032cc4d185a313c28e80248047008c002402582ae0134215808102da12fc7a080f30719008e00d8435074900166fc8171000a00944c88c38800b027c0508005016605c4045802500ca008c21a804d1c3e386c62083e1019638740a287510429032e0b8802d014212fc19e84cf1aba1d4446a844501d642ba059c171000a0094032843521de01e40598d9918a239041f0822501d902ce03c843521de05c41278435132230b462690b90ea205140598c4e80f310d40b890ef1c363634620842b1f6604543a881451c3901961f38c4b019640d453b4025804a37e40b88005003610d487780ef00ca006c0b8808b000a10d4877824f0c5e0f9403c80f7173618bc127804d085603f46c78d9702c20e8c1c6809109f61d643a885130f6e) (ReplayFast.packedGroup 6 0x29600280a4814f01b4061408984ee02240154097816a0d2a030c02b04ee029a015c0c90036150400d8033082a37e4064845707b641cc0b480970056125482980d3033a01840e7809f0476036c362839b0792440c07f8193021a038450e40db803600cc20a80c908ae428c22a40d3806637e404f8061039e034c2f8806d1e520a3411d8dd908c230e2069c06d019237e400d8033000a15048398ced1b1630fc6f781691a3a46a46ad81291c2103260018df48187000c61e40c18006386a047c00300023252026ce7f04ee0132040c003019101860408dab011e0182040c0811b5502960018e0a81034824019404d8c4e1d8c3fa8765102210c436f852302da48cc3004021808e173c07d83db23ce06ba001c01b00660134856906f014a343c00180a50066006c026906f004202040bc8dc50756371a040d06f186640246e34003814a00cc00d804d20de02047388c330006006c019804d215a41bc0528d0f1eca0082040c0a50066006c026906f215a343c060802102f20294019801b009a41bc001808101862e946d440c3814a00cc00d804d20de152c61940c18066006c026906f1b6202960528df90186030400d8033009a000c01086170aca034c8568e4b1a5604840bf8dea81a700cc00d90ad1ce2036c0698c1e81b7006c019804d1ce215940018617018600840698c55024205fc62340d3869e000a061c0c1014a00cc00d804d20de000c78783cd067e185c54f40c1814a006c01990ad0006008425f80c102f243cc3b381db1a59030600d8033215a3454010851d014a00cc00d804d20de000c060854d01da0f3421f40c19bfa00840a9816d097e02940018431027e1fcc3f489651bf1029600d8033092a013602680c31bed01366ec8003004226cc3b087bb0eca20440268277086200140ce801b00661054042809f0a6a39c406986230c2615ec1ec860309061b74060850f052222f446080a518a9034e00d8dd90006034c7c983db0d35034e6fc8dd9080e000a066c5b50c2e0bba061c02102da147427a8003000a006c0198415013e376413b806d0186153422040c39d320a340ce8a0308d6230476891df0352291a036c03320a6006a001c0050006378400d803300420014061806d01a630fc0a9906f211e03b480482431c9a384435c83111c29030e06d80c300360334010805b000a00cc20a904507b6039423b40db803600140698032819b00cc00d90ad0199034e8568d1c80db39c462940318aca0482001c06d044a01b41f08003003601b4010800500661054724851d02da43cc5c7876300621e146e48935215638ba001c01b01a601b40028033082a10cc29a8225000635b4269818b030a00c46e440d3804201b406980470856244c0028d5b00da0f8406980db000a3844072c021003610cc29a84d307dd000e21580470042059476c80030345036e010806d02f2034e0028d1c819b00140108d2f02f23922060c433062a134c04cc32b004e142a036c0330036414c03c402789a21a5c207402186f236040368df9004230e40138005018200cc00d8081019a41bc0698099066d0336040822d019a0f4a069c1e51c390306019801b013e05fc068823b051a0302036cc390066006c00284d9013e09a4036823b051a030404f828d09f20d3471040c188c23762036d07304d2153c13190f91de201b433791350dae3e8c1df91d8817f0f7c61640bb824e3632052c529073e2eda051c2d71d9d02461f0831a811f09a401a4089809a10c4052913080b302e408c860480a300140008c9a806b000401f4027804e00ce0008c90804f46a400d40259ada3574837822d1a99007e856801a8003009c00d81490002009400f8413086637d4263922b12c600cc1ba8dfc8067131c05d80f3081d009e012801f029202ec013802d003600042098433004200cc04484d3062a23e408a816307b6487407c85fb03fa3c52019c01b004e00b40008025003e008488d86b301c90006000801b02920094051801e802b14542e240018042005400080331d9e1d7c3a9808b06a100ce00a8dd8800300840128033006a00047448c5106fa1d9201ac015004200941674033804a310400acdf5002a009e0128c38802b37e400a8d15004e009400f8021005a02047d58033006a1d441fe84c3232d00d67ba83fc8067009c903802d004a007c27a802701ea02343a887b701a5009e01085b5004e00cc6c08e971aa500ce012801f004210c447c81630ffe055c6c040278042005467e86b31f65009600d92110066001400a8d1d004e480c01a803301da139400280251b3639346e48e5102ae09542b28050804b0f9401a803309ca104c0c884570a2e00146c580251c9100d607380338066001400a8d290af603b485082411c8a187c5524033832200540198d2b006603b400290a10482392c30f90fe806703b46fe857b000a187c019803502ae04740b68aa5071a00ac91a82430add00d6272817c806700cc1f280052142090407b40338c3e15ec00286651549007600e80bf1e0206aa013c0151a2a376400d83e50066369c02280211d121d944088027086614d41978fdb1bf1009e0138df6806700cc6fc801b08260f9401390451bed00ce10b802101823762013c01b000a016c00a84e500b236340b6814f1c4200d40ab8f610a3a047401980010f021f9c2808f67004e06c201ac4f5006a)))) (q (q (q (ReplayFast.packedGroup 6 0x440425582bf0b0a12b424f8097030600cc03788db043e03740af406f930a01bc65b8159190d01be0b081551b09018e03785df0681011600083ab086e104c0558017008a025c0984045800210dc055805501760b3403180450c7e0baa031c2270001011600084370156098400b80cf0002033421b80bb082602ac02a809b2202024c61c80c1005a0984022801707b60b3406182b7042e40049178d9d00c61d243a98fb31c89033600084370156005c0668261019f458409940cd8002021c21b8413057e02ec055805501360ca48808f6f002e030c064c4ab03ed030e1aa81308137000415f8093013608bc8fb40c1810e000421b80ab00163da415f82cd0b0a3dbc20985350a9a0ca405fccab0aaa32c205dc001086e09fc0c380ae811303ac0448dd4816b000414182b4800f00546cc8d950212001a00cc001059a0a0c6a280b1056a002c00c84b508c502c600082830c1d02a63ee8000810f021c00040a782ea0712052c389025e0652051c43721dd02860508437059a0a0c22a80af21ce141c17640a18866247a04fc82707f220aa04cc5bf0131026e16686c704c20c041db91f71d9216fc11e830d0e7102660438437081d025e0bd8187070e02ba003c429000d00560008fc5003644f429e8181002a0f740914015802a060421d820d01a90246085884e802b060400d853d002a3bb2047c6670da502262b28e4e810b153c78f408385d20154110408182720e2c22d4079831e457201fc6ed031e00fa036c54d1e3d01ae21b900e80c310dc000405f80fe0f4a010c43b08660082028c38f0531013676d8323071202c2025c00b2021011e8398de4807f0e3c05740379b2e36748978d9a806b088402a819501ad00ce00084370836098c87c85e90bd6153432140318c9e4172017c683077900ae3f7811a8003000466b402594560a6c5204021800200da00ac11f0381002600b800b01b1001605682831cca0b644134003886e25a2000c06d000200540158005000600242038c568013000400280031c86028c00a4001800200840048cab007e10cc00a802b000a32bc0548c110b020c92010c025002a028c010801b1ce230e2012c021098e14b44478015000a02842198e711a5e314c017818480430094004802120a6313a012c015001200ac0128deb049a00240028e48804b00240028e11224e0054004802b043636c2010c009064d005600a80091bed005601080250832021401580050b8e14b4263801b0866103c01890031e1e00548254031804214b4263801b086600948d48e71111e347c6c6848918810056018848d002a3d22018c099081d009601a80090002325c010841123e20084012802b000a00046088581019a1034048402580a200147108009000a38440508021111e013473891a920960f6c0694021800a000c721808f0012000c70380250102000c738802118850096040805b0182008683780c30056000c1f140098066007c019801b004200940268dd90112006c0108025006601345c58d15000a3884629802f24120024041816303450096019801b20a600cc00d8021005600140188ddf0486309c012802b000a08941898d6c8063017c0238c411a2a00cc00d80210062017c023804b00c209dc04b8c2c80c3011c03c404b882a00ac2e3920900c23104619821d188d011e68a802f016a05bc019801b0042017c0188ecb06ba04a43b0813b0206011c2a384150136263c121804b028a0184035404b8056375c025831280c3151c24b8ffd2256129c25d4047800a03f49048e21008e00147178083118a3ff202fc01b004200c42a3803308ae0f6c4e783ff20de03b402f8061005602fc069406199ee129c7f5405f8066006c010802b0b8e41bc0188547079a03b422b83db1a2a13d404f819d02da064c50680cf028d01362a080c88063029c02f80310042006c019802b0b8e150405280db224e0f2402690530175013627a802b000a0e6c0268de31bae1b7c354852317a6208c5e8404d82da10bc0158061009a1cb206dcdcb1af601346db40a780be00c4010801b0066001483785411b9635ec1988dc880bf036c00d803300be073c018801b006600ac2e380a681b7073c0188021003600cc01585412422032422b83db01a637f419880be81a7001423b8d9a8193400c0b440a7a0a6376410d82a3009a3152030c39700c1029600d803300bf414c0188d15000a366c7108c5303663942018c0210066006c0188415241200ac0028dc91ca215242e3845508ae050466d83cd037212942b2862b1802300c3808bec806300cc00d92091b56029c01084230065008602f80210036345400180d301920294053803081a700cc904801a819300140018db91ba235f42728c3507c2066a02fc0330036000c837805f1b8600140018e43014f08b4015405f803600840018031852a030a010c01b0062008400180ed18990086053801b0066345401780c9004100c600d8033014e41bc68a80030062011c01780fb21e61d84081805f019206bc29182231ba5032600181512252097c6f440319a2a00cc00d80a7019241bc01580050006374472c8c570a9638cc31580308193034c847854b0486000c706802b0a461b7c30c87fd0191034e019801b014e41bc68a802b0006316461a86190aca04841d040a78006386c0528d151cfe1d8408180a7008e255a064c0031c59) (ReplayFast.packedGroup 6 0x52a015c005002211ca00cc001086e3dbc88085410956000415f809318720014016817300020afc6c58001012630e4002802d01963a443a487531f66390a003c001000e00640174007800210ec0c68079059a0bac000853508ae0f6c21d8019059a161488183ab012630e4002802d011600441058007011a1d443aa875702061fac142804b1ada390c72680530986110c341802a809700043db80930c2630e2003c001000a00440498d3f000e366a00cc01b00020a0c15f843b000a022c0498535013e01e41669151014602fc00c836f07ee0fe4899850b016209cc2c183b10c8e02d4762830d00be37f2002c001000a016415f8c990002006c02c804b1a89018e164889905862d0a02cc05900c6325c000801b0bce018c0028cac80c7006c24a8059000a07e470740598036016424a80051bf1016664d8005003601642098c9880b3006c02c8001003610dc1668585193a021c000857b09ea006c21b86f50dbe187c1948c08800b000400d8005010a000400d8415000a3fa42e38031088e018a018c001050635147f68eed002e002c02a83bb016a0c2c8e8841500620b1405240318002351402a8eed1fda473c00a8437059a02141fc80b1011e160c327864b0062122c37785530121018e0008011012630e46578c75195210a417340058002004400d806300e2171c21b82cd000a00642c290ef1956063403c853508ae0bac117863f135a261416984a50d0609f42c08ca90572026a00cc0011a8a01541418437059a0224050807906de0fe41178018800b000400d80710b8e10dc166809301760a0c05191330112028413980790a6a00141b781eb07f20ec405880b50b060c3432386d300be32c205fc001086e0a0c0578089014214241fc808e817700040388093187232bc1168c888137171c4d686d9228e2cba047c00105061842031c4f50036023c04d827500c5026e0008437002211fc67a408f8002006c27a8437012643bc03882cd011216140088c9b00c609d467a80af00aa06545778ec907120ad475381e104b2328c4d6829304a1018e0008093187201c400d84f50112326c2da861700c502260008437059a00441418d45015e015417d4081898a0f4a038c01b000201ac001906f0b8e4044005912919ea351415384ab079a46c4496406d9e9e000202fc233048a017c38a870d17a9017e1228bd70e36302a017c80507e1004600d800100221534001802e8023033400880bb00da034c040805e806700040498033187101b60008093187214d42a080c30065017e0008437012630e487780339c8a38fc04a8e428023004420a803300b301b40004033810e000402c8011082a10dc05d803302fe115425584d90db202a414c805f038e37f202fc00100221364054888501810166000806b0023004401780a9019a02ec0618001012630e401b8df7012a37ea020c9ed0706278201bc001012630e470984bf005732c402f8e508023000421b8045059a02ec17580d509b200bc069858501521bc401980110c9a1914325848b0ad600ac1ce8393006e0c2c18684b6806f1b641d8892d061e026c05f803700e227cc0d689ea805700040198011086e011416680bb005e034c2c2845507f20fdc05486f1019a1a8418c802a8023000421b8045059a02ec17584d9005e034c2c280a90de20334019808f002200ae8a3802b045e2aa47d78a2c805709cc33683cd17622e8c5da8bad0e0a0222008c001006610dc02284d9015200bc05d80d30de20b342c282eb01aa023c22a83f907ee033404983b10c7e033c008862b0d4e08ac1444011879a384c04480410b0a136461c8465002211d401540118ca212042af801100b1033e00080330c7e0f341d880d5015202ec01780d30de2024c61c82c70d0219ec0e3846508fa384c015c3d1196200ac6ce408f884e1b4c047848b0ce219bc25b830b125900be00080a9086e011405d82cd0a9a00bc06740d5800205d42a7889081a7000421b845507f202ec16682830c2202c405785830312475a017c0010a9a10dc22a83f7008a00cc05d82cd1a8a0a0c00b82eb0ff600bc15988070149033e17587fb0d061bca066c0331bf1030e0008437059a0a0c05790e70b06192c2e091148103000429a80808183021c0008033017610dc1668415215a05fc837900f00060a642fa86d9078e0f34249849f09560c1433d892d089e1614141917a814b0ad4159822f04e5026e052809b1572167c55e40a595822aec2c68abe8137161c2c98ab680c70f847354045800201540c180aa806700040438437082601140c183ab006609840ba91011ede0b34249849f089e018c04c83b105fe48341b68469014a0d8a04cc7e10001018e0008437059a011401991050fc100ce000804502ea3dbc2a084372202127c25682cd017612ac15f8585030601bc01990fb00c60bac182898480df000420984d7013100ce0008087086e0eac20982bf1ede15341949101095607dc0194063892a037423740338002011421b841302ea3dbc2a091010a9a12ac256849f012e37c403782f10c86018c01980dd08de094c1284063800210dc7b7854d1be2104c04b806280df00047b7854d1be201140c18437059a02ec209910109560afc2c28493093e113c04b806f1e2a026c33b88db1259026e33d85dd037d01be0008f6f0a9a37c421b82cd0176104c02281750a82)) (q (ReplayFast.packedGroup 6 0x6c03086f50122005406c86d90a6a104c0718049819203fa00ac01b00c21bd400a8049082a07e4008404981a2005437a80010122009400d806108de00e40088413011500e600d85350539005606886f50002024400a846f0189005637a80010122006c01c8101004e007c00d80150106105403080470732025c11280bc80731bd400080e0802b00e403b4001804a006c37a854f0092000406c8111018d000606880490036153c00a802500c21bd405c800100d2023c071801b0a9e072419d84b108ad023e068801b0092153c0008025017201a400a80610dea031c0088413017e27da024c0d1003602cc2a7802501e20d4c05c804900d2023a05dc015017503c601286f500360184067854f011a15b406c8309022203c4059854f01f60a92088c01500c200442098415011502ee05d80f481f3099c516829f14d503de13387130df229b206cc0d101de1b62058c0d101b20f5a01fc0d106c202c4051868f007e1b4c05086e90ce219bc175800701ba0c2c10440938722024c03840e3a17a05dc03840c7818e29b453586fb14c9031e0638ab50e2a2a6a063c6fd0e122a62062c9fd13d61bf44fd40b984d6007a03ac0d1018900ee05c803b00e902b606881df195231d40a68ca2804f00ac1868033007a0202012c027148a00945198707147d00960138a45004a006c03086f5010a0c2452086ff147d009e00d80610dea009c010c0210021009e51f80d10036104c0138a330e321c4c52081051485009e012801b00c21bd406380f9010a0c1c52080270e2e113451d402793ae285c51a805d00f5008603080270042040a051c0610826009c010844a804b034400d80610dea005404180ad148a123c07a8011014602ec2098fdd14860b541d9836514660bfc181870f004902b636e80e30a9e006a024c04b009202b402583ff00bd038e51d8a450e021c2437d8a41146606f452140d1803615042088102809b01341b540c180da03ec4ea408f80ce03ec4f04089844a083a02dc057009e3fbc4a482ff00b50216067808e80db033c07b406b88260212033c033061625f2011c023018100ce015805a803f006c001c06d00064824044400381c637e420a808701a2007c0fc800300ce37d468a8dab1b0237dc6fe81530751000e06883cd006601ac00180e5095601e44964089810e022473680390106089403c8a1680ef039403b40878036036c1218e9f010637e41248daa807b0184027809f01ca00f403f805e809b021c026410f85fe078486840ed808a0284175405380a61a4a04ac2e105be025204fc061009e027a06bc0d7005d01fe03b81f300e9016e02d807e80f3016c03c407580ea30e203bc077187101ee03d8c3881cb0f9461c40b9822e30e201cc039187100ee01d8c38807b00f461c404f809e30e2009c417002502de2f1849a815702e405b4027804e0392010c0210155025e04b80ec807f008401f407d80fa020a086c1970105042e77b8082821313fc04140358bb600d2082c72304f9038e03080e28207018422a40ff80c2114a03ac04f00e901de027807681fb008428640fb844a020a07cc38501ef0c1404740e18122071a05bc017016e0382013c027007d02ae2828507015601c207acae9218201c2053c36906ce0b2c00340358ab217ba000c0a70001001600280350001021e043831c812f025c000403f807e0002079c00504420002026c04d00010216042800080d701ac0004027810e009a077cf6f0001000e001800080cb00140324013810e004a076c087064103ae00283ea81cf00148cd40e5810e0ca2070c1110001036e00284ca81b300142cc40d7800a24f206ac0050849034e00282e2819f0a3c00040cd810e0c7a065c08703f5031e002827a81870ab400040c183b2000205fc0051c4502ee7768000816b3e2400040b1831a0002057cf71000102b66c880008157021c29840a5810e1452051cfed000102860568000813f3a54000409b830e000202bc0570001015602a8000812b00141454093850e0002048c0050791023e00283ca811b00141e2408b800a09c2044c00504d9020e0028dd88103001411c407f800a08fa027c04f000101e6002823a8053021c0144071815e000202fc0ab0001016667a800080a706240004051831e0002025c175000100de4ed8a6300ba2872019c0012362161402b8cf4805f0004002802e8063000400281f51e8e072c110402f95a22524110402d80020014041402b8002015c1028cf48033001417082e507950046043800104020144057400784de0016000801b000e10dc9098031002a001403f8011012630e400c8d531bee02046fd40198002001c00d8437242637e2003c01b000e006401584110a8245440168d9b1b2e00040498c39002234fc002807f098a0f4c6c4402d803237e4000802b200e0f6c00285410822454421b89cf09b2006400380110116024c61c802d0ab604f46b68125012a35ba016c001000a024c61c802d002202343a887550eae1edc0818785050a3e543098f33042e34bc7248e511ada37240638167020a38ba015c001086e0b3400380890b0a024c61c8005005a3604015802f0a9a02343a887550f6e040c01986131c9214747214033800200140498c39005a2a548fa8a92805f00646c0802b000e02246fc8001012630e4002802d011a1d5c3f5808b002200cc01b852907da) (ReplayFast.packedGroup 5 0x18404b80b101a2006c20980610dea014c037801105e2071a004c01b0002003c04180250dea02e49048047012201e41128e7a800f000400d90ad0036002400384af08ad001e000801b00c2002437a8077000e0054055802501fe115c20984a1006e00ec06f4037803600040078083004a1bd4018809b0056043a018c0d110390056169801a800f1bd400d8061001201dc000800f004a00f400a8535014612ec01f8027006e001c24e805101f9001e0138061020e0284376800705560b2c0218030806f03440418037073e3f9453d89dd00ba28b200ac0610156004407a84130142024c083800705b6128422b40098036000401280610dea005400480ab002203d420980a10126041c04580e9000d002600a8001004a006c03086f50a6a028c01f8041019e00641ad8107001212e4284805e8083000437a801b002a028c01f80af004a00f473080a6807f022c012403d80c2038c29a803f01b1005601286f5002a00e40fb403b8086001a01cc35f0121005600d8001001e018437a81e3038e033c00c806d020e0154107400f81ca00ea000c0d10072003c01280150172000400d80610dea011403d801101ea123c2098093000e1bbc01e864d0c8a192c04e825b08260fdc05c806101a60214036835b060e010422688948083010403a856b034101ee022800f0002006c03086f5038e02140368307041e03ec072807a80ab01740604045801e000400d80610dea01dc02280c5008a027c37a801b00c2000403b8039001e009400a80b9002203d420980a10126001c175805500fe016402f81e903ba032a022c0d1013e00e401280150172000400d80610dea081c02280f5012603b2022c01b00c2000404f86f500ee003c06384af0956011401e807b00560202022c0d1003601840128015017200041038045013e1bd403b800f015200ac087809905d60d9c1c380708153020c00d86f500c2000403b800f018e12ac2578025002a02e401b839f18fa034467e815d1b09027e0688001004a005405c823706061bd400d8061000201dc01c800f00fe005204dc0f701f101fe37a8367091e031203bc309010900e6068800f004a005405c80010036018437a85350152081c01c89f3010a0c2414b400f81a2009400a80b90002006c37a835f001e14d4054820713d627cc384871b13fa27e40518104801f034400a802506b20d7c05c80010036018437a80e300ee0fdc0078083244e07dc1038045026a026c03f808f81f6050a03fc02b061a0baa007c01b00c2013c04f80e500be02d403f800f00ea04dc1329229004e01ea03bc01b00c21bd4012801506be038c024c01b0092040a00ac0d10002))) (q (q (ReplayFast.packedGroup 4 0x21403880e9009601a4168400f8dea003c00d400781a2006c03080050002090c04386f5082600442b385691d3e015c17081cb00b200a434281ef003a001c0348062800f1bd400d8001010e104c00880050486107c74f82cb015a019403e80eb048d001637a800505c23b340038019003600040438413001f00440fb400580360004043841300c2029437a8243001e005401a8011000e41fc05b8013019a00140678048802b0ccc02d80f28027104c19980230b76004a007c0010012006c0008243225100260848daa800f0004121801b2252006c000806b01b5000600d86f5004a001c2a78009001e00041af80d8801f018408883b30175000600486f50036001c0008113001e00840fe82130a9e019c00a40218012009437a801b00c2033c003854f0002003c046856d0612005607d82a50405002600080071d5a006a003c01b0dea001c209801100921bd400d800708260044000800f01060094030806d00ee00e404440078036000400780610dea001c036808f0105001e004801b000e000401280610dea007c010803d007601cc05585350542129400a4021800e000412d84a50012005625880dc802301840104009804a1bd40e88011001200c412d40098dea0094004801186b60242004c0090dea0744012801106c2096a008c01b0826) (ReplayFast.packedGroup 3 0xac06b81f10086074400681f68017006c00780130016016400280010486006c03086f5010e104c20f8011012a02140e34013800e0014000824300360184043841f005e00ac00a400f800e0004121801b0dea009c0e881f0801b034400d806100be001406181bb00d20f02003c0010486006c00280610dea021c209841f0ad200440068007001607b402c80f3012a003c00c80d501860132007c6f50d0a07da006c6f500360004043841300220014121841f00c200ac44380f3009e00cc18281c6800f034400d8061000a00041218087083e00b42098e9f0dea001c0798017128a020c0e8800f019e0bf4073800d011a)) (q (ReplayFast.packedGroup 2 0x1400340038012324404189910005002600185c7003d000e0018001000a03bc00d4007800e006a002c54d0035000e002801b000632b2003c0e508ad00060008dfc800b021c085400180020014043800920e604346d54005800a0004121801b00c21bd474f80070016021c209841f0022016c00a8059016a) (ReplayFast.packedGroup 0 0x10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26032 : (runProg 6 (evenMask 217) (s26032,get4 s26032 0) p26032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h38 h52 h72 h78 h85 h98 h99 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6409 u21 21) u34 34) u85 85) u98 98)
  have u89 := (R (R (R (R Z6410 u21 21) u34 34) u85 85) u98 98)
  have u59 := (R (R (R (R Z6411 u21 21) u34 34) u85 85) u98 98)
  have u123 := (R (R (R (R Z6412 u21 21) u34 34) u85 85) u98 98)
  have u35 := (R (R (R (R (R Z7588 u21 21) u34 34) u85 85) u98 98) u99 99)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s26032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),(R (R Z4769 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1896 101),(R Z5857 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2830,(R (R Z7607 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4070,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1183,(R (R Z4870 u8 8) u72 72),Z1183,Z1183⟩,⟨(R Z2168 u98 98),(R (R Z6936 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z589 u44 44),Z4412,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1423 91),(R Z5135 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z7191,Z2404,Z2404⟩,Z3270⟩,⟨⟨Z759,Z4614,Z759,Z759⟩,⟨(R u91 Z1584 91),Z5410,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R (R (R Z7413 u21 21) u34 34) u85 85) u98 98),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z1004 52),(R (R Z4791 u8 8) u72 72),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1960 37),Z6758,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u52 Z2865 52),(R (R Z7650 u34 34) u98 98),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4140 u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1224 u8 8),(R (R Z4891 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2261 108),Z6976,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3155⟩,⟨⟨(R u108 Z611 108),Z4468,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5162 u78 78),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2444,Z7230,Z2444,Z2444⟩,Z3288⟩,⟨⟨Z780,Z4668,Z780,Z780⟩,⟨Z1628,Z5487,Z1628,Z1628⟩,⟨(R u52 Z2661 52),Z7463,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u116 116),(R (R Z4810 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2011,(R (R Z6819 u34 34) u98 98),Z2011,Z2011⟩,⟨(R u57 Z2924 57),(R (R Z7756 u34 34) u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z455 u89 89),Z4202,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1330 u25 25),(R Z5047 u120 120),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u37 Z2281 37),(R (R Z7043 u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3196⟩,⟨⟨Z675,Z4520,Z675,Z675⟩,⟨Z1514,(R Z5186 u78 78),Z1514,Z1514⟩,⟨(R u108 Z2472 108),Z7296,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3331⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4712 u120 120),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1652,Z5674,Z1652,Z1652⟩,⟨(R u101 Z2738 101),(R (R Z7523 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3661⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4022 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1136,(R (R Z4847 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u121 Z2106 121),Z6902,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z510 u78 78),Z4292,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1380 91),(R Z5085 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,(R (R Z7129 u34 34) u98 98),Z2348,Z2348⟩,(R Z3234 u59 59)⟩,⟨⟨Z691,Z4558,Z691,Z691⟩,⟨Z1544,Z5352,Z1544,Z1544⟩,⟨Z2541,Z7338,Z2541,Z2541⟩,Z3385⟩,⟨⟨Z920,(R (R (R Z4752 u8 8) u72 72) u78 78),Z920,Z920⟩,⟨(R u52 (R u35 Z1828 35) 52),(R Z5779 u120 120),(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨Z2796,(R (R Z7576 u21 21) u85 85),Z2796,Z2796⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z971 91),(R (R Z4776 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),(R Z5865 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2852,(R (R Z7620 u21 21) u85 85),Z2852,Z2852⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4094,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),(R (R Z4877 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2203 108),(R (R Z6949 u34 34) u98 98),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z596,Z4430,Z596,Z596⟩,⟨(R u91 Z1427 91),(R Z5145 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z7199,Z2427,Z2427⟩,Z3274⟩,⟨⟨Z765,Z4622,Z765,Z765⟩,⟨(R u91 Z1591 91),Z5416,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2649 52),(R (R Z7420 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1016,Z1016⟩,⟨(R u37 (R u35 Z1970 35) 37),Z6774,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨Z2869,Z7676,Z2869,Z2869⟩⟩,⟨⟨(R Z347 u72 72),(R Z4152 u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1229,(R (R Z4896 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u108 Z2265 108),(R (R Z6995 u34 34) u98 98),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3173⟩,⟨⟨Z640,Z4480,Z640,Z640⟩,⟨Z1502,(R Z5172 u78 78),Z1502,Z1502⟩,⟨Z2451,(R (R Z7251 u34 34) u98 98),Z2451,Z2451⟩,Z3296⟩,⟨⟨Z789,(R Z4678 u120 120),Z789,Z789⟩,⟨Z1636,(R Z5495 u120 120),Z1636,Z1636⟩,⟨(R u52 Z2665 52),(R (R Z7490 u21 21) u85 85),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3593⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R Z3988 u8 8) u72 72),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1108,(R (R Z4819 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R Z2035 u8 8) u38 38),Z6833,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),(R (R Z7761 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z475,Z4220,Z475,Z475⟩,⟨Z1347,(R Z5066 u78 78),Z1347,Z1347⟩,⟨(R u101 Z2307 101),Z7056,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3200⟩,⟨⟨Z679,Z4530,Z679,Z679⟩,⟨Z1518,(R Z5190 u78 78),Z1518,Z1518⟩,⟨Z2476,Z7304,Z2476,Z2476⟩,Z3352⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4724,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1656,Z5695,Z1656,Z1656⟩,⟨Z2757,(R (R Z7529 u34 34) u98 98),Z2757,Z2757⟩,Z3668⟩⟩,⟨⟨⟨Z175,(R (R Z4030 u8 8) u72 72),Z175,Z175⟩,⟨Z1140,(R (R Z4856 u8 8) u72 72),Z1140,Z1140⟩,⟨(R (R Z2138 u34 34) u44 44),Z6912,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z531 27),Z4308,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1390 91),(R Z5091 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2376,(R (R Z7135 u34 34) u98 98),Z2376,Z2376⟩,Z3257⟩,⟨⟨Z729,(R Z4574 u120 120),Z729,Z729⟩,⟨(R Z1550 u78 78),Z5376,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2585,(R (R Z7357 u34 34) u98 98),Z2585,Z2585⟩,Z3413⟩,⟨⟨Z926,(R (R (R Z4756 u8 8) u72 72) u78 78),Z926,Z926⟩,⟨(R u37 Z1879 37),(R Z5803 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2802 u120 120),(R (R Z7582 u21 21) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),(R (R Z4781 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1933 101),(R (R Z6721 u34 34) u98 98),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2856 u120 120),(R (R Z7625 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4110,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1199,(R (R Z4883 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u108 Z2253 108),(R (R (R (R Z6961 u21 21) u34 34) u85 85) u98 98),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z603,Z4450,Z603,Z603⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z5150 u78 78),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2432,Z7209,Z2432,Z2432⟩,Z3278⟩,⟨⟨Z771,Z4642,Z771,Z771⟩,⟨(R u91 Z1598 91),Z5441,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2653 52),Z7438,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,(R (R Z4801 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1974 37),Z6795,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2873,(R (R Z7696 u34 34) u98 98),Z2873,Z2873⟩⟩,⟨⟨Z352,(R (R Z4174 u78 78) u120 120),Z352,Z352⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4901 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2269 108),(R (R Z7000 u34 34) u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3180⟩,⟨⟨(R Z665 u78 78),(R Z4498 u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1506,(R Z5177 u78 78),Z1506,Z1506⟩,⟨Z2464,(R (R Z7256 u34 34) u98 98),Z2464,Z2464⟩,Z3303⟩,⟨⟨(R Z801 u8 8),Z4686,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1643,(R Z5504 u120 120),Z1643,Z1643⟩,⟨(R u52 Z2673 52),(R (R Z7496 u21 21) u85 85),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3996 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,(R (R Z4836 u8 8) u72 72),Z1112,Z1112⟩,⟨(R Z2059 u72 72),(R (R Z6845 u34 34) u98 98),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7768 u34 34) u98 98),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z485,(R Z4238 u120 120),Z485,Z485⟩,⟨Z1353,(R Z5076 u78 78),Z1353,Z1353⟩,⟨(R u101 Z2316 101),(R (R Z7072 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3204⟩,⟨⟨Z683,(R Z4540 u120 120),Z683,Z683⟩,⟨Z1527,Z5199,Z1527,Z1527⟩,⟨(R u108 Z2480 108),(R (R Z7321 u21 21) u85 85),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3372⟩,⟨⟨Z894,Z4732,Z894,Z894⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5736,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2774 u38 38),Z7555,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3691⟩⟩,⟨⟨⟨Z187,(R (R Z4038 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1145 u85 85),(R (R Z4861 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2143 u34 34) u44 44),Z6920,(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z550 91),(R Z4356 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),(R Z5105 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2380 u78 78),Z7177,(R Z2380 u78 78),(R Z2380 u78 78)⟩,(R Z3262 u123 123)⟩,⟨⟨Z747,Z4586,Z747,Z747⟩,⟨(R u27 Z1558 27),Z5400,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2591 u98 98) u116 116),Z7371,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3433⟩,⟨⟨Z931,(R (R (R Z4760 u8 8) u72 72) u78 78),Z931,Z931⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5847 u120 120),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2806,(R (R Z7587 u21 21) u85 85),Z2806,Z2806⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z999 52),(R (R Z4785 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1940 101),Z6748,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2861,(R (R Z7644 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨(R Z296 u72 72),(R Z4126 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1210,(R (R Z4887 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u108 Z2257 108),(R (R Z6968 u21 21) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 Z607 108),Z4460,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1483,(R Z5154 u78 78),Z1483,Z1483⟩,⟨Z2437,(R (R Z7222 u21 21) u85 85),Z2437,Z2437⟩,Z3282⟩,⟨⟨Z775,(R Z4660 u120 120),Z775,Z775⟩,⟨Z1621,Z5467,Z1621,Z1621⟩,⟨(R u52 Z2657 52),(R (R Z7450 u34 34) u98 98),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3890,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1037 u116 116),(R (R Z4805 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1998 101),(R (R (R (R Z6808 u21 21) u34 34) u85 85) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u52 Z2877 52),(R (R Z7745 u34 34) u98 98),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4182 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,Z4947,Z1307,Z1307⟩,⟨(R u108 Z2274 108),Z7035,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3188⟩,⟨⟨Z670,Z4510,Z670,Z670⟩,⟨Z1510,(R Z5181 u78 78),Z1510,Z1510⟩,⟨(R u108 Z2468 108),Z7282,(R u108 Z2468 108),(R u108 Z2468 108)⟩,(R Z3312 u120 120)⟩,⟨⟨Z810,Z4700,Z810,Z810⟩,⟨Z1648,Z5587,Z1648,Z1648⟩,⟨(R Z2722 u21 21),Z7506,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3644⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4008 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1132,(R (R Z4842 u8 8) u72 72),Z1132,Z1132⟩,⟨(R (R Z2063 u72 72) u120 120),Z6873,(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨(R u57 Z2949 57),Z7842,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z506 u78 78),Z4246,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1357 u89 89),(R Z5081 u78 78),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2329,(R (R Z7108 u34 34) u98 98),Z2329,Z2329⟩,Z3208⟩,⟨⟨Z687,Z4548,Z687,Z687⟩,⟨Z1535,Z5261,Z1535,Z1535⟩,⟨(R u121 Z2519 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3378⟩,⟨⟨Z909,(R (R Z4737 u8 8) u72 72),Z909,Z909⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5750,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R Z2779 u38 38),(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3707⟩⟩,⟨⟨⟨Z191,(R (R Z4046 u8 8) u72 72),Z191,Z191⟩,⟨(R Z1170 u21 21),(R (R Z4865 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2155 108),Z6926,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z565,Z4386,Z565,Z565⟩,⟨(R u27 Z1402 27),(R Z5125 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,Z7183,Z2388,Z2388⟩,Z3266⟩,⟨⟨Z754,Z4602,Z754,Z754⟩,⟨(R u27 Z1566 27),(R Z5404 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 (R u35 Z2597 35) 52),Z7387,(R u52 (R u35 Z2597 35) 52),(R u52 (R u35 Z2597 35) 52)⟩,Z3445⟩,⟨⟨Z935,(R (R (R Z4765 u8 8) u72 72) u78 78),Z935,Z935⟩,⟨(R u101 Z1892 101),(R Z5853 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2821,(R (R (R (R Z7594 u21 21) u34 34) u85 85) u98 98),Z2821,Z2821⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z964 91),(R (R Z4770 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1897 101),(R Z5859 u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2831,(R (R Z7609 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4078,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1184,(R (R Z4873 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2170,Z6938,Z2170,Z2170⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z590 u44 44),Z4424,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1424 91),(R Z5136 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,(R (R Z7192 u34 34) u98 98),Z2406,Z2406⟩,Z3271⟩,⟨⟨Z761,Z4616,Z761,Z761⟩,⟨(R u91 Z1585 91),Z5411,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2644 u99 99) u116 116) u123 123),(R (R Z7415 u21 21) u85 85),(R (R (R Z2644 u99 99) u116 116) u123 123),(R (R (R Z2644 u99 99) u116 116) u123 123)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z1005 52),(R (R Z4792 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1961 37),Z6759,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u52 Z2866 52),(R (R Z7651 u34 34) u98 98),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4146 u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1225 u8 8),(R (R Z4892 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2262 108),(R (R Z6982 u34 34) u98 98),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3158⟩,⟨⟨Z612,Z4472,Z612,Z612⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5165 u78 78),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2445,(R (R Z7238 u34 34) u98 98),Z2445,Z2445⟩,Z3291⟩,⟨⟨Z781,Z4670,Z781,Z781⟩,⟨Z1629,Z5492,Z1629,Z1629⟩,⟨(R u52 Z2662 52),Z7474,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z4811 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z2032 u38 38),Z6823,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7757 u34 34) u98 98),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z459,Z4204,Z459,Z459⟩,⟨(R Z1331 u25 25),(R Z5057 u78 78),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u37 Z2285 37),Z7047,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3197⟩,⟨⟨Z676,Z4522,Z676,Z676⟩,⟨Z1515,(R (R Z5187 u78 78) u120 120),Z1515,Z1515⟩,⟨(R u108 Z2473 108),(R (R Z7297 u34 34) u98 98),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3337⟩,⟨⟨(R Z826 u78 78),(R Z4716 u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1653,Z5675,Z1653,Z1653⟩,⟨(R u101 Z2740 101),(R (R Z7525 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3663⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4024 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1137,(R (R Z4849 u8 8) u72 72),Z1137,Z1137⟩,⟨Z2112,Z6906,Z2112,Z2112⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z511 u78 78),Z4296,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1381 91),(R Z5086 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2351 u38 38),(R (R Z7131 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3240⟩,⟨⟨Z724,Z4562,Z724,Z724⟩,⟨(R Z1547 u78 78),Z5354,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2548,(R (R Z7343 u34 34) u98 98),Z2548,Z2548⟩,Z3386⟩,⟨⟨Z922,(R (R (R Z4753 u8 8) u72 72) u78 78),Z922,Z922⟩,⟨(R u52 Z1837 52),Z5780,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2797,(R (R Z7577 u21 21) u85 85),Z2797,Z2797⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),(R (R Z4777 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1902 101),(R Z5869 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2853 u120 120),(R (R Z7621 u21 21) u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z247,Z4098,Z247,Z247⟩,⟨(R Z1196 u85 85),(R (R Z4880 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2222 u99 99) u123 123),Z6953,(R (R Z2222 u99 99) u123 123),(R (R Z2222 u99 99) u123 123)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z598 108),Z4438,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1428 91),(R Z5146 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2429,(R (R Z7202 u21 21) u85 85),Z2429,Z2429⟩,Z3275⟩,⟨⟨Z766,Z4626,Z766,Z766⟩,⟨(R u91 Z1592 91),Z5417,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2650 52),(R (R Z7421 u21 21) u85 85),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3538⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1018,(R (R Z4796 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6778,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u52 Z2870 52),Z7680,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4154 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1232,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1232,Z1232⟩,⟨(R u108 Z2266 108),(R (R Z6996 u34 34) u98 98),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3174⟩,⟨⟨Z643,Z4482,Z643,Z643⟩,⟨Z1503,(R (R Z5174 u78 78) u120 120),Z1503,Z1503⟩,⟨Z2455,(R (R Z7252 u34 34) u98 98),Z2455,Z2455⟩,Z3297⟩,⟨⟨Z790,(R Z4680 u120 120),Z790,Z790⟩,⟨Z1640,Z5496,Z1640,Z1640⟩,⟨(R u52 Z2666 52),(R (R (R (R Z7491 u21 21) u34 34) u85 85) u98 98),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3990 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1109,(R (R Z4826 u8 8) u72 72),Z1109,Z1109⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6840 u34 34) u98 98),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2939 121),(R (R Z7762 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z478,Z4222,Z478,Z478⟩,⟨Z1350,(R Z5070 u78 78),Z1350,Z1350⟩,⟨(R u101 Z2310 101),(R (R Z7058 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3201⟩,⟨⟨Z680,Z4532,Z680,Z680⟩,⟨Z1519,(R Z5191 u78 78),Z1519,Z1519⟩,⟨Z2477,Z7309,Z2477,Z2477⟩,Z3353⟩,⟨⟨(R u65 Z859 65),Z4726,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1657,Z5700,Z1657,Z1657⟩,⟨Z2764,(R (R Z7530 u34 34) u98 98),Z2764,Z2764⟩,Z3670⟩⟩,⟨⟨⟨Z176,(R (R Z4032 u8 8) u72 72),Z176,Z176⟩,⟨Z1141,(R (R Z4857 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R Z2139 u34 34) u44 44),Z6916,(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z541 91),Z4328,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5092 u78 78),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2377 u78 78),(R (R Z7136 u34 34) u98 98),(R Z2377 u78 78),(R Z2377 u78 78)⟩,(R Z3258 u123 123)⟩,⟨⟨Z732,(R Z4576 u120 120),Z732,Z732⟩,⟨(R Z1551 u78 78),Z5377,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z7359 u34 34) u98 98),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3415⟩,⟨⟨Z927,(R (R (R Z4757 u8 8) u72 72) u78 78),Z927,Z927⟩,⟨(R u37 Z1880 37),Z5805,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2803 u120 120),(R (R Z7583 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z982 91),(R (R Z4782 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1934 101),Z6731,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2857 u120 120),(R (R Z7626 u21 21) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z272 u38 38),Z4112,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1200 u85 85),(R (R Z4884 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2254 108),(R (R Z6963 u21 21) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z604 108),(R Z4454 u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1470 u25 25),(R Z5151 u78 78),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2433,(R (R Z7215 u21 21) u85 85),Z2433,Z2433⟩,Z3279⟩,⟨⟨Z772,Z4646,Z772,Z772⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u52 Z2654 52),(R (R Z7445 u34 34) u98 98),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1029,(R (R Z4802 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1986 101),(R (R Z6796 u34 34) u98 98),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2874,Z7721,Z2874,Z2874⟩⟩,⟨⟨Z406,(R (R Z4176 u78 78) u120 120),Z406,Z406⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4902 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2270 108),Z7022,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3181⟩,⟨⟨(R Z666 u78 78),(R Z4500 u120 120),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1507,(R Z5178 u78 78),Z1507,Z1507⟩,⟨Z2465,Z7267,Z2465,Z2465⟩,Z3306⟩,⟨⟨(R Z802 u8 8),(R Z4694 u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1644,Z5507,Z1644,Z1644⟩,⟨Z2700,(R (R Z7498 u21 21) u85 85),Z2700,Z2700⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4002 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,(R (R Z4838 u8 8) u72 72),Z1113,Z1113⟩,⟨(R (R Z2060 u72 72) u120 120),(R (R Z6846 u34 34) u98 98),(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨Z2946,Z7810,Z2946,Z2946⟩⟩,⟨⟨Z488,(R Z4240 u120 120),Z488,Z488⟩,⟨(R Z1354 u89 89),(R Z5078 u78 78),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u101 Z2317 101),Z7076,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3205⟩,⟨⟨Z684,Z4542,Z684,Z684⟩,⟨Z1528,Z5214,Z1528,Z1528⟩,⟨Z2481,(R (R (R (R Z7322 u21 21) u34 34) u85 85) u98 98),Z2481,Z2481⟩,Z3373⟩,⟨⟨Z898,(R (R (R Z4733 u8 8) u72 72) u78 78),Z898,Z898⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5737,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R Z2776 u38 38),Z7556,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3692⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4040 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1146 u85 85),(R (R Z4862 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u108 Z2144 108),Z6921,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z554 91),Z4360,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),(R Z5115 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2381 u78 78),(R (R Z7178 u34 34) u98 98),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3263 u123 123)⟩,⟨⟨Z751,Z4590,Z751,Z751⟩,⟨(R u27 Z1559 27),Z5401,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2592 u98 98),Z7372,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3437⟩,⟨⟨Z932,(R (R (R Z4761 u8 8) u72 72) u78 78),Z932,Z932⟩,⟨(R u101 Z1889 101),(R Z5848 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2807,(R (R (R (R Z7589 u21 21) u34 34) u85 85) u98 98),Z2807,Z2807⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,(R (R Z4787 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u101 Z1941 101),Z6750,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2862,(R (R Z7646 u34 34) u98 98),Z2862,Z2862⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4128 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1212,(R (R Z4888 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u108 Z2258 108),(R (R Z6969 u21 21) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z608,Z4462,Z608,Z608⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5155 u78 78),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2438,(R (R Z7224 u21 21) u85 85),Z2438,Z2438⟩,Z3283⟩,⟨⟨Z776,Z4662,Z776,Z776⟩,⟨Z1622,(R Z5469 u120 120),Z1622,Z1622⟩,⟨(R u52 Z2658 52),(R (R Z7451 u34 34) u98 98),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3891,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u116 116),(R (R Z4806 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1999 101),(R (R Z6810 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u52 Z2878 52),(R (R Z7746 u34 34) u98 98),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4184 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,(R Z4948 u120 120),Z1321,Z1321⟩,⟨(R u108 Z2275 108),Z7037,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3192⟩,⟨⟨Z672,Z4512,Z672,Z672⟩,⟨Z1511,(R (R Z5183 u78 78) u120 120),Z1511,Z1511⟩,⟨Z2469,Z7285,Z2469,Z2469⟩,(R Z3315 u120 120)⟩,⟨⟨Z813,Z4704,Z813,Z813⟩,⟨Z1649,Z5596,Z1649,Z1649⟩,⟨(R u101 Z2729 101),Z7507,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3645⟩⟩,⟨⟨⟨Z141,(R (R Z4010 u8 8) u72 72),Z141,Z141⟩,⟨Z1133,(R (R Z4843 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u57 Z2067 57),Z6884,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z507 u78 78),Z4250,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1363 27),(R Z5082 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2341,Z7113,Z2341,Z2341⟩,Z3210⟩,⟨⟨Z688,Z4550,Z688,Z688⟩,⟨Z1537,Z5282,Z1537,Z1537⟩,⟨(R u121 Z2525 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3380⟩,⟨⟨Z911,(R (R Z4740 u8 8) u72 72),Z911,Z911⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨Z2784,(R (R Z7572 u21 21) u85 85),Z2784,Z2784⟩,Z3708⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4048 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1180,(R (R Z4866 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u108 Z2156 108),Z6927,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z2998⟩,⟨⟨Z576,Z4390,Z576,Z576⟩,⟨(R u27 Z1403 27),(R Z5127 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,Z7186,Z2389,Z2389⟩,Z3267⟩,⟨⟨Z755,(R Z4606 u120 120),Z755,Z755⟩,⟨(R u27 Z1570 27),Z5405,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 (R u35 Z2600 35) 52),(R (R Z7401 u34 34) u98 98),(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3446⟩,⟨⟨Z936,(R (R (R Z4766 u8 8) u72 72) u78 78),Z936,Z936⟩,⟨(R u101 Z1893 101),Z5854,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2824,(R (R (R (R Z7595 u21 21) u34 34) u85 85) u98 98),Z2824,Z2824⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3814,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z967 91),(R (R Z4772 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),Z5860,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2847,(R (R Z7610 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4082,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1193,(R (R Z4874 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R Z2193 u44 44) u59 59),Z6940,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z592,Z4426,Z592,Z592⟩,⟨(R u91 Z1425 91),(R Z5141 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2411,Z7196,Z2411,Z2411⟩,Z3272⟩,⟨⟨Z763,Z4618,Z763,Z763⟩,⟨(R u91 Z1586 91),(R Z5412 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R Z2645 u99 99) u116 116) u123 123),(R (R Z7417 u21 21) u85 85),(R (R (R Z2645 u99 99) u116 116) u123 123),(R (R (R Z2645 u99 99) u116 116) u123 123)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z1008 52),(R (R Z4793 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1962 37),Z6767,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2867,Z7665,Z2867,Z2867⟩⟩,⟨⟨(R Z323 u8 8),(R Z4148 u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1227 u8 8),(R (R (R Z4894 u8 8) u72 72) u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2263 108),Z6986,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3166⟩,⟨⟨Z618,Z4474,Z618,Z618⟩,⟨Z1500,(R Z5169 u78 78),Z1500,Z1500⟩,⟨Z2449,Z7242,Z2449,Z2449⟩,Z3293⟩,⟨⟨Z783,Z4672,Z783,Z783⟩,⟨Z1634,Z5493,Z1634,Z1634⟩,⟨(R u52 Z2663 52),Z7476,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3589⟩⟩,⟨⟨⟨Z88,(R (R Z3982 u8 8) u72 72),Z88,Z88⟩,⟨Z1106,(R (R Z4812 u8 8) u72 72),Z1106,Z1106⟩,⟨(R (R Z2033 u8 8) u38 38),Z6827,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z7758 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z471,Z4210,Z471,Z471⟩,⟨Z1345,(R Z5062 u78 78),Z1345,Z1345⟩,⟨(R u37 Z2291 37),Z7051,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3198⟩,⟨⟨Z677,Z4526,Z677,Z677⟩,⟨Z1516,(R (R Z5188 u78 78) u120 120),Z1516,Z1516⟩,⟨(R u108 Z2474 108),Z7299,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3341⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4720 u120 120),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1654,Z5677,Z1654,Z1654⟩,⟨(R Z2748 u85 85),(R (R Z7526 u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3665⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4026 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1138,(R (R Z4852 u8 8) u72 72),Z1138,Z1138⟩,⟨Z2117,(R (R Z6907 u34 34) u98 98),Z2117,Z2117⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z518 27),(R Z4300 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),(R Z5089 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2353 u38 38),(R (R Z7132 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3245⟩,⟨⟨Z726,Z4566,Z726,Z726⟩,⟨Z1548,Z5361,Z1548,Z1548⟩,⟨(R u52 Z2554 52),Z7347,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3388⟩,⟨⟨Z923,(R (R (R Z4754 u8 8) u72 72) u78 78),Z923,Z923⟩,⟨(R u108 Z1862 108),(R Z5783 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2800 u120 120),(R (R (R (R Z7578 u21 21) u34 34) u85 85) u98 98),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),(R (R Z4778 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1903 101),(R Z5870 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2854 u120 120),(R (R Z7622 u21 21) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4102,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1197 u85 85),(R (R Z4881 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2251 108),(R (R Z6959 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u108 Z600 108),Z4442,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1429 91),(R Z5147 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2430,Z7203,Z2430,Z2430⟩,Z3276⟩,⟨⟨Z768,Z4630,Z768,Z768⟩,⟨(R u91 Z1596 91),Z5431,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2651 52),(R (R Z7424 u34 34) u98 98),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1021,(R (R Z4797 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 Z1972 37),(R (R Z6783 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u52 Z2871 52),(R (R Z7691 u34 34) u98 98),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4156 u78 78),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1238,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1238,Z1238⟩,⟨(R u108 Z2267 108),(R (R Z6998 u34 34) u98 98),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3175⟩,⟨⟨Z656,Z4486,Z656,Z656⟩,⟨Z1504,(R Z5175 u78 78),Z1504,Z1504⟩,⟨(R u108 Z2462 108),(R (R Z7254 u34 34) u98 98),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3300⟩,⟨⟨Z796,Z4682,Z796,Z796⟩,⟨Z1641,Z5497,Z1641,Z1641⟩,⟨(R u52 Z2667 52),(R (R Z7493 u21 21) u85 85),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3604⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R Z3992 u8 8) u72 72),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1110,(R (R Z4827 u8 8) u72 72),Z1110,Z1110⟩,⟨Z2048,(R (R Z6842 u34 34) u98 98),Z2048,Z2048⟩,⟨(R u121 Z2940 121),(R (R Z7766 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z480,Z4226,Z480,Z480⟩,⟨Z1351,(R Z5072 u78 78),Z1351,Z1351⟩,⟨(R u101 Z2311 101),Z7062,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3202⟩,⟨⟨Z681,Z4536,Z681,Z681⟩,⟨Z1520,(R Z5192 u78 78),Z1520,Z1520⟩,⟨(R u108 Z2478 108),(R (R Z7310 u34 34) u98 98),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3355⟩,⟨⟨(R u65 Z866 65),Z4728,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1658,(R Z5734 u120 120),Z1658,Z1658⟩,⟨Z2768,Z7552,Z2768,Z2768⟩,Z3689⟩⟩,⟨⟨⟨Z181,(R (R (R Z4034 u8 8) u72 72) u120 120),Z181,Z181⟩,⟨(R Z1143 u85 85),(R (R Z4858 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2140 u44 44),Z6917,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z544 91),Z4348,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,(R (R Z5098 u78 78) u120 120),Z1394,Z1394⟩,⟨(R Z2378 u78 78),Z7173,(R Z2378 u78 78),(R Z2378 u78 78)⟩,(R Z3259 u123 123)⟩,⟨⟨Z733,Z4578,Z733,Z733⟩,⟨(R Z1552 u78 78),(R Z5378 u120 120),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2589 u116 116),(R (R Z7360 u34 34) u98 98),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3417⟩,⟨⟨Z929,(R (R (R Z4758 u8 8) u72 72) u78 78),Z929,Z929⟩,⟨(R u37 Z1881 37),(R Z5839 u120 120),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2804,(R (R Z7585 u21 21) u85 85),Z2804,Z2804⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R (R Z4783 u8 8) u72 72),Z985,Z985⟩,⟨(R u101 Z1935 101),(R (R Z6735 u21 21) u85 85),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2858,(R (R Z7632 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4114,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1201,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1201,Z1201⟩,⟨(R u108 Z2255 108),(R (R Z6965 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z605,(R Z4456 u120 120),Z605,Z605⟩,⟨(R (R Z1472 u21 21) u25 25),(R Z5152 u78 78),(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨Z2434,(R (R (R (R Z7217 u21 21) u34 34) u85 85) u98 98),Z2434,Z2434⟩,Z3280⟩,⟨⟨Z773,Z4650,Z773,Z773⟩,⟨Z1616,Z5452,Z1616,Z1616⟩,⟨(R u52 Z2655 52),(R (R Z7447 u34 34) u98 98),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z4803 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1987 101),Z6800,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2875,(R (R Z7742 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z411 1),(R Z4178 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4903 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2271 108),Z7024,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3183⟩,⟨⟨(R Z668 u78 78),Z4502,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1508,(R (R Z5179 u78 78) u120 120),Z1508,Z1508⟩,⟨(R u108 Z2466 108),Z7280,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3309⟩,⟨⟨(R Z803 u8 8),(R Z4696 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1646,Z5508,Z1646,Z1646⟩,⟨(R u37 Z2703 37),(R (R Z7500 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4004 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R (R Z4839 u8 8) u72 72),Z1114,Z1114⟩,⟨(R (R Z2061 u72 72) u120 120),(R (R Z6847 u34 34) u98 98),(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨(R u57 Z2947 57),Z7835,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z499,Z4242,Z499,Z499⟩,⟨(R Z1355 u89 89),(R Z5079 u78 78),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2320 101),(R (R Z7085 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3206⟩,⟨⟨Z685,Z4544,Z685,Z685⟩,⟨Z1530,Z5215,Z1530,Z1530⟩,⟨Z2485,(R (R Z7324 u21 21) u85 85),Z2485,Z2485⟩,Z3375⟩,⟨⟨Z905,(R (R Z4735 u8 8) u72 72),Z905,Z905⟩,⟨(R u35 (R Z1787 u33 33) 35),(R Z5747 u120 120),(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R Z2777 u38 38),Z7565,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3694⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4042 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1148,(R (R Z4863 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u108 Z2147 108),(R (R Z6922 u34 34) u98 98),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z555 91),Z4366,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),(R Z5116 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,Z7180,Z2382,Z2382⟩,Z3264⟩,⟨⟨Z752,Z4594,Z752,Z752⟩,⟨(R u27 Z1560 27),Z5402,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2593 u98 98) u116 116),Z7383,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3441⟩,⟨⟨Z933,(R (R (R Z4762 u8 8) u72 72) u78 78),Z933,Z933⟩,⟨(R u101 Z1890 101),(R Z5849 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2813,(R (R (R (R Z7591 u21 21) u34 34) u85 85) u98 98),Z2813,Z2813⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 Z1002 52),(R (R Z4788 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1957 u98 98),(R (R Z6751 u21 21) u85 85),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2863,(R (R Z7647 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R Z298 u78 78),(R Z4130 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1214,(R (R Z4889 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u108 Z2259 108),(R (R Z6970 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u108 Z609 108),Z4464,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5159 u78 78),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2439,(R (R Z7225 u21 21) u85 85),Z2439,Z2439⟩,Z3284⟩,⟨⟨Z777,Z4664,Z777,Z777⟩,⟨Z1623,Z5470,Z1623,Z1623⟩,⟨(R u52 Z2659 52),(R (R Z7452 u34 34) u98 98),(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3974 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1039 u116 116),(R (R Z4807 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z2000 101),(R (R Z6812 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2879,(R (R Z7747 u34 34) u98 98),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z443 65),(R Z4186 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1324,Z5042,Z1324,Z1324⟩,⟨Z2276,Z7038,Z2276,Z2276⟩,Z3193⟩,⟨⟨Z673,Z4514,Z673,Z673⟩,⟨Z1512,(R Z5184 u78 78),Z1512,Z1512⟩,⟨Z2470,Z7291,Z2470,Z2470⟩,(R Z3316 u120 120)⟩,⟨⟨Z822,Z4708,Z822,Z822⟩,⟨Z1650,Z5606,Z1650,Z1650⟩,⟨(R u101 Z2732 101),Z7516,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3649⟩⟩,⟨⟨⟨Z161,(R (R Z4012 u8 8) u72 72),Z161,Z161⟩,⟨Z1134,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1134,Z1134⟩,⟨(R u57 Z2076 57),(R (R Z6891 u34 34) u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z508 u78 78),Z4252,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5083 u78 78),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2342,(R (R Z7118 u34 34) u98 98),Z2342,Z2342⟩,Z3211⟩,⟨⟨Z689,Z4552,Z689,Z689⟩,⟨Z1539,Z5321,Z1539,Z1539⟩,⟨(R u121 Z2529 121),(R (R Z7333 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩,⟨⟨Z914,(R (R Z4749 u8 8) u72 72),Z914,Z914⟩,⟨(R u52 (R u35 Z1824 35) 52),(R Z5775 u120 120),(R u52 (R u35 Z1824 35) 52),(R u52 (R u35 Z1824 35) 52)⟩,⟨Z2786,(R (R Z7573 u21 21) u85 85),Z2786,Z2786⟩,Z3710⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4052 u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1181,(R (R Z4867 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u108 Z2159 108),(R (R Z6933 u21 21) u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3052⟩,⟨⟨Z577,(R Z4406 u120 120),Z577,Z577⟩,⟨(R u91 Z1421 91),(R Z5128 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,(R (R Z7189 u21 21) u85 85),Z2392,Z2392⟩,Z3268⟩,⟨⟨Z757,Z4610,Z757,Z757⟩,⟨(R u27 Z1572 27),(R Z5408 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 (R u35 Z2604 35) 52),Z7405,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,Z3462⟩,⟨⟨(R u27 Z941 27),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1894 101),Z5855,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2827,(R (R (R (R Z7596 u21 21) u34 34) u85 85) u98 98),Z2827,Z2827⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),(R (R Z4774 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1899 101),(R Z5863 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,(R (R Z7618 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4090,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,(R (R Z4876 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u108 Z2197 108),Z6945,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 Z595 108),Z4428,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1426 91),(R (R Z5144 u78 78) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,Z7197,Z2418,Z2418⟩,Z3273⟩,⟨⟨Z764,Z4620,Z764,Z764⟩,⟨(R u91 Z1590 91),Z5415,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2648 52),(R (R Z7418 u21 21) u85 85),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1010,(R (R Z4794 u8 8) u72 72),Z1010,Z1010⟩,⟨(R u37 (R u35 Z1969 35) 37),(R (R Z6769 u34 34) u98 98),(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨Z2868,Z7675,Z2868,Z2868⟩⟩,⟨⟨(R Z324 u8 8),(R Z4150 u78 78),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1228,(R (R Z4895 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u108 Z2264 108),(R (R Z6993 u34 34) u98 98),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3172⟩,⟨⟨Z621,Z4478,Z621,Z621⟩,⟨Z1501,(R Z5171 u78 78),Z1501,Z1501⟩,⟨Z2450,(R (R Z7249 u34 34) u98 98),Z2450,Z2450⟩,Z3294⟩,⟨⟨Z787,Z4676,Z787,Z787⟩,⟨Z1635,Z5494,Z1635,Z1635⟩,⟨(R u52 Z2664 52),(R (R Z7489 u21 21) u85 85),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3986 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,(R (R Z4815 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6829 u34 34) u98 98),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),(R (R Z7760 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z472,Z4218,Z472,Z472⟩,⟨Z1346,(R Z5065 u78 78),Z1346,Z1346⟩,⟨(R u101 Z2304 101),(R (R Z7055 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3199⟩,⟨⟨Z678,Z4528,Z678,Z678⟩,⟨Z1517,(R (R Z5189 u78 78) u120 120),Z1517,Z1517⟩,⟨Z2475,Z7301,Z2475,Z2475⟩,Z3351⟩,⟨⟨(R Z828 u72 72),Z4722,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1655,Z5693,Z1655,Z1655⟩,⟨Z2753,(R (R Z7528 u34 34) u98 98),Z2753,Z2753⟩,Z3666⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4028 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1139,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1139,Z1139⟩,⟨Z2124,Z6911,Z2124,Z2124⟩,(R u121 Z2973 121)⟩,⟨⟨(R u27 Z522 27),Z4304,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),(R Z5090 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2367,(R (R Z7134 u34 34) u98 98),Z2367,Z2367⟩,Z3251⟩,⟨⟨Z728,Z4570,Z728,Z728⟩,⟨(R Z1549 u78 78),Z5371,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2574,(R (R Z7356 u34 34) u98 98),Z2574,Z2574⟩,Z3390⟩,⟨⟨Z924,(R (R (R Z4755 u8 8) u72 72) u78 78),Z924,Z924⟩,⟨(R (R (R Z1867 u98 98) u99 99) u116 116),Z5796,(R (R (R Z1867 u98 98) u99 99) u116 116),(R (R (R Z1867 u98 98) u99 99) u116 116)⟩,⟨(R Z2801 u120 120),(R (R Z7580 u21 21) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1904 101),(R Z5871 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2855 u120 120),(R (R Z7624 u21 21) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4106 u120 120),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1198 u85 85),(R (R Z4882 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2252 108),(R (R Z6960 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z602,Z4446,Z602,Z602⟩,⟨(R u91 Z1430 91),(R Z5148 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2431,(R (R Z7205 u34 34) u98 98),Z2431,Z2431⟩,Z3277⟩,⟨⟨Z770,(R Z4634 u120 120),Z770,Z770⟩,⟨(R u91 Z1597 91),Z5432,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2652 52),(R (R Z7434 u34 34) u98 98),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1026,(R (R Z4798 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u37 Z1973 37),(R (R Z6793 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u52 Z2872 52),(R (R Z7695 u34 34) u98 98),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R Z350 u72 72),(R Z4168 u78 78),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1248 u72 72),(R (R (R Z4900 u8 8) u72 72) u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2268 108),(R (R Z6999 u34 34) u98 98),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3178⟩,⟨⟨Z660,Z4492,Z660,Z660⟩,⟨Z1505,(R Z5176 u78 78),Z1505,Z1505⟩,⟨Z2463,(R (R Z7255 u34 34) u98 98),Z2463,Z2463⟩,Z3302⟩,⟨⟨(R Z799 u8 8),Z4684,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1642,Z5500,Z1642,Z1642⟩,⟨(R u52 Z2670 52),(R (R Z7495 u21 21) u85 85),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3994 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,(R (R Z4828 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z2058 u120 120),(R (R Z6843 u34 34) u98 98),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2942 121),(R (R Z7767 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z483,Z4234,Z483,Z483⟩,⟨Z1352,(R Z5073 u78 78),Z1352,Z1352⟩,⟨(R u101 Z2313 101),Z7071,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3203⟩,⟨⟨Z682,(R Z4538 u120 120),Z682,Z682⟩,⟨Z1526,Z5197,Z1526,Z1526⟩,⟨(R u108 Z2479 108),(R (R Z7320 u21 21) u85 85),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3359⟩,⟨⟨Z883,Z4730,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5735,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2771,Z7554,Z2771,Z2771⟩,Z3690⟩⟩,⟨⟨⟨Z182,(R (R (R Z4036 u8 8) u72 72) u120 120),Z182,Z182⟩,⟨(R Z1144 u85 85),(R (R Z4860 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2141 u34 34) u44 44),(R (R Z6919 u21 21) u85 85),(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z548 91),Z4352,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),(R Z5100 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2379 u78 78),(R (R Z7175 u21 21) u85 85),(R Z2379 u78 78),(R Z2379 u78 78)⟩,(R Z3260 u123 123)⟩,⟨⟨Z739,Z4582,Z739,Z739⟩,⟨(R u27 Z1554 27),Z5379,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z7361 u34 34) u98 98),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3432⟩,⟨⟨Z930,(R (R (R Z4759 u8 8) u72 72) u78 78),Z930,Z930⟩,⟨(R u37 Z1885 37),Z5841,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2805 u120 120),(R (R Z7586 u21 21) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z4784 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 Z1939 101),(R (R Z6738 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u52 Z2860 52),(R (R Z7633 u34 34) u98 98),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4116,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1202,(R (R Z4886 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u108 Z2256 108),(R (R Z6966 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z606 108),Z4458,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1476,(R (R Z5153 u78 78) u120 120),Z1476,Z1476⟩,⟨Z2435,(R (R Z7221 u21 21) u85 85),Z2435,Z2435⟩,Z3281⟩,⟨⟨Z774,(R Z4658 u120 120),Z774,Z774⟩,⟨Z1620,Z5462,Z1620,Z1620⟩,⟨(R u52 Z2656 52),(R (R Z7448 u34 34) u98 98),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1036,(R (R Z4804 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1988 101),Z6804,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u52 Z2876 52),(R (R Z7743 u34 34) u98 98),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4180 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4946,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2272 108),Z7026,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3187⟩,⟨⟨(R Z669 u78 78),Z4504,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1509,(R Z5180 u78 78),Z1509,Z1509⟩,⟨(R u108 Z2467 108),Z7281,(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R Z3311 u120 120)⟩,⟨⟨Z809,Z4698,Z809,Z809⟩,⟨Z1647,Z5535,Z1647,Z1647⟩,⟨(R u37 Z2706 37),(R (R Z7502 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4006 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,(R (R Z4841 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R Z2062 u72 72) u120 120),Z6872,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨(R u57 Z2948 57),Z7836,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z501,Z4244,Z501,Z501⟩,⟨(R Z1356 u89 89),(R Z5080 u78 78),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u101 Z2322 101),(R (R (R (R Z7097 u21 21) u34 34) u85 85) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3207⟩,⟨⟨Z686,Z4546,Z686,Z686⟩,⟨Z1533,Z5221,Z1533,Z1533⟩,⟨(R u121 Z2516 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3376⟩,⟨⟨Z907,(R (R Z4736 u8 8) u72 72),Z907,Z907⟩,⟨(R u35 (R Z1788 u33 33) 35),(R Z5748 u120 120),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R Z2778 u38 38),(R (R Z7567 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3696⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4044 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1158,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1158,Z1158⟩,⟨Z2150,Z6924,Z2150,Z2150⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z557 91),Z4368,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R (R Z5123 u78 78) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2383,Z7182,Z2383,Z2383⟩,Z3265⟩,⟨⟨Z753,Z4598,Z753,Z753⟩,⟨(R u27 Z1565 27),Z5403,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z7385,Z2594,Z2594⟩,Z3443⟩,⟨⟨Z934,(R (R (R (R Z4764 u8 8) u72 72) u78 78) u120 120),Z934,Z934⟩,⟨(R u101 Z1891 101),Z5850,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2815,(R (R (R (R Z7592 u21 21) u34 34) u85 85) u98 98),Z2815,Z2815⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R (R Z4789 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u37 (R u35 Z1959 35) 37),(R (R Z6754 u34 34) u98 98),(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨(R u52 Z2864 52),(R (R Z7649 u34 34) u98 98),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z300,(R Z4132 u78 78),Z300,Z300⟩,⟨Z1219,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1219,Z1219⟩,⟨(R u108 Z2260 108),(R (R Z6972 u34 34) u98 98),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u108 Z610 108),Z4466,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1496 u89 89),(R Z5160 u78 78),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2443,(R (R Z7228 u34 34) u98 98),Z2443,Z2443⟩,Z3285⟩,⟨⟨Z778,Z4666,Z778,Z778⟩,⟨Z1626,Z5481,Z1626,Z1626⟩,⟨(R u52 Z2660 52),Z7462,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3976 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u116 116),(R (R (R Z4809 u8 8) u72 72) u120 120),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2009 u99 99),(R (R Z6816 u21 21) u85 85),(R Z2009 u99 99),(R Z2009 u99 99)⟩,⟨(R u57 Z2917 57),(R (R Z7754 u34 34) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4188 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1329 u25 25),(R Z5043 u120 120),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u37 Z2278 37),(R (R Z7040 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3194⟩,⟨⟨Z674,Z4518,Z674,Z674⟩,⟨Z1513,(R Z5185 u78 78),Z1513,Z1513⟩,⟨Z2471,(R (R Z7294 u21 21) u85 85),Z2471,Z2471⟩,Z3326⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4710 u120 120),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1651,Z5661,Z1651,Z1651⟩,⟨(R u101 Z2734 101),Z7520,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3651⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4016 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1135,(R (R Z4846 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u121 Z2100 121),Z6901,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2952 57)⟩,⟨⟨Z509,Z4272,Z509,Z509⟩,⟨(R u91 Z1379 91),(R (R Z5084 u78 78) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z7122,Z2345,Z2345⟩,Z3219⟩,⟨⟨Z690,Z4554,Z690,Z690⟩,⟨Z1541,Z5341,Z1541,Z1541⟩,⟨Z2537,Z7337,Z2537,Z2537⟩,Z3384⟩,⟨⟨Z918,(R (R (R Z4751 u8 8) u72 72) u78 78),Z918,Z918⟩,⟨(R u35 Z1825 35),Z5776,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2788,(R (R Z7575 u21 21) u85 85),Z2788,Z2788⟩,Z3716⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4062,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1182,(R (R Z4869 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2162,Z6935,Z2162,Z2162⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R Z588 u44 44),(R Z4408 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1422 91),(R (R Z5134 u78 78) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,Z7190,Z2401,Z2401⟩,Z3269⟩,⟨⟨Z758,Z4612,Z758,Z758⟩,⟨(R u91 Z1580 91),Z5409,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2641 u99 99) u116 116) u123 123),(R (R Z7412 u21 21) u85 85),(R (R (R Z2641 u99 99) u116 116) u123 123),(R (R (R Z2641 u99 99) u116 116) u123 123)⟩,Z3463⟩,⟨⟨(R u27 Z945 27),(R (R Z4768 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1895 101),Z5856,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2829,(R (R Z7606 u21 21) u85 85),Z2829,Z2829⟩,Z3809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26032 ok26032)
