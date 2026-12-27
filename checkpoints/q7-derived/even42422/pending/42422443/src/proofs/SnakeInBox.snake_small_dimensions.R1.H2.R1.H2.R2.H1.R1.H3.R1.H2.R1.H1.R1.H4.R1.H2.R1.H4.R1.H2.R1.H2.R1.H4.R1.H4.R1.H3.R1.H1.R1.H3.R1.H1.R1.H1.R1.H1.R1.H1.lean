import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16443547829) (lf 1071953475719790600) (lf 90117)) (node (lf 1017911383462019235) (lf 3375481) (lf 8117306064141126238228) (lf 1017911383462019235)) (node (lf 9298023808194401697948) (lf 1135043454868357240) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69825498701911) (lf 1008911877164236864) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 5435940873) (lf 139104664395965) (lf 1071934784021839884) (lf 5435940873)) (node (lf 1044936280432255142) (lf 1134992877333479452) (lf 129753110380576) (lf 1044936280432255142)) (node (lf 98531217821735768226848834) (lf 9297942725255005323292) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930430971941) (lf 1144052852273938544) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 48930482233353) (lf 1157563659344150720) (lf 96761587040268) (lf 48930482233353)) (node (lf 864788446912544936) (lf 954870335063883822) (lf 14898937936) (lf 864788446912544936)) (node (lf 6241755205) (lf 7895981169550786134046) (lf 6241755205) (lf 6241755205)) (node (lf 136904835899593) (lf 16577708126) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 990895282853224602) (lf 3178821) (lf 8559955861018387841038) (lf 990895282853224602)) (node (lf 12416622745) (lf 1035937878545055816) (lf 9445777909713082318918) (lf 12416622745)) (node (lf 48934106603593) (lf 7379562415175108132908) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144045712696983758) (lf 1044913185854963720) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 7158066364012550996100) (lf 113643749955258445145505848) (lf 108857557303304) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 3441023) (lf 81369766690836) (lf 99517145063557)) (node (lf 17114341567) (lf 9371846792941266337816) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612375) (lf 9150548940839411433544) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403094675) (lf 141304358887647) (lf 1153002877057400844) (lf 10403094675)) (node (lf 130304812884133) (lf 1116999920575774750) (lf 9445723845626832846880) (lf 130304812884133)) (node (lf 40136939708425) (lf 9371783744745506291740) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099005867797004452) (lf 16576610312) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 85232590831888008332066826) (lf 3326229) (lf 5369266188) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337364) (lf 1026919680415924276) (lf 990888681219326000) (lf 93091568025198314593337364)) (node (lf 7449862223) (lf 1134993975838375966) (lf 7449862223) (lf 7449862223)) (node (lf 16846266603) (lf 135805658841156) (lf 16846266603) (lf 16846266603))) (node (node (lf 122606352326807) (lf 3178833) (lf 6493992582353198022670) (lf 122606352326807)) (node (lf 855787295844221082) (lf 116561319690324) (lf 1071984262045827152) (lf 855787295844221082)) (node (lf 66526963769369) (lf 9150611975841031946284) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926084186193) (lf 720660604922314760) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 11208351879) (lf 16980599003) (lf 129749620555784) (lf 11208351879)) (node (lf 6912598055) (lf 1035935126880305176) (lf 8117288053041151606810) (lf 6912598055)) (node (lf 106115691421857) (lf 9371657643955939688476) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690018385) (lf 1135017065582559304) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 117108525670547) (lf 70927023808625) (lf 10737680396) (lf 117108525670547)) (node (lf 131403384938639) (lf 1026913083346157608) (lf 90165859713060) (lf 131403384938639)) (node (lf 57730333745161) (lf 9150539909450900865052) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076843046387410583718) (lf 98418102239244) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 51129505521691) (lf 3408169) (lf 120952453726220) (lf 51129505521691)) (node (lf 516135) (lf 1026927929907249210) (lf 8560181066288524214332) (lf 516135)) (node (lf 14698602707) (lf 7822320299542938452008) (lf 14698602707) (lf 14698602707)) (node (lf 110016824881924623630434348) (lf 1112516666208354398) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 35736342749213) (lf 3162463) (lf 7305757407988951777294) (lf 35736342749213)) (node (lf 35738221977645) (lf 1035951072684589152) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846119067) (lf 8265042163909842763828) (lf 16846119067) (lf 16846119067)) (node (lf 2007267) (lf 990879885126008840) (lf 2007267) (lf 2007267)))) (node (node (node (lf 81000834017453136196747268) (lf 114852675792889672121417788) (lf 1153051255569743880) (lf 81000834017453136196747268)) (node (lf 89462576903014139050622984) (lf 864776899690758172) (lf 990876586591518746) (lf 89462576903014139050622984)) (node (lf 9445602264933595480224) (lf 7084324429206577840156) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025212065) (lf 1026943867859796064) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5838675991) (lf 116061638510494949099438144) (lf 990882084149297164) (lf 5838675991)) (node (lf 7583703087) (lf 954857688331354156) (lf 108864268189756) (lf 7583703087)) (node (lf 1679499) (lf 9371972895929856196636) (lf 1679499) (lf 1679499)) (node (lf 62129454227497) (lf 98416223518740) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 51131384569869) (lf 3408183) (lf 1153042459476590604) (lf 51131384569869)) (node (lf 2023591) (lf 105562445316160) (lf 1044956066809086020) (lf 2023591)) (node (lf 134154714497172) (lf 1026913081534218280) (lf 134154714497172) (lf 134154714497172)) (node (lf 69826572574827) (lf 120952453169160) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 106113677910173) (lf 3178861) (lf 1152999578523009038) (lf 106113677910173)) (node (lf 139100906021045) (lf 1135032463510175844) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890928845) (lf 9150539925943575281722) (lf 123709890928845) (lf 123709890928845)) (node (lf 8121131093) (lf 12616957960) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 1335429) (lf 974951) (lf 990895278289027080) (lf 1335429)) (node (lf 55528894308389) (lf 3473785) (lf 792714902841458708) (lf 55528894308389)) (node (lf 1564735) (lf 1144052853146370172) (lf 1564735) (lf 1564735)) (node (lf 52232909938719) (lf 1116998268758130752) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 3288440841) (lf 9445872513900345000124) (lf 738671705165299724) (lf 3288440841)) (node (lf 26941055082509) (lf 878294296917508126) (lf 8560136014899087638560) (lf 26941055082509)) (node (lf 127007083520135) (lf 7379508363183486566428) (lf 127007083520135) (lf 127007083520135)) (node (lf 107598678076773038304280644) (lf 135799215603720) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 84628054252196339615170568) (lf 3383707) (lf 990888681219162124) (lf 84628054252196339615170568)) (node (lf 105564995944616) (lf 1026927929101942830) (lf 17180917840) (lf 105564995944616)) (node (lf 6241755149) (lf 9371720695450234617886) (lf 6241755149) (lf 6241755149)) (node (lf 1117020816129425608) (lf 98418102501424) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 18144022454287) (lf 3293509) (lf 6936669404126758780942) (lf 18144022454287)) (node (lf 16711688377) (lf 1117002671837872200) (lf 129749620555856) (lf 16711688377)) (node (lf 66526963769431) (lf 900814490990870572) (lf 66526963769431) (lf 66526963769431)) (node (lf 1144045712428351662) (lf 693635708220506120) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 2483101701) (lf 1153058410315284712) (lf 1062958370958917640) (lf 2483101701)) (node (lf 125906229502117) (lf 878287699444989976) (lf 1062930883168305172) (lf 125906229502117)) (node (lf 12819226783) (lf 8265105198911463276568) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 1008916275210747976) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 14161240211) (lf 140204578824383) (lf 792718200033984524) (lf 14161240211)) (node (lf 129754989985965) (lf 878296496611885096) (lf 11006509092) (lf 129754989985965)) (node (lf 57730333745223) (lf 7822320292945868685340) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616135) (lf 135805524606984) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 120407194837147) (lf 3490073) (lf 127550328700940) (lf 120407194837147)) (node (lf 101716973625493) (lf 1116999922052169780) (lf 8560181059691454447664) (lf 101716973625493)) (node (lf 16040845519) (lf 7379472340983537303592) (lf 16040845519) (lf 16040845519)) (node (lf 1941613) (lf 120958292295760) (lf 1941613) (lf 1941613))) (node (node (lf 105014032031887) (lf 3293521) (lf 8707601871202370748430) (lf 105014032031887)) (node (lf 1126004372998078618) (lf 1135023667417153620) (lf 1153052355081388112) (lf 1126004372998078618)) (node (lf 6241869851) (lf 1144008871808729132) (lf 6241869851) (lf 6241869851)) (node (lf 62129454063665) (lf 84666958954504) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 891803995751956615) (lf 17114816699) (lf 1044956066809085960) (lf 891803995751956615)) (node (lf 15503532199) (lf 1144021517937393688) (lf 140747824168986) (lf 15503532199)) (node (lf 106115557171377) (lf 7379454319987958022172) (lf 106115557171377) (lf 106115557171377)) (node (lf 70925010329633) (lf 8265105231896812109908) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 99516071190661) (lf 70927023743041) (lf 87966836064268) (lf 99516071190661)) (node (lf 1071953480082833550) (lf 92368305782824) (lf 1071946878650286116) (lf 1071953480082833550)) (node (lf 15570903238) (lf 963856089681149980) (lf 15570903238) (lf 15570903238)) (node (lf 62129454243941) (lf 135802974158860) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 33537051025421) (lf 3457325) (lf 130849266335756) (lf 33537051025421)) (node (lf 1515699) (lf 1135009370007896122) (lf 108857020432452) (lf 1515699)) (node (lf 1744981) (lf 900812291967615016) (lf 1744981) (lf 1744981)) (node (lf 139104127590605) (lf 78066265194504) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6509830175) (lf 3440993) (lf 9445579720543152078862) (lf 6509830175)) (node (lf 68723839311917) (lf 1117015865977405536) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057749) (lf 9298167918430513791028) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023651) (lf 11006148616) (lf 2023651) (lf 2023651)))) (node (node (node (lf 113811198697607) (lf 141304224768189) (lf 738668406630367244) (lf 113811198697607)) (node (lf 89464347826477860678582280) (lf 954848892238331932) (lf 1153006175592775706) (lf 89464347826477860678582280)) (node (lf 581699) (lf 8412490002516081475612) (lf 581699) (lf 581699)) (node (lf 123709958095008) (lf 1117015860944175200) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10268893319) (lf 141304358969569) (lf 11811553292) (lf 10268893319)) (node (lf 4362477613) (lf 1008913530458210348) (lf 127555966140476) (lf 4362477613)) (node (lf 1695883) (lf 9371981903129110954012) (lf 1695883) (lf 1695883)) (node (lf 66528037642313) (lf 98416626106394) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 85837127663781805736230924) (lf 3522871) (lf 1153043558988234764) (lf 85837127663781805736230924)) (node (lf 4362543157) (lf 1135012668542779456) (lf 1153049056546455620) (lf 4362543157)) (node (lf 52232775721031) (lf 1116985074618597416) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438324327) (lf 130849265778696) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 123708011454623) (lf 3162479) (lf 9445723835731228196878) (lf 123708011454623)) (node (lf 106115557138605) (lf 126456924340326) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709890863261) (lf 9298167921729048674362) (lf 123709890863261) (lf 123709890863261)) (node (lf 8389566517) (lf 720904) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1335431) (lf 2023655) (lf 5369266184) (lf 1335431)) (node (lf 99517145063587) (lf 3219847) (lf 7305757411287486660628) (lf 99517145063587)) (node (lf 8523358271) (lf 7379472332187444281368) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424664121374) (lf 9372062987713613070400) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 5436219405) (lf 2089087) (lf 891794094777597964) (lf 5436219405)) (node (lf 59926672416781) (lf 878307491057238046) (lf 990879885126402080) (lf 59926672416781)) (node (lf 7896134315035445444742) (lf 7084387479601361141788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497681061) (lf 1466376) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 101715631349909) (lf 3260685) (lf 103358656905228) (lf 101715631349909)) (node (lf 1532083) (lf 1135014320159031342) (lf 122060555403356) (lf 1532083)) (node (lf 1695823) (lf 900806794409476126) (lf 1695823) (lf 1695823)) (node (lf 1117020816129196200) (lf 135802303053884) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 86440483642843358226989070) (lf 3227975) (lf 8707556835206096961550) (lf 86440483642843358226989070)) (node (lf 9150449853405299277976) (lf 1144024264971190339) (lf 1044956066809086032) (lf 9150449853405299277976)) (node (lf 66526426882073) (lf 9298113870836938735660) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129856946257) (lf 81369229328392) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4630618117) (lf 1153058410315186360) (lf 122052099571720) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 878304192119652376) (lf 8560280123490093989908) (lf 8412526040113757855906)) (node (lf 1581121) (lf 6198817663272125448220) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 8486529204579442917448) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 46731190542357) (lf 9445881521099733975230) (lf 84668301131788) (lf 46731190542357)) (node (lf 11142328850567662002214) (lf 878307491728326696) (lf 130852890460196) (lf 11142328850567662002214)) (node (lf 57729796874309) (lf 8486403079600620503068) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643271) (lf 135799215603724) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 8043492070650799079562) (lf 3326235) (lf 108857557303308) (lf 8043492070650799079562)) (node (lf 6936804533563976614036) (lf 900822189384204346) (lf 1071953475720052784) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 6862972514117985091624) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930661) (lf 140749501890640) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7010483411371519295630) (lf 3490135) (lf 9530179598) (lf 7010483411371519295630)) (node (lf 35738222026781) (lf 1026938375871692886) (lf 1153043558988234840) (lf 35738222026781)) (node (lf 14967087323) (lf 7084387492795500675124) (lf 14967087323) (lf 14967087323)) (node (lf 111225898279995991730552880) (lf 990876586591076360) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 40134926082057) (lf 2072701) (lf 1044957166320730120) (lf 40134926082057)) (node (lf 15503581351) (lf 878294296783290396) (lf 7305757414586021543962) (lf 15503581351)) (node (lf 141300197728417) (lf 8486258964412544385052) (lf 141300197728417) (lf 141300197728417)) (node (lf 53332555735073) (lf 9298167936022699835476) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 6641530511650192507012) (lf 70926889590849) (lf 1062937480237678604) (lf 6641530511650192507012)) (node (lf 26941189365801) (lf 1135014319756378152) (lf 103365904662576) (lf 26941189365801)) (node (lf 876621) (lf 1008892085954936860) (lf 876621) (lf 876621)) (node (lf 66528037642343) (lf 135804450734092) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 33537319477269) (lf 3522863) (lf 127550328864780) (lf 33537319477269)) (node (lf 2023609) (lf 900827140743299136) (lf 122052099571780) (lf 2023609)) (node (lf 48933972254741) (lf 8265096200508301541416) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135037413930598604) (lf 90162369495048) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 4362346525) (lf 3391845) (lf 1062927584633323534) (lf 4362346525)) (node (lf 68723570810909) (lf 1144037463741677664) (lf 68723570810909) (lf 68723570810909)) (node (lf 105181121531399715726983244) (lf 8265042167208377647162) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056371) (lf 90165322481672) (lf 2056371) (lf 2056371)))) (node (node (node (lf 927837191354310794) (lf 141304224719085) (lf 78069889089548) (lf 927837191354310794)) (node (lf 128104984289447) (lf 1008913529384468508) (lf 8707854079378573721626) (lf 128104984289447)) (node (lf 55531042054213) (lf 9297933718055750565916) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 9372063005305799114848) (lf 6913040483) (lf 6913040483))) (node (node (lf 10671546503) (lf 141304224751809) (lf 655372) (lf 10671546503)) (node (lf 62126769446953) (lf 1116987274916986924) (lf 13288128580) (lf 62126769446953)) (node (lf 1794187) (lf 9298275991627431346204) (lf 1794187) (lf 1794187)) (node (lf 108807456308923179341512744) (lf 1112479278651703328) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 103914386186389) (lf 3522875) (lf 1071986461069115404) (lf 103914386186389)) (node (lf 4362543145) (lf 954873081494143048) (lf 1062958370958999622) (lf 4362543145)) (node (lf 118211661586583) (lf 7379508371979579588652) (lf 118211661586583) (lf 118211661586583)) (node (lf 110621361578709332567638062) (lf 738668406630367240) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 123708011454617) (lf 3309935) (lf 693635711844433940) (lf 123708011454617)) (node (lf 139101174472877) (lf 1144040762276560998) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976811344076) (lf 9150620990736868098106) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980582645) (lf 15838576648) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 1597579) (lf 113643749955258445950943320) (lf 129749620391944) (lf 1597579)) (node (lf 125906229436579) (lf 3441021) (lf 81369766592532) (lf 125906229436579)) (node (lf 8523341871) (lf 7896107267041817853976) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862871) (lf 9150539933640156676168) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 5436219425) (lf 115457138711704186634616894) (lf 999880487445102604) (lf 5436219425)) (node (lf 11068316686594672459788) (lf 1026907585788018718) (lf 1071944679627030560) (lf 11068316686594672459788)) (node (lf 1646665) (lf 8412553052910864777244) (lf 1646665) (lf 1646665)) (node (lf 134706081079461) (lf 135802302988296) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 101165338640532) (lf 3408145) (lf 1044938474622779404) (lf 101165338640532)) (node (lf 33538930286613) (lf 900827139937992756) (lf 8560136023695180660784) (lf 33538930286613)) (node (lf 5436465167) (lf 9298113863140357341214) (lf 5436465167) (lf 5436465167)) (node (lf 7449960547) (lf 1112519962461585468) (lf 7449960547) (lf 7449960547))) (node (node (lf 88521357615247) (lf 3195211) (lf 720654011073822734) (lf 88521357615247)) (node (lf 94905178124558541550665754) (lf 1008922877850550356) (lf 1062971565098647632) (lf 94905178124558541550665754)) (node (lf 48933972287513) (lf 9298167914032467279916) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926084202577) (lf 1044916484389896200) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 1105927) (lf 8389615675) (lf 140746078945288) (lf 1105927)) (node (lf 8412526040113757855876) (lf 954870333587488792) (lf 9445777882225291624468) (lf 8412526040113757855876)) (node (lf 96718788228421268288176160) (lf 8412426952121298173980) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 53332690051161) (lf 1035937872975020104) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 83418980840616371454885892) (lf 70927023841401) (lf 1062934181702746124) (lf 83418980840616371454885892)) (node (lf 131403519221927) (lf 954870334661230632) (lf 8117360116132747804708) (lf 131403519221927)) (node (lf 57729259970569) (lf 9371846795140289593372) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526599) (lf 135800692178956) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1286173) (lf 3359007) (lf 1062958370958917644) (lf 1286173)) (node (lf 9002857884217955877012) (lf 963877535123947578) (lf 891816085010546748) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 837761897184313384) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429613) (lf 135805256138840) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 8191210140627843072142) (lf 3195229) (lf 792711605111881742) (lf 8191210140627843072142)) (node (lf 68723570860085) (lf 1135024766928781398) (lf 8781713156148537688168) (lf 68723570860085)) (node (lf 14967070931) (lf 9297996781644673400884) (lf 14967070931) (lf 14967070931)) (node (lf 1007715) (lf 1071941381091704840) (lf 1007715) (lf 1007715)))) (node (node (node (lf 221195) (lf 70926889361469) (lf 1062977062656868360) (lf 221195)) (node (lf 26940786647049) (lf 878297595318222876) (lf 8707709964190497603610) (lf 26940786647049)) (node (lf 141300197630113) (lf 9371702679952213475356) (lf 141300197630113) (lf 141300197630113)) (node (lf 106390194929471084095537184) (lf 9150593984532266614870) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 7822230220957683957892) (lf 70926621089889) (lf 792723697592205324) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 837764098019508268) (lf 11811881008) (lf 35737416622121)) (node (lf 1695949) (lf 8486529180390187106332) (lf 1695949) (lf 1695949)) (node (lf 66527500754985) (lf 135805658841100) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 51131384602653) (lf 3473717) (lf 999920069864292364) (lf 51131384602653)) (node (lf 1564839) (lf 1008913531800387648) (lf 140746078945348) (lf 1564839)) (node (lf 134705007206549) (lf 9150548923247225389096) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298226494919463764140) (lf 4563501064) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6509830169) (lf 3408231) (lf 78071231807502) (lf 6509830169)) (node (lf 106115557187741) (lf 125357412712548) (lf 106115557187741) (lf 106115557187741)) (node (lf 105181121517887267174711324) (lf 8265096210403906191418) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9224480056518695862450) (lf 1062939679260966920) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 3288457229) (lf 141304224653501) (lf 990869989521211404) (lf 3288457229)) (node (lf 128105521225897) (lf 85771236016156) (lf 96767761055776) (lf 128105521225897)) (node (lf 97926681115941660810297348) (lf 8264925057125391384604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8634112179769926238370) (lf 9298276031209849946212) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1253401) (lf 1157564759124410560) (lf 15570108428) (lf 1253401)) (node (lf 106114751783085) (lf 1144021519279570988) (lf 13288210502) (lf 106114751783085)) (node (lf 5436448837) (lf 8264898036627138740254) (lf 5436448837) (lf 5436448837)) (node (lf 128108608659625) (lf 12013928496) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 121508719763613) (lf 3440961) (lf 6936642382528994508814) (lf 121508719763613)) (node (lf 8120639529) (lf 1008916280780783688) (lf 1044943972181147718) (lf 8120639529)) (node (lf 1108003719927611542) (lf 7822257251347178405932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140203773485231) (lf 891790796242665480) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1008911880453079192) (lf 3359091) (lf 720657309608706068) (lf 1008911880453079192)) (node (lf 139100905971869) (lf 138551552344176) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298154428528259072156) (lf 7822320312737077985344) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980549861) (lf 891809487940616200) (lf 16980549861) (lf 16980549861)))))) (node (node (node (node (node (lf 1106053) (lf 16443416757) (lf 103358656905224) (lf 1106053)) (node (lf 1351717) (lf 3408249) (lf 8707601874500905631764) (lf 1351717)) (node (lf 9298023808194401632412) (lf 1135043458626453624) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690001951) (lf 9150593972437638709312) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 5436088335) (lf 139104127525053) (lf 1152999578522468364) (lf 5436088335)) (node (lf 1044936280432255140) (lf 1135014318951071772) (lf 130852622024736) (lf 1044936280432255140)) (node (lf 98530627489893313900199942) (lf 9371729701549977747484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 9372081032898448162936) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 84626873552489231146975240) (lf 3318163) (lf 891809487940616204) (lf 84626873552489231146975240)) (node (lf 97318457409704) (lf 963877534318641198) (lf 15570108496) (lf 97318457409704)) (node (lf 7315497029) (lf 8264916051025648255006) (lf 7315497029) (lf 7315497029)) (node (lf 136904835899561) (lf 16577790056) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 990895282651873428) (lf 3195205) (lf 9445399576558056931342) (lf 990895282651873428)) (node (lf 16711622837) (lf 109960491827272) (lf 120952453791824) (lf 16711622837)) (node (lf 66526426882133) (lf 9298023798844391161900) (lf 66526426882133) (lf 66526426882133)) (node (lf 1144045712696983726) (lf 1062927584632881160) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1089541) (lf 141303956283625) (lf 990900775847247880) (lf 1089541)) (node (lf 125906229469349) (lf 3473791) (lf 990873288056635412) (lf 125906229469349)) (node (lf 12819325103) (lf 7896161310237346398232) (lf 12819325103) (lf 12819325103)) (node (lf 122610245099679) (lf 9371909869724328706120) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 14161191059) (lf 141304358887615) (lf 720660604922314764) (lf 14161191059)) (node (lf 103365905588388) (lf 1135014319085289502) (lf 9445732852826087604256) (lf 103365905588388)) (node (lf 48933703852103) (lf 7379562406379015110684) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008066820260004) (lf 135804450734088) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 85232590957988797898440714) (lf 3375385) (lf 5906137100) (lf 85232590957988797898440714)) (node (lf 93091568007182266614972436) (lf 1026927929504596020) (lf 1071953475719954480) (lf 93091568007182266614972436)) (node (lf 14966972615) (lf 1144001175227334686) (lf 14966972615) (lf 14966972615)) (node (lf 16040943843) (lf 108863664291910) (lf 16040943843) (lf 16040943843))) (node (node (lf 105014166282383) (lf 3211601) (lf 738668408778031118) (lf 105014166282383)) (node (lf 1126004373065261234) (lf 1117009265149542484) (lf 1153049056546455632) (lf 1126004373065261234)) (node (lf 66526426767385) (lf 1035922479812231212) (lf 66526426767385) (lf 66526426767385)) (node (lf 62129722499121) (lf 10334978056) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13355835527) (lf 16980598971) (lf 130849266401288) (lf 13355835527)) (node (lf 11342766243) (lf 107212585173016) (lf 8560009910810986151962) (lf 11342766243)) (node (lf 106115691323553) (lf 6346436651858344083484) (lf 106115691323553) (lf 106115691323553)) (node (lf 70925010329689) (lf 1144024264971518024) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 117110136283283) (lf 70927023808609) (lf 792721498568917004) (lf 117110136283283)) (node (lf 131404458745999) (lf 1026927928699289640) (lf 990882084149657636) (lf 131404458745999)) (node (lf 15570903238) (lf 9298113862040845713436) (lf 15570903238) (lf 15570903238)) (node (lf 9076870068535266164902) (lf 96765009592332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944730714125) (lf 3424553) (lf 122052099571724) (lf 15944730714125)) (node (lf 516119) (lf 1035935129162006586) (lf 990895278289256508) (lf 516119)) (node (lf 14430134419) (lf 8265042157312772997160) (lf 14430134419) (lf 14430134419)) (node (lf 110016824868412175078228012) (lf 1112518865902731368) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2214846489) (lf 3211615) (lf 8117414147233648443406) (lf 2214846489)) (node (lf 35738221977629) (lf 123154631360608) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029675162) (lf 9298059832039456702516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007251) (lf 999887084514967560) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1171471) (lf 114852675792886373586534460) (lf 666610811518697484) (lf 1171471)) (node (lf 89464347826477860678582308) (lf 878307490923020316) (lf 999883785980477466) (lf 89464347826477860678582308)) (node (lf 9445602264933327044768) (lf 7379472334386467536924) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345490593) (lf 9298185957018279116896) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 5838725143) (lf 141304359002361) (lf 999889283538255884) (lf 5838725143)) (node (lf 35737416605737) (lf 954870334929666092) (lf 12617121852) (lf 35737416605737)) (node (lf 1695939) (lf 1035913683719208988) (lf 1695939) (lf 1695939)) (node (lf 66527500738633) (lf 990890334245060628) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 85835946946058649289785356) (lf 3424567) (lf 1044957166320730124) (lf 85835946946058649289785356)) (node (lf 2023575) (lf 107215269527616) (lf 1153043558988234820) (lf 2023575)) (node (lf 1098999269653364884) (lf 9150611973642008690728) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826572574823) (lf 122052099014664) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 123705863954589) (lf 3195245) (lf 990869989521817614) (lf 123705863954589)) (node (lf 103916399599773) (lf 1144039659006836836) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103322218709) (lf 9298113878533520130106) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131061) (lf 557064) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 1597573) (lf 974935) (lf 999902477677985800) (lf 1597573)) (node (lf 55528894341157) (lf 3506553) (lf 792714904183635988) (lf 55528894341157)) (node (lf 4362592315) (lf 1144052856904466556) (lf 4362592315) (lf 4362592315)) (node (lf 69825364418591) (lf 1135012667536048192) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 5435924489) (lf 9445872513899808129212) (lf 9932275724) (lf 5435924489)) (node (lf 59926672416805) (lf 878300893987373086) (lf 87966299488288) (lf 59926672416805)) (node (lf 127008023109831) (lf 810733702350274588) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280612) (lf 135800021008392) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 84628054252200188107210760) (lf 3326217) (lf 999895880608120844) (lf 84628054252200188107210760)) (node (lf 434227) (lf 1035935128356700206) (lf 14898937944) (lf 434227)) (node (lf 7315496973) (lf 8264979101420431556638) (lf 7315496973) (lf 7315496973)) (node (lf 1117020816129425576) (lf 135801497845808) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 17044242358287) (lf 3342661) (lf 693632413309550606) (lf 17044242358287)) (node (lf 12416524441) (lf 1135017070347386952) (lf 130849266401360) (lf 12416524441)) (node (lf 53332287348761) (lf 9150485875051465343020) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372022478413690945710) (lf 9932275720) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 4630585349) (lf 9445854497302812360888) (lf 1071965570347876360) (lf 4630585349)) (node (lf 125905692565637) (lf 878294296514854936) (lf 1071938082557263892) (lf 125905692565637)) (node (lf 17114325167) (lf 9150548914451132366872) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194702) (lf 9150593976835685220424) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 7748434236364146507923) (lf 140203773386943) (lf 846761396367736844) (lf 7748434236364146507923)) (node (lf 129754989961380) (lf 878297596123529256) (lf 120957285662756) (lf 129754989961380)) (node (lf 48933166964745) (lf 7896107269240841109532) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798886) (lf 135805658841096) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 102814874558611) (lf 3522841) (lf 129749620391948) (lf 102814874558611)) (node (lf 103915996881045) (lf 1135014320561684532) (lf 990888681219424304) (lf 103915996881045)) (node (lf 14966972559) (lf 8486276985408123666472) (lf 14966972559) (lf 14966972559)) (node (lf 62129722712165) (lf 127555362160720) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 122606218076303) (lf 3342673) (lf 96766553096206) (lf 122606218076303)) (node (lf 1548349) (lf 1144030866671910996) (lf 999920069864292440) (lf 1548349)) (node (lf 6376087635) (lf 8265042160611307880494) (lf 6376087635) (lf 6376087635)) (node (lf 70926083956785) (lf 891797393312530440) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 2751668233) (lf 16846250171) (lf 1062970465587003400) (lf 2751668233)) (node (lf 11745419427) (lf 711654512359882780) (lf 792718202181648410) (lf 11745419427)) (node (lf 106115557171361) (lf 7822176177757792567324) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332555800657) (lf 9150548947436481200212) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 117110136316053) (lf 70927023611969) (lf 990879885126008844) (lf 117110136316053)) (node (lf 1071961176731410574) (lf 107213658914856) (lf 1153011673150914596) (lf 1071961176731410574)) (node (lf 15570903238) (lf 9371909845535072895004) (lf 15570903238) (lf 15570903238)) (node (lf 66527500755045) (lf 12013142028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 51129237069837) (lf 3359023) (lf 140746078945292) (lf 51129237069837)) (node (lf 1564857) (lf 1135014320964337722) (lf 1044943972181000260) (lf 1564857)) (node (lf 48933972369477) (lf 9150485872852442087464) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104127590573) (lf 81365202731016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 53330676293663) (lf 3490145) (lf 78070694838286) (lf 53330676293663)) (node (lf 68723839311901) (lf 1135030260728823904) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767837) (lf 1144013269855240244) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023603) (lf 792723697592205320) (lf 2023603) (lf 2023603)))) (node (node (node (lf 783713206178758790) (lf 139105067180253) (lf 9529573388) (lf 783713206178758790)) (node (lf 89464347826477860678565896) (lf 954870333855924252) (lf 990876586591584282) (lf 89464347826477860678565896)) (node (lf 1630403) (lf 8486276978811053899804) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 1135030259722092640) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14429659287) (lf 141304358969537) (lf 12616957964) (lf 14429659287)) (node (lf 62126769446957) (lf 1026915282369413164) (lf 129754989428796) (lf 62126769446957)) (node (lf 1794243) (lf 1116978477548830748) (lf 1794243) (lf 1794243)) (node (lf 66528037642281) (lf 135800021450778) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 88521223397525) (lf 3359035) (lf 1062977062656868364) (lf 88521223397525)) (node (lf 3825639465) (lf 1135014321366990912) (lf 108857557385286) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 1144006672785473576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438291503) (lf 140746078388232) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 106113677893785) (lf 3211631) (lf 8707908115977032499214) (lf 106113677893785)) (node (lf 106115557138589) (lf 1117019160754192486) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103322218653) (lf 1026922977138868282) (lf 139103322218653) (lf 139103322218653)) (node (lf 7852564565) (lf 14764703752) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1597575) (lf 2023639) (lf 5906137096) (lf 1597575)) (node (lf 125905424130211) (lf 3375485) (lf 8117414150532183326740) (lf 125905424130211)) (node (lf 4228341807) (lf 7379508360984463310872) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424395685918) (lf 9372081002112122585152) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 3288604681) (lf 70927023726687) (lf 81369229328396) (lf 3288604681)) (node (lf 33538124849165) (lf 954870333990141982) (lf 999887084515360800) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 7379535384781250838556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134706081112293) (lf 2023432) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 828750302635278484) (lf 3293453) (lf 891816085010481164) (lf 828750302635278484)) (node (lf 1466531) (lf 1144021519413788718) (lf 130856648556636) (lf 1466531)) (node (lf 5436465223) (lf 9371846796239801221150) (lf 5436465223) (lf 5436465223)) (node (lf 1117020815994978472) (lf 990895284127760444) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 86441664369572614550798350) (lf 3260743) (lf 87970459942926) (lf 86441664369572614550798350)) (node (lf 34638710399003) (lf 1144024269602144328) (lf 1071977664975962192) (lf 34638710399003)) (node (lf 53332287332425) (lf 8265105209906579554348) (lf 53332287332425) (lf 53332287332425)) (node (lf 62129856946225) (lf 81369766199304) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4630683653) (lf 2056315) (lf 127550328799240) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 878307490654584856) (lf 8707854076080038838292) (lf 8412490009117514285188)) (node (lf 96716463925156082222497824) (lf 6346391615862070296604) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9371954918370892693662) (lf 1026930673720262728) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 46732801155093) (lf 9445881518900173848766) (lf 990876586591076364) (lf 46732801155093)) (node (lf 11142328850567662002190) (lf 900812293779554344) (lf 792723698934480932) (lf 11142328850567662002190)) (node (lf 44535120437257) (lf 900805694897848348) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777095) (lf 98416625664012) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 8043618172539944263818) (lf 3391773) (lf 990900775847247884) (lf 8043618172539944263818)) (node (lf 9002857885867424759972) (lf 900827140340645946) (lf 990888681219489840) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 7822257249148155150376) (lf 7583965257) (lf 7583965257)) (node (lf 62129722662989) (lf 140754065293392) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 8191075032088930599054) (lf 3211609) (lf 129751902421006) (lf 8191075032088930599054)) (node (lf 68723839311931) (lf 117660831318102) (lf 1153049056546455640) (lf 68723839311931)) (node (lf 14832853203) (lf 7379535397975390371892) (lf 14832853203) (lf 14832853203)) (node (lf 111225898279994892218925104) (lf 999883785980035080) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 79791760605869319544422404) (lf 70926889607277) (lf 1062971565098647560) (lf 79791760605869319544422404)) (node (lf 15503515783) (lf 774704907143184412) (lf 846761398247063578) (lf 15503515783)) (node (lf 106115288670369) (lf 756690506821730332) (lf 106115288670369) (lf 106115288670369)) (node (lf 70925010313249) (lf 9298185950421209350228) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 7822122132367603810436) (lf 70926889525345) (lf 1071944679626637324) (lf 7822122132367603810436)) (node (lf 35737416622125) (lf 1144021519011135528) (lf 11811717168) (lf 35737416622125)) (node (lf 876623) (lf 9150593952646429409308) (lf 876623) (lf 876623)) (node (lf 62129454243913) (lf 135804584968204) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 51129505521685) (lf 3375413) (lf 129749620555788) (lf 51129505521685)) (node (lf 1564851) (lf 954870336271843392) (lf 127550328799300) (lf 1564851)) (node (lf 51132995510293) (lf 9150539916047970631720) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135037413930598572) (lf 98312) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6509830173) (lf 3424613) (lf 1071934784022282254) (lf 6509830173)) (node (lf 68723570745373) (lf 1035953267949748324) (lf 68723570745373) (lf 68723570745373)) (node (lf 105180088500219139439820828) (lf 900822187572265018) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1859795) (lf 90165859352584) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7600842271574514024582) (lf 141304224719069) (lf 891790796242665484) (lf 7600842271574514024582)) (node (lf 101716705222821) (lf 1026906486276390940) (lf 9445723842328297963546) (lf 101716705222821)) (node (lf 97926681115943860034904130) (lf 9371720694350722990108) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15504023779) (lf 1035953266137808996) (lf 15504023779) (lf 15504023779))) (node (node (lf 14429708439) (lf 141304224555201) (lf 720908) (lf 14429708439)) (node (lf 7583703081) (lf 1116999921515298860) (lf 655428) (lf 7583703081)) (node (lf 1925259) (lf 9372062967922403770396) (lf 1925259) (lf 1925259)) (node (lf 108807751488355205353373736) (lf 135800424103968) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 121508719730843) (lf 3350935) (lf 1153051255569743884) (lf 121508719730843)) (node (lf 4362543129) (lf 954873085252239432) (lf 1071965570347958342) (lf 4362543129)) (node (lf 122609976533143) (lf 9297969755648862617644) (lf 122609976533143) (lf 122609976533143)) (node (lf 110621361578709332299202606) (lf 9529573384) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 864779649745649816) (lf 3441009) (lf 8117261028144852451348) (lf 864779649745649816)) (node (lf 139101174472861) (lf 136348770959472) (lf 139101174472861) (lf 139101174472861)) (node (lf 8265136760400524181660) (lf 1116994970223247418) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16712114405) (lf 15972810760) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 1335443) (lf 113643749955258445950943288) (lf 130849266237448) (lf 1335443)) (node (lf 99517413531813) (lf 3539325) (lf 990873288056537108) (lf 99517413531813)) (node (lf 12953575611) (lf 8265042148516679974936) (lf 12953575611) (lf 12953575611)) (node (lf 123710025162911) (lf 9371900862525073948744) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 10035244966473235529736) (lf 115457138711701987074490430) (lf 1044916484389896204) (lf 10035244966473235529736)) (node (lf 103915728511141) (lf 1026927928028200990) (lf 1153009474127659040) (lf 103915728511141)) (node (lf 44535120453701) (lf 837755300114546716) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099008067021611234) (lf 135802974158856) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 101165808427158) (lf 3178773) (lf 1062952873400696844) (lf 101165808427158)) (node (lf 33538661720085) (lf 954870335466537012) (lf 891809487940780080) (lf 33538661720085)) (node (lf 6375989319) (lf 8412724190796216795166) (lf 6375989319) (lf 6375989319)) (node (lf 8255299691) (lf 12013142084) (lf 8255299691) (lf 8255299691))) (node (node (lf 105014166282395) (lf 3244363) (lf 720654011610693646) (lf 105014166282395)) (node (lf 105016045559963) (lf 1026937272601968724) (lf 1071978764487606352) (lf 105016045559963)) (node (lf 66526426865689) (lf 9371954890327439704108) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926084202545) (lf 1062930883167813640) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 4764803079) (lf 8523833403) (lf 120952453791752) (lf 4764803079)) (node (lf 1368103) (lf 963877532842246168) (lf 87971265249306) (lf 1368103)) (node (lf 96718788228421268019740704) (lf 711654510547943452) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 53332690051153) (lf 9150620998433449492552) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 83418980840616371656237060) (lf 70927023841393) (lf 1071941381091704844) (lf 83418980840616371656237060)) (node (lf 105015240155279) (lf 963877533915988008) (lf 8781442902787499622436) (lf 105015240155279)) (node (lf 57730333810761) (lf 8265096193911231774748) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143297191) (lf 1466380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 18143888236565) (lf 3440927) (lf 1071965570347876364) (lf 18143888236565)) (node (lf 516153) (lf 1008908580441292858) (lf 990895278289092668) (lf 516153)) (node (lf 14430150867) (lf 9150422822457658785832) (lf 14430150867) (lf 14430150867)) (node (lf 110016824881924623630630988) (lf 135805658841176) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 8191210140077751713934) (lf 3244381) (lf 792711605648752654) (lf 8191210140077751713934)) (node (lf 33539064438813) (lf 1144031966183538774) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846151899) (lf 8265006135112823734324) (lf 16846151899) (lf 16846151899)) (node (lf 111830139851395718072385586) (lf 10737680392) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1171595) (lf 68726792364093) (lf 1071984262045827080) (lf 1171595)) (node (lf 57727649128485) (lf 878300893853155356) (lf 84667764604954) (lf 57727649128485)) (node (lf 7121298999747529801888) (lf 6420241642551826022428) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 106390194929471083827036192) (lf 9298167937122211463254) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 7822230220957885309060) (lf 70926621089857) (lf 891802890870751244) (lf 7822230220957885309060)) (node (lf 3288719401) (lf 878307491996762156) (lf 120958090969136) (lf 3288719401)) (node (lf 1679555) (lf 1026906484464451612) (lf 1679555) (lf 1679555)) (node (lf 57731273269289) (lf 140754065293324) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 33537050976269) (lf 3506485) (lf 1044956066809085964) (lf 33537050976269)) (node (lf 1564823) (lf 1026926277485690944) (lf 120952453791812) (lf 1564823)) (node (lf 134155184283858) (lf 9150593959243499175976) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135037413527748780) (lf 108856348868616) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 53330676293657) (lf 3424615) (lf 990869989521752078) (lf 53330676293657)) (node (lf 139101174472891) (lf 1117018061242564708) (lf 139101174472891) (lf 139101174472891)) (node (lf 105181121531399715324264476) (lf 8412670162993851039802) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2007157) (lf 1071946878649925640) (lf 2007157) (lf 2007157)))) (node (node (node (lf 5435940877) (lf 141304224522429) (lf 999877188910170124) (lf 5435940877)) (node (lf 828759099802173604) (lf 107212853608476) (lf 103364830920736) (lf 828759099802173604)) (node (lf 97926681115943859833552900) (lf 8412499009715336232988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1117019159479058534) (lf 1876069) (lf 1876069))) (node (node (lf 48929945346057) (lf 9482770506747171569856) (lf 15838576652) (lf 48929945346057)) (node (lf 106114751783081) (lf 878300895061114926) (lf 130855172161606) (lf 106114751783081)) (node (lf 6241787981) (lf 9150341752166807830558) (lf 6241787981) (lf 6241787981)) (node (lf 136904835915977) (lf 1466448) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 121508719730837) (lf 3473729) (lf 666610815545278478) (lf 121508719730837)) (node (lf 8120639513) (lf 1026930675532202056) (lf 1153030364848652358) (lf 8120639513)) (node (lf 1108007568553853078) (lf 8264979109117012951084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140203773452495) (lf 78070694395912) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1008911880453062808) (lf 3473779) (lf 8117288049742616723476) (lf 1008911880453062808)) (node (lf 139100905906333) (lf 139646433361931) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976408625308) (lf 8265042170506912530496) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980549845) (lf 96762392346632) (lf 16980549845) (lf 16980549845)))))) (node (node (node (node (node (lf 1138821) (lf 991351) (lf 891816085010481160) (lf 1138821)) (node (lf 29140078370853) (lf 3424633) (lf 8781388850795878055956) (lf 29140078370853)) (node (lf 9298010295745849426076) (lf 1144050654123114616) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332689936415) (lf 9298167925027583557696) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 5436219407) (lf 9445872513900345131228) (lf 693635708220506124) (lf 5436219407)) (node (lf 1417261) (lf 1144000076588236828) (lf 792721500716531744) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 6862999529118679597084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64328745918533) (lf 12012584968) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 84628054144109948558278664) (lf 3514795) (lf 96762392346636) (lf 84628054144109948558278664)) (node (lf 105564995961004) (lf 1008913530592428078) (lf 15838576720) (lf 105564995961004)) (node (lf 5167947789) (lf 9150359766565317345310) (lf 5167947789) (lf 5167947789)) (node (lf 128108474212521) (lf 16577839214) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 990895282853224596) (lf 3227973) (lf 5903651735997144842254) (lf 990895282853224596)) (node (lf 12953526441) (lf 109964249923656) (lf 122052099637328) (lf 12953526441)) (node (lf 48934106603545) (lf 7822320301741961707564) (lf 48934106603545) (lf 48934106603545)) (node (lf 1076488969238724782) (lf 1071934784021839880) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 872488965) (lf 136905641238713) (lf 999907975236206600) (lf 872488965)) (node (lf 125905424130181) (lf 3539327) (lf 999880487445594132) (lf 125905424130181)) (node (lf 12819325087) (lf 8265096191712208519192) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612319) (lf 8412724213885960978504) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 10403111059) (lf 141304358756543) (lf 738675003700232204) (lf 10403111059)) (node (lf 1062952877965025444) (lf 1144001176099864606) (lf 96768029491236) (lf 1062952877965025444)) (node (lf 57729796874311) (lf 864776897878818844) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008067021611172) (lf 135804584968200) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 87421711769747) (lf 3408153) (lf 120952453627916) (lf 87421711769747)) (node (lf 103916265447589) (lf 1035935128759353396) (lf 891809488611885104) (lf 103916265447589)) (node (lf 16040714439) (lf 9298275992726942973982) (lf 16040714439) (lf 16040714439)) (node (lf 16846282987) (lf 135802974240838) (lf 16846282987) (lf 16846282987))) (node (node (lf 122606352326799) (lf 3244369) (lf 738668409583337486) (lf 122606352326799)) (node (lf 9224227824150620029082) (lf 1117009268907638868) (lf 1071986461069115472) (lf 9224227824150620029082)) (node (lf 103971162662587912732344344) (lf 9150620983040286703660) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 70926084153425) (lf 792718200033984520) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 13355901063) (lf 17114816747) (lf 140746079010824) (lf 13355901063)) (node (lf 11745435815) (lf 1116999920173121560) (lf 738675006653104154) (lf 11745435815)) (node (lf 141300197744817) (lf 6420223628153316507676) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010329681) (lf 9372062992111659581512) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 99516339658901) (lf 70927023808577) (lf 846764694902669324) (lf 99516339658901)) (node (lf 855780697969049742) (lf 1035920282600914984) (lf 999889283538616356) (lf 855780697969049742)) (node (lf 1646790) (lf 9371900838335818137628) (lf 1646790) (lf 1646790)) (node (lf 9076870067985174806694) (lf 135801497583628) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 33537051025429) (lf 3457321) (lf 127550328799244) (lf 33537051025429)) (node (lf 319511) (lf 107214866874426) (lf 8560280145480326545468) (lf 319511)) (node (lf 14698569875) (lf 8412616109902717845544) (lf 14698569875) (lf 14698569875)) (node (lf 110016824881924623227781164) (lf 1112519965414375528) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 35736342749209) (lf 3277151) (lf 8560136005003482988558) (lf 35736342749209)) (node (lf 68723839311925) (lf 123158389456992) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810525) (lf 9371846808334429126708) (lf 1810525) (lf 1810525)) (node (lf 2007219) (lf 1044923081459761160) (lf 2007219) (lf 2007219)))) (node (node (node (lf 3154370575) (lf 141304224768237) (lf 693632409685573644) (lf 3154370575)) (node (lf 89464347790445215167578120) (lf 900805696709787676) (lf 1044919782925271066) (lf 89464347790445215167578120)) (node (lf 9445602263833815416992) (lf 7822194192156302082076) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345474209) (lf 1035951067114553440) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10268893331) (lf 141304359002337) (lf 1044925280483049484) (lf 10268893331)) (node (lf 3288703017) (lf 963877534184423468) (lf 12617187388) (lf 3288703017)) (node (lf 1794255) (lf 9150620974244193681436) (lf 1794255) (lf 1794255)) (node (lf 66527500738601) (lf 1112485875318915098) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 85837127663781805736280084) (lf 3473719) (lf 1062971565098647564) (lf 85837127663781805736280084)) (node (lf 9076653869361316282518) (lf 1116998270033264704) (lf 1062977062656868420) (lf 9076653869361316282518)) (node (lf 134155184283796) (lf 1035920280788975656) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129856897071) (lf 127550328242184) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 106113677910169) (lf 3244397) (lf 1152999578523074574) (lf 106113677910169)) (node (lf 139100906021037) (lf 1144039662764933220) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890928797) (lf 963872582355566650) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566565) (lf 13288128520) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 1138823) (lf 2040055) (lf 1044938474622779400) (lf 1138823)) (node (lf 55528357404677) (lf 3539321) (lf 8117360107336654782484) (lf 55528357404677)) (node (lf 4362592303) (lf 7379400274593406222360) (lf 4362592303) (lf 4362592303)) (node (lf 105785658228184424664186958) (lf 1144019866925006912) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 3288604685) (lf 9335178535360133824700) (lf 792714901499052044) (lf 3288604685)) (node (lf 33538393350157) (lf 837756401438113822) (lf 891800692518862880) (lf 33538393350157)) (node (lf 127008023044231) (lf 9150395794262824747036) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307766132963) (lf 98417296834568) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 84628054252200188107194376) (lf 3178765) (lf 1044931877552914444) (lf 84628054252200188107194376)) (node (lf 483379) (lf 107214061568046) (lf 15972810840) (lf 483379)) (node (lf 15906611405) (lf 837756399626174494) (lf 15906611405) (lf 15906611405)) (node (lf 1049465172316979368) (lf 1112511165563125808) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 52228882915351) (lf 3162439) (lf 8117261024846317568014) (lf 52228882915351)) (node (lf 16711622825) (lf 1144024264971190283) (lf 140746079010896) (lf 16711622825)) (node (lf 66526426882121) (lf 9371846803936382615596) (lf 66526426882121) (lf 66526426882121)) (node (lf 62129856946281) (lf 792714901499052040) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1409392645) (lf 1153058410315284664) (lf 5906235400) (lf 1409392645)) (node (lf 125906229436549) (lf 878297595049787416) (lf 1153002877057892372) (lf 125906229436549)) (node (lf 17114325151) (lf 9150593950447406153752) (lf 17114325151) (lf 17114325151)) (node (lf 8265145767599913156766) (lf 9298167929425630068808) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1220629) (lf 9445881521099734106334) (lf 891797393312530444) (lf 1220629)) (node (lf 1433647) (lf 878300894658461736) (lf 127554355527716) (lf 1433647)) (node (lf 57729259986953) (lf 8265042150715703230492) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214755541699262988326) (lf 140749501890568) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 102815008776339) (lf 3162395) (lf 140746078846988) (lf 102815008776339)) (node (lf 134702859460757) (lf 1144021519816441908) (lf 999895880608383024) (lf 134702859460757)) (node (lf 16040714383) (lf 774711502401011752) (lf 16040714383) (lf 16040714383)) (node (lf 68727060930667) (lf 135805256138832) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 122606218043535) (lf 3391829) (lf 103363622961166) (lf 122606218043535)) (node (lf 35738222026805) (lf 1008923977362178134) (lf 1153042459476590680) (lf 35738222026805)) (node (lf 8255168603) (lf 9371846805035894243374) (lf 8255168603) (lf 8255168603)) (node (lf 111225898279995991999184944) (lf 84667764260872) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 4899151881) (lf 16846119099) (lf 1071977664975962120) (lf 4899151881)) (node (lf 15503515811) (lf 878288799225069596) (lf 8117360110635189665818) (lf 15503515811)) (node (lf 106115557105825) (lf 8264898035527627112476) (lf 106115557105825) (lf 106115557105825)) (node (lf 70925010313305) (lf 8412724220483030745172) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 117110136348821) (lf 70926889590897) (lf 999887084514967564) (lf 117110136348821)) (node (lf 1071961176664227982) (lf 1116985075893731368) (lf 1071946878650351652) (lf 1071961176664227982)) (node (lf 1900745) (lf 8412724189696705167388) (lf 1900745) (lf 1900745)) (node (lf 57731273498697) (lf 16576544780) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 51131384569883) (lf 3408175) (lf 120952453791756) (lf 51131384569883)) (node (lf 1515687) (lf 1144021520219095098) (lf 5906235460) (lf 1515687)) (node (lf 51133264076869) (lf 9371846801737359360040) (lf 51133264076869) (lf 51133264076869)) (node (lf 130307497500845) (lf 84664140267528) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2214830105) (lf 3514795) (lf 990869989521653774) (lf 2214830105)) (node (lf 33538661785629) (lf 1135030264486920288) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057693) (lf 8265006138411358617658) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056419) (lf 90164517175304) (lf 2056419) (lf 2056419)))) (node (node (node (lf 927828394254614662) (lf 139105067180221) (lf 792711602964119564) (lf 927828394254614662)) (node (lf 97318121824421) (lf 963877533110681628) (lf 8191345245313766752282) (lf 97318121824421)) (node (lf 1728707) (lf 774704905331245084) (lf 1728707) (lf 1728707)) (node (lf 140752589668512) (lf 1144037459111051360) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 10671546515) (lf 141304358772929) (lf 557068) (lf 10671546515)) (node (lf 7583703085) (lf 1026927928967725100) (lf 130854501072956) (lf 7583703085)) (node (lf 1925315) (lf 1134992876326748188) (lf 1925315) (lf 1925315)) (node (lf 62129453998121) (lf 1112510064575086618) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 103914654638235) (lf 3391803) (lf 1071984262045827084) (lf 103914654638235)) (node (lf 3825639449) (lf 1144019867797536832) (lf 999907975236288582) (lf 3825639449)) (node (lf 103367511405016791359471638) (lf 6862999537914772619308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 110621361578709332567834702) (lf 666610811518697480) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 123705863938201) (lf 3260783) (lf 5903651739295679725588) (lf 123705863938201)) (node (lf 139101174472885) (lf 1117019164512288870) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053717661) (lf 9150611983537613340730) (lf 139103053717661) (lf 139103053717661)) (node (lf 7852564533) (lf 14898937864) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1204363) (lf 2039929) (lf 120952453627912) (lf 1204363)) (node (lf 99517413499043) (lf 3391869) (lf 8560136008302017871892) (lf 99517413499043)) (node (lf 4228341791) (lf 7379562404179991855128) (lf 4228341791) (lf 4228341791)) (node (lf 123710025195735) (lf 8265096218100487585864) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 5436088329) (lf 70927023726655) (lf 81369766199308) (lf 5436088329)) (node (lf 59926403915789) (lf 1008893187278503966) (lf 1044923081460154400) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 7822257242551085383708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132901) (lf 98418102239240) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 87971199107220) (lf 3326221) (lf 103359999082508) (lf 87971199107220)) (node (lf 1466515) (lf 878304193998700596) (lf 129757942218856) (lf 1466515)) (node (lf 6376005711) (lf 8265096195010743402526) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 1112510066856788028) (lf 1925227) (lf 1925227))) (node (node (lf 86441664369572614550765582) (lf 3293511) (lf 6493974567954688507918) (lf 86441664369572614550765582)) (node (lf 11584834534455804051482) (lf 963886881576763476) (lf 1153042459476590672) (lf 11584834534455804051482)) (node (lf 66526963769429) (lf 9371909854331165917228) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926084202601) (lf 990873288056143880) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 4630814725) (lf 8523849851) (lf 129749620490248) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 900803497686532120) (lf 9445723839029763080212) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 7895918118056491204636) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9371950412022486253726) (lf 9150611991234194735176) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 46732801187861) (lf 9408965512754617893054) (lf 999883785980035084) (lf 46732801187861)) (node (lf 91277957943850287122137102) (lf 900827139132686376) (lf 792723699739787300) (lf 91277957943850287122137102)) (node (lf 57730333745221) (lf 9150485866255372320796) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407277777063) (lf 135800021008396) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 8043618171440365453450) (lf 3490077) (lf 999907975236206604) (lf 8043618171440365453450)) (node (lf 9002857885867424759956) (lf 954865384912748602) (lf 8191345257408394657840) (lf 9002857885867424759956)) (node (lf 7584096337) (lf 8264979106917989695528) (lf 7584096337) (lf 7584096337)) (node (lf 62129722662957) (lf 120958292295768) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 8191210140627843104918) (lf 3277145) (lf 130851414065166) (lf 8191210140627843104918)) (node (lf 33539064504365) (lf 1117010364661170262) (lf 9445732885811436437596) (lf 33539064504365)) (node (lf 16846135515) (lf 8264979113515059462196) (lf 16846135515) (lf 16846135515)) (node (lf 1007733) (lf 1044919782924828680) (lf 1007733) (lf 1007733)))) (node (node (node (lf 106507) (lf 70926889492573) (lf 1071978764487606280) (lf 106507)) (node (lf 8486285992611741450374) (lf 878296495806578716) (lf 8117414153830718210074) (lf 8486285992611741450374)) (node (lf 141300197695665) (lf 9150341751067296202780) (lf 141300197695665) (lf 141300197695665)) (node (lf 70925010280529) (lf 1135023662652325972) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 7822230220957885309074) (lf 70926889525313) (lf 1153009474127265804) (lf 7822230220957885309074)) (node (lf 3288719405) (lf 810742500255236140) (lf 108863462883376) (lf 3288719405)) (node (lf 876635) (lf 9298167905236374257692) (lf 876635) (lf 876635)) (node (lf 62129454243881) (lf 135805256138764) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 33537319477261) (lf 3391797) (lf 130849266401292) (lf 33537319477261)) (node (lf 1466535) (lf 963877535526600768) (lf 129749620490308) (lf 1466535)) (node (lf 102762974726248130400632852) (lf 9298113868637915480104) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1067481769849749676) (lf 96760244568072) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 53330676293661) (lf 3457381) (lf 891790796914212878) (lf 53330676293661)) (node (lf 106115557187765) (lf 1035953271707844708) (lf 106115557187765) (lf 106115557187765)) (node (lf 105181121531399715726983196) (lf 9298059835337991585850) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1859763) (lf 999889283538255880) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1006739465) (lf 141304224719037) (lf 78070694395916) (lf 1006739465)) (node (lf 128104984289445) (lf 1026927927893983260) (lf 90170691190816) (lf 128104984289445)) (node (lf 97926090784102505085681668) (lf 6862972507520915324956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 9150621013826612281444) (lf 15772475619) (lf 15772475619))) (node (node (lf 14429642887) (lf 141303956119745) (lf 14764703756) (lf 14429642887)) (node (lf 7583834161) (lf 1135001673426501676) (lf 15570108484) (lf 7583834161)) (node (lf 8634058124478226382986) (lf 9372080982320913285148) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 136904835916005) (lf 98417297195044) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 103914654638229) (lf 3375425) (lf 1153052355081388044) (lf 103914654638229)) (node (lf 8120705081) (lf 963880284506996808) (lf 1153030364848586822) (lf 8120705081)) (node (lf 1108007568553951430) (lf 7084387488397454164012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 110621361574202983892762670) (lf 792711602964119560) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1008894837821505688) (lf 3457393) (lf 9445426601454356086804) (lf 1008894837821505688)) (node (lf 103915996946589) (lf 136352529055856) (lf 103915996946589) (lf 103915996946589)) (node (lf 9298167940976811344028) (lf 1144016568390123578) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16712114389) (lf 17180917768) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 1597587) (lf 113643749955258445950812216) (lf 140746078846984) (lf 1597587)) (node (lf 95119098552453) (lf 3359103) (lf 891794095449096212) (lf 95119098552453)) (node (lf 12953575599) (lf 900803495874592792) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862863) (lf 8265105225299742343240) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1812111379) (lf 141304358985967) (lf 1062930883167813644) (lf 1812111379)) (node (lf 130304007577765) (lf 1035935127282958366) (lf 1153009474127724576) (lf 130304007577765)) (node (lf 48933166964805) (lf 9150422815860589019164) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041039229092) (lf 12013142024) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 101165808427156) (lf 3227925) (lf 1071960072789655564) (lf 101165808427156)) (node (lf 93089501971846011145191444) (lf 963877534721294388) (lf 96762392510512) (lf 93089501971846011145191444)) (node (lf 7449731143) (lf 9298167906335885885470) (lf 7449731143) (lf 7449731143)) (node (lf 16040960235) (lf 16576544836) (lf 16040960235) (lf 16040960235))) (node (node (lf 122606352326811) (lf 3260747) (lf 8781370833098833657870) (lf 122606352326811)) (node (lf 138001394393243) (lf 1026937276360065108) (lf 1153043558988234832) (lf 138001394393243)) (node (lf 66526963769417) (lf 8486529189186280128556) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926084186217) (lf 1071938082556772360) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 4764852231) (lf 17114833147) (lf 122052099637256) (lf 4764852231)) (node (lf 3154452519) (lf 1008913529116033048) (lf 6936696432321592819738) (lf 3154452519)) (node (lf 96718788228420168508112928) (lf 9150296715071022415900) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 70925010329693) (lf 9371981927318366765128) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 99516071190675) (lf 70927023841377) (lf 1153006175592333324) (lf 99516071190675)) (node (lf 131404458762415) (lf 1008898684836642856) (lf 90165322743844) (lf 131404458762415)) (node (lf 48933703852041) (lf 8412670146501176623132) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266394310) (lf 2023436) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 18143888236557) (lf 3490079) (lf 1153030364848504844) (lf 18143888236557)) (node (lf 466983) (lf 1008913531397734458) (lf 1044938474622844988) (lf 466983)) (node (lf 14698586323) (lf 9297996775047603634216) (lf 14698586323) (lf 14698586323)) (node (lf 110016824881924623630630956) (lf 1112516666074136668) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1318945) (lf 3277149) (lf 8117360104038119899150) (lf 1318945)) (node (lf 68723570860077) (lf 1026943869671735392) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070875) (lf 9298023803242437673012) (lf 14967070875) (lf 14967070875)) (node (lf 2023669) (lf 792721498568917000) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1269899) (lf 114852675792889672658419772) (lf 1153049056546455560) (lf 1269899)) (node (lf 57727112224777) (lf 837755301926486044) (lf 891797393983979546) (lf 57727112224777)) (node (lf 9445602264933595545776) (lf 6641602571436743295004) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106390194929469984315408416) (lf 1144031961552912470) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 1237015) (lf 70926620958785) (lf 90165322481676) (lf 1237015)) (node (lf 62125695688745) (lf 900814492802809900) (lf 129754184122416) (lf 62125695688745)) (node (lf 1794253) (lf 9150611967044938924060) (lf 1794253) (lf 1794253)) (node (lf 66528037642341) (lf 1112479277443743758) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 51129237020685) (lf 3522869) (lf 1062970465587003404) (lf 51129237020685)) (node (lf 2023615) (lf 1026927930309902400) (lf 127550328864836) (lf 2023615)) (node (lf 120960574963860) (lf 9298167911833444024360) (lf 120960574963860) (lf 120960574963860)) (node (lf 1957999) (lf 5368807432) (lf 1957999) (lf 1957999))) (node (node (lf 6510092321) (lf 3539303) (lf 999877188910710798) (lf 6510092321)) (node (lf 103916399665325) (lf 1117018065000661092) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103322218715) (lf 8486457139288823463994) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389599349) (lf 1153011673150554120) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 2214715401) (lf 139104664527069) (lf 1044913185854963724) (lf 2214715401)) (node (lf 1044931881915957412) (lf 1116978478823964700) (lf 10738073632) (lf 1044931881915957412)) (node (lf 1630279) (lf 783712104586002460) (lf 1630279) (lf 1630279)) (node (lf 59930162520133) (lf 1135043453861691504) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 48930482233365) (lf 1157564759124213952) (lf 15972810764) (lf 48930482233365)) (node (lf 106114751766697) (lf 878307492130979886) (lf 720976) (lf 106114751766697)) (node (lf 7315529805) (lf 9297915704756752678942) (lf 7315529805) (lf 7315529805)) (node (lf 136904835915945) (lf 2023504) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 846764701413228692) (lf 3522881) (lf 8117234003248553295886) (lf 846764701413228692)) (node (lf 12953526453) (lf 1026930679290298440) (lf 8560280150977884684358) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 9150422824656682041388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140203773452463) (lf 78071231266824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11208532131) (lf 3539315) (lf 738671708118220820) (lf 11208532131)) (node (lf 7084401006900703232156) (lf 139647305891952) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1826911) (lf 900825486107148352) (lf 1826911) (lf 1826911)) (node (lf 16980549813) (lf 96762929217544) (lf 16980549813) (lf 16980549813)))))) (node (node (node (node (node (lf 1204357) (lf 1040503) (lf 103359462211592) (lf 1204357)) (node (lf 55528357437477) (lf 3449251) (lf 9932767252) (lf 55528357437477)) (node (lf 9298023808193998979228) (lf 1144050657881211000) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69825498701855) (lf 9371954901322555981888) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 2214699017) (lf 9445872513900345131196) (lf 720657306387382284) (lf 2214699017)) (node (lf 33538393350181) (lf 1144021518205829148) (lf 8117414157129253093408) (lf 33538393350181)) (node (lf 127008023060679) (lf 7084360458003596869660) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930162274341) (lf 16575987720) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 84628054252200188107210772) (lf 3547567) (lf 96762929217548) (lf 84628054252200188107210772)) (node (lf 105564995961000) (lf 1026916381881040942) (lf 15972810832) (lf 105564995961000)) (node (lf 7315628109) (lf 9297933719155262193694) (lf 7315628109) (lf 7315628109)) (node (lf 136904835670185) (lf 1112497971423395888) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1302559) (lf 3260741) (lf 84671925010446) (lf 1302559)) (node (lf 12953526425) (lf 1117002668079775816) (lf 127550328864848) (lf 12953526425)) (node (lf 53332287348809) (lf 8265042159511796252716) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144045712696787118) (lf 1152999578522468360) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 1409359877) (lf 141303956185273) (lf 1044943972181000200) (lf 1409359877)) (node (lf 99517413499013) (lf 3309953) (lf 1044916484390387732) (lf 99517413499013)) (node (lf 17114325179) (lf 9150539907251877609496) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579599) (lf 8486511190180933402696) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 14161207443) (lf 140204578824415) (lf 10334978060) (lf 14161207443)) (node (lf 129754184655012) (lf 1144021518340046878) (lf 108862657576996) (lf 129754184655012)) (node (lf 44535120453641) (lf 9298023790048298139676) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 135805256138760) (lf 1892455) (lf 1892455))) (node (node (lf 102815008792731) (lf 3424537) (lf 122052099473420) (lf 102815008792731)) (node (lf 103916265447573) (lf 107214464221236) (lf 891809489148756016) (lf 103916265447573)) (node (lf 13893165199) (lf 6862963506918730334248) (lf 13893165199) (lf 13893165199)) (node (lf 1126030764565946594) (lf 12013207632) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 122608365609119) (lf 3260753) (lf 8560027918612425900046) (lf 122608365609119)) (node (lf 1126003273486450842) (lf 1135023663659057236) (lf 1153051255569743952) (lf 1126003273486450842)) (node (lf 6376104027) (lf 1116987273641852972) (lf 6376104027) (lf 6376104027)) (node (lf 70926084153393) (lf 846761396367736840) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 13356032135) (lf 17114816731) (lf 999920069864292360) (lf 13356032135)) (node (lf 11342766215) (lf 1135014318682636312) (lf 10335420442) (lf 11342766215)) (node (lf 141300197744801) (lf 7084306414808068325404) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332689952801) (lf 9372081006510169096264) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 117108525703317) (lf 70927023743073) (lf 87966299193356) (lf 117108525703317)) (node (lf 1071961176731410598) (lf 1035935127954047016) (lf 1044925280483409956) (lf 1071961176731410598)) (node (lf 15570903238) (lf 8265105201110486532124) (lf 15570903238) (lf 15570903238)) (node (lf 1908841) (lf 135802302988300) (lf 1908841) (lf 1908841))) (node (node (lf 51129237069845) (lf 3522857) (lf 129749620490252) (lf 51129237069845)) (node (lf 93696104730989123072213014) (lf 1116999922454822970) (lf 8707854098070271393852) (lf 93696104730989123072213014)) (node (lf 8043744303020015894674) (lf 8486403086197690269736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127639781) (lf 1153057309863182440) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 4362346527) (lf 3318163) (lf 8781496933888400261134) (lf 4362346527)) (node (lf 35738221912093) (lf 1117015862219309152) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718605853) (lf 1008905280094470196) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 1071944679626637320) (lf 2056439) (lf 2056439)))) (node (node (node (lf 81605370723245044522893318) (lf 141304224768221) (lf 720654007852449804) (lf 81605370723245044522893318)) (node (lf 89464347826474012186542088) (lf 900827138327379996) (lf 1071941381092147226) (lf 89464347826474012186542088)) (node (lf 565315) (lf 8264916049926136627228) (lf 565315) (lf 565315)) (node (lf 140752589668572) (lf 9298194964217533874272) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10671562903) (lf 141304359002305) (lf 1062939679260966924) (lf 10671562903)) (node (lf 62125695672361) (lf 1008900883859898412) (lf 122058407919676) (lf 62125695672361)) (node (lf 1925327) (lf 9298194926834138529820) (lf 1925327) (lf 1925327)) (node (lf 57731139051561) (lf 1112492472388780058) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 85837127663781805736280076) (lf 3506487) (lf 1071978764487606284) (lf 85837127663781805736280076)) (node (lf 1515577) (lf 1116999922857476160) (lf 1071984262045827140) (lf 1515577)) (node (lf 1761367) (lf 9150620980841263448104) (lf 1761367) (lf 1761367)) (node (lf 69826572574767) (lf 129749619933192) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 123705863954585) (lf 3309933) (lf 8560280120191559106574) (lf 123705863954585)) (node (lf 139100906021021) (lf 126453166243942) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218701) (lf 1008908578629353530) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389566549) (lf 655368) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1204359) (lf 2089207) (lf 108856349327368) (lf 1204359)) (node (lf 95119098552483) (lf 3187075) (lf 846758098370002964) (lf 95119098552483)) (node (lf 4362592287) (lf 8264843990133075312664) (lf 4362592287) (lf 4362592287)) (node (lf 105784551419033653416149022) (lf 9298276011418640646208) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5436088333) (lf 9445872510601273245884) (lf 846758097832804364) (lf 5436088333)) (node (lf 59927477755949) (lf 878304192522305566) (lf 87966836457504) (lf 59927477755949)) (node (lf 8486466157489772093634) (lf 9297969746852769595420) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108474425509) (lf 135800692178952) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 88520954929301) (lf 3195149) (lf 1062946276330831884) (lf 88520954929301)) (node (lf 1482931) (lf 1116999921649516590) (lf 17180917848) (lf 1482931)) (node (lf 15839494349) (lf 9297996769550045495326) (lf 15839494349) (lf 15839494349)) (node (lf 9150634525732254580904) (lf 1112519961656279088) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 52228882915343) (lf 3211591) (lf 8559982882616152113166) (lf 52228882915343)) (node (lf 16711622809) (lf 1144024265844047944) (lf 999920069864292432) (lf 16711622809)) (node (lf 48934106505241) (lf 8265096202707324796972) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926084202605) (lf 846758097832804360) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 2483134469) (lf 1121531563521933496) (lf 120952453726216) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 878300893584719896) (lf 990873288056700948) (lf 6641602578041397330052)) (node (lf 9371810785588751483038) (lf 1143997876692451352) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9371954918371161194654) (lf 9371954905720602493000) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 29139004497941) (lf 9445881521099734106302) (lf 84667764260876) (lf 29139004497941)) (node (lf 11142112670088899641358) (lf 878304193193394216) (lf 129753378816036) (lf 11142112670088899641358)) (node (lf 48933703852101) (lf 8412616103305648078876) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777123) (lf 140754065293320) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 6862900449933387776138) (lf 3244315) (lf 108857020432396) (lf 6862900449933387776138)) (node (lf 134702322458773) (lf 878307492936286266) (lf 1044931877553176624) (lf 134702322458773)) (node (lf 6510223439) (lf 9150359772062875484200) (lf 6510223439) (lf 6510223439)) (node (lf 68726792478821) (lf 135805658841168) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 122608365592719) (lf 3359063) (lf 9530114062) (lf 122608365592719)) (node (lf 35738222026797) (lf 1026938372113596502) (lf 1071978764487606360) (lf 35738222026797)) (node (lf 6376087579) (lf 1144009971320356910) (lf 6376087579) (lf 6376087579)) (node (lf 111225344864161882050265136) (lf 84668301131784) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 4899282953) (lf 9372081034554964132026) (lf 1153042459476590600) (lf 4899282953)) (node (lf 11745419399) (lf 756690508633669660) (lf 846761396904886298) (lf 11745419399)) (node (lf 141300197728433) (lf 8412471988117571960860) (lf 141300197728433) (lf 141300197728433)) (node (lf 70925010313297) (lf 9150593983432754987092) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 117110136283269) (lf 70926889590881) (lf 1044923081459761164) (lf 117110136283269)) (node (lf 1450033) (lf 1116999921246863400) (lf 8707854084876131860516) (lf 1450033)) (node (lf 745549) (lf 8486511165991677591580) (lf 745549) (lf 745549)) (node (lf 57731273498665) (lf 16576610316) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 18143888187405) (lf 3440943) (lf 122052099637260) (lf 18143888187405)) (node (lf 1515671) (lf 900825487919087680) (lf 120952453726276) (lf 1515671)) (node (lf 51133264076821) (lf 7896161319033439420456) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104127393965) (lf 87963077804040) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 35736342732825) (lf 3375461) (lf 1044913185855406094) (lf 35736342732825)) (node (lf 68723570810925) (lf 1144037459983581280) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718556701) (lf 9298023806540972556346) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056403) (lf 891802890870751240) (lf 2056403) (lf 2056403)))) (node (node (node (lf 927837190347636870) (lf 139105067049149) (lf 846754799297871884) (lf 927837190347636870)) (node (lf 128104447402149) (lf 1008892087766876188) (lf 8560280126788628873242) (lf 128104447402149)) (node (lf 1859779) (lf 9150359765465805717532) (lf 1859779) (lf 1859779)) (node (lf 140752589652128) (lf 9298276029010826690656) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 14429642899) (lf 141304224751841) (lf 13288128524) (lf 14429642899)) (node (lf 4362477609) (lf 107213927350316) (lf 140750105870396) (lf 4362477609)) (node (lf 1925339) (lf 1144000075715706908) (lf 1925339) (lf 1925339)) (node (lf 66527500509225) (lf 1112516661644951578) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 121506840682651) (lf 3440955) (lf 1153049056546455564) (lf 121506840682651)) (node (lf 8120639541) (lf 1144021520621748288) (lf 1044943972181082182) (lf 8120639541)) (node (lf 122609976631495) (lf 7084360466799689891884) (lf 122609976631495) (lf 122609976631495)) (node (lf 110620845065368920025317422) (lf 693632409685573640) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 123708011454621) (lf 3285391) (lf 6936669407425293664276) (lf 123708011454621)) (node (lf 106115557073053) (lf 1135033563021803622) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103053652125) (lf 1035930176393625658) (lf 139103053652125) (lf 139103053652125)) (node (lf 7852433461) (lf 15570108424) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1335435) (lf 70926621024345) (lf 127550328700936) (lf 1335435)) (node (lf 125905692565667) (lf 3416479) (lf 81369229721620) (lf 125905692565667)) (node (lf 8523341883) (lf 7822320290746845429784) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862875) (lf 954873079682203720) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 5436219401) (lf 115457138711704186634747966) (lf 990873288056143884) (lf 5436219401)) (node (lf 59927477723149) (lf 1008913529518686238) (lf 1062937480238071840) (lf 59927477723149)) (node (lf 8486466157489704943750) (lf 8264979100320919928860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705812644005) (lf 135801497583624) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 828750302635278484) (lf 3326223) (lf 990895278289027084) (lf 828750302635278484)) (node (lf 1482805) (lf 878307492533633076) (lf 140753058660456) (lf 1482805)) (node (lf 7449747535) (lf 9150539910550412492830) (lf 7449747535) (lf 7449747535)) (node (lf 7449976939) (lf 1112516663926652988) (lf 7449976939) (lf 7449976939))) (node (node (lf 88521357615255) (lf 3162443) (lf 6936696425724523053070) (lf 88521357615255)) (node (lf 11585104751533025091634) (lf 1008922874092453972) (lf 1044957166320730192) (lf 11585104751533025091634)) (node (lf 53332287332377) (lf 1008900882047959084) (lf 53332287332377) (lf 53332287332377)) (node (lf 62129856913489) (lf 999880487445102600) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074183301) (lf 8389615707) (lf 130849266335752) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 900827138058944536) (lf 9445732846229017837588) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 8264852999531353325596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843297) (lf 9371972920119112007752) (lf 1843297) (lf 1843297))) (node (node (lf 83418980732527781374738436) (lf 2105473) (lf 1044919782924828684) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 954855489308098600) (lf 792723700276658212) (lf 97318524477583)) (node (lf 48933166948361) (lf 9298059818845317169180) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608413863) (lf 135800423710732) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 8043618172539877081226) (lf 3522845) (lf 1044943972181000204) (lf 8043618172539877081226)) (node (lf 9002839869819446395028) (lf 954870335869190202) (lf 8781695110963702595632) (lf 9002839869819446395028)) (node (lf 101553901350691461298487368) (lf 8486340035802906968104) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 68727060930605) (lf 135804584968280) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 8191210140627843104910) (lf 3178845) (lf 7305703364793423233038) (lf 8191210140627843104910)) (node (lf 33539064504349) (lf 1117010368419266646) (lf 9445777921807710224476) (lf 33539064504349)) (node (lf 14832853147) (lf 837768494254080052) (lf 14832853147) (lf 14832853147)) (node (lf 958563) (lf 1062934181702746120) (lf 958563) (lf 958563)))) (node (node (node (lf 122891) (lf 70926889492541) (lf 1153043558988234760) (lf 122891)) (node (lf 1384489) (lf 783712106397941788) (lf 8560136011600552755226) (lf 1384489)) (node (lf 141300197695649) (lf 9297915703657241051164) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010214945) (lf 9298276022413756923988) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 7822230218758660702340) (lf 70926889394241) (lf 11006148620) (lf 7822230218758660702340)) (node (lf 62125695688749) (lf 878300894926897196) (lf 11811815472) (lf 62125695688749)) (node (lf 99740291233317385855844362) (lf 9371954881531346681884) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 66527500755017) (lf 135805524606988) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 51129505521677) (lf 3424565) (lf 140746079010828) (lf 51129505521677)) (node (lf 1466519) (lf 1008911878976176192) (lf 130849266335812) (lf 1466519)) (node (lf 121510330785941) (lf 8265105207707556298792) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135037413930401964) (lf 103358119641096) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 4362346521) (lf 3359079) (lf 9445624756539425865742) (lf 4362346521)) (node (lf 106115557187757) (lf 125353654616164) (lf 106115557187757) (lf 106115557187757)) (node (lf 105181121531399715726917660) (lf 9371846811632964010042) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1728691) (lf 1044925280483049480) (lf 1728691) (lf 1728691)))) (node (node (node (lf 2214715405) (lf 141304224653533) (lf 78071231266828) (lf 2214715405)) (node (lf 128105521160357) (lf 1035935127148740636) (lf 6493992592248802672672) (lf 128105521160357)) (node (lf 97926681079912863791333380) (lf 7822203199355556839452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 1117018059967430756) (lf 15504007331) (lf 15504007331))) (node (node (lf 7895918115861830975622) (lf 1157564759124410592) (lf 14898937868) (lf 7895918115861830975622)) (node (lf 97318524526761) (lf 1135014320024813612) (lf 15838576708) (lf 97318524526761)) (node (lf 1679437) (lf 7822176178857304195102) (lf 1679437) (lf 1679437)) (node (lf 128108608659657) (lf 135800692539428) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 121506840682645) (lf 3408193) (lf 5903624714399380570126) (lf 121506840682645)) (node (lf 3825541145) (lf 1008916277022687304) (lf 999907975236354118) (lf 3825541145)) (node (lf 1108007568553951382) (lf 7379535393577343860780) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 131407411994799) (lf 846754799297871880) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1008911880453079196) (lf 3482023) (lf 6936696429023057936404) (lf 1008911880453079196)) (node (lf 139100905971885) (lf 138547794247792) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976811278492) (lf 9298276008120105762874) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16712114357) (lf 96761587040264) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 1597603) (lf 113643491687329514818043960) (lf 108857020432392) (lf 1597603)) (node (lf 125905692598437) (lf 3383707) (lf 8117459186528457113620) (lf 125905692598437)) (node (lf 12953575583) (lf 9150485864056349065240) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862815) (lf 8486466154184659615816) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 10134659219) (lf 141304358985951) (lf 1071938082556772364) (lf 10134659219)) (node (lf 130304812916909) (lf 107212987826206) (lf 8191345248612301635616) (lf 130304812916909)) (node (lf 57729259987013) (lf 9297996768450533867548) (lf 57729259987013) (lf 57729259987013)) (node (lf 1062977070778040484) (lf 16576544776) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 32437673631771) (lf 3277077) (lf 1153024867290284044) (lf 32437673631771)) (node (lf 93091568025198314593337380) (lf 1008913530995081268) (lf 96762929381424) (lf 93091568025198314593337380)) (node (lf 5302181903) (lf 1116979577060458526) (lf 5302181903) (lf 5302181903)) (node (lf 15906726115) (lf 135804450734148) (lf 15906726115) (lf 15906726115))) (node (node (lf 88521357582479) (lf 3293515) (lf 90169483231246) (lf 88521357582479)) (node (lf 138001528610971) (lf 1035944475614822484) (lf 1062977062656868432) (lf 138001528610971)) (node (lf 53332287234073) (lf 1026915280557473836) (lf 53332287234073) (lf 53332287234073)) (node (lf 62129722695761) (lf 1153002877057400840) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 10134610055) (lf 16980599019) (lf 127550328864776) (lf 10134610055)) (node (lf 6912548903) (lf 1026904287253135384) (lf 720660608143589402) (lf 6912548903)) (node (lf 106115691421873) (lf 9297870667660967264284) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690051105) (lf 1117002666804641864) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 99516339626131) (lf 70927023841345) (lf 738678302235164684) (lf 99516339626131)) (node (lf 131403519221903) (lf 1008913530189774888) (lf 891802891542118436) (lf 131403519221903)) (node (lf 57729796874249) (lf 954848890426392604) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394278) (lf 96760446189580) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 33537319477275) (lf 3375401) (lf 5906235404) (lf 33537319477275)) (node (lf 466967) (lf 1026922978950807610) (lf 1062952873400762428) (lf 466967)) (node (lf 14295916691) (lf 7379562412976084877352) (lf 14295916691) (lf 14295916691)) (node (lf 110016382146554406048989228) (lf 1112519964609069148) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2214846493) (lf 3342685) (lf 8781442890692871716878) (lf 2214846493)) (node (lf 68723570860061) (lf 1026943873429831776) (lf 68723570860061) (lf 68723570860061)) (node (lf 14698569883) (lf 7822320306140008218676) (lf 14698569883) (lf 14698569883)) (node (lf 2056437) (lf 87966299193352) (lf 2056437) (lf 2056437)))) (node (node (node (lf 3020136461) (lf 114852675792889672658288700) (lf 1071986461069115400) (lf 3020136461)) (node (lf 57727649128457) (lf 878304192388087836) (lf 84668301574170) (lf 57727649128457)) (node (lf 9445602264933595545760) (lf 6862963500321660567580) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490653) (lf 8486529217773582450784) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 2080579607) (lf 70926084087873) (lf 90165859352588) (lf 2080579607)) (node (lf 4362477615) (lf 900827139401121836) (lf 140749300564016) (lf 4362477615)) (node (lf 1925325) (lf 9298185919634883772444) (lf 1925325) (lf 1925325)) (node (lf 62129454227529) (lf 98416223453204) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 51131384569877) (lf 3359031) (lf 1071977664975962124) (lf 51131384569877)) (node (lf 1368215) (lf 1035935129564659776) (lf 129749620555844) (lf 1368215)) (node (lf 1098999269653364884) (lf 8486529186987256873000) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856929895) (lf 5905678344) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88521357631641) (lf 3309929) (lf 1044913185855504398) (lf 88521357631641)) (node (lf 103916399665309) (lf 1135032459752079460) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103053766813) (lf 954865383100809274) (lf 139103053766813) (lf 139103053766813)) (node (lf 8121131109) (lf 11811553288) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 3288457225) (lf 139104664527037) (lf 1062927584632881164) (lf 3288457225)) (node (lf 1044936279962468516) (lf 1116999920441557020) (lf 122056528871456) (lf 1044936279962468516)) (node (lf 56630687899719) (lf 9150368772665060474908) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430971973) (lf 1144050653250650224) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 48929945329673) (lf 1157564758855778496) (lf 17180917772) (lf 48929945329673)) (node (lf 864788446912544936) (lf 900827139535339566) (lf 14764703824) (lf 864788446912544936)) (node (lf 5436448781) (lf 7822194193255813709854) (lf 5436448781) (lf 5436448781)) (node (lf 128108608430249) (lf 2023512) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 990879889489084564) (lf 3547567) (lf 8191020979543525720078) (lf 990879889489084564)) (node (lf 12416622761) (lf 1035937874786959432) (lf 8781650087062056714310) (lf 12416622761)) (node (lf 53332287348821) (lf 9297996777246626889772) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203773255855) (lf 990869989521211400) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 15235063971) (lf 3252619) (lf 738671708655091732) (lf 15235063971)) (node (lf 9298023808194401697964) (lf 139651063988336) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690034719) (lf 9371846814931498893376) (lf 53332690034719) (lf 53332690034719)) (node (lf 16443547861) (lf 990888681219162120) (lf 16443547861) (lf 16443547861)))))))
set_option maxRecDepth 524288 in
private def p37845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102c2088a8d12ba2a92a67c9752373287c50e506d80b6533c836808f2371533e03b808322095336406838d1055532e1ad8462930728444c154c982424f9c48645658e0e1592a63c53b0af1531648a89731315530e4e08a0f13414f969f2897d92fa25fc50d4957940e255aa60c0b3064125ae50f896aa97f10a416254bda39e01ec9a954bb80ba52e61f0942a9f43052c7d054b784921b02a5ac977086552c620e94b0950b29f44608a84a96751fc190545b901a0e34a2d5465a8ca0c82a1bd43725e34bc497984a125f152c612282fb058952be406870310555206406945a98132fcc60288c7178d2ff6402836f29012d86215878496af2d5c5e18bf311ba2d825abcc0917fa23645ab4bfd91b623745e14bcf979e23644618bfc935f20143f0856b103e2fdc4d753e9868e4fa449f54ad82c24852a4dc15f21652576213949a920f241c4ae432186160c82a55c80f107a22b2530ca6111b629e2a54d1412947020483c5473815a0174a39805d2945529e02e81ef07d605f2a46d48d021152962f581ef28b1528e0a7813b02a642caa50c30f07da0df43fe8334a8b30174a2c549f8dd61bbc5c14bf7943e28025b4cb6911a223345b04b6997ee236c5b4548b86f22014a45494593ee2512a4ec05d00b6187c0d9549b80ba526618888490751525e86090f50282429aa4ac979140b281c50254938ff222225e7cbc311822f3aa48c0652821523e11a82aaa91b24145054339861e0ce2a37c05d062251baa45c269103e52264a289f71411521e187837d066952161d8811f2479520e1bc880506161f8c1029481903e0c7ca3fc955140506de073841f036106ce0d9835b036d51cea39815d28fb051c851544f885a513aa3dd1ef0296484aa3cc7fd111151de3fe883d111151d6483897ca8e7017486591fb02864902a38c6730d35249e5038926a8df106c1d0544f80ba016c079944ea8db02b4083410b8096042aa35c80d0fe6518c1a6882aa8d320343fb838310555196a32810693f3285c4924909921227e43dd5467a87a248aa32c9551249518e33986c092ab285c4aa5461909222c24afc90912be0d1aa2fc9791287281c4a149d7943e275aa2ec927140e25e2a2dc7f1105527d64fb89f4a3db055c8f6545987e60602a2bc7d106c9515641e87d8a8a725d421954519ff63fe424d8ff6a887016ca0b944298132d9446f8bc696db302446a88bb16d930265b488c9181124a60a5813d23f5241648289289f9b3f4424d8fcca89f18a40dd544d8622203c42487d8a5e312cc25392f0a8973f9c7f1849b1fc92b5656a8207040a2c8256acaeb04122b52199c30f06650cde1878336a54b4a9496e829521d1512614b92d0a88b20e41cbc30d072d510e02d944328920244a22544980b63dd4a23c07b1ea9505ea0b8075010201fc8825445810a3d22a21c05b1ef651067ae80791ff550fe7e486a58d4a01d404090dca87b287c4d7543b907a22baa1cc2cb1ea550dea1b82cb85963f22a1bcf5d1eb2126c7ad42cb852a3fc2164c2c906b20b2aa1ad431016d50ce0fe8254a863261c48fc9ef123d50be29d8560a85b16dc098488f8336065c09a831107461f1c1b24331861e0cc2445c88f0f7e222aa15c31110860e9aa14c81301d614ec2bb51a5901a1fcc6ad519986220e82833c80d2851354e3fd888c957b2af4043809520e92af6833808b23312ade55e8acd0b2a2ada352d0690116469234fc80d1aa51196408824d0cee1afa08ec69f0f821a9208ac11d069e0452230c46506961182a14c38d0fea20baa13ce071cda236c73854258716046c1af827ea8470d2c1ac827e9cfb382473e88bf1cfd50863ff869aa83f23b421088b0a83b0e2c140541b870e50660f2811a93bf115422283648de3262437889039206277aa0bd417012e022c8365417a372022483a49e593ca26164ff8984a82b0e14140941386b21172418c389106126ce4c18a111365504615a8347129e281c4b1449388d6124aa07c80d0acb0e34418455d8aba1f0c2b2540d8f7e1f3c2ad540b871603ac08d428384921b0a13ec27d069a0a0a6adc38d105d309e07380e50c5a13c40104c25984a309c615857f1859356606585609aaf0e3c4184d53871e20ba6a7cd4f1ab2356c2bf8d529a9f353c6ab85831aa1353e2c485951a9d30966118c290b063092611c5890b2a308aa04c05b00dd501e12886730d7d50163f98828a80703cc314842d0aee1f3c458540188ce140c33f802b08ed4ffe1be845e922324449fec9ef13794fee23385030d0e00d423b53f98ff21f629fbc71d09e94fd62dc87d8a7e710a41b253f18b7a13d29f7c7f110594fb61c38462931b283c4c653eb868e254c9f4ca1f12bd4f8e216883d27c54f9e507892c9227279c4e38912a7cb17243f3885e939727344e5456b8a7215aa9f1c80f0c3e239445853e1902209241b253df884e21241d253dd8ece232444d53db8fd61cd473253d98a5a01ca9ebc213044a00829eac38b27a703ac08c53d1870e07ac08b53cf881e072c21d53cd901e1df49e5c2510d894f269e48e7b0dc2359a9e4c6c90d9e35a29e3c6c90d9a38fa9e2c2490d7d399636486710d1539861b4830b04160f0418f4e5f9cca397c3688e609ccb1b743658e64a78703ac2bb53c184f209c41b253bf86d20eb421a53bd8ce21aaa9ddc20f043a008240cc8051031) (ReplayFast.packedGroup 6 0x11ca23bc46708ed0e5618683948ad7202c2b5481d900a2072410c8051041206e402881a903f201440f456d901615b244cc8071131226e403889a912f201c44b412380b2048a240c46909011216234848493f31b2c9e3412180b2048218ec30b06390c7e185831e86470c2c191406780ae019a241c469090527de20593be80c3015403049ef82d654324e9c3112a2d25fe4bf937e939b14ac936497f8a2627e24b8c97f12e125464bf8950928f25fc4a3493792fe24da495c97f1255258e503896292e7281c4e9493192e624c2490c9731241245e4b98916933328444cc49b1939a26c249ac9cd126927564fb89d4929327dc4a449e9942e28524e8ca1713a125b650b896c9267285c499494b943e252a49cca1f1271271e4e38a26936b27bc4da499193fe26424b3ca0f12cd270650789e8933f283c4e047bb93fa1eea4cec9fb0f75135e4ce84d69337266c26b49999332135a4cbc99f09ad259e4cb84d6868f259c1a3496592ca0d1a4b1c963068d25864b08346aac3017402d81b2aa13140cab054d5901a5352a75c41929d552de40894b6a9df150ca77543b901e50eaa57c38d295d51ae37a946aa8c72044a31541f901e507aa16c05d2859500e4079402a80b2034a024831901a20c26adc80d1ab5501e408940685072044141413380ba04ca097c05d025d04d602e8134826f017409b54018972500224bc46b092d123e235848e80d7016c03553d980b64f62039c05b00e522b640788ac87530c441d443a786220e9a45ac80f116922be40788ae82630174098454788da151a417c80d105d20ae406882a9053203441448b3901e22ca055c31501550cd618783348d83204436053cb90224f2a362c8110d891af640886bc9cc31fb473053c590224f1235fc8110d7d1b0e40886c2892b11ac24a449188d6124233cc46f0cf10806189820080db016c03653c390264f0a2bac8130ae915f6409857c8aef204c2bb457b902615ea037c52d00dd1f2e3e59508951b103c54651a58e0646924e2c9ef1389532602a8143013a532403042558d760952ab9c36502220ca406855718a4a13d2a99c5b52a65543602d950caadf15a426b8483133228444c7556d89b213942f9556b80b60664a1681f7001e0294221845300d655a615b836493e3271c4f8556791261dc2a7bc52b0b621984a7b55658a5a0afc3c25563806e08caab0c4772abf279439f490b92e6242a803c07b00ea401a11cc27706c908c611c8009046101be02d8041058201baa99c5b30fb14dfe9bf851b0a3a4e6a91fd23f02aa54ca91fd0c7029248fa049c09324f925a61a3897f12d1546647e951911fd557600d80d6aab71c4c38886730d8955664118900aaaf1314386555591b24c22936c05b0b7a06ac9365553aaa643148558141222d554eaa9813d02ae4952aa9d287029648f2aa8c29121d5243e508890e9e273c4c78a8364aa9f087c13e554d88da13d29efc31127bd26f64de89ef130d54de2a4803701ad49b6a9b8130a16b49b48ac814d216949b60a4816124d954360cc950caa97211c458554981ae060aaa3c8a305861e1aaa2d5170bed044ea978112874b0c4421283a4a147428c0aa813f02b242ca851d54502c205348515545a19605249204d57901a355aaa1c7cd0e4a1b043c5554186220e921d1c311074515e6409857893b7281c4ed553f83ee07d41c3845caa7b14ec3ec553b81ce10a40d8409381263f9aa9cc011046554de007806c927b273449e553581123efaa99c13f215d54c6044900493c7278c50889a2aa5f0d6c22d541b81ce506aa96c245058d54ae47e88f70712116a48ec9ff1239272650289c8925b24b45078980aa530e3c1b254df8b62537aa63c813298d549e0d2950080e3016c0385525a9fa0d944138900aa4708d41948364a6ff27e49b9852126d927e628b851526fd26b64fc89acaa4319342e8551f82ee17caa8ed12f00f24752a80c6632a01546e4558630aa331fc4446551790860e8aa8ac46f0fb1544e1c3845aaa2318f42eb491592e624524dcca111371543e2d88630aa1b0284a16550b89ba1364409880f0c5554261aa87d50d7d541e35987848de31bc423b550582f207eaa81c8250fb15406450863090d321a443a87d8a9ff0a6c17f54fd888e115c1b254fb862a0c4c010491392261d02a7cc64b207953de0d2862ca9eb53d4a7b86410c964ed2a7bd4f5272a18e49ce54f58c861954326938ea9e7067c0d18364a9e308fc9de49e7938e279a319c38b023518be31984e50c5d53be0778576a8c3203c21394609163203c45854ed871a0a02a75c835100e22ec3b38896a9d30c3c06283810669300602e83a186220e825b4c17902ea157a5b2cb6916ca300446a8bf2a9cf503406954e58f9e1efc2b054e380ba016ca70c34f069606eaa6fc6610bed53764c189a2874310941d051ab88421172416c80d10592b6602d94b08acb20342b24a5d80ca46aa52bca5714ba0ef45294a57877e0f4c56c4a4b9496019452b54db80b653668d590e900f64b5a8cac2c504a21e02836d06d00b64654861807b25092fde27884e90c62534c3154a1d97ee2872a6bca1113c530164648c04a7df20349f74c0591b63012a6ac38f27dd534e02e805b083e03cc0d84c278032005c002800d09d203ac6134399861a047c1cc54d1861a0e62552c05d00b60d3c1a581b0951b)) (q (ReplayFast.packedGroup 6 0x1bb436f8d62adb35b5c6b486e71ced5b5e37486ef0dc635826a2cd452dae38cc3728e3eadaf1b843758e349a8b35246a586dd1a895b5638b851712cd5b4e4508786ada3061c2b386128bf7169c28a89988beb17d426e85fa874b210c1d256cfa7fa176ab37c1352cde04c2b66c99f13015b2e1c5827e9227142c4898060ad93113418245d982de50b2091c569007a120a05cc12301720ee42ec41218b520482b63c54f2b0d26fe4de85d8926324c44df56c58222114c0fd56c388ea26f42e956c19126335ab5fc34d02315af627c8474ad770c9c06856b98076120ab52c3712d495ade45988ad06961efc416475b8fbe20623a9c75309be1d6ab5ac49b094240b2b59c2510d7d5ac61af86c0ad5f014437785a329155ab641e96ab8c32507ab54c5bd02655a9e30c941f0f9e4f0aa7dc02129f6092c1b256a584d25a8ea2f843aa7e71f443e3825127e520fe41f884109e95a861c7811a9ef7106444b4f75a82e3d247ba80911ef55a7e0018011046d5a7616181a300e15a6e41e88e511095a663f1881ead2f20eca68554188365502b4ac7e70b9e217ab49c1ef07d6117ab48d39523d20204827568f8376571602195c4ad1b1f9c1b983c529815a2e2078436ad130fe4a7456878b2a2072b42c7fd29d15a0e0598106874b049c1d254c38a2a14dca61860cad03103c4688375103a525421b567f8e3a1d5ab3ec83d116154462d39510acf716c4b3cc52909e959de31d8536aceb10b445a56738c9e1e6429b55ed8a8e57b2b38c94512b1589eb139526acd3098cb34868aacdf10944e9566d834a07e2ab5c16f2ad5593e2d8964eacd713bc3aa566993a22502b33c4ef0be5599601f89de89af135c9fe85d0acc705ac0ce9526acc3203438555eb8eb61d5441f95eaac4b120cb12858b016d597e29581a500d959760d281f6acb721dc33285f709de1d42b2cc7d30e4d26ae22c8308922f245c4d5565792ce2682b2ac8770be1594e4c889a4aca3022c971564f8a5618b2b26c1a527b956860d295a0ac974f7415f94f308a609cc17f5649a232022c806564780f659160408f56ac87022c7f056418b7a06e2b1fc71d0f0d58be400962eac7b027c1b25545aa8a265ab1dc8432a8158e601080bf046d58deacd8476ac6b55a40d6c1ad00d958ce295806cac6326444cd562f84520ccaacfc50108ea26f4acf562d86de206aa84c67f2a1158ae2818474ac53212421388aeac4f109409a55b9806656e2b12c5930afe120ab11c91500c15886079857a936715a423a89b30b49587e2908966aad301b4ab49408a8630e0419a40fd8aa203f4a188474ac3b57bc0304921924226fab0dc4230745586655a86e51711585e16082c306c958562ab95ecac2706b40d78364aad310a4ab456118a8615e2acfc63f2b3d583e27a813510960e8ab06c2190041582e296806cac1300fc0208364aa871474aa15607826e581621388490745580e0088234abf311acafc40fd8aa203f2b00c04706c903f607e80b6abff34a43758d8a8ab3143443e85590bf14fc638e805d27e157f6aec87d8abf70e0408d53bd8a4a4ef2afcc71d2ae157de48e892eabb71fdcaed4e1f8d52387a6accd59026957d6068880301a557ce33285f6aa3714b4a8d55f18e960c22af7d4c508ed57b639095eb8e3e1f62af4c22f04661a6419a55e7932226eaaf2c5690905578ea9987d90e4213d2aebc05b0a5a1c7434a95d6abc319ec23b55df8d7e1f4c2bb55dda8c61e12a83c71d0a4a541aaedc383105957660518546aac7006c11940dbaac60cd206ac0db000e0352aebc68f2b9957560cc8072aba716fc3ec55d1a7ba0afc03781a3033e53cc9e08453060d573e4ec89d10d15573628687512a9b21f443595332a9a1f62ae5c1992b09572621189d2ab1b050cac655c78e3a0a743aa55b98a0256e2ae2c5272811570e2a88474ab83127cadd55bf90e21f62adec8770ea156ee3418476ab73154c23a55b7920223fcadac83d116956ce2138849116956c633986be933b1a2c4ea899cab5f238c44455ad89b2139c3aa55aba9e601b4038803f05760d92ad4c06d007e0d92ad3c53b0aed569633d8754ab471c743aa55a18a5618c2acfc5a70ba556762b980f6ab0f169cac3559b931a2602accc683097211daacbc6950ea9565630789c51325564e0668334ab231fec4444121813a051c090558f81da03c4010558d813a0482ac5c7bf2b1315842fc55878c72174a9f8c52927e11a3e0ff868eab0b05aca9355838f9e15e2ac0c4e5109a01c415d83a2aaff153423a557d83fa0082abdc459060d55e60ae802d00c128562de8a1488f7154c23d55778ce61a72abac8a111f955cea3a8438aa8f00dcab9554593e21dba091c5a9013a048aaa1c6a90909549e0508130aa370afca04551783420d925fec5af17f9543615f8070aa03043c0888364a9e3149424854c98d6a1c2a347c68f0d5e19e29eec2bf278f14b403853bf8a4e010c03953bd8d66124a9bfc527008601b2936c275061135661889544911f017444746f188ce1bc2611c7c72a852ff601694c8944f1f8c5fe49af8b0626ba50fc41127b9285e2969546942b14a4a804a118a5a549a507c5292a35281e40494f09253050c49449ff900635624fec5a1184527ee40493bc8d5b202435646ab90121aaa23ac46708e911e6233847888f7119c23d447388ce) (q (ReplayFast.packedGroup 6 0xe565758b5b12ba2cfc1d78a8d15322f5cbd181bd086625d44b5969b147e07b4539811f07295a6e0de8b5b12ba2cfc1d78a8d2f4610cc4bc8a0501f207ccbd9873717be17acb4d87f10ff62f6c5cd88db234d5ece87d930500b601ec8d9511b97ae2bacbd181bd00b607a40f381e316b628fc5398373078e017ca218305048a10a4166875d2f622f8c4ae93e317be100c39b911aaf63017420888c9087625d48dc8897106620ec1d48b3eaf5f10ac45957ad917e20d444c57ab960e017c032906aa8732bac51f8017000a2b04119804b28715ea695282a715d52b6617082f505e62b62a47c017000a0bf4226948eaf4f108c3c357a5802e0014aed940f04695e8e16a82e905ca2b665838b5b15b22b02bd0c883053e101abcfc05d07ca50aabcec9752f3746e444b545d944a51d421d4105a8ba0412bccd78f06115e5e02e805b036613c427494d311e6239c315579590f617dabc9c35f0599302641d8898979f2f3c60457918bd60602bc7c37f1002088c19b578d8fee5e22b51c3712d46098abc5c38306695e261c1882eaf0f0e0c3fb8332af0b13cc270829d0ead29865308a7caf0713cc270837f04360aac19988010ffa1d42bc0c803019a521a5d3c3d528dd2e5e5d38bcb0b9e2e5abbfc8790ead5df68dc893eaef7108c8cc577380ba5dcabbcc7cf115d5dce0be81ed2ee6060abbbc8830ead5dd62858060a337016c8cd90c900f64a3abb9c0c509e213841c08179066a5a1440185f0a3cb016c9c6915700f647925d3d7730b9617345d3577394d21724540499b930a266abb8c05b2ee23d7c89f808120ed5dc6bb8808b00f63df2bb8d1d92edf01d4816576d88d611b4b80576b91c64fba8d5c38911d646aa089c38703d6044abb4c7f50d3d5d9e45281a70c615d961f78460a67f4cfc146912aaec709bc35b9432910322043ec576190f65cfabafc69f03f55d762fb85f309ea220443785572a29183e293804326fe12440c385670c1d5d6e1c083308ee7010c4d4877313e213543b645fb89f617eabacc567092d5d5e01e95428b4b153c2d25755857e5712ba9c08b26a95d461498060ae9f192c2a78e14acaf595c29b5585814256142df942d2beb57d42ad80d2aa73000ca9c574d93e21dc2ba5c01108ca124aba4c6730d795d1e07c863703f15d1607c81f2aa0b1134a825743814a065c0985741865608ba9dec04327795cfe0ba8451080d5cf634c86910fb11dce29389a9134227c44cf86110c1a061c2b38073092e0ab43538772ae77078c9bf566b89ba59aab9cc36f06455cde42d871712255cd628b84f92b725374b39573386ee012c1304969861a10544b457318702032c08c572f83fa551a356c6710d595cb61f8888aaaff12dcabf48258fea20949f785f0933b1c5c38d899cab2b1c74286967b2a9613d2241c4ab007615a4aca8482ae5700ac25996bcae5314140188474ae4f00ec242572588ea5c8e4de85d0ae431074163571f80da07e401f804129f95c760798576ae371a543a9571983324dfab8bc1a526fd5c5643c8752ad071124b2ac2730611197e2d8865f2ca90cfe1b69682821b038c2b54105821a0cfc082571386de2072b00c0452c015c4600d800901ad557601b955d046d5c3e131970da912207a2aac5390aa95c2e2109702ae13107c0da834f08bd5c16372948aa6bf4d7cb849035095e40629afd3892e0a4d7ab84c4b7097a4d52ab8c46b2ae15c1e021852709215c1625984af20815c0e1c3845eae0303ac2bc56ff86b60d2c08d56038006580a8f5c135026210941d151cf806e035c8d4c01b0469469e2cd87e11039468e30f842d11651a0634091a3234e19fc8d446818d021a0c34391ea8d03474434091ceadcf0f1c1e683bb1b6135b68c580751f5931866b68d6f18ba0eb46304d6f9ada0ec41db8d6e9b070a5c6c14d47adce352c3688d46adfb0a74b3f56fba62a0a5c9744d758d661e1416280430aee125a6b6cc5f1ada0f0c6ba56f9851a512496e4d97adf2365c2998d86adf314c429a8d88aab321ccaac56f782f2100a6c1c293255d35ceb7b8d831ae60eb46bf56f7adee35d41dc8d6eadef0ecc1e28d6cadeb12f425b84ab26915bce07189ae9833032c60c4745896e12ac9a540e581d20394010473d8e7a13443a25447adb65bcc808544182f221ec2fa517f8a0619fc2588476a1cb53140304f7592d60e5a72cc68d2a6530b607780209857505c7ba9447288130a68bf807b2449307e35c84969833200c19b4907a1ca1a1c8b5459f8b3e451427c91288b3f141427f93528b1f163c2cf89071836162460f49078b22162c715459f8b1e387460c85a11c41163e2c7859f18521674615459f8b46167c72c458f8b0e16342c78c2c8f77241c3dd56f3897212b49a44dd587a20edc6ea5447810a511ab78c5150c8214dab6bc0332d793516b6b8d44addf13bc26e8750ac5b1f8cb1656ed940a27cab75c6d919c55ba64b58a12adcf1bac36a8e3a9acf1b4c37486ed1acd5b9627784e52dc720444078780adc300dc06856df813e0342b6ec4a3094e40fa9b5d6db26d612a4256902ca6d75b6c9b584c1203d5b6e25284bf09764082725c6fb105d39266e98cb3023e3442612c67f1c6527f661289fd1c92162c2c28e4e9c93392c2cb8e5893fb166c4fe85911c915b6637b9462ac7b00dc06a80d3061e58f2b6bd6d72db2) (ReplayFast.packedGroup 6 0x25e44ba897712ae25ac4f48ad517c62da419087e30fd22f6c5ef838f2ed52da6056811495ab2b5459f83ab00ba20ecb4b811f14e60fec5ef87e9117e0c8442f80ad0b8a05fa56ac3ab12ba0f941f18be317be29cc3f48835117e0c8442f85c528e52a960268aa507ae248e073811a87af059c560818907ae2d6a21fcac107af28fc0eb804b1f750626560805d002e001402d8189040608d41f48ba705522cfc16782f9061a2c1c11e841303862a64a69841f03622ebc06e80e7101628fc1bb93e92e65070e03281b7038607240df9007147d06de02d91928313017402d82a705560be41f483d7087e0fbc5838b21167e29cc11e841303122a6403281bf023e46120c4c36b0616017402d94d303622ebc06e80e71016257c51f892300960734057810282cf2b0402e8017000a016c119943916d2059c0db8a9882cf017402d8ad502ce42fc834818921492b565758ad51f0e43040e481bf200f2ef453980c5294d3e1e02f8d83052a29cc1f592ea96d32bacbd18005002e08cc952943916b60bfc5b48f871532071c860829525013e1e02e805b2a752da600280170466209602d8167217e41a42c9c08321e1059e02d927500ee467a026c82516d22f6c026838f071a50e2026cb6917b6209457594432ee201345de800d09d2059c2c98f8704ea1c1c37e8b7b092650da7c3c30928852da64129771009a2ef400b800500b616842c48595147e2ebc5cd80eb2e6208dc5b48ac115aa50fa5b4c04d177a510c41297710b4228fc2c48baf0b2a2e6c075973116d22c84575805b07164f540b380c716b629cc1e0805f25c659148374b6996421f8c1b782cf037a0eac2268b5b11ba10f44bc8957063e0c8456a80ad27aa2b02412d443059e5dc40268bbd037a3e1c15583ab089a2d6c4128bdb0b3a16842c4859506ea23745bd8a3f175e2e6c21e80eb0a7615e44bc9731090e28145908bd32c5a1b445eb4825a8861134bb88bbd001a13a45b4838f0b26209438386fd16f6124cb7a944a904b2ef4bb89443089a2da41c7859316b60b3c560882506e2401c5904593905e1fd45cd84cd0b262dea5b4cbbd147e07ec2c58597175e2e6c29d87f516d12096a21844d16b62ef427884e100b60e3c8c593ef105a20945ef87f511ae2e6c2e49690a3170e3c363844d16b62b041b883ab059e2ef40de805b116e10f45eb830712f225ec29a895713ea1ec43ae918b03ee0fec0ba88fd023210acbc9518b8eba0e3c02d80e70852046416680ad04a20c845e987e90ec62f7cbb58be2a00f2d6c1d58bbd037a0fdc1ee83f52bb60e0c5ef8b3f03f622dc60c8839087a4f945cd4f87a8865dc40268bbd002e001414d900717b63e1c56082352bb61fdc22c8b5b17ae0c1c29a918b03224b8c0258b3f147e0ec4a748a729f0f09d47c384cd16f5401ea21977109e6005c00284e90b3a16842c4859516f628fc5d78b9b01d6531cb988487046a2f4c17b8275160e2f5c3c285350da21d949d04f878b3a164c5ed906717353dde2d083958fc65c4a0b3caeb009a2ef422c844d17ae51bc29a8b3f25c60ef49848bdf11b24fbc5ed404d872a01340f781e914e62a64a2182f9291e2c1c5d38167167d3dbe7c3908301164782600c7f11051059e02e805b00ca047c7bb8f6e809b2d6c1ca81bd17ae059c02681e703da2a645468a731802401c58382f72885401e8038b5b05ea017402d806516da2cfc08f8f6e96db0eac5b68b5aa00f0eac5ad82f500b6505c17b8b0700ca3ddc08f8b3f16db25741f2919116da55cc5124f7780ba016c832808b1ad9300602d82a92f060bdc5908b0707860194971906f01163dda026c16717ae0e5402d8a3f1802505c02682f716f62c1cbbd82ab04ea1332600c167072a2d6c5eb82f509e613a402d94d905ee2c1cbbd97831642401c59f895d18025e7c3c38be315322f7c3b38065078a471a803c05b075a401c7a9577b96b6103451f837305ea06f41d5843312ea46e48c88b3f2d362f8cbbd8bdf10722cfc0de8b5b081a28fc1b983ab2f5710cc7bacf7512e95dee1fd93e303e55a6e3b388c910763dea8c8c95d07ca2f8ca758bde82cf2d6c5eb82f51582536c1838167147e012c8c5d18b1ea5401e8038f76a317016c88dcf7300f63f9a0b3cb5b072a017402d81e703da2a645468a7302ce0a6c0c88b3f0762047c971918900f642aa0c8c05d2ef5059e5ad837105ea06f415583ab086625e44ba8977128646e449c89e902ce446c0c8811f02962cfc4ae83e507ba2f8c5ef8b6d164220d43f4885e8323017402d81912322462c1a2808b0f3e09a288dc2ab00ba01ecb4d924682cf0dc417a82ab075610cc4bb893312ea46e402e911b2d3642c40b18167015a17142a7855d17355a6e08f818f167e25741f28be32f5a2f7a88dc05b20d50e5600b800515d65e8c1ca823328724a940f88308872b2bac02d911b15320e540f794b12f5629ca1cacaeb2f46536c182911b16b62a3454c8bd715d65e8c0de805b048a0e545f188c92d362f4cbd982cd0eba5ec41b4837506e62c845ed8a3f0dfa1fdc34f57b3af4606f41ad8423167e0ebc21c897512d646e4b4b8c09023e17f43058a73175e07b42bd8577147e121c29d8b7b17361664bb8569b97ae2f8c46484f309d2016c35387630f020b342118b3f075e20ecbce8438872b2d6c1ca836906ea2c845ed88e92bb5)))) (q (q (ReplayFast.packedGroup 6 0x3022a53c7e32e71307e2928c1e9c971fd472554418cca5102a52c36f2d31527607596a0a91f14b4b4e54858a1255e250ac19d1429281e3678a06a8ff140caaf8476a8e714ac0d7842b00e551be1f5978086730fb419c545d91de535260cc381183151663fe9688a89f03aca63468f8e461a3aa1fc81329dd50e63f994aea86f139c3ab54258a1a5dda06dc0db04614fa624f9542a7cb537423b53d581d615c4afa527b8a9a1274b94523d90021a6a5b0cb610f014796a8096baa39319842f951c7806e5d028d6c513094e5c9a8d3d4dd0a6d467e0ce85bd233705b4098492fab1a154449789852e51465621482c6a3230e3c41646f18d521bc28c5c54f0ba5461624d93faa23f1484aa2506d8a9a561a834c0bd0041401e2ee84f49f0f4f041844f75abb61c4a613c46d2a292fde05a8c1297c71fd44144bdf8f0a1e0c216872517b7187c4584bd78b7a598a5e9c133026e02840c249b381fe26ca5dec53b0ae92ebe2d3961e974f119ca8444ad895a550a5cdc1e52e052dee1f295c88f13148c29486bc8bc317842ae47838f12139c3c14b6d831251fcb164b69814204ba5adc46b008e55f259fc51b2bc92c860ae815b20111dfe45994610842100a3bcc7790efe13d242fc83910bd21763f288390e622172539c7e514e52c1e02e8aeba146554a086c60302192b6602d911700f6470a56ac803019650c2560c0c52ee527ee120876513f52af61e4873910b92a9627884e917ee07943184a998fbe1b94546c379103529ce39c8839077a217251fc37b234d287e1bc86eb104125763ae8896927b1f7440e492389e613a402d91950591209607981ba8c67533c44d459381c2041a21fc3a908460c021ebc7dd0dd6206a165c23d04c506de3f4832082cf0dd43ee83b3107210dc4be885c809b510c02684f309c2059c3aa41898fc60c7a0b3c04d09e613843a8804d053a0a7c0b38ac1059e5e7c59f818916b60be4583826117b606dc19c8b21076e29cca5282cb10ee1164a2c433986fa0a9a165cbd7177a14d4aaa42a78ffa0cca130c8f107124fba0dbc413047a0c345eb880506f24b8c29a8bbd11e606dc460879917c65ab49f18baf1532038ca484189809a0a7c14e979f167e09840c492e284c30eb459087fd2f0e09845ed4189809a059c21883072f3e2cfc2058ac106e20c345eb829d053e0b3c29a8bbd03122f8c464883b054e21c44778bdb04c23dd421a4261875a0ec45908a732ee20ce4b428260854f47940db83ad07622c8453987fd2f0e0ce4b428bdb04c3033451f859b173506de02d91c900f6447a0c4c535177a0dc421593e311ca59f4a1d8a990bfa18643be81c7175e2f4c40580e3047e1b541a38965127a25140ca808104d1059e167804d09e6138402e805b0312059c17e82f7053e2d6c5838bd70ea25e0ca15840d16422cfc1b483ad086625d48dc969b17c64b8c29a8533177a2dec472856517b606dc46d911e83874b8c87581b780f646b20c4c04d09e6138402e81bd02ce0bf414f8b5b0ea207740e88bbd2f2229ca0b3c04d09e613843aa404d809a059c1308b5b0312071c0eb8a99147e039c319418983860b3c153804d02ce0624590826116b60da416582f7036e2c1c5eb8a99081a55842c985fd17c6201c464945d143d06de17b8b0700ca06da165c017000a08dc93a41c3809a070c83642a7809a059c1308b5b04060b2c15397a905d22baa165c04d02ce09845ad83d704f20b2c0e381d71532248c51f42cb809a059c0c48b2104c22d6c1b482cf04060b2c57582f7160e10345eb82ab0756016c41243d7859e080c026816703122c841308b5b06d2016c1eb8aeb05560bdc1d58b0717ae103421f882596da10cc59f897523725a6c5f185931532166603291928b27017402d9561289e10b4a4e8baf03622ef4613919b0b1628fa21fc1d7284a28fa1ebc04d04060b2a130c189002e00141308aeb046e2094165c3d7087e0b2c0439280887f0f5c02d90c11ece01f483f43d780b60a54196d0c10b2641aa130c2fd29b6070e56c8bd68313016c1bf818916b652c45d38b07167e0984bc181c315d62a6420f845f2f2e2f5c5ef8737077a4baa130c3e907da0fac5758bdf14e6017c87d873717ad06261bf977103120eac130832d14e60f5c575821b07ee0f741538bdf167e0b3c17b840b10722c1c5eb88d5087225d44bb896b237227a4a6894eb2d2a047c5f18b9b1532513c60c949d175e28fc2c58bbc87af0cb4539837f04c2017c860432d86fe09840c483ab2ee20fd41ef83f915d62cfc5ef97a307ae0cb406280cd147e2e6c2cd859917b62dec383978887af20e42058115147e0dccbd54261838e075c0e88a99147e29cc0738191818a045a0c4c05d2f062bac0c4927b03ae074451f8a7302fb03140be418987920ebc5ef94bb167d059e026805d1582059c0c48b5b05de0dc45528a99151a071c1eb8ad517be09840c880ad02fa29cc1e590c5028648f2130c3ab07ba0fd42198b3f14e625d441c811f12d653420c8c16703122d6c56a8bdf038e2b041b882ef00b60aac101843f167e25740c88be3160e22fc11e8065087625e44a18abd04c110fe0e3805d087e0ecc91e91f7023e03145394ad5838e0174bcf83f7167e10fcb42948514e50f5e026816703122d6c5528a99038e2a34560837105de005c0028b21046a0f5c15583ab0866) (ReplayFast.packedGroup 6 0x1274811582b900e20243b658298b6e05cc2fb57a986565ea2c13cfed30123e8ac12c08b1fbd6086c109803b006602e045980ab0471e44be0580bb0163f7ac10d80b25ad57be030867b2bdd602ec01980b303f02247f3581d810e3fea378c67f0a0a00c43c6849f0de1606e912980923e160669809809248d5e960b797a4b02f05dc2fa581582de16dc8fd55358a365b72046c08d2a69604e23781ff00414b1e18780d68e371a1c33f92c68b5b1c6c2d68966b0231b9466d580f8ec218327dec7f90d451dbe28b876e935b1a9c8d6499d8116023c7de47198e3226722aac107135a1552c06c37d06c92e9e3cf8ba6b0170244c0152af85124aba92fd25f096e3eb288fc0590b5e447a8cac0430a4e124cae2825123295d16ba28052b0131484b6e55c38066570ac03c0ff028e02dac02c0a30ab5283e33085b1141d600ebf890f0b00314ac0d28072afff1df4385476f8e2e1dbabe5c7912f9526f6adc89bd2ffb16a42a981470ba55fee19480d4aff35374b5e57f79026203c31757f580de523c296830f06fa56a2bf9c4b3095e3d7abf8d0e9012e3d4aa81c3650472540c38544738caa38a2000c54d0c9613e423396f11346260c23996bd000217eab3bc5152ced5fbe473943a8bb306642ec57ed934a5bc2bf5c64121e55fa656a83350ffa17d293cc41d08b9279693c809381264b5a3a1c50308ee27943a157d380762cfaa84c5032fa6488ca849220afcf006cb7057e58e2e14744b357e38e2e14744cc57e18a025422bedc42111654ade95c854d256d49e6bf097db012a49e2bf0d7db1fbd5b3eb678986afbf1aec24b57db812e5f6abeec4cd09255f6e04c8fbaaaa70164aa9472f8e2e1d02239c4d5130626e4239872f0ba15f66453884eafaf006c11b55cf8ce2573c35556e780b25b9abeac46b09855f4e01995b92c5615449c157d18d4e22443c557cf83564dfa07ec09d027603f2aa9c5a92aa55ecebd98536af9b26244f3873caf971a1cbe057c9a912206abe3c30f062608d2be2c21b06fe0fd419855bb806a56eabe1c0e706c95f0638b947eaf7f5bc4a6e9572af7b108c16357bb803608babdcc2c3277d4a1e2939286ad2714ac0d59693026d5ede97e84b71fcd5ed6a1f8020a6e34bc4a6d901ea06b4dc42509034af67554c4d0423984de08e2bd8c0a5026d5eb635a9432a06f40dc25b938aaf5740c425b938492c353444b68960af5302840b896e0af4b16dc09956dd80b25b728cad37f232a5712bd1c1730265534ea69849f0972407aa69d36f094240ca920d2a92606534c97c51ed857601c420f8304925324a48f6814f02ba49028f6c92923da47cab06c22d2c195e7e11894a10611558e0039562af2f0c3c1898236af2709cc1948230af2305540b09290af130a4c954565b830a596c0c057818a0a00c40a585d71223244403041ad807e06b22ebc5a90296175abbdc80f1026069431a5777865605d4bb9c44d080d5dae26e84ef0ead56aead5835f2ecf0104ab4574180864dfc0cf9568a50f20444098043092d47ee0cc81329dc70a7434a82752b3a08c41878ee2a3ef47ec0b0815d23ed47ee943815b23f5562e29d855a9f1305240ad8f88a98b145c3cc86550a6d494e0cc89ef0b6e05bca168133001e02a47d983a313a6562a8f7d1ef0aa2494a976c061298a11d2958d2ed25613ece15d81a300d524b62d485a71f650486adc892d024140ae28b85132055415e31d864f20ad4c463229310ae73113422c92eea5db0a4c9764ee3ab5a3b8c15b82bb2b523cd6229827906113b8ea048071060600fc0d193c09dc33b8c2a9854d1dc13b8e77185511e6940962898515204903c615f9681291e1c74296878701e20c143e8845911615cde14f88830ea55216adc94c529094a8e31d864f25455cce4088496ae270a7ca1255e38a1a578aa1bc4d9286d5be628b87970a6d5bd628e96b8adcf1454b6ec5af12cd40b681684b7096a40ca816d387097240b29f4c03b27d15b5e1399660adab16a42d392628c8f19443239310ad770c3c1888404ad6b0c541888134ad4303b407396e0ad3b191c32b93b4ad3324fc4a582b4ad2f05bc0cc9695a85a5a4e007806cad1302840b8803706560362ae9c5c12ba55a1e2778758ad0b4ff4a8856818a56069403856738016007c11756638af218d2b30c3250461596e0508136ac8b13642738758ac3f200419955f587fe57960b683a8ab931efc3e686a0ab5353ccad440f1857e14b438e95652a361e1c181830500e203c4216838527c1570640980f306c956764089660ab3305d4a8081f2ab2f20f44738888a9bf1434441817929bd56164e089a0aacf1484ab3557f88a60c22abec7f90d4155e62248308aae71544b6b5561865608c29eac0ef27a9557e0b59584aaab0a5cb9b40fd806603f23bfd4ab0efd2af63f28abc82cf23440b344838a36120a6b7d6e71add554e27e96d4aa8b1434b2d55438fba5a02a9dc5172ce541b6280906c96db0dbc5b64b9782722e5aa8ad4052f49147e331976687af23341eb41238a3e048aa84c02b2afd53be25296dca9b71274b5a474589821d12a24c3ab2df1359e14894489a8f359c6a354d986fa5a4aa6ac7e12d0d534e01a95c0a99f00a4acc54bb808a5672a57c29d2b2d11ee019847a944f0c2c5134b9b883e2e6a086c57f021927ee36489fa83130dbc0c44c09882e)) (q (ReplayFast.packedGroup 6 0x612c7f44473ae7611cc7f44613863a1e8404587170062184cbe08ba73109184e14a8729023a3f5c2668c248b570a6cb6b44d786f25c3a18ec31d0b56446c30984d70d2e12649de870e8c271a5cb8b8684863b16ac42a88b7223600c432682750c260c7439f84c50cfa0afc29693dd291e1f44183819f0e2a114c3a1867b0d6919f62d58613063a19f439fc85522365c5c9bf95c503320afc82a863d2f023ee40459266863b16ac30994850c9a09d442a88b7223600c4282805508ce1d7438b97c10f1e5554397867b063a27847ba92e3175e6174912467da5f64c1cc31930c8c2716ac3098fe901164bf2326c5ab10aa22dc88d80310c9a19f439f852d0fa24ebc38a87418d0e1d0a39fc8550b8a00c42828fdb0d0e4fecbe68743130e1e8426a93fd272654849c5467d90aa00c4282805508ce1c5cbe0878f0e5e1a1c48989e113ce04e40a58baf13523f54a9d89cd248919362d582950c264b040458fd28c27215401885050c9a1534b15805f2d9d16ae2d584992236184c9de86968c2716ac24c88b722361414233867d0d0a1a5c38788930a4e4dfcae28043305e124c38b878f0a42061c0cc82ad0ace1a9cab3911f13da497c4e286450c251c3e81b84af0966410a34bd4db25e24dc425790208d0b5eac25784b3207919f6b8b92f12ef260b22d5c8b7223600c48f7989704ea16ac15f852d27ba546ca4787d12b8a5a04183819f03ca003c001871509be13bc392845303c207a42bd88b10f06131440886b52ba25fd433d86970dea1f5c068947f0ac2163c3d085f3270516ae2d587a10f1e4c1a2d5d1ef116e446c01885050b5611dcbe0947f1312261426989e7134a19f439f9891260d19f6b8b93128b57624cc4b8275223660f445b867b1eea47bc01885050e2e0c74971885730d21d042d589e10a42224c4e095670eda0ab435395c52aad0c7638b911b116e19ec7ba82750a0a145c045831d1f2e131444998912b8a26a4156974c8b574e3c2d592248b5b1134a7f45ab93de6174931985b25c50c7638b867d0d0a19ec13a8203116e00c4282805508ce022c7cb8893312219144d189a91342243ca6b8983133227c44e385ad00c21cbcb1585ab30561db442b86a70e1e2054aed96b711c237146a68371061602d43dd831c9f2f40f4a6289a329ae260c39795c310ae3e5cc2e900ab1375614ab34f7584ea597cb8b8003002213147ba82348fa30afcb40948f0fa1625e8f788b7223600c4c4b93af0d0e626c3d0989d9dfa3becae8589b857e5a04a47852d28fe1c543e8d6e30f0e57443e888b0a75f4ebc0458ef71dea57429d7ce8f1d1a574239fd39b275e1e8432a873eb1335314a6e95c2b12f47bcc4980312f821a1ca695313aef24c4a82ad39b011641527ead2c501163f528f7d11b050a623413a91ef312b0afc18151efa3de624e98392c981163fca8f7d88d23de3fac04592fea3df1e3c38b8275052e0a1445b911b00621414964977912fe47bc23b8989130a27c44d298272ace0ab417f844d25c662463228536a3df0a1414b82752592446c45b977912fe13143c787170062141402a84670cf61ce411895632a72576c2ec8fb30e1e22cc35398913126224c3b689eb00be260c4cc8cb92c5616bc0bc817723dd624e9c2808b20796246c138643112638bc723805f0bd632e2c13cfed01164c02bbcc6612ef14b2638b911b0062141423385272e2e5a5c964867b2c8711dc4c0982701166062964d2870a4e08c41879741064a590c9714fdba592022c7ed588fb122141402a8467311e022cbe99245131e16bcbf1589181164b12c47c08b257d5de6b2f94f7034a16c42959681007e15e431882bb2ef1623614a94d3a55252d60458fc8a6f32554a5a44b5a6f2534c25a849f20414de625c84b709424de226bc52109ad622e42a872ea3c3478481c51d580ea475235ac70d0e26567435a882d0f8a0d92c44c179080102ee4c3891f0175621e3c6878f2745621634392aca3c301d48f05883900250c239dc2ad2acd135e42a87170a0a0154233863d0b4e2ebc26b89e108e21ceac40d6010ae6125ac3fc59b103d1cee38b878f0e7561f60ad9344a95b52b4918587ba5c6056c9135879901e1e0ac3bc6870cfe4ab2c3ac63703f51cfe39f84d30a6d61ce1f081348013006c00480d8b0e3056c0b09234b0df0284aa3586d9f225214817586b80ea3e42be6c6872f9a4feac34c85702b6244ac33d67d0f0d61961949600b0c71e84c2558618caa1e8429b472f8f1e1cbabe0c78f2f81615603d9854b0bf215c14d92e2b0bb0a6cab0585b90ae0524489583d889a60f2a69d4d3095e126c9bc5859901a203c47f5623931604e4b11585782b6588ac28d85103f560fec1f985580ea3f9ac29c0752065614607381f6aeef0a6cbbb584f81163e12c26c54d0aa648828fec7170062141402a8467290a15348fe962b1302259c5d785a9258a2f5c922584b8a2612bc282864b234e49eac24c7170f221d02c1ad835308f01ec7b95845aba604dac21c4af1fd1446ec1a911ab083274cb0288fca1cb00c4282927b02c24392c1fd8351ee560f614d8308aaab0584aaa583bb0721fe43895393a72615349c558398e261c4433986a2b06f5404b1e5835811660ce03a91aeb063093ca7d45c7806214144c5891500c2260402a84670e2e5f942e38742b05f010c248582da076) (q (ReplayFast.packedGroup 6 0xc0a4ccc2b91331309618a92c6975f05c4a934ba78f8a20b24f6c811101a1c424f0c44f0611271e1878313045d2706227926c8fa31f4403b808f235d266615e83648fa3464c03d927c8f9300fc20f873c8edf04d405487d88e874f04181473dab3a1cf239fc0372f8e004401f95228e7b08d438dc30f30191c3e3878fe7010e1c3c18e927c8e1f023c045831d1f751bc602097ac8d6323bcaed467d93065782326c44f0609143e03d8f70863b446c28795c50d2e0c72287c50f063a184e309902c8a1f446c15d82bf056e0c7424c87290c9a09d433e845924da143c35886970a4e4a1c77d97408d6312cc34b8527250e3a44ba0450f80b60d3c1a888272ab6149cb8b937f00860664287464da2360c74326827905760adcbdb849b09661ac42938fe48c9b446c15d82b7063a1264394867d0d2e149cb8b928726fe60bc0cf85770f861f5cc1c88272b51171e0b681f2863b0c7488d85c7057e5a04ae2806f0cfa55ec3268273291e01bc29686b101163bf44e346b19d223a4cad4464d84fe0e34394811d098e1414326930324821c6c7f3930125f226047198e350a36263436897268c9b022c7f7879f0c990c7688d85c7057e571403793dd0e520c74abd827504f21ac4c4e86b581163a4218ed11b0b8e14b415f9681291e0c743e8872511621e0c408876f2ba11ac6262873c8a1f11ac41395b70cca079c2878391042a089c114832900421c2c05586b10f9e151439384f48b8f624c2e386b50062270437845c78b8e1c3c13a957b0cf91c3e88d85c72b8a5a0435a87290e1e116418282ab0e8601c403584e5001e466c39f473d8346067ca7993e10f7a1f2440686a30e111cbe0b0814924c11c3e18e80310e7a1a1c9fd9823130240e49ce9375131a5f4c9c645c78b8e1ad438789990e5d270638b867f0f1a51fa397cfe70e5e4c0a4ccc71700622e9c0458fee8e1f171c387911a91c34e8c045905c8fab1e44c43476f9d5a022c79845c78b8e09d4101911b056e1c5c35a831d059e238433e8459307a27043b792e30faa26644f08811101a279e262871093c3446c0cc82bb056e271c26c84e524a6572cc3689e1062a0c4409b49e1a236572c15d82b7006214141b297432c4654224e3cefb2b51266677e8efb056e53cc4cc92f925fa439497f499988b200c428284670cca07dc09c8061303224323eac35113311dbe36382ad037a00c43c8982301161dbc33d880d104e13146fe8d490e1a0dc413593cb12861f544bc94f30876103c68849c188b209d401885052cbe0694331800330b207dc4e381392bde5f1a489d69709b2494a33ec31d0cf923862e3827522360aec15686b5063a149cb8b928726fe0664c1e867d08b22384ba08e9101163bea470c7170062141423388270ede4b8cadb866503ce0e4419488e12a1261b2470c9811316615cc0d476f806214143c88517304619ec38586a70ede27ac4f894d71352612429b88510c6e24023ddc08b1fe9171e88d86b5063a00c43dd88e105ee0be4489868727f6608c77d92f926123bf42e389c725fe1cfc332956a9227446c47082f905ee1eec15d82b70d6a0c7439e89c11dea3bdc7e892bf0a3a271c4f0891306c9278677b8999904e26624e3c2bb056e14ac331966d2b5213141c7955a93830c7439488e105560eac17c82f70f761b1c0de82cf0f22022c2628dfd1a920dc421e945f04d52666262955a91c31eec88d82bb0d6a0c74018850511c21a1c9fd982313163bec97c93091dfa24542e3845906124bfc03093c10cca04e4c2848e1a2360aec15b88e1069e0d5c1b1803f2b52597c28884c51b12244c3c88fd09227022c96091fd311e4b0c05285d891c3446c15d82b71226022c7478e8d11c1244e77a8ef711c33cd41b247bba2361ad4b8b937f0e87066439fc7170062141423394d30d0e4fecc11981913011ad6c4986b5063a0a1414b973906091cf67ee808b25951ad688d82ad0d6a00c4282870f0de219fc3c68477131227c43978fe51fce1aa43b7472f8062141433f84771302263404593e925f11c3e38b80310a0a119cb8b937f03321bc433f96428de33fbc04593028d6b0c7414b9739050a49b4c46467d9fea022c984447382d661ba18ec67d08e60c748164685916e621c3ce93a08cfb11cc18e911b0d0a0afc29693dd00de523cae2968103321ad433e879d1e5a3cacad4845304e60c1a33ec31d08e619f4342911b057e14b4ae2968127ba066435a93031fce19fc03794011312279c77e8efb0e7a617cb2546b5898e00c428284670e3611dc4c0898d0c9a1e74819936f272e499428d97272dba1a9c38a87848d0b11cc983831d08e619f401897c10cfe4c0a33ec47322360a1414a867d00de3bf49548efb2c9519f6239829725c6113414a8285063a446c1828309056e0aec12b9303260e4aa477d8efd0de209cc97c85272b511936394811d30ee38ca239c31d0c26022c23987a10c9a446c15f96812b8a409418e87a1006214147f78fed22fe5374c48464d899a22dc82d90430cfe205c71994051c7d184e25884af096640fa239c31d0e2e00c4282808b0c2611cc5d387a1099a40fc6c494c50536268c80694d710ae1cba239c285116e0c743ae87a12236133402f8cb308e617f444986451c8638a445981ef05760c12239d11b0f4222dc18e875d0116133402f8cb308e63f94c1397791fd6) (ReplayFast.packedGroup 6 0x365298fc3af07920f046dc4e7d9c1639f498f8e0c84b3096412f92ac82af055c0a792128d2751243494e0b9122382a81fc50d2be512f625e903e8de312bcbdf426f84de1bc2342c7a10d0954d62349534937b14044de408d812202324cec091133959de27d9676a5471944951568385365a0aba0d2872e81059e20581668cf31a4433c56278142589ac13c7ef304d187620b861caef313fcbbc4a0f834e283aab9c4af2ae5621e3fa958aaef714acbbd5885853a5c6a1ebc37907ad11ee280847a8c3703cc30d561181de58426bac5251ae95d760bd975cac1f0174b0747738a421dcab1cc0372c715f4e42284f49f433e847164e1f89565f4a254c5690952387a8c5c54f23162484c03518b89f6192c8c545a58c7216926d7cdaf00ca348ac39c52d2fcb01bca4795a8aa3f12aca8f56d388d25f926b3c5292da510be4558443085d1a4e6b392ea8d1b1a34349467983fe1ae433c586f90ee5dacaf94743aa3600fc15f91ed0e855996a8d806f2cc961b604b92e2b0d3139c3a855a783ea07dc1c381188c37186cad35863806602da957c291255d617e187837f29e56176aed80d0b0b701e490652cf85120a449675857b0360b1aba3d31f1cfa3a0e98f8e829c175d1c73e931f1c155d1e46088c91176383a741c8d51d054c7e46d88c5263d382e46088b91c154c7e4688e80a4174c7c99985532415241e17d838524f119fe483867f0d06439a3bbc77704a25d1ac24d653024557ce43b95f2b073197c45755758cc655d2c17c8792cfd175e28485d68cbf143432f4935849a19dc36041658642059449a895ab05b1bacb16582b87121fccc14c8f51059609e1b680b3064539c60a58ee69adf1a947a84c9199de33ac4618cd098c331846b78c91190a0ebc6434c9187820ed46484e079c0e609c70188c91ce15efe27c97beb04f231c46f8e109c0f236c46c88c11c0d608e01b832b046d03a607380e900d94eae88b908f028e42aa9c6d3ab275a18ec9c653ab8c7a19149c1471fa9ea4ec49c2864f275519e638f8678ad7f0d7cb5f581ba81210a4036461d90760e5a30bc61d0c2e13d2c0cc50d10ee59faba0c5272e8160362a180ef01555ff63fa882caf83108420d884e8d6b1ad4be057f58086149c2494e859d82025c74257ed8f8a1f5c18783150ab60362bf4c29d04ea1a5411857cd905a1c2a189c313061e00dc11a578185425f32b3dc16f2f010bfe38e850d2cf50b3616682feaf9b0c44187888302f21012be5c2a107fd5f061aa835306920d5c75d57b78e961a8abdac17b11065aeabd6c50d2bf15eae15f852d0e3a1e12b49c5bd2d25329e65383b919215e7e37d8496af0316dcb5a57798a1214149a746938d26578a25ec4b3097940fe81f84af0976405a81fd013096240fa25ec4bf097a4d72ba5c0430a4e11ac02d982f2e965ed2ba8c0951ea5548604795211ea55d3648088fd104e22941b257478cea1afa9cad3950c7e4e72b87c82707215b5e3258536ad3b58d4b21d6431f7558deb1b96b8ac8758d4b21964b81164302b21d63524f9590634b9010ac6b54844ca84649cb31a4c72c4995811e3d4a232d5211fcd0a0e141974908ca08ca3b6c76d1329548604a9520a75f14149d74f3184ea3cc2b15c0872281588e27d85fb134659daafec98d123502ee05d8474abdf0e04bf455e1a9420c02a9dc52b2c6926b64c689ad0e15270614d89c0a58f1434963550989f654ea4f1c4fd2a76278ca844991894e2644be9557990ee1d4a256c03b0959555628e85692fa6224c4c989c50c19548e2de81ab0261548604390f0aa3f11a42d396312fa55426283988aa7d35004acd93e8a9bb0de413154db8292535e0179750a9a712043af96f093232644bf64ad795ae0824576547f81d615eaa3dc29f2af106b629581ac9d6b00d4be54eb39d6a3acc1b24ebb9d7a3aec1b2545f88de136c27687572afa1d52a2bc03521b94ebe27c850122814e4e28b851522cd45d63d29174827f446409f90cea71f050c92a53718f4a62422e3c1990b8d4d1e22c866503f54c4ea3d814902c247ca97dd61f054e1d4a4f0c29f13c11db64f8876c8c9b0a7c32652cb826e04c40b683a2a58f220cc1448818f326242437c86f11014afe09b813107b20f8c18452718ca25a72933c653271d497e3e39456a4b304dc0c143fd82ea0cac1fe45578aae028c0694ef59dea055c09e8fb0a48b351c71f8e390db23522920c50d2a3d3e267c48fa702863e3a8fed1fd0292058493851fda4b2052c9a351efa336558a8e4d641026946ce156919b0b5946be118956330e5466e139826d06c902deadc898727fa247c2a98121013a5ff40c39747016d465e03d807723f1447e14e911ea3275e24971517fa9f6093c1b24c1781fe154460b511f84ea1a54bcf971a9eeb447c3878f74a23f1c3c8d9406182920182872d28f21ca4a4282bc7f11111415682b90470c8a413a447c88f026140f632a864f207540de28685590bf221acafe4fdd8b6205dc8e449118a0a00c40b089111fb9402e0ba844d03f53f7642c95109fb721dc33288fc9faf0a7cb8a4fd593321e127e0c4ef0bf13e8671488d51bf53e5e42c85da9eeb01ec9824f71814205ac0684f318d2a617277bc8830a1a1d6277acfa11f813a360478e8c9d5b576c41687f304693a461b28999060e3a3e21087869d1b01ec8cb4d118556))))) (q (q (q (ReplayFast.packedGroup 6 0xe046b08215044e01346a2804904a62b344a68ac906692b3656186eb17b12b261008ac587020cbc08c44898b964a42024c81104021b1c1c0871b083e110c0248117017a604c4a6846b0d8101262448049278e1b0a55bc7231b3a0804620838105f210745f58d6110020cd4a7480bd158a093c38d8ac90dd61b646f78da3156e338a564cac90da231446958ab71a6d2b266298d39156e34b2562cacd158a1b445648acb2c192b165638ac512d92b3637586d917d22f9c4b647239b3a1c8c5f58d61100253a45664beb883a2044128871a959b0804391841d05f236743638c4115aa0e041878801066a02f46b48acd049e1c6c6cf8beb1b4a34bc36a8da697d7204c5f58bf30daa339455b8df097e733ac55b8df297d7315469d8d4f0776017c88a4acd97d62fcc36a8acd159e58325f9cbf317ea58325f5cbeb17da58326b4c8111332501a3e8d2451a8e39ec36d8d688e4736743e88723060506c68e481b09b43107c2218b6915d5367e0f8811a8e4736744fc82010d8e0e04187821504520a740268bdd19ba35146b08e771022367ca5e894d09121b0436180490e4614b47484d9f93f231046f68381294239e41df92eb0f3a4bbc22c81169b3b27e41008c4107020bf41118d9d1bda36846cf819183d606426cfccdd0776017c8754d9d8702046c100826d04460bf44fc8c4107020c3c0f8844303d611649f08db91cbe367c36888d91b3a336402f8eda9b3f367c6f58cdb156f017c1dd8ec693f30e041878ab72bf6110c9f086810dc727e43718e3b0dba38e273ac67b30b64f223e8c0c527a10cb63e8832c9ce739cc73a9085029a425a73ac145293539ce0ad93129c6b0eec31792e325ce591c680805f20dd2f1e1c08118976b0cd43e180aa9747057c84f909313c6427255bc67b0d023512525c6bb098d1a0636384cc84030e04b0f9787156e358455b8ad506720804270975b018a13c42fc83812c3e013427984e900b60ccc3df97870d8e310417d82fd25f61e143408ba3149607c422c9771099a27e44578bcf154a4bbca7a8a571ccd292e02e805b160e06c45254ba38d8e508a55bcad506720804270975b018a13c42fc83812c3e013427984e906661f043e197870d8e0c3c55b82fb27c23a3c9e24ab7818a2b547198b0703e25dc455b86e50dce2f1c5d18b870afe62a45da4e3394fa1b945274201b17a0802718ce311c6639cc3748e749c671b5c3698e769c6338d471886d11c651b8e36f86e31cf508061c086c704fe5d6c1c083330f825e1cb0f86c71ac21b042358d45091208044a658bdaeb603241c0961f2f0e02f418798bd0c3a52f46b058c599ca1b3c62a4ca1992e32744618ca0a393472409758c399be32641de8c68a97b0934a5e58bd86b258649f098af88d61b1c264936b16fa27e45c0561988d61b1c263936b2c322df2688c7511a21616e37286dd15954f265678bf50dc22f726b0cd5f279239dc6b08e74ac1f0e04187846b2c022532a93c5cf0b9a2e62a5ec25312994d867ba94bc90b7216cc57518da2b63dd49b04c4188364634a0d8c4099973cf476a8f4319963c5a8c6d85b29d1332e14b885b18e13106c5e841b1882549c8cc4c4189ca13ac26e960e986b01d48c6460b986a3104663860b19ad31063038603199530d661b8c350c023102c60c075238562fe02082b700d555064219540b17b0e0420d833530b71efc1d15323b0b645f23d1c07922f11e4e3c993230f224c723c9c7a30f264d5ac5dc04100d562e6283850b224962a62438578a67f02248045111a67e0a3c1489110a0d3319c63885c918c925b6b06961e84870e0418783652d7e091c121894d819241a230ec24731510e5e4b5861c8563104c16a82b1072e25b44a657b389fa5ecac03c0270a9e601a016c5a70c7600b2c5bc72509e9544642a9510805b057427f802d0936154cb6157278ebe5c9ac5ac50508ed62ce2809862b163446c88c4829905250143f88750b15f4b8cc5791110116400ac57c70f21d562b6862808320dd62ae10d938c8b2716442c946338c6610eac54c2430041629e3ef86dd1035629642288aca7ef016c29693f6b0c7051cc31566789be599ac51c5eb07e6222a091c1232b364fea6e4cdc9075a3812c50c7d30f9a170a3a0c0350e81547e28d951eb12f1efcc4b4d638fc2012c2cd948a9ac31b546b14d5f9abe62846b086cb1ac9628637286d91ce5627e36e95b5ab6a206a6afc6eb0da21b746af589d8d92623ac4bc7cd0d45624e37e94b6b11f1d8c511588d94464d763ae93ca8e8b12d49ae8745202d622e3b38a23912e1ec43dbc9f5144519de3b287b113e6276c50286ab0f6e206a100c24d0cee0802b07d199074602842e0960eaf7f387caf396c6a31702742d48027231550d62d78482981b02740198143286a5ca25fbcc0d01622fda606cc0d01663222b74c49d02454f661e28d9285870b0c9ec55f393b627caadad6ed0f6125f646a83b3086a25f442e54b3add25342a24c23d05b6013c134538d86fe0a9a430c8610f6a218a6dcc30f06fe0d926d8c42b2b6910f61fb821b2f0d10e647194aa867710f419d843887a70f4c1da83cf079a327a1e9cdb1190a0f4c6dc4db1877a0eec6474d9b879e0ef46d84d958fc652ccb164d93886a5254b164d098bfa53d49c64d019a02364c681860b1b3534066ca8d010c0234226cac6030c0e) (ReplayFast.packedGroup 6 0x4f0c142860b1a5e4ed48b49237290a4d8a529c3810e36090cc188302949f42dc88c814d22b504f609e84cd0fa9223609c95ef13c5221e5b4812f2ac65d6a3e3d4a91ec11ade0fe8232827f293c09f8e711e2904fe0b081491dd904f635b81390faa31041c0813f1002587c3808695066a04f41ae87c7101e089c443888d11ee2e6cb818b69149e294c18e91fc94a73c440b08f1e949f0d841ae8ed11d660534763488787021adc09f961f100204f411387c70d2a04e456a85f5110e277e22c811a89e7136c27585f2827b0e0435b813f10020cd4b0f821909e604f43ea8303083a583c26246b78272310456a8381061e09d49c6975b0666367c3de85f51b424f0209fc4f307020c3cace813f0e161fdcbc380db2bb607f44ef413f827e13ce09c87d515aa0e0417e95fb03e2110cb1784f30bea1334130959d14a513ce1c0962f188201243ea849905f257ec22181e508b213cc17e95db149e295c35b814d1da2294c8ad46b7870242dc35b8eb294af1f540248ec72232294e38d86b78e161adc2624a4fabf631043ea849905f2110c0f2845909e6293c0b0814b1dce3e9c38d98bf00ea4622527d5fb18821f5424c82f90886079422c84f30702293c0a48eed1f621c6cc5f8c34949f3c4c80498bf3181278e739873d262605749c7473d9ce64eaa279c28502725e940998b692d521394277954b2eb601c43c3829d223613cc39e815f25c64bbc97589e322391cf68a0907922be45648b0915d0f42224c6d744f3a11e425c5d190a0827b04e43ea804918822b541c0805b002a13a402e84e109e2293cbc184f303e206c4583813d0bf21ff4153945d11e608a414e97030cda1c2c44384210c6a1f3cc5444f3949e13c4270805d02722b541c085f315d6116427982a7053a5cb2279c05d09e2138456a81390be62bac527978309e6005c002800d00b601245cb873d1a562bd239ec44305f21f541c084c50e7a587c688473d84525d8c39e4a4f89e2138402e805b0272310456a8a4f0bf2295c57581f1172e446c88b4a4f87022b543ea84f309e2138402e82a71b3e04e42f98aeb08b2222ca5784cc8fab1f54560804918820e0454a8a6514f214cc5299783149e013c7f34a5394f214cc97184f309c2294c52b82a71fce013c527822304ea1d54b7d9144952b1f5456084f109c201740248c4115aa0e046b284f109c201742f98aeb03ca116456c8bc316ee2cec54a8533023e4b8c9308161215d2b6671c92e325de193c56c4e3980b65dc471c8e3b029a5a4432a91409c770174857864b216538e602e805b029205846b6865524e535960f88b07027a17e4153945d1ac938d611e84d69be308f4a6e83790fc25c326f7c14902c249ba6f6cf030e3537ae7a98da7810241aa6d1d64925c52b169718e8d3159299e90a911902ba4d1226fc4df1f811f5656a83810faa1ff4533975b018a368c5624da598ca32541de8cc29b47367c2fa4ccba47e4b8a562c7d510022b54533975b018a1fdc3fe87bd0092310418782272bf6110c0f2871b16d262fc6b48ccb158a367625e861326a535a69e0871299972bd46658d2ba09202048f34ccb999605348e280812019332e7da8081231d2bd69719391029a4992562ccad1a5632cc29a939094cf2b143eacad507020c3c1998335019202f4afd81f10886116453388132eda466c38d81fd16b62534b80824f0f9e0c0c14e87d5110e605a533c381066657ec19a84592bb63594a7481f103ca110c05e80c90092310456a830f19960a745339817248221ac2d9966b1e065cf2533c333053a359419a8b69061e35a40fe8b5b317e1d14533826d046625b4127830294cf136c5338adf16662bd471a4d6984021c6c92f8f471e7a3bbc76a8889029634ba665c381066657ec19a84592bb6359462094e903ca2da422180bd019201246b4888b0faa0be417d8d9d0e363cf47778ed50296332a6cec1fd049e08ccc09869a8fab57ec22c888b07020ccc19a95db1aca3104a7481e516d207c422180bd0192012456a8da51b46204438d8d9d297a1f5427184ed0f0d369610098bf1b3a4d848c690b7223205346954da3911635943c187d51b3a1c6c7a38f3d1dde3c5c0a68d2e9b3b2d6c3a247d58faa5bec6ce871b317e4d826cecf471e7a3d1479689e31e8535a61c083332bf60cd422c95db1aca3104a7481e516d207c422180bd0192012456a830f302e221c3e387cd0b6a497c41e919b0d3617cc0fe8b5b317e136c1198745297a0be43c1911b0fab42dc8b5916d0faa39226b2c2750e261c44114813e9ac3181c93f413f97d60c0a09ec13d027e42da09ec13d24ae0554921413d829204f49444d4f901a203c47b4d478d2a1c4a69bcced19e2230467a4d2f992234b446988bb19ad34b667888d919a934ae6548cb70b9232b2671ccb3196a32e446093168db7446c87c40498d8e5e3402446d38da632cc6248a670daa52f465846d38da629ec62994bd0db6338a369c6ed0da62944a5e8c508fa31f449228d470dae1bbc6b24bf396b61afa5f3c6bb0e3a1494100878696932d245f38c510da2314a5f3c6eb2dd52d2662a8ceb0daa339257ac80f2b2e2b363ab976b2bd906c620f81b094af295c57a8b4907762a02564c4592bf52ade38d89f988865bfa391c547109e1f62113c1f12bf5080640784210e3501264fc8d9d0e46080455b83030452)) (q (ReplayFast.packedGroup 6 0x5a049da4c35997631dc6618cc5117a4b7c1708cbe9787335c63c8cd311724b7c1708cd0976b17249d68ba3919e22f46794b77a9fa57ea59dccd5187e181c67a49f9992e27e466a4af5a9fa046a373cc4f195e1bb466d46df8dbe1b9c6294ac9987a019463f4191870206445644a1d903228746044ad999a633343728c4c959301a4620813f083e04cc272812f001e01cc0248c2a8dc71b8c71842438702367c12147a38f46172c2e68e528f4739342e78e628e470cbc05e80c9061e2534c0984eb09da5db43914243abf604fc20f80690092310412181392bde22340978133001e1394aea8ab7159205840ae87a325a12b26845815f21d52ade87a8ab700f24b440ad920c956f45f40ad91c2952b4b44906815b2211090e09f8139083e01a40248c4116d2090c5298a65152a4b449268aa58292442254ac08914fb025c8a04a659f623d840a4900894af295c7bf8085205d295e03f809723b5294e4438a5314ae052c0448fa694af61b47ab4a5382c205347a68097215d221e9688161029a42a23eacd510b9e35723dec595119e4eb2264c4d909ba18c2154d0b525cd0a3e97792e70c8a4b8a121c13915aa55b40388c2a827f0e04024845b0e361ef419a8c4103ca07ac5b481f108ba080456a8243027e4b4474c80891d8d04fe09f8e8b1dca025c775413fafee0524769813f102617d443b8ed71d8a0aa41478d0084875fdc4098a6480d308040248c4115aa0e0420e8beb08b61c6c0f881e503d6204c3de97f7066a2da412182c5058e01a4264813f14c91326b338780855f5fdc409860b048f3b4c75280891e19090e1c08049083a116c0f28215858a582c163418b83ca107c0da413d883a093c38d40498316136c27080490702085408d8443027a091c12187bd1bda09d4199413d8faa295c0c58227042a0e0408d84592bb6110ca0d8bc70192221c53e84dd09b6138426c813d00920abc264962f14a6204c407950b14cb182c78044c9a8362cec100871b0c62204c3058a64855f0c3cb0f83330f7a1c6cb008253160d08565e387d5110e29f40c584db09c213641c0896d129a2a541998b77042a0c0c5f582af1026567424b84c8952b2f1c3fb87bd0316138426d894d0702221c53e896d0faa046c22182430e36093438584cc94fb0e0405e8bb48e3f342438f41b183ca06c2534ca7d14d25dc24fcc3bd18cd277e4618cf4910b22e466b418b8702277c0c542b3808e1494bef418b93f204f452b818b2f0e0ce415987d5152a253c442806317360e0419987c30f7a2f1cb0f80bd01925c0c38d81f1156e5db4c5493c3154a133430e870a956f182c317911b22d12a561c0818b06661efc3de961f2f0e1f541878421040222bc26693c12991253e69b88cd117233ba442c2b30702062c19987bd06725e1c52b813d156e2e6c1ac98bf2e0607c47b7862719a21ade4678cec8c4f233469642b397360e040c583330f7a0ce4bc3961f178e295c09e82cf188229fc53e8c9d187a33ac66e8cf1055e105463f80650c4e0acc11d94bd056a1d9467242b3827a295c5e3818b2f0e0e04b0f8cdd067233c43138b9b187a01946208c9d082a0b3c1008cf30ece0aca313ca7d14fe253c4a889db144a27eca758ce519e652f4100418b9592062c52b813d2bb622120c5c18b15aa04f452b86b71592165456c418b95aa04f44438a570d6e2b245cd95db044e062c1c08bc7065e2b045378cd3197633442c18cc710260abc61b8c7900ca49248c388c126fe01c466b862728fd062e56495db15ea062c52b813d110b089c6698ceb0a6a4c241138a57027a1adc56495db19a629f41c08ad5178e0cbc56088c711a633cc67884212fde59f441e9703152a571c7ee888495eb2b5409e8a571592576c1138cc119762b6665f88d914ae04f456a8cbf0a6a4c22157c0bd01920be420e8a5283172b54620813d14ae1adc56495db044e2b645cd8595186e10542c18cc7102629a4402830d07022f1c1978ac1040602f40648049059e0c3c08d844323361c6c626823b03fa0de4a6e8021127e093c4a5895f18f2062c1574ad9992a32742ca8c9694d329a42ca8a6e958329acbb68a6d0b0615fc53f982914e12996ace8f408d6f29941018bc7017a032452b813d00920b3c56a83812ee21adc10c962f04462b040108d9f0236506c22183032ee202f4064824f14a6080440997f70c163cda560ca5114d62b043f08beb09ae08fc53b46b7aee229945e380c914ae04f43ea804915aa0e041878af515b22ddc4fc86b696ef09d410897d512992b66a9c811b08862b6257ad771102a080c167838105fa0be457a8ac102362cec221871a967702f40648b5b16752b0652c8a511be229aa532cbc7065e0e0453289df10592996bb88bc7017a295c09e838114fe57ec0f8844303ca11646698c3d16ee25b456082010e3633ccbfb860714c92b0661e98bf049e2b0463f4b77861e01243ea813d14ae2f1cafd844315b229fcbb880c90d6e085457a871b2c1e2ceea5e8b078e16132257ad59d1e712b6613a8f3923351ade35b8eff0e352b0603291b0952b0e045e380bd2836367cb1780c92fee294a532d3b1118e324252bc88702fb07ac0be488798820e0444380c528322da2443c381022e0e0419a88010fee1efc3e187bd29425d6c09e87d50932310418781f1088607940f584592f4a466cb5488b1110e) (q (ReplayFast.packedGroup 6 0x97c804419195aa0e0459b8b351bb6377440094bd0669063645b85cd0fba2a3450189e902fa090c6ef417d877e217a09fccf71a66105408f83bf107252cc42f404d87020124034835908ba22dc22d81eb03e2310456a804d027e05f4428818d1976330462587dd151a28244fa8cbf05e614d496887b31b4a1cc4b178cbc831b0e04024806906b2116c0f581f115aa05f442885f5027e013422e88b703ca06f411d8c4119ca0b5c2e481910496172440285951032282c50689cb0cba14d40c6837918a506362fe8535193630ec4b48603031a3324a1f812f24d50b5e428823b070229bc5388cd319a2313464b82f306f2280450492d113ae25144fc826929ba58bc0278203199a32b4bad94bd199e1c2c356847d099506464288ce5116e06f42e48191049733ac62a82438a6a0bcc99541918b2a20644e4865882fb04fc0268381009201a41ac845b03d607940f8845d18822b540be8ced11ce32fc6758c9b1876334467787e10c0e28720bec13f009a0e04024806906b2116c0f581e503e211741b08c4115aa064416b824b054e528447381fd019202f40be8b5b0d260b6c4a6813d18ee31d463c8c7f0486320a16dca5f14d62a1c538824314fd092e11d8ad5150632046618a8119e2315c66a824f049633944a6859505e65d6c10184d685af0e04024806906b2116c0f5845d18822b545f582d7190106461c0835908b607ac0f281f108ba2b5415698bb03220b5c61f8cc319e2315c66a80650b2a0b6c8dd42d7849a07ac0f281f106b20d84a5088e714d252f4b078a5f14d62a1c5388a7f0d26090e3f08a1c83230e041ac845b03ca0ab4c5d845d116e07ac0f8823b0322239c3c1824305c240048df80812661090e3b3876519d106466788c5719aa339c1bc82db0a6a19da09fc381009201a41ac845d06c2310456a87f72f0e46ac478833503fa04fc0be8723008230aa0bec359001a248ca19413f83fa0d8412994430e450136363978d05ae0e04024806906b2116c0f581e503e22b54026817d17d662ec0c8813f2941064656c85f5048606446228c571862312c2e4859500ca478a16bc6c707020124034835908b607ac0f88ad510020cd4bc68a69027f1b1cbc686d316925f54a5e4069827e1b1cbc6813f00920e5c03441918dca337c63d8c39197a17240328190848733046788c7f159231542e4819185b646f20bec17d318a33720bec17d189e1b2c628417d8db21b9466c4069827e06440be824300d20e041de880105ae587a1dec13f1a8a1a0409f404d9c6601321cbc6c728390b5e36382231692518c33986bf17ce51c209fc19102fa090c09f840900d208040248ad507020e5c3fe888516ee0b5c1de88b713be32ec3f08cd293bf1ed45da87e119e631fc4ef8cea976b31dc6628cbf13bf1d9c1708c90877b0e0402483970ffa2ddc442819102fa090c09f841f00d2080456a8461077a277c6694b7791e220b216bc13f06ba0c3c5bb82d697471d9c7bd4b3b967602344ce92849677430c7a78097218d0b5e0248397110a0b5c0c8817d048604fc20f806904022b5423083bd13bf2b5465d8c2b2d024efc349947f198e160c985488583e223cc23042d7848606440be813f083e2b54034804919a60b5c45b8461077b30acb4080712ada1c7a16bc243027e107c0c8817d040233cc6208c9d107601a463f839708120b5c64a8cea85af327463f83bd18de0b5c67543bd987a33cc3038c7f15aa62ac59d4397832205f4121813f083e08046208ad507020e5cb178227077a22144ef4af58b2a4d0a4efcc991872338465e8cdd199a181c6728a1c910b0ef4113819102fa090c09f841f0402310456a8bb513be328457a8ba3110a334a5dac7df0fd6330259dc2db18b2315450e8c4a93bf0ef411389de95eb33d46618b3b19aa287467849df827e01241c0811b088e4b7c4ef90450112455a4efc13f0702046c223819102fa2b542fa8243083e01a4100804913be30d45e18cf093bf06440be8ad50bea090c09f841f00d2080402483810236111c61a859517863352349c5fd28fe182a1dec381027e0d7418787f715ea20b21cbc19102fa090c0348201009231041de867b072e34244ef8bb503e211843a988b70d2631c4676873525b91a4e62187390d26443a621cc7318da1d9ca7587b78e621edc3d64bb595aa369433d85f513f22ed42e492da976b31c487487530d25277e6208069048606440be804904020ef41cb8d0905aa277a50ec595118628724efc3bd1882090c0c8817d0092080403483971a120b8463643978cf6277c5da8c7118e6317c63788b9072e284c42e8c6c976b1d4c968955125d5277e968867b13be55443a992ea93bf5e1c101838115aa31c46328c7318b61f9c16d8c4305021bf46358c6d0ec6090439895ce877b06440be824300d208040248c41077a4b444ef978718d2088c5da8c5b18860b7463649dfa5a22b541c089df18d331ec16a8c6893bf587c11189df176b5544975869525d1277e6388c6518e6317c6378c430fce22e41cb8a0115190ef60c8817d048604fc1008c4115aa0e04c618da510020cd4afd81f1088e605c4fc95db077a16545da89df261d0ef664e8cf1077a31ba684cc7519020ef462d4ce58fc21f9c6784cd786f2535264bc6eb151932563b38c918a6a288a5e1d5db178616542e48c3d19e62b2445e860723d2) (ReplayFast.packedGroup 6 0xfac1f682430496080402f818d101e0aba0c6c04907d60fa411383ed2e6201fc22682430496080412382e525b201241f48381023202f406484410e36113422883eb044e0fb4b98807f03ca090c1258201048e0b9496f824f00be06341958289009a2004560852331762974340424380920fb41f583e9044e1134b98807f0486080412382e521d1090e1219108831b30fc61e8c371862063461946938d26315465a86ed19d51a4e3498c490dd2314a349c6ef0dd632ca144ca692ee22e5c1448ae115ce1654578467788da136c2fb85628c4f19dc669862719a119de33b8cf111a633aa340cc791902233c63f467791b21ada32ec65d210e465c8bb465d8cba418c04190928cbb465c047917a8cb3136c3ab86a289bf137ca1242b190760ac21ded76d07790a2687a92db05124aaa2fac4211161148e20e813d29f50ef623784db159a1a8a0a0c42111d6118a09dc929028242cc84b813b21950e6642393f4809b5cc402643978122025c7b542db8e8a12d4a234141828251f4843414182a60504842428ba54a0a2c86b425f8eb6272432e408d933a2cec046981c8497097c125424f8fee01241c0824e809b01241c0804d0fee093e127882c85af081c95642d58a46131a12fc089012240ba121ca7d1ec1013603f804907d20fac1f68381048601346cf811b04021134884824b9ffe022c995404d84860e04026811a80ef3bc475c80771db901360268049089a0e0408c832b2549090e12f807f009a01241f483eb07aa0fb41c082cf2bf607c40f28119019202f41958b690486092c17682d505ca091c13d9443048a2c3430e424384020b5c1218d0319fe341c3de8d0485af35fc6bd8d790f7a35f2100d06905ae08046cc42d78b9e17346c742438486047c6328c6f18ce1ef4638424785ae091c2e685c918950b5e6aa8d5d0b96315a125d2cf0495097e0248381049f114408d424ba2ba0a2c87042478faa3132100c5cb1b2106c627884eb0041064695792a480ff089c02483eb07da5cc42fa404d80fe080402483ed07d20facafd81f1089a0794220804d0e36204c123860b1a02017c7438ec5012e3b3203fc049070201fc226811a827f0d84bb3407f80920fb41f4813f2c8a0fac1ea83810232032405e81910362010403f4191ac8a01a4615418d919e0b9496f417d82fa052c0a390a082fb45840a1923480ff0d641b0807e827f136c276875880ff016ca7d940880d30104036404dac8a1324b438630809301a40268245070201241ac845b03ca01fa026c381009201a402694a1019202f41ac845b03ca1174473835906c201fc127892329f6138c0368c2a80ff62ec615404d809a0e04024806906b2116c0f581e503e2310456a85f500fe1fdcbc391ab066a2da409f817d3176294c52b417d83fa0d641b0824f12461c8a09fc381009201a41ac845b03d607c456a85f503ca31045b48a53031901fe1c0804900d20d6422d81eb03e22b542fa804d08ba22dc0f281bd188204fc03f817d1bd237dc6878d3d0b96165466b818d1402282ca1e89cb021a196432e85fd032105f60268381009201a41ac845b03d6079462085cf02fa34ec0c682f31be505f63f3804d0b9e0e04024806906b2117445b845b03d607940f881bd188205f469a8595031a34e429a82e105da19746988d2713962facb178a0b1abe20620bec5cf07020124034835908b607ac0f281f1188205f40c682f31bcd06369688aa5031905f66208049070201a41ac845d08b606f40f881e50b9e05f445b859519ae2804505943d1396043432e86590bfa4ccc1c0804900d20d6422d81e51882064629a80851bca51fc9bf91e282fb22dc685859519ae282c4e5865d0a6a343203fc13f07020124034835908b607ac0f88ad50bea013422e88b703ca01fc2e787e7077e20e40be92d11432284c50d8a0512d624dc0c883351002064c1258af519f22a6468d424b80924b441c0806906b2116c0f28cfb05e6347a0c9c415073106460de80ad267e05a203fc30d027e01341c0804900d20d6422e88b708b607940f881bd047606447378d5d179a34745e588050fc20de420a811f178e032405e94bd1cce1b645468a011412275c49c895f128a038c72d824b0666080c5ad826729ba51fc03f85fd0325092e3e188010af2398c23e86ac8323013409f85cb07020124034835908ba22dc22d81e5037a06446928cfd0b2a335c50589cb0cba14d46904191809a04fc08f8c4100920e04034835908b607940f581f115aa17d42e5818d03222da4121cfb1012e49820c8cc4100920e04034835908b607940f581f115aa17d444685cb025e04cc00784e500da2ada0c6d24d16d22a5209fc04d07020124034835908ba22dc22d81eb03ca07c411d8c4115aa04fc7288e571bc634646aa811f06f206341dd8d912c5e394c3728a991412251472a853505e6098c101975b16d2492a0c6d2d105e6395209fc381009201a41ac845b03d607c456a85f5009a117445b81e5188204fc6a88e4f1a2a37643ee8415023e0efc41c94d125a225bc4b882e5140a286c6c78a9902fa58bc3d1413f809a0e04024806906b2117445b845b03d607946208ad50b9a04fc68b8de1082a047c1df883929a249544b88b6914360cd43ed817c827f01342e68381009201a41ac845d116e116c0f28c4115aa1f7409f818d0dca1b640c883bf25a2)))) (q (q (ReplayFast.packedGroup 6 0x207436386d10b1238f4711867304921afca31848b2c7e1a7235cc7ff043e31e43a58dc5274e0e54b168f770f1a162436386d118424ea4711869d1c7a1ae4a27471b98ee1c6c62d4c83947e320657a8c2118ff07b465c4c7b9bfe0bd47214c7987ee62aa38dc40b086e0eac1d683b31b8a62ac72343e387c61c6a63bc2df081a10ea639c3ab18e531d68338e1a98e707846ff83ad078a375c1d28e4698df0e1417e845c98d707aca894c69870a0bf422d4c658dba082c5b649978b221cce2af853b1c451cae20684348d5b236c721460386fa0fa422d45ff883a0fc417c845a891338dc31b81dd1c8614d446f82f50862061c39986c7132e250c2448d4d06e24f3c4bd89f50bfe30840fc804b1f7d122639986c7030e38dc721853511be0bd424493cf12f627d43d987310e6a391c3958d8c8913390c46f8e370e661b1c29a82f50dfa38f462c8dad071a07744cb89db030e18dc218833d06d20dcc3568dc5184211f43fb86030c5e5c04a27882d0a82386c47e863128b255b465c81f70911265e46f897913e60cec9e787b307560d9c1b483710e6a37146a68d8d0eeb1fdc10d83328e6718dc218869f030e38dc31b81dd1c8614d446f843103f24a6c94a88fd0dc21fc46ad8d4c8bff38dc31b8e430a6a237c17a84310d8e1ecc39887351c8e36343958d4d0e1a319435381f70bfe5274317472b8d8e18dc0ee8e430a6a237c17a84310dfa10f471e8dc518b236b45bd82f71bae4a141d681f707f60b42302c37508765254c5345ff8c6e390c29a88df1a26071c2078431171a2e446a68371087625e44bd894313ea1ecc3d887310e6a1cac3998e471b1a31940fb9293250a18142ff8307132e0ab44f8877498cb0dc4a2c83fb1b8a4b8c10483ad18bb297462dcdd716f636b2301ce370c6e390c29a88df1a26071c218870d0e120e341228c5b017a07dc62e8e230c064e7499688fd05ee09d4a2c8d8d258a082c6e24c5d901a390c46f8637086203ac9e183650f86108c4168dd711fa51646e289f7075a25e4168895707f639846c64c5ba526180ca4e8e2298b31d944fd95f30f610b467218e2f0a6a4b8a165c2d10595315eb00849698a3005400280d080e758240394c4b86da06da623c5cf23e5311605a80b1145d310e1be83e908b931060878048987f1e041288786987b37f472083b31ba5054e0a98159211d30ee49a86c108de008261cc71d0f01062e073818a8517017409b813109ea58141f1945e83230a2c0c890fa98670ee462e428b83220a2a5e5c71d0a1a14b4b718c272a664fda5e3cae127ed2f0e70683b11be9156643c832b05425cfa26fc2450fa910fe44194250ab2137a0a1c139015a053c0a1923b17862f2c7c48fad186610fc4418bc6887f10fc5e34c379cd239ac4688e00986b1994480443f889a0a7cbb9843f2ded30ce0488fa4978f2f1c7db4c318cca5e525f3cbe7207d30b63fa975e97d71144aba4be79cb255125e5c15d02862f0c7d84bc7863a3ea23b6c6a90eda12b2247c8131022123a5e1c1430116491a5dad24f063a4baa5cbcf352e8110fe14f97132e6e1c84bc7843e96ef1f3c3df884d2b112cd61a7834b03712bd605a832095e3039c21693e095cf1d1c3a484f495c316cc27884e50d1912ee25d864b2df12b661be838504692a965528756959b0a84c114ac986de3652560c7fb0ab52ade4328871184d2a96436887f184d2a563fe8334817302742d485532b7226044c393e7123e4ff405c4a8186b20d2c14046238c465c7253ec23d05ba5372537c7df2e0929a6062975a94bb08f416c826294af361c6e083c11bf501ae2ec8199001e01aa2e9c55308ce174c4db89bb12ce261438a95a508f5294e04e9806943b23ac457427b848a09ea046cb3b011a441404a8f5494370fbc22f499d933a430250cc56f092d156627785592c29284ec0d81b493f3387caf39586808f011c35d84928e8714b43a149df8e3a5c4a4e4c031029616a4b6149c5899a5c1a4d3c86d0fb12676940829524e91f2615f826f0a5a09d4a8d8071060e000c00887c892e31e7c8d3940092df502401f830323da466a4b4c96905e60bbc652496998a60bd462349398616103c9f587a28aab1614070866d0cce06f42e28554926f106c47983db08bd179e2f390069253238cb3e4923871220aa446c38911ea5ff2442c4212a951f5621497c28f471fa41e2831e8ed31fd48c8476191ce0fb422e475b886223e4ba392ee8e471fdcbc5471b824e0e82369c7f707060cda07ac0f518591a7e6ab869f0fe223f235bc9d512b104260708539016615b4a33810887cf0f9cb1d4681b14a52ac3ab45d181a6035c195818089a3135426886390a9a1742269c56909aa134426984a30c821a044e2860d0ec21da4b78965309011a06251856909a2134c4c989a729a50abe32182ae8a471164aba43bd8d6a3c6a172c5e30ab50abe2559554851306649ee424f8da22dfa125ce0b2e8e384a123c1e900d9090e02185272fb9089e35a8f22840314ac33081a52a1d06364a38a0d1519046e4bb833a8193080c15240bd8d6a3bea03fc07f1d823c240458e9480ff01fc0488e8480ff3b2c0448e9c809b1e1445740498702046c024844d00fe089c127804d10020fa41f583ed07020c3cb988119019202f41958289031a09ec1b083bd0c390636b98804903ca113403f822707d2) (q (ReplayFast.packedGroup 6 0x353454c820d1c6d045e6ff837511ba535470d80cb2f1e38dc3ef881d0b12045c711411b9c8a37fc71788dd06ea088408d94d51c35046e7228e2f1bfe237411083950b12388c1688c2103961f8c1ba8c7b05d6353408b80ad018e0c8465c895503aa046a08bc38b01d6058c08b42eb9c8a60b472142219c8a37fc71781cb11ba2834a3a82211972075463d833a84432834a3a8e450396237411081dd06750886722837503962834a3a88dd03ba5a2c21b8d1308160882168c1cb0fc623741ba8f7703b6280c506895528ea0c8419d968b086e02bc689840b197208866eb83e31b1a0bac72141cb91ba0dd41d583c107860f141d68d8d1972391c6eb8b7b074a36b468981cb04422834a3a8c7684433ddca6a83951842386c2c480c70bda1fec399420d843208b43ba416398f637fc0de8b93171e0b446c6820d1c8a0dd40b18e2f11ba14fc6e28489197207ec1e3833b12f22814a6a8e1b1832032c10882210f1914fe46e83750fc60f0419d897912ae2814730832129aa207471b80ad1c3616243ff942f1c4512261068e451bfe058c71788dd05a236340de848928b2031472388fb2f1e0f2471b92ef0e720f7c0b38dd6891308347228dff02c638bc46e837505a2363463d81bd184207e42d088ff05320cec977897907f2281449e8e4685330f2438d8e4682c7083472282d11b1a31ec6ff81bd091238dc0b181ed03c63084689829907560f041d783c91b8a375c723837f0ffa0cd40b594b88533037c2078375086625e44ab89271cc237141bf81070532550c72383f915290a662cd8e1b100617944cb4107815a0334083859b1c35058e0b18dff041a39141688d8d18f606f465c83c700be1a241e3820312f6252414c4163841a39142448e370fbe0b446c68c7b1bfe06f429f8dc502c6200c3fe8e1b1c8e23441e48739067625e44bb8a0513d228fc4318c210b9e31fa0b1c53f1b8a0dfc1068e4505a2363463d8dff037a0ccc19b83ab015a05d465c805f02c6375c1f08e4711a20cec4bc8977124e24cc2c981690b9e386a0b1c2d11b1a14fc6e2837f06660cdc0ba8cb900be02b41d5820d1c8a122471b87df1bfe0dd463d81bd081610cc4bc8977140a249c499859302c6386c08f8d1303ce3084c3f86c70d9638f4124827e8a7f122471b8dff041a39141688d8d18f606f41e08e6112aa25dc34444899bfe0834722837505a2363463d86730d3a25e44ab8a050d7237143f18321015a12240f68c212982386c3ff85e5132e1ab440e44899bfe08347228c7b05a23634339869d12f2281435c8dc5106e1f8c1ba8957064202b465c805f016a386c3ff848925ca446440b92ef0cca157c39e875b0a7e14f4b3748378d8e1ab4b1644899bfe1ae46e2820d1c8a1f8c1ba8c7b05a23634339869d12f2255c1908cb9016a386c0568977126606f420384890ab91e361c5877581ca046235cc20d1c8a37fc1688d8d0ce631ec34e897912ae1ae44bb8933124e28140de837f2c3e5e3c05681751972017c0b481630b26386c2e78e4707c2375c08f8d1303ce30843568a3e8b2737fc1ba81bd183230840f985930c36388a37ec5172f651ae6101822303123712244c5c50bd6178c65c8e1b00be1f840b48af509111a760de86898d5a0cea339c3c90d3a391a244cdc5087b02b4bc7420d85a231ec6ff843d0ce636342448e4707920e340de8b8d17221f9439c86b91c365ff483388b70d8e1bf419d8e431c7a25e44bd89770ce225cc4fa89e90d161a243d687b310c22af410685010a2e1d7cb5e883713351ae66c684891c8e1ce433d83c9037a390c3a988d525d60cec4bc897712ae27a43c68a7310c237146eb85cf07be32e2244c38d11de4fba21ec2d11b1a31ec6ff81bd1c5e10f48d28e370912344c35c871b875e0f1c6eb8cb907cf049c21283e68d73390c39a8e2f0a6a37fc46f8c7b037a0cec4bc897b12ae27d473087b31b8a1b1cbc6469d87560f046e28223271910f6717838d1b1a37fc72388d707920cec4bc897712ae27a421e8673a34a38da21ec3c911ae398453987391b8a375c43087f70b9a172465c8e1b07be564a168cc7b1bfe390c3398e450d3a38bc46f8535087a391c47e877525be50e4168829f1c6e1cc49d3443d9c8637fc63d86731c8a1a74717853511be0e3440680bd037a10f46e283690e3625ec4fa86b905a20fec0fd81f709be36b434f86c70dfa1ec43b28e3c8d7310f46e283c3197231cc68991a509111a761c6869d116e23549f78e468d3b06f434e8e470eea0cec4bc89570d725e346e28c750f1b1fa41b4968d19011dd61c683ab078a1dd46e246b98e0638dc39887e50dfa38f436389db12e627ec7328dad0406091417b86b906760eac1e297871b891ae6398897b12ee27d44f487ad0eba5ef46eb83b310b91a7621e945d11de371461092df28b650e41b682f70dfa38dc38d8dad1c7a25e44ed89fa8ce7390c63d8dff037a0dd446d86b90ce631e438d8dc512f21f8c50298a7103638dc36386d1043e1fe43a595771c7919ce6ff8e4311b60dd440a81bd1c8e23e43ee92df05ee36b42068c770c0a25e471b8957140a087c40d86c70da238f433982490d7e518c292963f0d3a1ffc4008e1b1b8a0f1464146b99bfe390c46d8375102a38bc47f853525be0bdc6d6840d18ee18144bc8e37140a087ca6a8e1b0ffe1ae472387dd1036) (ReplayFast.packedGroup 6 0xfdc01b8023000a1a4434a87470e921fe433d80bd2a6617cc2a484791302263429f95712b625afc2c790f28a7f1a9c36096bf0b1e44fc7af91ad226114461cc86950db5137e83e80811ec9122e8ef9853228910de1cc82250d2a1d2c3fc88771246164a1fbc8770d2a1d1c3a488290d2a1a44112887706ee002c00287470bce0fdc21b85e30bba21ac3e884899022001c34886950872151c05e973c8873122cb58857a886f1e24a0287d087ef178c2f5839906ee220c11680370d2a1d2c1fb942b065a62c46308d9d03e243e421b8f9900ea460221bc14317ee32a21fbc0070bd61774441966e873321dc34a940506ee21ac44182d5006e089401180070ff219ec1cc85110a5a14ac29382db2e9202f43e8859f07ee50bc2f182e30872122426f913722c610dc2b4915089bf137c0a1815b029e176494444df81163e62244ccab196a32b465c88c30b124eca21cd387228a4dbc9cb93a330f615a43218cc6873321dc34a940506ee089400580050d221d1c3a487f909ea02f4a9988110fa20e621fbc69505b613942888023000e19ec2cf83992e7a151c2b3843707ee238221bd1371eca58dc89443f785b60fdc9a9808b202d0fde28898b5130226144c689a507ee40cc9b796f527410fde045905b110241421cccea71e5a022c76a43778d2a133216ac0bd07ee20f4407822d006e0894005800500061a4434a87470e921d2c3fc973d05aa0ddc1cc85bf086e552c442853e886f21e443b88e70306278c9ef8c61061225a49684399aae2131a1bbc83d101e00dc00385cd295636c4b3a88b52b6621e443b88e7060261141bb818313c631845a49119086e4c6216ac80f07320b5427a443781123fba1fbc83d101e08b401b8225000e1a4434a874b0ff20fdc21b887910ee239447388e3087256dcb3a95b306a60ddcc2287d1030631849744439817a1d241fb883d101e08b411286910d2a1d1c3a587f92e7a122421c443787ee20f4407822d044a1a4434a87470e921d2c3fc88b106a65cf421b843887ef20f434887470e921fe426f88ab114202f41fb44df8e8e1d2411280030d221a543a587f90b9617343e8855f28761084215947309bd17364719481069650ea2e5c80f001600143e58789073213d22afc8a511ce21dc43c87470e92002c0028617107a1a546d198410abd164e1848c2a8abf08b401b80070e9631840c181850b7a06749654439907a203c01b80070406157c21c94ab2cea22d4ad988b710f221dc473984506ee060c4f187d10b95157e01b800b000a080c2af88b710f221dc45188e711c6164c3bd89d309ea16fc0c189e3196a3184644869316d9164e10187d10b261de42df818327be278c2e5ccb518c22db4644459386021e142968c2a8abf20f400183f70bea14fe216842b0586137e1808c2a892b0d643608b60886f000c24c84370d02122616d843d800a000c29284910a8257e221bc49906b222ac35f82db0ade12521fbd67d0016001440788af073259e21f1cd4b1a8216546a1432191920da421a897912ea255c8dc83210f6a22621efc6c10d8619d445585290f0d04161b9810508750e96350829d0d350dde1ac88a30d7d0cfe07598a886670af46b34027804e154c28084b92d850cc61c584de85d71064170988a85c717b4ac842d186de629a165c0b31895070657a81c126f10a9e1ba98a7292a1caa0abd1f702a6421c0af90ca82a70a9c0ab8153222d0a9e8fb90c485335f24135429186f65234133427f8dee5d2213dc0eb01ce18d2133c7e130fd097e06f840f12bd08861bb82672ce2609a106c41d05f6118a0edc7e9040a0c7cb3882ca83ab1cd497541cb86da02bc3f483d128c9058e1f5948682370c7c35b8e64822f1cc43d9410b83da0452083c58501c20cfa067c1d10675032e7228dff06ea046c6e280cb141225140678381020e363408583ab2c5e38dc08b8e4707960ecc65c8dd7018a53a4be28a690f7e353410186e514ba586c6d6411787020eacb178e3706ea516463c82a71972353410183b10dca3172085c1071b1a046c6e280cf070239140658a0d28ea280c4998a09128a37fc71788dd06ea042c3fe945918f20fdc65c8d4d15aa58bc153833503aa386c71b8203015a10dc2ca85cb0dca097c0b483410116099a085c1071b1a391408d8dc50196280c4f48dff1c5e237472388fb0fba4bbc1ee83f51bae32e42e6885e820f033c722811b1b8a032c5069475140627a44998a0112d637fc71788dd020e042c72388fb25de045c65c83df1bae102ca22411783aa173419d886105c60a4439c8d4d02d210f471b410b820e516465c81d5022d041e1e483c71c8e516465c40cf819e35347178dff1842076c72285a1023637140658a0d28ea282c48288dd06ea0bbc21d83430215033e7178dff1842076c722811b1b8a032c50694751416241446e837f019e086c6c68107022f0ba419d410786ea0eac1e483c70532391c65c8d130ffa037c0838334819f046c6e2837f1c5e37fc61081db1c8a16840658a0d28ea23741ba80cf07560cc419982a71006391c47d8e1b0b921ef4c0b929c819f10dc19d840d059e09ec6d640cb9bfe38bc46e837517262e3ca6a8e1b019630842d0881d10421f7c3638e37022e3534bc7837f0446030c067861d04fd045e50f8e42819737fc1ba8e2f11ba535470d8b93171e0e0460c80cb022e))) (q (ReplayFast.packedGroup 6 0x50246154a3f94e628fc5684a7395960e145b14a5d91a2235c5e44a57948a23445194a3f919a2b3a50fc34d282527a6237846b16be52dc55849dbafaa2e224dfc6190ae923ee5f686dd17a91256276846f09c611ac24a475b8eb623ec5fa49978d921b3c5654977901e20f461347a386d21e8a4b9d10101163fda430c86115a125263f986a0927b50e4117493197da23045f849278e8e2fd45f488fb8db22b2a470cb0d161e233458848cf89da136c3ab82f90ee9229626d846f08da59cc35095ea91330d243e2882a9103130c5c24863907a524a430cab111a22b3a42fcb51171223445c547bd8f7a43b242ec4ed09d60e24be0845e906f0cb441487758eea2fe45fa88d116c520a600984e305f2502240cc81917922f344668bc490432a0c53d88cd14fd2076275801d03be49623dec7bd1fc5206640c8bf911b2300a40cc8d3119e2fd23e5cb791716234c5c247bd81164bca3ddcaf915de2304579477b8ef6232446d8c068f1b230458947898f12232446a8c0a8f132ffc45f8bf88ef72dbc4608b668ef3014452347758eea2dac4668b668eeb236c46a8c028b3b236c5e445878eea16742c38bb68eeb2e242c48b748e8f1b1c2378775158e1b843758bd50e8e2fb23bac46f0da21b543648acf0e8e2b0a3adc6d10daa2b3a3a3c7f307491cf612486c48e671ff411a471b8bca031c2ae436190220d741b0880f058a1e2a36dc4ed09b60a7c55246c3a236420c0408f6a8d7f200c2b046b9a6121eec87f43978d720e5c8a546b981224c2235bd5db01ad05163f088188173051405c46ad973216845d240b98a0200cc05c45a188da11ac2d0858914725c045ca469f8b06166c51d46478a56016c2dd98b68c7f191c9c1863f27091a761a794ca8d136124b784675a15e424c0a391408ce7323464588cd191d194665383ad078a327a319c05d0b6e5eb230ec16d033a5aa230bc89d109d18563278f968be7157c8f545d38be203342fb45cb81aa6014068459f8d2a43e22c7c8a92c7d157e18a80a92e7914460cb97b080471a542668022891312b489a443d80ea45e21f1c9312b190dde28085a70c7a5c9216ac5153121056628a937082af1e9496f41538a025c92011c377006e0894005800500061a4434a87470e92008c16a815702a605641a4835529021f443c4946309ea18542484159844a00dc1bb802305aa055c0a986950e8e1d242f9843c82a721e433188ef02a5055e11282d50046122447787d1017a0f8a0a9c1850d2605460ab815302aa05640a890968913008c1bb866688f7022499543e3844a000c34886950e960f8c1818c2b2b8a502429686bc887b20a43e843f7987e518c3c043e38d221a54b59825107ee518a16ac0230c6e0ddc01b86950e921d2c428867b087a11ec1f182d50116412216ac08b202e3e64828851505a911ee21e80030d2a122221ec023006e1a54428867b087a451431b8509244e4d4c0ae85532d9e11ea21ec3770d2a4e421f1d15b213644a48b185a70a02154cb91847a85ab169c284805502ba174a011c377006e000c34a88510cf60b54011843d228a4e449139353272e05742a985a707c510f68a2903300ea021c8ef965f2529008e16a8377006e008c00186950e921d2c21e848988f23d94047807b1f8a597c7c044798102022c04a907d2cbe433a21ec8510b3e365c21e90491eca405c7cc905100aa017c2d3863b0a2a174a21ec59f0116456c84d912922c6154c25985a70c765c9221cc811101a1f421fbc0050e8e1d24ab896e5000a1d1c3a4843d2ae22104b9e43e38a0226fc23d432191e2248a16ac37705aa08b401b86950e8e1d243a5855d07c620a4130869f10f20c841fb92e3087210dc9a7934d0a9e485a21bd84d086d10e66c28dbf078237e221bd02f2706305c91143218e8e1a543a483e3105221e445b87f9105e0d9c16a82610d3e00dc1bb855d045a1d2c25e84370642157c3a587490e8e00dc11682d506ee15741f182610ff21a544178367105222dc25e869f10f210dc19084790872385223cc55108f110e61bb8695097a00dc2ae85351c2d0c8619085531c2e385470d8df90f2e1ea4328863b082218ca190c5111b0a36fc70b8e151c3637e43d4863b08220f041904437886e10e490c920f0c96295a21cc55d2e9e163a21bd01524364d6c99d80ff1822304c1e08c1487c700dc1bb855d044a1a5421c84bd086e12241f185cb224a022c80a45f39022002c00286910d2a1d1c3a4878909ea20fc2e6c5b92e79172e2a7858fa026022c89143e38aba486490d83e30c9638a43758e2a89130ddc01b84890a22157e7ca808b212d14fe2dd973c8a23153484a808b1f2512262a8855306ee11e68a6808b207510e62ae83f7087211e49c192210aa610de21b8d4088f30f8c21b854d0aa2488a21cc55d269e4d3490b83e30a9e10de70b86eb1c310dde34a851106ee12f41fbc61307334044260934c86ef1a441128377086e14443e88695000a1d1c005874910221fe41fb80bd2a6613d43c4839910d621dc441803709120b8c349843908f214fc971815b30d645ea29fc53f25de056c8c180751f3d11e6973815b185110e6435888310ee08941bb84370a221f4440886910ff21d2434a83f7017a54cc0028747001613d43c4848905c610e423c9121224e44b429fc6450f4a38a223cc22506ee10dc28887d11022) (q (ReplayFast.packedGroup 6 0x1ae440c82471855040e07d80e109da136c5b38c070842040c1be81651886117457983eb14fe017c5fa87570e6e0bb4887416581c22d9c35c81b701c22d9c22680fb180e1ae453f881903d2091c6098aa127be2d1c08f83bf231242ac0328bb5119e2382081c0e116ce1ae459487e9020611340db8a7f07a229fc59480fb180e03845b381bd0d72206463d81e903e2304c5508a4527be278c1b680af168e171408f8164836f07bc40c4103965203845b386b9103206f408140fb8d72224407d82211921040e0f481f1048e07bc5508a4514fe037c1b680af07a206dc4ad8905282e040a178c01309c6305216cc46d13fd097e23584b48443230445d8c0281f71ef435c801f0016097c16c81cf0442576c1788b2b0fde20c4c1586c717c211c407d8b8a85e31ae416c81cf04421f9c45d825f0f7a007c005883130561b1c24f8b8501f7159437d823501f508865d488bb174103ee44884e309da1e043de86b901f62f845fc8b2b15a22fbc1b582090ec6281c96689d90aa2255419140fb9122138c2768781100e22ec41a8b2717b22b2c5f4830b06d60824338823f01f65db45d985391212254c4e7831f10ae1a2a07dcb2706d60c2c2a488070016007406b8a430166609c110920523fe254c44a80fb12bd0b6616c88bb117a2f1216ccbf9118e2f3212fc0e10d722dac45d8b6281c31ae407088910f11071623584c481c31ae42188775038a302c35c846f08da11ac12f94390fe651ac568944d17de327c5fc837105e208fc5a588090daa26fc8c8830d08162ee452380e112be24fc13487790e025f5212fc1c50f7a1ae45f08c9f17f2073c5d487eb08e22e2cbea85650d8e1bec56895db17de0dc4178823f165619c410482632cd2329c49f41cf801611b400e87690fea5ff443083831929071635c8c9f038a073c19b825f05b21ae446a87bd08de11ac3c48ba117b2127c4df93cd0fce2e145d98be90aca202c29c89970ce22b2caed8b27061608243d1895312b224244ea88530d150b6635c88d5086211bc236846b28721fcca3591910f122e845658a4317d226fca2687e706e2202411f8bb3168a14e40708585061a102c1d9895f068e254c4d894c10ada2c9c23f8b8f28d107160e783370d72071416c825f0f121ae446a87bd09da138c23591a31272235ca3587849273138cbea86fb17bd235e24f8b84917f2e4c5f2847117550b6664f86b8838b1ae464f81cf0389097e23687f510c232642ad41c5866e1ae446a846f08da29ec3c48b0d153e21844df840d17422ecc40580e3117e2f64a1c87f315964644a268371047a0b645218b45038a0c341d9825f28a522fe35c88d50f7a11c45c285651596576c1b8823d164e082449c486188da179465041cf8d7210c40e787750272002c00e88610ed2576c06c48618272002c00e985c8d7f10b45ed41cf839e0cde35c84310ee9073e19b81390d72235400f800b19921574aed81cf0d7e1c043838bd9046a2e845938acb0412173c90046bf827233242ae86b911aa1ef42358ba1170a173c35f921e90bf11c45df449f97b211c45d041cf90be0cdcaed8139199215743de846b2faa073c84d849f096248720e7c3cb0d72235c5bc8b1916e62e4c6ab8369036e26fc51b895b16ea073c482810690bf0cdcaed8139199215741e586b911aa217c2e78ba090bf04e466484312426101c3de8f950112483414f870f24651afe2508f94866f3334aed81390d72234421887bd08d6297445f8c1302861afc6698ba50aa602c452b833710022f7423884c510bd0cde1c088bf027210c4237846d289a50c419b840304360a6c43082ef2211334e23688039006158a35fc13909d6136c23686be999b04e435c8431199a33243ba4ccd8d7223542ae8ccc999f2c7c05a8b98988b311458d80af147133365d080b5164d32f665f8cbc999313ac26d846d0bf21fd42b04c9f993e235446b8bc48367546c0d94c1389d6007409a8c13026122fe45f88d1118a302a35fc6bf0bf1331e3fd846d0ab533162c18a332eda2d52661c7750d713306237923c997f32fc46f88c917a124f600f800b127a08da2ceccc10b3a2f12660c8df11ba2fd265fcbff11962f1264fcc9f179932f65b788c716c526fe236846b137d32ee2378205040e2cac5f08cb990021a8a653c9d70f1e281a650c7f50ab532762378c9c993f237c5fc4c9d8fe61a8a64dc46f0d361a8c38196728b33071c2cc4c998d7213ac26d800b08da007454185f911a229fc3b495db0fea3256068856099232fd45ff88b917f1320e4618bf4990313ac3fa867698ff234c5384c7b8d72002c00e80d101b207c43b4881898eb007c00583891d5931ce414832c8e67007c00587f90e6529be1f693fe8b23012c2c88a6e98bb13b42718c5b883a3a3a614c73115d9308657b8af3119a2bba60bcae9157e2c1458f81db17993056a04832c9827187ca304c11a256474403d93548e732f6439c8bf8848f004c271824697ef23045ee433d964e2ca44608b2c84d72e945d088c117550996135833d04c92b5e56b8205040e2c8a5c8cb6b0d7211b4235877516c651ac46988bb16be2d645b7847f137e2d525c7c7750e022e123bcc77917152e36213949894bb297460188dd17992bd65d082e58ff60b9245fcc07117e300a56ac80d09da136c237801909c6210caa69056957b2bf417a8b0c954b) (ReplayFast.packedGroup 6 0x1bdc8a240fd8026546c02887bd17f21ae407e87a11eea41fc083c0811ecd03f63de8f7521e102c6237846b3125014635c80fd1032071402840af84122f92028c0fd020e02c407d80e10f7a1ae4237846b023610840a08b8917ea04242318385070e28fc52286ed00a202bc0b18b0e815f03f408386b901f6046c21080b108c60df45948387148a03841c28a3f06ce11841d58bf505ba08f40ed826918422504bb28955015e29fa084c0fd0282041c058801309c605945678385021105960a0816483973fc4259930482cb03f435c80fb02362e2412b8165016220dc181416588de11ac9e6871105b5050608386b901f603f408d87bd08de11ac3ee88cd170a0594b538bb30b1a050456583790dde207c5048945289223840b1d3cd0e2212d20a0c10701621ae407d80fd023603843ee88cd170a050416781cb02c5059608380b10d7203ec07e811b01c21f744668b8502820b3c0e5801309c6290c0b2810915950596237846b02c9072e237846b070e29cc5218165ad5e08f411f88e1279a2fa20a0c6b9119a041c07d80fd0236108405880e108c2118c1d5838706fa29cc5218b270dde168ca4194a51842280c1f78955104202be0578c4a8237301c4668bfe8207012c0278a3681fb040c0e781070712203405880fb0f7a11bc23580fd10ba117c1a983590842106c62e8c272bb62cb45a686c50fb61fcc1dc88bf0aca046a07ec103020e0e2405880fb0f7a1ae427684eb09b6138c00e83ab02ca1264bea85650df61c04aed882d18ea1d443ed87bf023610840a086bf143a1e14ab282f91eea4afc1d4840501fa06de56b8ac3155a082c55440fda1be439c85f90a50a06215407e90e102f6422208dcbff15a62fc45f28b2d0e620dac104811a82cb040c0e7810701f61ef40b2982b117d0596058810702060e240a0880d017a0594237801308d60bc49e681b70e1a248c19687bf2a76507a0dbc1033056041a0b2c38902c7004c27181088207041c1c480b10026138c0818109841a3052081c10702c61fd449186c70ed2040c05883890d7203ec0b28141101a108422f80bd0db60eac237846b039604240db8c811436088464d870d279a0b2c4698a4315962c341b681da836f1ae4058810701f605941c4842108be050440680bd0db6040c0b187690fea248c0e581090d8e11bc27184db075613b4275800b00320074235975d01a2286c110893d1936267438681b7279a0b2e51e836d182d072e236846f0fea513426d87cb09d600741f583e9026a17dc33b8221065626740db8a3d157e29c40288ef5292d06de329865725fd058e35c81030f9602c4083838901f605940a0880d0842117c05e86db09d6136c00f85f1036e327414d9439238e24f43f984eb08de11b400e944d02c604d409d8c7f14f506de3de86b9093e234c42f8b98820702c408383890d7203ec0b28141017a108440684ed09d611b4271846b020620c4b80882d0df61efc2fa88af0c5a1e1407389988207041c1c497fd01621ae407d81650842117c00f800b003a040c084946907d60fa4383870101a608cc3694109963e234c5934103862e02c408383890d7203ec0b28141101a108422f80bd0db613ac26d800b003a17c406b8103173228f45e280b30212549c42a8a711436088449e8c9d2406082c5df4109a4661cc43ce8bbf0e0248c2081c3170016007406b88d31742040c521410781c21ae40838cc301c206dc58b87e90d722d8c0848b512faa159438086c70df62ac45ae8b5f06d6082411f87310ce259a43cd95ce8213038407d8b6f137e2d540e78b530f7a11c42c08b5d28721fcc5c88ab123220dac5198051021106deaed8cc2823f11b406685e5100502c607086b9023e02c4083cb5911a62d8a081c5c90b2e02cc91740b181f6038408f8b6f0206073c4df8b5316aa1f9c05881ed1466041c33095db162e0db40598554820f07b40e7800b003a1adc0e78b5303da28cc2c287e7037a1ae4aed8b1706da041c0598925245e255442c94c08163047c0708103039e2d4c07d8b6f137e2d5427584db0016004c271801d14c617e42e780b12bb6079c58b80d900da02d488d90968163298c5a9800b003a28cc06980b10b0a48ba08fc10301f613ac26d800b003a0e240db81cf03de07c412385f901a60cdc22681cb174e047a0e5c4db039e13ac2fc80fb2bb62eac5438b2d0b9e02d41e8411f889a11041d581ef003a073c0f884eb03d204c41238389101a004c4df80f706ca08eca4c81cb2bb6047a0e5c1cf037a576c5478a31162a2cdc52f8b3901be16140e5411f803a002c06984eb02620b2c5458a2f14b62c6c08f80b1188d0b2e186801d0016034c1658c4507a2173c51c8a93172a0db406f8c4b082a0d1a1e8d323212d0b2e1868a6b149a28a4536841506da037c165834790164faa19bc1ef003a002c0f880d309d607a4098824713c61c8c5438a5b14d628a49ef80b314be0ee47c7843d211d088657488d315dd06de3de86b908d61a5c26287ca82cb2ffc4698bd082071ae40818cc302ca206435c88cd03e2290a0b2c6b902ca330c05e8103119a06dc40c83370442037c54f4337803a004c07c844308a608ec648880f06ca26fc07b422182060dec0b28cc3089a1ae44668805036e20646488a9f03de304c9ef8821168a047c1868839077e10544b041b783d220620b2c6b90eea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde45468a09128a27d43d987ad0eba1af45c0823f0eca1d8c1348aff172611e421588b4846706e410180fd032a080c08e846b05b6131c5be8b850e6241649cf9365011619fa0dcc4ed09b6007c00581b904a208cc1178757198109460dc80fd059e11bc00984e308d60944a0482bf10520b6c26393cb170a2d445c0874706e208fc131894112aa27443d18b1904522df43f287311cc9094614e829b01fa01441ab84eb09b611bc00f800b04a20a2c2fb9421046a174ca37872312010d5e1ab885b07ba44949a7807b23990f767ba87c686af4bdc186cf75020f41fc0839146851713ac26d85f104a3199419641b9a55a065607e8051032a13b426d81b904a2047410389270ead09465ec86d517a9081e2378948837303f402884ed09d6136c237846d09c6007423588110d821af41af835506b2094403787871ace55ec0dc830711da227422788eb0fb258643ff811d0be258141458ac52cb6428c53f86eb14f50656276846f09c611ac36786e11cea2fa436086bd04a21e1c475830681fb2b440ca8be1061a081c07e92ad0dc22fe207ec207032a2f8407e8c0315a20824bc68b2a840f06545f08ad108d60d5c57b8207098a141a1abc30d032a2f8407e8c03101a2b4427684eb08de11b4235835704122cac18787f72f0e576c3ec844f07ba0c1c42793cd2aad0d5e363830d032a2f8407e8c0315a20b3c28386fb17de08fc1ab8b2b2f0e576c1fa844f07ba22dc5418b6b1696074420596a286af0b3c1b58357127e25044a189d713a225e42094507861a2b442358b8b009e3f347e744138fda0b3c237846d0df62fe45f789fb1cca281c588878f0ec60be435c8c0b16d6208ca2689f716950d5e363826304ca08fc0278bef0df62e2a186c0fd1806007c0ca800b046a1fdc1c18ad1040608ccbe3829b061a20b445b86c7101a11bc23687d910660b3c5fc835716d60c1c2838c0b082614cc0e28b8a8a0f22dc237846b279a58144748bef16962f3411f840b03ba5a8a209c46f08d61044511988f0eba4f2c5f74357916e0b3c47a82f911d62f345888c0b0a6a1064c45430d81fa300c00f819500165e3411a42d78026138c156876528124d9c7ba916c832b03f460184ed09b611bc3f98195074a06ce3ab869a832b03f46018ad108d62fe43808b8b009e064e299964081fb2b4416784ed0026138c1bc819501fa22dc0c99409162208f45fc830706061bac227845508b258bc595982d141225144fa826928922e2cbea86f70f0a2fbc3b287b1010202548ce419381fa06545688379102a0b3c237846b17f21bac0c982f911f24f345f7823f05ae28244a281b304d10b5e5688bf90dd622dc1bc881508de11ac40d87db13ce0e920d9cad108d6013c2628b8a83272b445fc86eb01fa22dc0ca8379059e13b426d846f15ee1d5c16b81930cb204743ed830c832703f4184844f15a2136c276875715ee0b5c4d58bf90dd622dc0ca8379102a0b3cb3988011982064c47b81b317521f84186ca8d0532282402789451716537437b823f17dd06ce16c811f148e2a0c0e6804b00be3d3a0c9cbf90dd622dc1bc846f08da11ac47693cd289a2f345f78b4b0a6a08fc97194dd0776251c5418a0d28de53545d440fd832a2b441bc8815059e11bc236801308d61ae407080fb017a2dac605880f084203f417c93cd10322fe44678af717de1bac11f82d729ba24fc4a3896b141a0c34b39880129b21f64a268a83182620cc5a583bb03262a8c0f4861f0366468a186c4ed08de625c32c96ab0fb61ffc5dc881f0b062ea216bc203197503f658880fb181603f4b148b4b08260c340708b6b084222bc3df88b315a208f435c819506f2201440a82cf08de20645fc83032346186437583a515462ee403280e312ca50444a2876528922fbc37b8b8a832b2b441bc8805102a0b3c5f086e505ae2c4411e83570d72038407e80fb16d6302c21088b32c5217f45a5830d082620648d1861915462ee403280e30b22258c4b289af148e24ec4a28ba9032a537438d82d9037e0824339435795a20b5c588823d17c21b941bc82cf116e2a64504894529ba09a4101820900962cac5238307183213ac26d801d089e11640248a6901ce17e40988aeb15050b5e5688be10dca2054167846f08d60b5c45b8a99141227d41ab823b047e2fbc36293cd0eba2fe447c87ad05f21cd457b435797c22b4440a86e505ae22dc54c8a09128a0de4167846f08d653741348207009e2bdc5c582f911f24f3458342d797c22b44237801f001611ac07080fb16d6302c17c93cd0e162bdc11982d683b70d5c0ed45038c6e32f2280c5950b4112ee1c58af088ff05e4618443d89f612ea20ac6eb14f90fbe210876087d70a7cbbf43e98a0e54421e8c3c91b350dee4648e82828f051c8c54141895e05021b3c0313169099e1bd8266868f0e3c9e943378a0662e2160c8f3314509be160826e86431fc419042f18a82188a023c525008d0b7621097ee80a3214402842cbb0b25d3205bc147016d02ee01980ba84431404b61420d80821cfa0edc34f310105964f6955a82c71434c37414189f26262000c4af0001046e23497e2821359ecab540fd80a22b44009951b01c22dac5fc875d09da136c271846b01fa1ca43ab875105f22c443c2946b18060de437581090a662e2cb6c86f71495042616787af13e6250ca248b8b2236) (ReplayFast.packedGroup 6 0x2f2471a8b048b332ab41798b268b2307c49f6458d89363fea2c5c0312c39161617982e1155516063ad8ac717d21bac5f6456d89da002c00c801309c600742358c3f18761e02177c56d15960bbc5b1456d85e60bd45584555a5a24b8c04880971ead1406a5b85008a731b1c36b888081fb004c27180fc8a6311bc65c4507901a203c47c45018a022fa43658bd88a0323ec36486d117b90136026982087af01948df43a5874a2f142988b84874b14cc29a8b7886af11bc235873c8683092437f86c085bf2af416f82e116c50c361a7835f05010b5e5ac8b050b322a5a164c6ad0592166c2cb8bc8859328f42808a44832b0b2451d819514710b2616481950b162e62164cbad0b2e2e52103c4eb08da138c23585750af203cc31841c5848a5c820d9c46d08d603cc2be41958b0a15fc51e411d823a075c0ec8b58823b28cc0ee8a3c81fb615c16440fba812606ca964051a64a12bc993404d81fa11bc235804d0d8e52dc02880fb023a1b1c12f81070da2276a08ec0fb00a211ac23780fd009a1b1ca5b811d096a1b1c08386c92faa2df2083d7d5170103ee235846f01fa013436394b717d2041c5fa811d17b21b3407d411d89da136c23782070fe6087c0d9410788d611bc07e804d0d8e52dc5f486d701f75f545c2405188d611bc07e804d0d8e52dc27684db2faa0b6c5c28b810da21b245c48b7d00a21fcc17b81b280a32e045c284e309da004ca04878500a22bfa026c04d0f7901463b2901b23a602049ab404d809a014407d811d01fa09d4271801305ee502408340b188d602c2083c46b065a0c746b786870163131434b8b7c80a303f408e827509da136c02687510026138c0ca80b105fa0beca04832d08b2113402892eb15ee360c0834195a0325d4c89540b1816203f408e827904e213b426d804d0ea202f40e28709101a0c3400984e3303656a4b4e40b181fa047413884ed09b601343a882cf08de004c23580b10d8a1bfc3ba951b0d723044196819511f206f49e68697170a2e2457f8b7d081a1812145c5332b6906562358b6316a214cc81a411d89da136c0268751262a03f408e804d032a2fe45ec82f709c6004ca0492f505fa2d8cc3b821b05362c9c1e298b0832b138c276846b08de03f4a5b811d05ee1e1402684db0ea206545ea82d716110656235846f01fa52dc3988bef05ae2c4208ec04d09da136c3a880e101f703ec57b8c2915dd03ee39c87370e6a2f82070d16b20b2022c9cf404d81fa13b426d846f09c611ac08e88b701c2014407d8b6b18160bf417d84210eae0134a5b869b0f0a1efc457404d89da138c13a86f9312e013208ec0fd08d606548d28bf5023a1c1408b8b84823b2fe4167846f023a0bf417b83a516c62c34400828a823b2fe427684db0eae2bbc08e8cc104060d5c593428b964e10341ba93d8832b065407e846f08d646941a083d7074a1f6c261846b08de52dc14584b50a664d4a145cb8905162e021ebd1a509da136c2358757023a33049b28203096a5f545c58b8915be2c641abc3cf16d90d0607e91a5032a1ae427684db08de09d437c870503262e2c5c48b810fba0a2c3ab8adf0cb21ffc4008b7316320f3c9758ac9089e101c05680b31202042c51b428b859e0bf417b8b5115fe0dd43b2881b2dda1eb20cac0fd059e11bc39491a5051609d438286a31002064c5c58b8916321cdc1b7962d15be283417e82f728ea2d440ca8afe832711ac978819285171ca4235811d043e5f543a28b8b0e6e2b7a0cac3c50e55045e978944a8207004ca8d832c81fb03f4028811708b208cc0ca82cf0a0e14e447a88ed0d8e014445b846b098a0a2c081819317122e4c1eb8357106a280411d8341237225740b2453988d61314145810303262de451b81d9051614d47df4507822e141c07e435786f20d5a283c05108b2004c271941b08f301b419644138eca2fc21fac2030e521a8a1eec80d1749045e08b819501fa0144235846f060e23e49e681c50e210d5e134948907ad045e16780bd01fa01440ca830704661b1c45b846f08da203441187d91066045c4748357038a104c0278b5117260dc420883dd07ea02545c0843b0ec65e72209c80d017a11bc236805110461f6441986c7116e064c5a88b9306e210441fa8b81047e1d8c134977d112d0fd63638051116e11bc23593cb0dea1d745be87b7112d0f76237846b311e288c9ae8b80832711ac0c9435788d61314145c46b170a013ca25411781fa01440ca8823060e08cc36388b7059e11bc236846b11fa4f34a26811717d22d8c5e28b45047e077420596a5009e09462628b84822f11bc07e8051032a208c23688fd289a08cc16781170a6614d45bc8b59167a1c041b8840b12fa2efa08bc46f01fa01440ca882308da23f4a26846b060e4f3440680bd0fb20c2408b825108de03f40288195104611b4a268b2f08d60c1c9e6882706120eac1dc8357162d045e40680bd08de11b402888230fb2209c363846b05162cf40ee811707560f1458a8357ac5e555a08bc051116e0b3c971833b053e0a6c4bd989713ea045c5a0428b901a02f4237846d00a2208c3ec846b07660946971829f0536625caab4233959611ac2628ab525e2064a0cac195037311ac16d84c71569065607e8051116e0b3c27684db08de004c23581b9040608cc39481950ea21a84ae482070fb60b6c2638b851712)) (q (ReplayFast.packedGroup 6 0x1f8405e80af12ee03eca528df102ca280c1588af9048f255420e82f9304e164452440fb8b3603ea0b2c977118211bc23684d7144e08fc1da8931169a204442187d8815f23cc35c846f04060ce40b280af0ff21a8c4bb874b067a08143dd4165840611bc5948209040a2f7457987f92f6d040e058804d00fa23cc05e86b904ae0c840c6810304060ce40b287f9015e2ca41048bdc815f080c19c88f30d720de446080af084259f49f196ad0bfa08cc1048a9b2de62ec2119ca8b2de62c72057c0af06790596101846f12ee1a8419e820917ee2f92081c04d0162095c179807d11e602f4190818d0d72040c0b2418d88de11b42c09619102209a43fc945482cb01344798321017a1ae4956873312ee301c2b6826912621d8c99b916d009a25dc2b68f4511e61ef400984e30e1e446c9dc981b048e20a453788a482070bcc12b86eb0fc22304956873312ee09a4498823f1ac6135c07dca490b065db45dd407d81620bcc02680bd07ae03ec37583790fc208cc1708c971412251403e826902060a64a6e804f047e041a081c04d01620bcc05e83d701f608cc03e826905c21f842378203067255f41798103031a2f541048b248207013cbea8b7d04122c6203ec0b101f61f8402682f3017a0f5c11982e1192e28244fa86eb08de040c29a87b30e5205941018fbd07ae013405880fb0dd60bcc05e823305c21f8464b8a0913ea040c29a87b30e52095c0b282033076126419c83792b6a1c5c3ae85950d722144237801309c611ac3858ad727961b14142940904761d04a4587932396116403e928a82cb0bcc37587e106f214d4ada875d192e28244a2825708d6537411d84c502c9040e05880fb0fc2013417980bd07ae08cc1708c97141227d44a28a0123720de4375825708de2f4408182fd064609fc5e0823f0ec6098c1fa87ac84ff11bc236846b102209fc9e587d9074a2c1441982ea864713b4271875d0f021ec437b83a485fb11bc236846b2b3a1c2c3ec883310862e8c59e8b05082e25749e54103816203ec3f0804d05e602f41eb823305c2325c50189551412251435c837904ae1524237846b10ea1fe43fe8bbf0e162c7c10498270646105451e8ccf160a29c420e93cb03d6040c63542e1918223645e842338fc21bac12b854908da239c16e89770d721ef43fc87fd0e6623645df8b1f08e208245bc92ad0e165ffc2d082c90b060cfc5d640fb87ae02c417980bd04ae01340098bc90a6a03ec16e89770ff21ff43998bdd1652082495a951b2236437207dc3d7179214d405882f3017a095c026846f08da301c46386b901f6204413486c7046607149fc871284d311bc235856d0d7908ce05882f3017a0f5c5e48c07118e1ae402682570a6a03ec408846f08da1b1c37b8bdd038a1f6443987fd0e662ca410492c3257a153496041c588de11ac419884305d62d1c5878417311903ee60380bd009a13b4271878117da1d8c9988f2f26ae2adc9d2870f229102c602684ed09b611bc00984e308d603ec45b87bd0466071462e982105fa0beca8d87870f0a59f4a5b86f90dfe568c196844d111602c434b866115be446c5c283a50e6a451a0e2c8b7009a0b7413482e1038a0ac445b826905c2138c00982ad15490b861ab804d05ba004c27182fb28121614158c78d161909a61ab804d05ba152400984e305c20bf417d940904d213cc158880d17da301c587876b1e0913ce421841b07b60e8a158c2fd05f602f41ab82dd056216645868b0f16262c2ca2d876304ea13ca2ccc35705ba16162c284138b32104c5ff45998ece1dac5f442698f7a2bcca2d87070e0609a22c2cff3236a01d487e44f3a56243f2158c4eb08de002c236801d07560fb422683f310de036409a813b14b229ec52f8a77150e0ac452a42e1838a013417083f107b60eac1ab82dd07ae2fd45f68c07161e2d1c57982b18ec6090415843d784c20132170c357009a0b741c2801309c649e422e9409083e09845fa8bed180e2c3c550876305c20f5a134caed08e22b7a07dc04d0d72239c47988f10bee1b1c07d8acb15a62afc56785350b2a051450589cb04d206f432d85e50c0e2a22134c04d0d7223cc2fb80fb157e23c456785950d8e2b2c29a88e715a613b427182690f022b1c3b1938a84d31ae44798abf11e22b3c2ca8145141227d4565853511ce2b4c237846b04d20b3c3d8875d0ece4f2c55542698d722b2c4798abf0a6a239c569846f08d609a49e58aab0b0a1d9c99842698d7223cc55f88f1159e16540a28a0913ea2b2c29a88e70a9213b400584e3003a1d7462e87870f620bb455485ff0c060e1c2cc8a2b01ae076405991f881f7013435c88f311ce13b4237846d09c60e1431180fb102209241ab86ff18ba1e1c1d2826908b601fc4344269870a1524005801309c60b1403695a903ca07846128f1b09e63b8207dc6b90c4603ec6158447009a239c27184ed0f02004c13440fb809a1ae447384e309da1e0431180fb06590a9655b82a481f7004c27180fa8c47004c27184590c4517de02686b911e623c4473801309c6608422c85f70c470bec60a45f788d611bc2b686bd15962b4c55f8581158e1d8c29a93a084d354b4a04418d86f208fc36c818d04d117962fe860103662aea2c6c4a10b19174e235804f28a1173e5fa8583176514c611485308b932d4c0e88a6a8b4728e40eb8b528b43) (q (ReplayFast.packedGroup 6 0xb6c21b934c821b037c0269821059e02f44bb87fd0ff211b403b86b908de0064c2c8869048e20f46a988e30c520434128818103560cb2128c00b003a077c0ce9548821b17f4005801d01b204340a881b3833a278a086ca7b14fe29d453683750dba18141a189ae81bf0134c1082cf017a25dc3fe87f90fb611b403b86b908de0064c2c8869048e20f46a988e316b22d8c5b38b5316ba2c5c29a86dd06de0b442ca95b51402282c3ae943d1396037c2fe96350cb5037e236846b116a59d41ad8a910afa04345aa4077803201340d980df00ed091e00c804d30b22ada0ecc019009a0b7c17a8b7b1689074e593945918f2040c3918a4315962e84056804b0b2e04120e6cb2907822bca0e4c7e1163506fe208840b1699040e066810280ef167403b8b588367140c65f8b5883230ba417a8aee83171d743b18165a7962d7a03bcb6711b22d8a024cb7b15c50066c10801908b231cc026801911e602f4227845911ce01dc02484eb09c60074235816514e22e6457487fb00be06440e681bf147a062c54b419188de11b48628eb707761f644218b3c82cb013400c88f3017a113c222845900ee059453d8a550a6a4b8c0d990c1052e06420d9c04900ee29ac00c844f009a23cc47384eb09c6007423581d9039228a4526818ba89e18acb37818a83233bcc55b929682cb13ac26d801d03a6430402f8aef0a6a4b8c6658d592f2103ee1968d6f0d4a0c747ec401980321ae407d83d702ca231c4608bc882cb320c5e240fb803202f402680fb0ff625dc35c8bd117fe23641308c0681f7006405e86b9009201345cc8ba1118e23645d58ba501bf1fc44bb4019817a002c03b8049009a11bc2368013003a00640638bab14d6203c21082dd2cfa304c0b2951b01b22c6c06f844d04c5037eaa089e3166e19841db8ac4818f0134057c46d05c9006644880bd0d72002c03b8049009a13ac237846d003a02bc460801907da0f6c1f8844d026a031c43780df111a517453580d70275037e23680de818f230444884ed09c6204440696e3126229fc3dd876300be3b6200cc04d018e006444540df958209aa063c049009a178c0c84019817a012402684ed09b611bc00c84e3018e178c1ee954c818f02f4005807700920134275801d018e2e94535945d15aa034c09a89e2818f331c026407988da2bd203bc04d001611b400e83f300f203ec05e80c70bd60b0403b80df29b25c0c56080d6818f03ec05e86b9018e01e402683f300922e643fd85ed12ee222c5e880df08be0e245e488c1178903ee063804d009211b447982511731037e1f984ed09d6136c237801909c60d7420d841f2a9a596a063c04d08da094402480c71472076403c8ba10a6a49f2063c63700f201341f9804928b2031c58d80df175603ec45b88f117421ab45d28535072a091c50091b9036503ee5d5863709d6138c5cd863101f62a4a06fc8e72e15031e06380de848f224431b84eb09c62a4c31881c90c0e4a4a0d9c3e7166e30242fe860103662e5206fc7fb020501e602681ef009201e45cc85ed009a01246638b9880f307bc271801303c201b4026804909d611b406f88910c6209445d08a930a6a231c30386b92286477422c80792659037e024804d01be0c3ca3787fd12ee2eaa06fc04d04ca07840f581bd0092091c45b88e711e2292459680df180e24ac5068f76848f0134123826583d607bc2368261059209463fd85ed0ab5091e35c804d00920fcc12388d90a6a09847938ba5180e1fec4bb424797422ffc41e82e281bf2eac5538a490ff6040c06f836d28d906461308ba4820711b42f6856281f707246b040b180f63db2024c049015f1ef4235869704a101f6593820515dd01260268261009101de02683f303de17ac0c2404982061b1c05882f3009a01f447980bd0a9213ac237800b08da007405780fb00922ca41b58191046629141c381f12e0601dc49b83f3101e4f8c09b827e8467012cc13967104c901de27180130162013403e88f302061b1c17980bd015e03ec0248b29048e01b46038233161e0dac0c882570a9213ac237801f001611b400e838703e21644b8185ff257e0fcc117807704ff29fc06c826390de04ea123cc0704662c3c1b582f3017a1ae41238959128a098c132823b047e012c4988a4510220e1c3ea42478fde0c7cc1383ab17362912119c7ef06d60bcc11e84190ece098c49f89411296255415a831f304e01941d58a4517362a820c8c46f08d60d64204841d18ba107c2108b0f0d8a2a8411e841300ca5a64131404981f602c4026807d017a1524237801309c611ac3fe897702ca0d6c1ac841d3036317420f8049161e1b145508a45082601940258f8482cb5284479800b003a536453781f101a503ee02680b100fa0bcc47980bd02061b1c05786b90a920de43f088c102ca06443fe94a106720df44bb80fb1be2135c158823b047e107449894d914de2044c1b419191e62cb4210967d27c65ab42fe823282cb013403e88f30d72230405882f3017a040c36380af04ae13b426d846f08d605943fc87330e16091c1428755058206449e680fb150e0f345134191850a0c0c0c842478d8e23cc12b824708420b74b3e96ad2ffe17f413f85830d3e2b941c381f107e2117a13fc7e1294a37c426b8a0116060d14a1e856a848f1ae407d8af9294a37c450182470561059647986b91182) (ReplayFast.packedGroup 6 0x1be4351853116e62ae493685d2820f02d403b83750092013447288b717e20bd42088107164a043421d8979140a206c3f080af173d042e05a807706ea012402688e5116e09a45f882f50822041c59287fd02162834a3a843b021b07440eb8a7728b22902085c8b708de629c40d8bd50fc21a6c5cf8877198d041e1ba962d1b2628341e183ad28ea29dc5a1843b07ce071c54e40b58092013447286c70dd209a4083407780920134477801916c62d9c03b86c70da21bac4f44077803222dc026804916c623945b7807711de2d9c0a8846f08da02d43ec8843165e04745108a0510ce04340a28267198902d600c8049009a23945b788ef16ce2d8c45b87fb0ff21ff45a98b5d162e0b445008a0913ae46e44ea811d165e02d45af89fb15fa2dec56d820b27b502d645b8019009201344778b6716c61ff458b87f916ba0b4450189550ff62d4c0b28ab10412609ca538a33015a02d40858a6282cb013402488e504d2006445b8b6316de23bc5b387fd162e1fe45ae82d1140246e408e8b2f06de1b743fd8b530fb601dc0a88ab708da11bc43484ed09c60d5c37f875d0f0e2d445bd853308e22b6c88895b482a30c3c1888b17165e0dbc3f1811d1442281464b881b0d8e1b444f4411d9076105c237846b1746225c0c58afc80ef0064024804d11ca2dbc5b184ed09c62044b718b5f0ec63c8403b8f3f1e760064026854d021b331c5a940778032012402688e516de2d8c4088b5f0ec6204c5aa84e309da5b8c4778b670bc62d4c2c18f3a8093012405e807680930124026846f08da1ae44398867017a1f6400c98590d71041641e87f12b5d03261b483ad13ee0c7c16780c88207094459340fd848a03f206fc3c306750126c1082cf00320134275846f08da02f403b86b930b2091c43480492a3220cc42180df02062d645e28bd1167a2a5c0df811d038e2c7c08683b1020a29c2081c01d09d6013405e80770d720064123846d08de616443480492a32210c06f813709c618c4081853516c62d1454f8bff0c0e4b9c15483ad14f62c9c082d65b28b207e2081c4eb009a02f403b86b90032091c236846f30b221a402495191086037c271863125c6608400c804d040e331c081819502a204141d883ad02ca15fc58d945914d505965369459163904165aa857f16a5037e0269821059e02f403b86b90032091c236846f30b221a40249519108620cc47f87f108d6037c0828b6316de2cbc29a841703a61b1c1758a23311e2bf43ae8164820718fc08141d396de2d8c23782690d362d7cc4e8b5c820b608402480bd00ee1ae400c824708da0134237985910d25464419884301be07740828b450a6a040c0a8c207198e2ce42bf8b36820b608402482cf017a01dc35c8019048e11b4026846f30b221a4a8c88331086037c0ee810525c60cec29a897517fe46e4604864125c90416c108049059e02f403b86b90032091c236804d08de616443495191066210c06f81dd037e23fc3f883b1075a0ebc0828a7b03a62bba082d82100920b3c05e80770d720064123846d009a11bcc2c88692a3220cc42180df03ba06fc29a810514b605445178373087625d48dc8251965a08ee237846b1746225c57d875d0ec64f2c592415188d6077c945928d21ca431a082d82100920b3c05e80770d720064123846d009a11bcc2c88692a3220cc42180df03ba06fc47f83832f0e080c082945914aa31e42988a51060e29d43ea86e104765a8a082d821017a01dc35c8019009211b4026846f30b221a412395191066210c06f8535040e331c0ca8103a7124d3489f831d251d037e02682cf017a01dc35c801911fe1fc4236846f30b221a41238b59178a2f4459e81bf01be047458f8723015a04341d883af14e22ba4a2c810318f228f455f804b020a081c0ca410da5c6043419d411d875a27dc971810da5d625d43c8979a81bf00645ac80bd009a004c27181bd023a07441c780e714e255a4a2c8ac5075a2c7a024d821059e02f403b86b90032013400984e311c625dc3fc87fd01be01245e48bc5163e2efc1ba82d11402280c50689d712aa51d473089f715d22cf45bd9409060e2c1463b89fb037a04745e084bb05ad012606f804d30420b3c05e89770ffa1fe423680770d7211bc00c985910d2091c41e8d5311c607740a8810d174a2e8458d8b9d0a6a1814971840d08160f045808049166d054606f81dd009a02f44bb87fd08da01dc35c846f003261644348247107a354c275800b09c600740a882510c5a09840c2976d01ad098627584e30c5a0064bb681f884a3037c0ee815109c6004c036846d017a01dc35c804d08de0064c2c886911c609440fc82612c0a2072130c46d08d6043c2be84c5074a161c8ec976f227d0946271801308f10546271801300da037c0269821059e02f44bb87fd0ff211b403b86b908de0064c2c8869048e20f46a988e309d6002c00e80d903ee04c40a88ac527be48ec53d8a7f14ea297c1c98604821b037c0ee804d30420b3c05e89770ffa1fe43ed846d00ee1ae4237801930b221a4123883d1aa6238c0058013003a10b408688b50eba546c12880d904c20544562865d14f629fc53a8a5b063214d4c4f42618026013441e842d116a546c23680bd00ee1ae4237801930b221a4275801d30a259bc0dd4251817a002c00e846b065a077c06b82c90306065c2628d69074a)))) (q (q (ReplayFast.packedGroup 6 0x124477804f01921ff406f80cf061e01dc041837509c613b447286a70f0222dc237846d015e104403c843b03a2075c08f811d0fc2206c50091b9016a1d8c44b95b51066023c76c87d8816b10ec05a810281bf1a9c23786c70eb662bc11186a080f325d48dc8979140a01dc208808306ea013c0268049116e206c3da87e1112e1d8c03c40cf819201dc0268019021902be064807701060dd4024804d11ca22dc5ff82f5019e02bc5069475087607440eb8a8728b22922057c083009e012402688e517fe1b4403b8375116e206c3f080af1755033e02680c90ffa0c3c03b804911ca11bc236840f081a06fc5538b1310860f841f38b7b0fb22a1c57c805f078e3b1a064c083009e01dc024804d11ca22dc0648bff165a1b4417a962d141a51d44fb8b4d019e103c55383e7150e074406f40cfac5a2834a3a89f7169a0dd46c9843b0786071c54383e7154d032602680490192006417782cf09c613b4472804f0d4e1e0407e82de819301dc208808306ea013c02688b70192033c0738a21144a2814a3a962d08761b44081c1031689039e03b841101060dd4027804d116e11ac0738b45020610ec4bc8a050a7258b2081c1d1038e29ec1f38a9e81cf020c3f1807708220dd4026804909c613b4472804f0d4e1e0445b87630da256d444b889b2c5a364c3dc85fd140228341e180bd13ae51d4355843b047e09040de81d7038e023c0738a2914a2293452c8ed90661039e024804d0bd619a2067c07701060dd40278049009a239445b8b27162a1b4406781030f6a206c5069475087607440e38a5b07ce2a2a067c375144228945029475103610ec3f081d103ae2c6c52d871b145d032603b84110106013c3538049009a23bc45b883b019e2c9c064823a819f0dd423783ad13ee364c4bc86c7315e255c3fc86a104060622064c37514422894502947513ee10d421d8b270762075c3688a5b145e206c38d81c88107013c03b8049009a239447788b717ea301c17a8763082203245948083168e20ecbce89f6810701dc024804d11de0324594836911ca301c208804f17ea1d8c17a84e309da1a9c3c088b708de11b4188884301ce0f945bd8b0f0482033c3ec87f9315e2f7462c89fb13ba51d44a8843b01060ad2073c84306222ca41b48411116e13b426d846f08da0734579843512f225d44ab91b91cc2225c5ee87b50ff20c7c3ec82031e1e3c641f586a28193012402688e511de301c0278bf50ec601dc17a88b708de11b418787fd01922d1c42183e10fb2033e1ae83a28193104441d8897144a51d40a2837106e62b3c5228c7928b22bcc53f83af019d013e03b8049009a239447788b708de11ac0278bf5180e2fb417a841104d21b1c0838833108607145a3853301ce2e2459486ff159e0dc40648145886a10ec1d881d714fe5164522410780920134477804f17da2044237846d020e2ca4187810b8ffa1f62083c049009a23bc0278bed102201dc5fa82f511ca301c45b846f08da0c5c0738b47062221a455b87d90ff22f740838b7b039a07545794107809e012402688ef0ff22f7403b8bf505ea2fb44728c07003213b42718787161e0d5c3b38733060e2b3c10492ba81cf1044237846b13ee20ec064c97523725a6c44b935d161d013e03b8049009a239445b846f08d6013c5f48bff04d2104436380e7164e1f8cb168a01140628348dc895528ea041c064831106aa2d14362883b12b903260268049164e23944088077116e13b4237846d09c621a455b87d90ff22f647308aef01922d140ec8b7b0f0e0d5c0b2410780ee012402688e517fe104445b80191066210c44b8b450eba27dc1ab82ee81cf013402488e504d21b1c03b8bff082220441ba88b7003211bc236846b061e1ff43ec88331086219c5a280e7140228348dc9475112e02d43ae93cb05bd039e40d87e1281a2e8205ac43508760ec40eb8a7b28b2290a027c0770092013447288b7016a042c08380e7028a05440278b2d155a10440c58b231532181450081d1038e46e452d8a8b02060f9c41d8b1483171bdc0c98b18809f20440a8814500ee0dd402688b708de11b43f1962d141a51d44fb818b0ff21bdc05e8ab70fb21a8c421820316662abc0278298831722dcb168a0312aa0544073814500ee012402688ef0032007c00582350e2612640c58309036e2db4a5392b321b20f041e1948514aa17ac95c418b828a01dc45b962d141a51d44fb87e306ea012402688e508de11ac0b293cb16f61d740df8aaf168256d421d8209012a0a620b2c01f001608d4408804d003211bc23683071df221a4152415181ce051440880770092013447288b709da11bc23684e306ae1bfc37c875d0f0e02f4434815106ea05943f1962d2b6a280c299895516fa398456f415180ee0dd445b804d16f60bdc968815102cb2c8c58c87df051505461ba87e3075a56d42998b32828b0bd403b40e780ee013400c80e7021b0bbc63c819081cf012402688e500ee20443fe846f08da0c3c3ec8843037e0dd445b810d140228348dc9475087620443fe846f08da0c3c3ec8843037e20cc23581d103ae071c073945914922e8c44b935d1459039e4198a87145229345d1838101ce4fcc52c411f823e0b64514411d803201342e494590b45043602688110ffa11bc236830f0fb2219c55b807706ea22dc00c98a710361f84a068b9d0dee) (ReplayFast.packedGroup 6 0x14a42de963f2c0a2f4a19dc52d2dc657420e2c05b057e14b4bd5806f291e58fca31824103890ce688d907486470534857431f828605248f8431989ca22143c34317abae0592188c50d03a616d412086910d322f2a11dc199019d082e105823a861718f48a540e3926a038a17fd2f3248e02e490342fd85420cacaae42f9814602842e142f7907a2394444426391ca59f212dc78516c20b1212cc2e52a9507fe8cd820c83af096412d9032818707fc01b805b041a604c11a81d7017e030c13142ef98a6313c36e8c5484b709647fd825b1fa10bb62a280aa850f0a1c954425984b24cbc12e92b485d70d241aa8281138d0ba60e9800b0b990b961ac946316c10b8e8a3971522950b8615f806a85bf3e3c0b08f9485bb3e8c0a58a6480e7076403942d9a95a0574c3e415182a2073a16bc2a11ded0b4e4538c2285a30a84b8a42418a1a0902164d6ef10e208f2160c4f909f6449215ac0072351097e390825e8563453c0a09098855313e4a6742a78e3a6064b8992ee854b16c402d964d0a5606b4a7b8201036e15e44229658853313f427d915c852f1e443cc917285170a7cb64427f857e040cae8426b88d2259c4c6972684d31524a20906084cf02e4b9c986284cb21dc6a78be684c75fecb1e426189ba136445581a70c69082e294820a84bf16ec0db425185425582126c80f01426114b02944d2d1214f45d74247885a58fa105c5bb0e4a06da0b2c52d0a1a1c7407381d32dc6059472c820a84831c74ade423f8b6214ac0db423d8a52070411dc5292dc64fd40db423380620512105c8830ea1082614f886d2cfd081e3e4832c8017002c323420580162b9a101c00b0bcd0776005958e83b3002c8bf40f5801603d2072c00b01c9075e005894c83ab002c4b641d380164fda0e8c00b27e1073e00582fe839b002c34641c9801658320e3c00b2bc5071600595948383002c41f41bf801658e20dcc00b27ad06de00584f4832b002c9dd4021801600820c9d2a325410646150971a831b029cb9e418bacd659ba0c4c6f121910596005850d27ee2b84151966a82a3130c5c141458a9a5fe408e411f893626f208ec4fb2dad04362a6864b0441041eb258fba82072044c3c40e78e3a14b4bd596e30d5e039a07ed61300e5037e14e97e9310a09d406f82bf2bc1039e005871d0a5a016c2868bc72b99038e56680b5238d037e296871d2fd20afc14e82750f0e0c0441e8f3111ce51e2067c16b16d10326157913e818f0eac1d38c60816b092437c9462816715042a195f917e502be3ff953c8107482c04193210aa24832041c54d0a9e482203ec4af0a6d01462c6805080f3236c153407780160934129802080cb002caa597d31161013e6a294630fa1013623485a72add012603d91b6803f1144480401d848a1e1200cc34f2a5d004e16993791cc1002e00c801d16c601340058013003a2fd400f804f0d7223145ff80bd12ed007e363846f08d61f143fc850103190076009800b0d8e013c35c8019009a11bc235877b017a25dc0c687f9296e62ba009c00b0d8e013c3de804d0fe25f5444c94cd12ee097c0dc8269170a1b545c0400b80ee013c3de80490032013400e800b162e2d7400981cf28ba2d4c519847116a21594177807d1561004e00c807700162c5c185801d16ba01e402787bd0d72012402684ed09c61dec5b3883d27c620141b7808315222d4c2388b51137e2d5407189af0b0617f4a5294ab11622804204842b092a2d844af8afd0dfe08f4558400b803a01e403b804f0f7a1ae4024804d11b60bd405e80af27c625dc04187db0fe22e945948bdd154211c41858369038e103c5c489bf176e202c07180b3016a2fb40648b0f0856002c032820b15e62dec17b8b47075a070496883fb14fd002e122801f001608dc17b80130429019602680bd12ee1fc4271801300924f8c03680652236031a064c2410eca5242063cbdd009a20f402784db08560bdc4578af32b461cd48734065809a01249f1804f0f7a02f44bb87f11542138c009806d234249dc0328b0f085659f433092b6816b11bc2358340816701e402786b911b601340248077003a02bc9f182f5017a25dc3f88aa117ba2ca4271801300da0064237846b0e662b3c10492ad0e164f34587830700ca4682057c2f5009e1ae446487bd00920064026877b17ca2cb40e7945d175622fc524856500fa2b4a00ec07900ee013c35c804900320134276846f001611b4271801d08d61fe405780bd12ee1dec40681cf28ba51aca1c87d901ae1e0442180b511922cb45d58a4915a62d34059823300960eb410182051f1a3e3cc4b829f15f102d6005801d01ae2dbc58b8b5314662d7c55880b30ec6012c7ce40af809a1fe400c846f05de0bd41768adb043e5eda03cc01916c60134024804f0d7201e45fa88c517fe4f8c54f840f038e20f403b8b2706d2020c5d089bf1766173c07189af294a17f45069461116251d45a2842b075a0b7c2194083818e012203cc077164e013c3de8049003201340e7945d1742290c03c8bd9093e2e142b282ef159601f6104823280f30134024945d1486013c0e78ba10fe2203403b8b27003211bc236943905de2b2c05e82330fb2080c03e874b312d01de02786b900920064026830f0ffa25dc03b8b6317fe23143588bf480ef01343fe830f12ee013c35c804900321ac43bd404f809a)) (q (ReplayFast.packedGroup 6 0x159c306419787ce0f946f580430a4a025c04a937f2a362cec0c381992e2e42a488585a90a2a18ec15481970d66441c4b98c392fc2224420542a9812e025459d9717221618ec28a937f033242a42d486c712e60aa44c0899f099a183a1f3c3e51bd6010c292937f2a36061c4f2971703323d8c49685150c760f9c7b286b3277a3d7c7ac8c390932153401a88912d7a102eb66861087cf0f946f580432a362794b8b8f5507ce3d621f2c40b07c910360488ff88817022c0138fe487f73d6c04b910287e70fcc1fac07b01163de21f9d07301023d6a1f8c02725f10fae509806c838f5eb42da82f10752071a1f3c4b109f256ec3d482a3930a43dc4d29676838f5eb42d9850d0e3a307c0e3954d0ea259fc40082a3089662221f2c02721dd0f86048931a87b727841dbd1a511f10d5e013804880cb01949534293adb612d49a5406580ca43ba086c4af021909f60d094ba82af057413e415585660d9204cc7a902ad0216a31878280cb0a4c9704049809254749924049809241cc04291028093024402440278e3a009c1ab852d00ca279414e82bf017a024eb71896e80cb009c04c809301320d5c037852d004e019423e871d057e546c05e96e300e258fc01f842d06ca0b6c1db815524f90ede14f84490609055697190f1010e05548c98fd120660edc8084099804e041c04c80951fbe009c0838095011e144c1ab80652f56546c7a886a700723d942528485131e260c7ac84f92b750d5e013832c838b0a4c1db402786ae0f6c0e28151004e0a1e17f8fe6816f0ae422680bd1d3e40bc81c8999016e0a1c7c840b782ba618c13e8d6d016e40c21edc357004e60fa1a1c34323950dce226829d1fae21e4111943705e90d5e01390f085e70af42218304804f0bcc0e2802702a2602a179c1c505e6009a17ac2a10e3a0b4443c83f7080e0ffc44e95e485e70544bf8420d812e43a20cbd10d012e3d920a8c29d01e1009ec1a8027038a30ac28695c70cf60a74c0c806508fa0b6c2cf81971e9241c484184f900561e9423b8151130a41ec4d28158832f071461580270a1a571c2cf829d3032019423e82db01023d647b584f90f4a05447b186891ebd009ec1a8026816f02948cf402780ca11f40e28c2b05b61ad40139683089a0a2cc1e82bd0572095c10680811d6241c483c8999016e0a1c83140b7805600ecadc80b713164194485816d032e5d12106c28b05720af4226968305820a7435a8e871eb23d947b08999041a3d2c143c037065605d4a8096de841b144cadc8033016e26147a689a502da0834ba18f6b10f25daa013c1c518560b04032847d098e0b6c14e86b506ae3d2483e907120f241bc015802720c60a1c1799064850f41e47588bd7050e41ec841863b05e9009e05c85532b72057c832898727fa18548418a1520f618ec2d3802685eb1e943338e28850f00dc22c89ab060a09cc13682bd133254040cb955e84fb18f42d381d78aa600cc11041c580ca11f419d852d291e01bc0e2828704fa0b6c263807f07b656a4225837303ae34fc96b82f51a910dce1b981c506f10a1e0e2806508fa131c16d827d0546600c97181d71a52464c143910487bb05241db43db87c20f741ed8e9687c33b3478580891d3d0f7604b80911d0d0f6e0458ec487af02447e541c5867601bca47852d037a019423e871d0e520afcbd580f12a3659349ee81c5017a5b8c145963f0d82000c0cc83a12b521f043e698a108a622c40e983070e9e0b6c263985f2d960e3448081e30b96278c6498cb7196a059c6514345868a60d47a4439581020e521e6d5f52ee50f0e26f83c30102418c83b908301fe1e9460e43c39ebe3dac40b87a51c7d0eee29482bd07be2d821dbc6830a0a162a1bac87917d5083632787a50a6d081e40b85691c4101960328695041a081c4f2420d80ca1a5438e833b0a5a3b8ca47806f2dc601fcad48317069e09dc19e820d076e129c04b808b2202442401583bb08e606641ba806d2b72580c4c0872313590eee85488870b52043488343b79ea60e960488fde841b019419d8ee31fce0834890808926390836032833b1dc601fc38e852d2dc60c5ca47806f1fce1a54ad48277067a0d3c23e820d08e6066403696030e460dae2628d4685ff022496b420d80561284771836b0d2a56a413b833d05fe00dc0888329041a08d48e7965f00da006c2a496d52dc204e40f082210722209c38f42ff89420dac17f92e286d711ec8a0433d8542598219dc33f06730e9419c40658676608403280e7aa42041a032c32d0a5a0afc038963f085a02f403781032a3600fc1b293c1060e0e1c1c4837d2cca1d0c14f9605050a000c00780e700b64b8c7f3836b076e0cf44428065026a1d3409c81850e26035c24c854907760f0c86391212286515cacf43c3810e4a2c4889292877758ac94843b799960604b84861f0c4a189c3a781d286d7452c043929a85e70534179433bb0420dac38e80bd06760cfc1d2c393072b022c8354393a2363d221b5c71d304202f419d836a86f33f7c04590e886eb0dd404b80911e950dd67c6808b21190dce04b837181223d4a1b6c8c519dd02de27d849b016d0dae19f833886d314342db81d285e716a4086907681070bcc041435781023d4a19fc33f01020d1603d8f528687448403a901086835f84acd8e1e867f615487840df81ce037a19ec2bf0356) (q (ReplayFast.packedGroup 6 0x539ca3c446f80ca004c20c842f053a10361118308858313fc16040e580ca106414e82f301c90a4624a840d0962400a072c0450832004c21789e300ca1a64baa85250e3a5b8c05e829d23320a440728453124658040ee8213044a466c483963f2cfa5e1423741dd853a077425fc7490046524c0e0847b802e08ba0eec1dd07a70f4c6388c3318bd077697798b10f4a2d241818ceb0efa253a072c9e3017a31849778593042608948cd943914c2077407281f28523019420c97550a4a1c74b7180bd0cf2116423d84bb04e6466cb00829089770a742c9447b8832116400980652eaa149438e96e3017a0a74bc2859304e6084c112919b2c0211be07a81d0885f0194292871d2dc60a74179827d806e02f412a80d101bb133402395008027106402285250e3a5b8c05e8065053a571c3a984e12856004c06e8183006e5e4c217825516b609f41b2442f857a069c217446d84da466c13ed50104f90376032829d0ea6571c27085250e3a5b8c06e87fd08e211b4a439655152911b605e85252f2611ba06ec013008a019414e875328561064292871d2dc602f4b4f8231097a09cc06e89e3020a520419984430813466c1b7c57303a10cce63092ef099a11ea082c71d0666198c22c985123350376b4f8037046e002426687fb0865004e0228065053a1d4ca158419037a5d5429280dd0306278c24f846d08120af4221963f18c2228c08292ef00261e94c58401398da31f46758c8b19b632941b78012893f1ff4a438a9504e6164a24ac40d201911ee6598ca311b632d2236c04501ba060c032829d0ea61064292871d2dc602f433c969f0462466c148967d0f0e0bec3339850852302f443888650fb215c40e840dd80ca0a7420c82f308da019414e9793006e02b4ae384e10ea6106402297550a4a1c74b7180bd0cf20954b008b5b037e0d94a8080dd08f603dc2b884bd099a1254b88832f04225e343ec8d4510ca1c7c3338e151836350c715859b00960a4224ac7fb2b1511ee292871d2dc65404b00829d03c60784412824706120c1424b82110efa5c4472588ff08f6415436186450c9e11f6045915888f723fc36184799c0e509c73488c51c0111b6032829d0ea614941bd847108d911ce0a690bc88e30af4b1f88a328ed11b6032852508d911be12a846a85df0bbc23786eb302111be67586e119b90dee01b97d706f5095601b800f0036027c8cd822f06520d944cc825488db1c74b7180bd053a571cbc984e108d6027c8f7446b806e2d6c22f441580ca0a7420a445f86ca58049ea81d086f700dcb70969f01b250a40e8c4cd09210116292871d2dc602f4032829d0cf201140e885bd08322f5c50a819d049a1a643a4841f0152157c25e8723290e229c1258781109e18d4977812b090e0dec21ad8712142057c8b0441f833a16f402e85252dc604c4c22960506d213241cf81ef07a310dc184424d8e3a5b8c21a844504990ed620f8d7307a236f41da8dce8867562ca78418b814200dc20785f3281a0362022c525017a019420c80450316111421943c9897e12c480e437b996e318c1e48ca28497382c1258e7d06f623347084445853a0d2c1808a950877088c3a944338a4a1c74b718431049b0a743a9966b29420934184418b8832149438e96e3017a019433c80a9086a1a64ae9843300ca149405e8419086a02a402e871d2dc6062c21bc2732c0206e20c5c71d00ba019433c80bd0a4a5b8c20c84350d32574c10280a903160a7421b89ab061207bc25e84cd0e3e0f3e6e08d87079e38b221bd2e713560c24977892303de191425e84cd1c5238b44668e2a886b02a438e96e3053a1d4cb358231049a10ce15e819b2c0e58fa126d19b13a61442054c71d2dc60a74003801b014a02a411782372e7a09cc8cd89990b1d062e20c80650a4a1c74b7180bd053a19e40c586992ba617ccba181352c0a0e7c61f925f233655fa022c5250e3a5b8c05e8065053a19e4050816b008a062c15e819b0d320934b1f4431853a1a6411194870611062e0c5875286030af4180441f88624c7c6b94419aeaa0cb2022c0a1006e02f414e840f01b20344266942909220044022919b045d0c06b1f84210601105ec3281c8882b0af4b1f84210609091e292871d2dc6104c15e824688275704208d60129e1103e050805d065e0ca4ae996272cde58040e48752832749c40c9440d896612fc99e40b9897202e2205c61326b10fc643f875887bb21341d14369ac0a5e9c1d142ff8e3a285ca95420d834e22ac31741c782be075a046c525057e0e949df963f085a59f2032c065011a0fc20cbd5d32bf10596b3e963e811b019487880651fce023403282fe811b0194baa983280cb009c032808d21b6022c7e74065832e1ad4013820d011a3d6c032816507e90196013820d011a3d6c206820d004e02348138f5b032e277c032936b07ea277c802902706d23eac1ee900e811b08347a9911b032e1ad4baa92870086016c319852501220234037937f3036071cad4420d841a009c04590ee841b022c6d3808b2eaa08321f3c08926510f963ec856f07af1334a784197804e065c1f28fcf1ea20f5c7a897550a1d0f960cb86a5032e009c04590db2eaa025c86c43a58a4a0afc0e993bf0c4a58fa0cbc19700f60f9c7b9819707ca0f9cbaa83a487cf022c0cbc1971ec2528c0cb8f6107ca5d5404b91088553) (ReplayFast.packedGroup 6 0x324c1dc8c8881731ad41de8f2b1d3a3ba476f92e301723ca21d9c651190a323c1d98c86882b5f94615440f808630aa204c03125d90f3e2dd97d881131914327905522b2022499a43c1872e4b5cc0f830a872f193c82a864508f90dde1cb92de86df006cb97436190265cca197c525250e0d82191c09925ae1e9c98441bf837e37246f441bf837e0f141dc8dcc837f36d41d98dba813f149438e8013013e07bc0df431383de5b8cc22839f06d108d611a82f7987e08543c3423587de0bdc0fc4105869a07f400e8234813f004c04f80e5a6fe30aa04fc0650026030407285250e3a5b8c04f83292c0204140c0821103a257044128629187d084603795a8820b019406085250e3a5b8c19480bf006e01745ad84cd0825027e03280130182149438e96e3008a037404f40c186aa084204fc0130a4a019404f80c1310e0acc08240c1808a004c06082c3834a30aa126cc3f03770b143c340c181ca027c0608065002601140f081e302d6149438e96e30cf20934186801d03765a3ca718043032a1d4c3fd816711fe5034444427d87820ebc6db41678a4a1df40b3853b092d093603280370a4a1c74b718235072207f4a798c2a813f019400980e5008a05ac01b85250e3a035c8e7800f013e028c00e834d049a0b140dd963f0c520742126d7170aee271211bc901113a56fa108c34905020c4a082d4ed2c0604120eeca4f1bde495c0a5934481cb149438e80e503de004c0dfd7b9185505960b292e281cb004c072830f00ca0ca461585250e3a5b8c03281bf013e0d94b0b86bb0f0906fe02d846a803b0c3400e828081cb149438e80650026084400980650a4a1c74b718045049a0c340de81dd25c600dc33c87292fda03747b88c512dc203540b2800f0036028c0829199046e06fc072874f0ff607043ec424d8a4a1c74b718065006e5f1c11a80dd2fcd0776292871d00ca004c0ee821183de0842123c44724f21084b1f4161a5de0584072421186960d641409603058630aa0f7c42d08521e1a0eec06500261ad4292871d2dc600dc0ee8237003607f4068950113c9077602280650d6a149438e96e3006e0374b7080d5001e006c04f8235037e07cc29281fb0c3607420dfd6e318de115ca7e801da7c200720b0c16108e645820b0c161029249ca0b3c7fb28a903963288c8d190e323c0b38c84808b2794009c52500ca0a74072804500260c04238843a808b03940328419053a03c4218804482b7056c8a0815f2125056e0b0815b2445011614e849f0ea5004e07280650832004c292871d2dc602f414e825501ba0cbc1949601008a03340df822303925e1418489ab03de0c84a3c883d179e102c20441bf817a149438e96e300ca0ca4b00829d01e2571c27081bf04221334bc68d450915034e0f08308808b02f4292871d2dc6019407283292c02106406e829d04aa00dc00992e30cf2103c069810502ca01140e480af2f0a29e4432883d150a4c22022c0bd0a4a1c74b71806506520a7412a80452b8d059639783232281039620c8065053a0bcc0328419053a03c400992e30a4a1c74b7180bd0cf20774123869901ca060c02e80a92ba610dcafc8205083e0c244d581ef099a1c7c1e7812da05a0d0a072c065053a03c497180bd0a4a039412689d306de3184a58845910c658fa072c29d01e2149438e96e301ca274c1b78c61233652c422c81a102c9039614e85250e3a5e14bb5812d07a603944f1412d8a4a5b8cb029199025a30fc21b957f111d093614e976b04fa09344f1436f853a274c25f845918c109f614e976b07a64664126c0a90261091e0ee806508320a74078801325c6149438e96e3017a1d4c126969f0462274c0c1919b18c21164a58963f06de59f20eec06508320a7400985250e3a5b8c05e8679006e095413e8139048e1a6406e80d70a920774139919b08da10dcb009785020a02bc07b885110ca20f40f18bcf22964e8c9ac90392ef212e420a41dd806e035c05e822f06120c0c008845303c20772123c41900ca0a74292871d2dc609f40b58139017a095407880132b8e1d4cbc9969f046213dc428826d233611b4a80955d0a921fec08280f703c607844128247060a125c24c877d11fe0d0c20a914122863d748a5802b06ed1056b94898725fe4c04b42930886174504185914283d7149420a41d5aba604c2072c0a902690116270846a8027149438e96e3017a019414e804500261a64072818303d602fc066822329d20ca41809601097a0754204c4cd105e5dc45c38a350b362dc20f5c06508320a741798065008a03940c1803700261064292871d2dc602f414e867904aa10bc22981eb2c021022217c065053a02f4292871d2dc60114072818304aa00dc00984190cf20c24139826d2c025404204c0d706675034057c0af03a107764cc80f7ab1603da082d88703a1039620c80650a4a10bc07282bd08861114b1f960502090396217806500261a64baa829d08de0114032919901ca10bc4f180130d321064baa85250e3a5b8c05e810508b2114c491960108120772082c0e5008a10bc4f1806500261a6420c97550a4a1c74b7180bd053a3184148849504e604144158332892b12ec03240e5885e019400986992eaa0a74072846f8446521c2c9442f80ca00dc0098419085e086414e80bd0a4a1c74b71822306020954194960100425e1423784591882))))) (q (q (q (ReplayFast.packedGroup 6 0x10cb8b973b03a600840df82f9108e23f41e083768113004c2aa40098a4a1c74b718065008a1a640098089001201fca2180ab290e02cc0748749004608140e0822f2e7a00442a081d081d301940448009008a1a6405594870e3a1494009807f01660374bb580b9026a278c1e9855481bb001cbdd40ab80260024a21806500fe149438e96e3008a1a6433c80ab066a620c06e8749040a08f404181c113ca5cf40f98541099a5c1ca7040dd8012011405598830e46004c61589e52e2e07ec21786668157004c38e80ab0173149461589e5008601b40cc84348157004c04480aa813f0ca438e852518b6116c62096e32fca580434c809f07de06cc11a409f8e3a149462d96e32cfe5dac27083290e3a580422e81c90146185cb9e400980ca00241948089002600dc17585250e3a5b8c20a89e4801302240098065006e0bac292871d2dc6011433c809f016608bc0088333001102ce5408385003902ae6308554813f01940228089002600dc175809f0a4a1c742aa843518c1027e292871d2dc61a6433c95d303150226292871d2dc601940228699002619e410f8217045208ac3a6874b017a020c21a808913c6510cafc80b9013e103c010409f8a4a1c74b718545301a02acb9e82b3069e0d6c00c88472fca06ea044c0650cf2011434c871d0e9a02f400980e90166287ca2195f90416022418c8043083a0b12044c0e900ca011434c80b31246004c50f82290e9619e4292871d2dc61d3405e8083086a2794afc820b0632221420e821503d2027c1bb8d2f02ca077404483231cd6371c1dc8de68167004c2078013008a0194114874b0cf21a64292871d2dc61d3439480bd010610d407489e5037a08aca0285cb099a058406e810f0922124c1258b65016622ac2bb40e98e3a149403280450d325b8c05e822b0452004c4f280e9088e03742e540e980ca004c02282290e961a64292871d2dc602f44f2822b185603a42e5409fa5c64b44977828f0f5610a473488b91cd9020e02e8196808b044c009808315020114a0a830d00ca027c03f85250e3a00741bf8c2b13ca1554021806d13a606640c182ed18c104be0ad92e28227004c0418a81008a505404f807f0a4a1c7400e837f185627942aa804300da06640c189e3086a0eca041c045013e004c29289e5025e020c08981e503e20e1c123953e810704bc00989e50216020a097c01313ca04bc24f812f0026027c4f280650262528419082310e9e0efc6154131825e004c04f80450a4a1c743a9828501ca27940f781e908ba0e2421886270916278a041c12f008a027c0098d57010613346a282d8825f004c04f804513ca149409781830262039438e81ef033a0664b3e81b3987e52fc3c34131813e04bc0c18013008a2794032871d0ea21d4c26e8285099a04c43918d451b3a107c07281e3033a1c7c7d04131808e149438e82b52c0653c4098937f073d04c60cc94bf280658fa097c013013e01144f281f303f6199c0d98082817325a41d992d0808b011400985250e3a02e4a0e838b15020d5400e40b9802601144f280b903ca039205cc013008a279405c810b83be039205cc013017230ac38e852510ca019404f83690026279433c812f097502e6009809f008a2794292871d2dc65bbcaba80b90262042c266800f287e53c2098c90130a211b41a382b28217079c09884ba81d31494021806d00de03a40f3846c808b083c292871d013e004c022810b03ea07840c18471092907d64738457187e0a020f0c10b008a083c292871d03f607cc47288ef187e1e1c009828106922a04292871d2dc60c346dc8865116e027c032867906d211aca5f89e300860bb463084cd05220c52085c045041e027c009852500ca1c74085847103ea0784a5088e7088e580c17b41f5813e060c009849482170114107809f00261494032871d021607ec0fa94a10642239c1188c3f0f0e1d3c1df94be8217011410788650a4a1c7447288f3187e1e1c0f985250e3a5b8c04f801300ca19e41b494bf021612ee4f1808288fb52c43c3420f841e004c04f89e508fa060c24a849f83c2039224ac1f909170664615447d841e1494009809f13ca1c74b7796e303f6111c22b80b908df08446154413808e104a05cd6b50171083e00980650ea61334023846f041e087414094ed15b211ce2178c2a88df1c742928013013e279426680472dde11bc238d73b185511be26696e30106278c16c96b52e863514a7e88e903e61e1c0f781990589020e26680831b3a1b7c37340838aba32cc624808319510b6616c8a6688db23f448088a32a510b6616c909b02be456a148c29125c50c566448cb318c632bc6328cb485db016c3a782ed032904be2358199062a04ba235c71d2dc621c443295d306d21dba1dfc5250e3a027c03286792dc610ec4e9810b13c60bbc266805b0a4a070438e957113c6019402196e30cf253c405c85410b861f6431088711b3a338a085c19923f604bc2df8841062a042c15a43bd877a37546d983bf1b85111646c88df1c1d0e7e09b960506d21e1c1cf82c4887714940f797b8886b5814bd3919885db0bb40e9442d986e10b473788db1c0910c6977843505de4da482e93a30966107a217c0430a4a502447c877d048510b646a88d3119a380a214d2e325a20a3c3d58e6a883f48e49b4916f290a4eda1e4c3c926d212cc82e43bd996e) (ReplayFast.packedGroup 6 0x5cf41f8408380ca002415080110e3a1d54009806500120a84008982f0a4a1c74054886d00460bacb7180832e7a57e42a089c5185502de324863d252102a6008806500120a84b3f4083aa2a2d5a009c06500120a84008982f0cce004a03ac6572546191494f401380ca19e4292871d2dc602f400895c70d32020c00482092e7a5bf4150982f011a004c03a80b70146149438e96e3017a019415081eb061202a48cd800d0ae20f5a05bc32d0d865a441a1922d316649a2009c01300ca02f4292871d2dc60044ae3800904125cf45ab95f90a8a02a6292871d2dc602f403282a103d60f42009c0650022571c00482a1305e50e4184401180ca002415085250e3a004c436874910f200441f685f5046230fc3c3838505f60a02008c009002621e438e80112cfa10ec0f58c2a8023004c00488790cce0042010c4dd2ac617842a340118012004c292871d00ca0044010807f10f21d2426e82a1016e5204054823107f246bc38f847925be03146268cd105ce319a05bc0090026019401088790e920cf4a2d871f08f20dda053c64f262101d61e4840a80431c7400985250f0e30fcb71800910f21d24436887f0022137427b80650cf216ac15e82bf017a520405f83650fb215c405385470bc20cb415f82bd00ca16ac1508729004211e41cb830b068602dc03a91db0c7a4772010c6c3004103160be90bd028647d2054ca81061a0a049f082450f1500868f082e280271374270806500120a84292871d2dc61d4c009830f064a086411680a907aa316cb008021018a0394074846f08c5039629296e318b6580422785f50f9e07440778576818b1c74b718c3f109e06341b240a980ca00241508753002608b410c8325061e149438e96e309c202a406280e901ca2792074c89d11465cf4b008021014e150c0aa40e580120194150801301520314a309469080611c41bb871f0859031606280cdaf1a23e2062d469018902a6032800905421d4c206801380ca002415085250e3a004c03f80a901662a0400e83ff071a03142399460818b23e412583768153004c4f28009002601fc292871d2dc602a4220844b08dd02fe25e902d07323672054c4cd00120194150840702da0ffc00980a9171a11c447e40b9897a04b2054c00900ca0a841ff8011002601fc292871d2dc651843c3842301525804209849127a6199c0fc40a98542101c3a9940502160e42009c06500120a843a985250e3a5b8c00884e1017a004c13980b903d610dc8cd96010152029c076817f2e7a01b42028407109211f205cc065002609cc00482a10ea6084c11280bd0a4a1c74b7184e101421e1c26680ae814311341ff842710920282057c525057a2664b0080f50921028622683cc8027019400482a101ba149418080bd0ea61a6438e96e3002219e400980af0612112422780b901421014a308787057e0cb205cc5252dc602f4b0081d10a4a5b8c07984871fa902be032983d0011004e0328009054203742928301017a1d4c34c871d2dc6004433c8013061219a4224844f1246104c38f80a103aa04ec3498d9d195902860bf83d93089004ec1e806480230024009817500ca0cac01b82a10cf2149438e96e3002221fc436874904a25e5cb4f87d907ae14eca0582fc80231334004801302ea019427084dd01420a843a989e5008e019434c85250e3a5b8c01b84e1054207ac05e8255086e471c008849106121124209836501d603dc2e8401380ca0024150832b015e101427080370cf2149438e875300261a6461f8b5b01465132057c00900ca0cac15085250e920dea009c5250e3a5b8c004806506560a84b5d8753080e1a6405780b3002502be004806505420cac203840508365aec01b85250892117a050c32b006e1494bd480a102e22ebcb44962716b61334b5a96a12852123c20995472e0e2cd2055c27d1bf9027e6c08d71075a35da044c6990cf2149438e820b09e202acb9e401381ba004a022c3b50aa9004e01b80d9099a5b84023941d045e00442194009802600240448045013d02ae2b7862c813f127c0c2404580260024044871d0a4a316c63580ab008a019401b82eb016602bc279809f045e004400b80e8815f019400480ab0e3a14940098089006e0bac05980b918b65b8c022967f09c2105c032800901561c742928013011200dc17580b3017259fc2708b5b2ed6316c63596e3008a19e411780d7002202bc05f8c5b02d6118444e8787109e049c10a40bf893e060205cc0bf01b902260048013018a060c044812501c902260098065008a0224a21840f03910226044804500260314a21852500ca19e438e96e300fe1a6400481832ba6081405580b8818b02ac00485250e3a5b8c03280450d32004c33c803705d6043c19480c50e92020c20a8180818b033405f80c500ca0ca4292871d2dc6011434c86792cfe5dac27081c92c022d840f78313091a060413095d903f25cf4bc688a911f2199a087c0ab0026019401b82eb0012149438e96e3008a1a6433c810f0e92020c0c08c2b2886010c03681df01d1043e05580130e3a022405cc0b9076903a603280370a4a1c74b7186990cf21d24102823d03820be405780d681570024292871d2dc601940228699002619e43a680bd0106060424f871d0a4a019433c80450d325b8c05e874d010610d4004818303021d2c1158229042e004c0448c2b2886)) (q (ReplayFast.packedGroup 6 0x599419641138012043e05a97ab0659042e032800901061d4cb3f80eb004e054422c810b2c0a164c03f82230769042e004871d00ca020c0a88459286e1d4c17283730b2503de3d387ab26dd03ce07992e081eb00241ab40f3a5aa0a3487740efa6ea44f403d91d681db0a4c25a9348808f150c02340eb8e3a13641fb40e9a6de44dc045902681234dd489e809125bd03960fc81fb0252060a062d1350c8a44ba060c6e30111020e04180090173009c05b980b050d02de1fd912e814f5de420483e126910236889953125a1022689b83e7204d020e032829d286e002438e875307ee0b9445887cf2dfa143401384c705b6199ca02940d0e3e15d470a8e2d1c5238ac70e88cd0b064dea03fd2e307ea444a023c0f50af9003688d913680130194004800d017a14943598c39107a1c745b096e30d2a19e402381db114208e438595db0fe2580c50c87d8808f149438e86b316c230e4b7186952a0e19e4b3e82631252239cbff823704ee08e42b88c56801b0024032988500fe002438e80650d2a14943598c39310a2d84b718679001a076c45088a704721c2caed9603092e15bca81826f18550036004871d00ca1a543a884e12e3614943598c39310a2d84b718679001a227461586b30a4a010c1378497287e0654385882710460d942b887d8801b14943598b6111621f3c3df800d04b60d7c2bb82b2801b14943598b61008609bc24b8d75287e0d3c0ca97cc8013002402381cf001a510a03acad908c2283c22e400d8a4a002402381cf001a0d8428680650cf2571cb7e80bd0d3221ac1f2404780ea011c4f240758832011e032804700121434ae382410e3a0b5c319808306920d5435a8ecb01822264140875125c63cac18f80750bbe0bba041c065008e002438e808d0a1a571c041887d0ea1020e03280890011011e00480650cf21a640468047053a02f4041404780126064053804700ca1a6433c80b7282a02e422e8353010502e633c834906fa54ccbd6800508f502de053806500121434292871d0886114cb7e80bd2c0221acb3e84cd2e7a30fca78857106c9029e0328699001219e438e80a7053a02f41978082814f011c0328699001218cc33c8525014e0d6c1ae83532a665eb400684cd29e215dc3e783a728860194266850d03a6606434c834b10560c04b7e8223016e17ac63092e3054e0a44c5887a5170502de266850d03a62d5c05c82a716622b741d78b4e814f019434c80090cf2023405380b7017a54ca05bc0750011029e0328009011a1334c0c94050a1a19e4292871d02a25bf405e886b2a9a59f4b9e800d29e215c48cd80b917062e1c5a78ab3180a1bac98b408d8a4a1c74b7140898cf2020ea998075a8865eb2023c0650012277cbc0804701ca30aa023c06500125e040bc888305421a64319850d0cf25bdc203832b008e0d6c1ae84252a6617e4b9881f2808f05e4441850d16ee0ea2019d469281e08c2010c0a7260218f497f4011810601d405b926725250026032800905421c740238755011a1494032867900120a84023803300fe004404480210e3a5b8c3a9887f134d0086150856f05660a041288020811b011c032800905420c94b4f803306a201fc00886790a4a1d4c43f886d0fb215bc0e840478066004403280e9011200cc00885250e3a1d2403f96e3011a316c06280472c020742062c0090066112c4f2408d8a4a1c74b71803300fe1d24044801101d6011c04680c4808f149438e96e300ca18642b780470f0e5cf421183ce81d700cc4f280090e9201941508325080e0ffc26e84e10d32022400886790a4a1c741ba816d03da078c0ba9405099a0e442ae80eb0c6a53c4a26800f0a8d03ae2928619301a1e0424681b88113019400482a10e3a02243aa8065011200cc00880e980fe30ac94382e881a716e429f40af870a0cf2044c03301122792023c57306ca1334023408980ca0024044803300fe0044a8584dd054219e4292875310fe21b43ec856f015d031601989e4811300cc4f28065002200cc03f80892a16229cb9e856f0a4a1374057c2c30c5902a6469844481131374292871d187e13243c395a1297d00ce008800900ca19e4292871d017a5b8c01982092b8e5cf434c856f041600340e8403380ca004405e80330a4a1c74b718009054219e404482d10ea616ac43f886d0fb215bc337808d84c21334208408989c200243a48419017a01941508525099a0224b1f830304460282044c44d0a4a1c74b7182a106125a0c1128213015d00ce00480110a4a1c74b7180bd00ca19e401982092b8e5bf41d2973d0d3202242b785b9041607bc3158015001a151c0b3832d089a06848cd94fe806701940088009017a106426e85250e3a5b8c150867900661d4c2d5887f10da1f642b782b30c5a0834a8b40338a4a1c74b7182a10cf21a643a480330c3a467c1ce855e8067137429296e3006630fc264862b03de5a0cae04033889a149445588a701420ea43ec8223080615bc069862c802700ac01980311e9500460328009011a01fc00880a900260a84c178525018a010c072869d07d50396943852508965f92062cc2b011b004c032800905420044c1796fd011a1134196401380ca002400982a1002260bc333408383264e5494d401380ca002415080110026020cc1783768153019400482a10cf21c7402e95f9065e16fc2e0807f2ba6) (q (ReplayFast.packedGroup 6 0x1b40138009098e01240448065004e0024113801d008a004400585290e3a5b8c6a286e3061a2a0412494b71b721f4c3e087cd11120a84b35969f13ca14a4c00877d01b9002ea34948128b61fc419e823111121d3c005406d802214a438e96e300ca0a740138009044e01b415f97ab061209241ef827301f901b60048065008a0a74263802705b600340108227003a516c37194b70f821f3444480e3002214a438e96e304da0eec8cd966b060a1df404c83f504f60f0a010c23128d23512008c0270012089c00e806d008a019438e80110a1a571c010805b0a5a080c048945b05b6131c540967d00fd0086022806500221434ae380f48023009c0048227003a0044048806d28b62a04b3e8667098e0b6c01080799c5637ec46280ca8023009c0048227003a01b4a2d804500ca1c74167829d2b5a0b6c263808d01e20afc33580111b561e1c7148d871c5638946fd946100f20ebc6e8408d801201b426382db008a009c113801d28b60034333808c813344bc8ea901e811b1c7c7148e2b0dba3892036c045004e002403684c71a8a03a2036c0270012089c600801c808b009c0048227003a019438e86910d321d24036820b00b60114a2d80b505b6131c5c3800d049e2e0a022c71d004e0024113801d0e920194348869900da082c02d804480ff032c03f847880db00240138227003a01b43a4804901071c7429681d304b20fda03fce07119637f2036c00900da043c0048027044e57c400e406d80ca002416d8027044e00743a5869102a201b41118083011a199c43585eb0bba178c03f835b06ba15ec2f99037018e494490892e72226470499c92e50b5e063c497407f80120194111874b004e274c630807e811b020c032806d0012009c113801d28b60b6c0a884c70e960bcc004806504461d2c013967d13a601fc077809f1c0e02aa041c00900da02d40138227003a516c03282db02a2003426389df0cce1c7c7158e270da238a2036c027001201940a88045844e00743a58592803b002403280270e3a01b4294801d008a2284b718c5b07ee30fc3c082412dde0b4405387530d821f3412683a3142231a430180c3030a132c07683bd0119011638e80450ea2019402296fd00da026407a404580ca0114053850d0012132c00e883105b601b42948027010635143a982a10181029e14e8752808b029c4f280a7008a0194036800901d6203c294801d01061434265883105b6009c054834d0896013c06040a98a525f92053c04500ca00240368529003a020c3a69894808b0194004806d0a520074041874d0996009c07a804501430ae418140998012019401380a081071c74059829d05f609b4aee8752803b01b4294800900ca1c7400e88a12aea0fdc3a9829d13c90116a02804f0019007600484cb00ca1c74022806d0106016c0e7800905b614a401387510ea6137414e82a113ca030406b8a81061a086c00e821d020a0e3437186c10fa61f341d180dd01ca30f40538099037e02a49ba40e5a00a594488940dd834a598a06bc0270012019416d805b039e1d4c14e82a1018227946a2946901a7580cb2f40c1a7024d04994937d01ee216472040a185d23a6c78380971e49011603286990d2201b4041805b001214a438e96e304160fdc17280d30e9a229c05089e5034a0304111965f001e4b2c1d497cb00890306041871d00ca1a4402d806d0d32082c3a680a10a525b8c00483f7114e034c17281cf004e069406096332fca003c1948381064a4b2c0c181f28183037496583a92f960ed404640a180125eac05a8308810701940048027010601b4294871d018201940048027043e088c1fb804901ae028419640d7ac0a0ed403f408381061d4a060c0650012009c0418592810b0d64210841d0109020e14e804880db019407982a1053a020c00480270e3a01b4aa78a8104361d4426c80b3003a0234024838d11f22404b0280a793ca002438e8751098e0b6c1de84d9004e078c038877d018101b603280f3053a020c03680a701ea279438e875109b202de62d96e308ae0842053c06d00ca0024079829d0106009c38e86910d3208ac3a684c70092016c296831103a65b8c1fb8089108e574c2e1854511d61f4403b804e80db0194079829d13ca009c004808300ca03cc14e80d7098e01b4bc68d45011101b60138009050a019414e82a10e3a1d4404682db098e012450b84d904820ad4b01806d033246641de80b70272077c0c19537014d035e032800901e60a7401380490a5a27940048065098e03cc3a6822b042e020c283829d004e1c741fb889d2e7a03942a280d7011201240d888e90082013a072c009004e074c02440d780ca020c28380090e3a0fdc44e973d01e608ac114821705420a7401385b30a7a151402481b1007e010423680d701c903ce085800901061d4cb3f80eb286e1c7401382db098e0224089812511d602cc07995ff1b110496089800902161d4c032967f01d6049c111812513c9049e2aa96050769049608980270012042c3a98089098e0b6ca1b967f01d6049402787d104a61df455241258e3a50dcb718009004e01242aa97e501e658141c1809e8227042c041811308a22792089c10b13ca020c03280270012042c38e94372dc6044c19297e50091044e03280090ea61c74a1b82e505e9028e05195e88217020c38e94372dc61d4c08581130612) (ReplayFast.packedGroup 6 0x5cecae2937f19de07a470683c707960ec46d48e8116f637d2057c7990c8a224c5fd84f90a423ff405484af00fa02cc02185270ee6135435397592985028e04880a1009600d427c8029014e1e6432286b511260cec45b8005013e02bcbd780a32b8a19ec34b80b5a7ca0b52057ce6d01525d04b8c973b26fe02bc2298cef07422f0c7ab40a98d2e02a2057d7192e7633bc7d181491fc10246050804b006a13e40538799067622dc0028091015e22ccbd781a3277e014416a89a30cfa028a048c645067622dc00280af2fb652acbd780a3060e50e404840af815e029a025cfe30053028405387990c8a1484449833b116e0014014804b09f212cc16a89a31352260c4f884770cf6028c72184c50086149c3b994090d4e0ab424b87710ace1354a61404ba5a6028401480a70f32191435a8893067622dc00280b509f212cc16a89a3130611dc33d80a31cda390c26284cd2e824dfc13c81e71ad6012c61740b5811643b2054c4c51c85028605080a91ea5028605480a121ad028e45994ab2f5e068c0048070814302a40538799067622dc00280a1220213e401584b305aa268c4c1972b08ee19ec05191090a1a02d4c5294ab0ea102d63f58799220213e416a89a913e23b0c75f88931c86131488384cd0086149c2a586c728121c6439d40a38f32148405140a18676029c3cc8893116e001414e8ee30142143434084cd097a390a050c0a70f32191444988b7000a009c876802b09660b544d1898308ee19ec3a994ab014102a604580ab1f92022c05498248167119c3cc86450a4212bc0a096571f1a16bc4f78fa4815f1e643228893116e0282054c0a70f32224c19d88b7000a0a7477180af015236a2057c03109fe029c3cc864511260cec45b80051fde017c25882d51346260c23b867b0ea652ac7368cef1c865cec26340ab81163f8a054d7db2f5e0c12053c005260e001487e80052591028e02791068143199c7364081a10202047b4409f916e220cb898179053e1134bb998a52bb6092a04cd4a31ec1024e0278f5e8123199c216408d9c0e11e404688dd119639fa046c4791c0e38344618e088033023400c8e86811b01ec0458e88811305b409940659bfa38fc4628e4280bb33ac1b68ca4804f5de49d782c1224100660408eb080230f748cc805d036d003645988ad06961efc415400989b261a2002c0650012001401386950d1e089c00680df002200644f288a100b61c7433181a5142213241644019800a01940048027044e003406f89e5001a1c7400280650a5a002401382272dc600640048065000a00340088695098a351caed80d2803309dcc394011800a00340048027044e1c7429696e3062e019406f868f0d2a004462d808d05a20224473887110ca23cc47887d90122116ca898019070a0df4118874f03a614f42df854113fa060457581b50c164dda044c00500ca00240138227001a037c34a808d05a21c74296801118b65b8c18b971b0122116c63486030712580c334808905fd024638e808d0012009c113800d0a5a02dc008408d800a1c74006852d0022316c0328009004e089c06f808d08ba0e141c4836a811b00240138227000a019434a8011001a037c38e852d18b65b8c057987308c50226bff9408802302340448065000a0034296871d0012009c11396e3062e037c34a89e530e6523c13b833d0aaa274c26280110e3e199c6a38dfb1ba20e0c1d68dc081130224046c065000a0034296871d0012009c11396e301be2794c3984c504ee209c6a3408980ca00140c8800d0a5a1c740048027044e5b8c18b80df04de2794a47987304ee13146a3855513ca56a41c180110e3e199c6fd8e2d078a3702042cb2105bd020e251868880ff12bc119407d89f201f203bc51d0ed9013e257814480935ed4027404789f20122003c007008d00cea028032802f0d5400b407589fe0a62036cd4f2a49013e0bd843e809312e44b840458f221bf2011c4591869008627e9860803b14244e4401786be04fa008c69725e2403a002c0090172019414e80270012089c00e800510e221e438e801111ce115400b95ad0f0258fc49a82fb01b5005e0028011004e0024113801d11ce0c84032829d10ca21e438e802307ee0114274852d009d0046032829d001a0afc182400d804e0024005c3f3013100160048027044e0074002804900b6073c0414005804e0024113801d0092220c286800b0642019400881cf000a005c00695c700e900360138009044e007403284c301da0084006404f844e131c0068439009e1f44b9e834d03fa028c03b404980ca009c0048227003a012402d808500fe01b2042c009004e089c00e80490107020c032806d801601b429683210e3a131c04480b31a89020e3a4808280db14b438e829d057e024a024c027001201b4024407f8e3a1a4434c8749041501b60088529004e0024113801d00160c8403282db098e00340108d450dc60bec13694b705a61f04196844d1111008638e86910d321d241058b871706527c3688ab3016a2dfa008c02700120124032829d0016009c0048227003a1c74263800d002256b40108c5b05f6619a008c00b004e0024113801d010a59f40088045816a0bec3c140118012009c113801d0016019400684c7053a0c84050804e80170044013800900ca002c0e7805b01de545426180ed169e2e1c46d8b828017)))) (q (q (ReplayFast.packedGroup 6 0x69403a827f00963b5c89c91652172144c31d85a7024242740298477130226344cf9535235a184438a97d080a700fc33d81ff0cfd012e29682bf00e20694259804b28021e7c151404b84fe14b415f8071034a06640c3975501e500ee05580bd02c20e5404590fb0076012c8af805322ce03d48af80b700a6056a05bc05322ce169c01580b701eb44ec1a09154816f5c6405090bb223a0534086915480a73b6402d802b09665c5c0d2965f035a5a048aa98bf001e000c15d864b0a9a03740ec90bb08a616a407a8221029a447201dc095011643d401d90c100a6056c07e90ee80a75c5cb2f9681001e0aec06e816701ee04140aa403b8116025487a90c1011600ac25984f902d600a40b89719016e0a7c22685c702f60c2407c867b04ae11dc4c5890b00a600ec87740b7811612cc09290eb21ee02dc8454171805212cc27c8167053e0a2c79a82b70576429c226826702e105ee14582bb056e0a7c79a8fd72b5a3b6cad441719d7a422ca79959882d75c5c0d2965f035a5a04c5f800f057603740b3829f1e6a3aea0b3d0a7005616a487990eb029a04320aac4cd22625c5c0aa416181561c3c87e87910a2e1c3c01590f5009e43ca041cf491ebe020c7b140b38166411a09ac87b0a4501d6002915d00ea5d5413f964d2266456c8ac879f0269056e2668155ae825fd4b83834f069a577a0a8c179089a1984b2e41478cca116402197172e823ecc41395b6828b19945f3845930b104fe8a88133286a42da09dd1551322459a09cced313223b3a09ac991229904ce8a8864122c504c614b9170825b04b43cb9174825b00a48b74129ab661dfc43c8402824f454c320916481bb467c06e40b5932a041a017c44d04fe0afc296807103320014017829b060900be7d1814b1fe252d47f7802f052a1e7c25280b52ee9034e289805501a618ec23490411f5e554c022814b121a26dca7783e9208a27047e9802f052a5dd208ec5c505ba0154289846909f63f24a6b890d121e26344d18fa31fd216a4251811d12ce1d7c24241258332572cac0823a82475a0415d80dc82273d9c3cf8f64821f18eca7c40cd853e21e4066840682173e0c03d8f6680230e8c4258010820b1134764852b034a58ccb408069001e0aec8cf9599215a051c84840f7894e13ec87980f721f103f625384fb21f243dc31d80f081bb0694b19800f035a14ac2de9693259658143e780dc81ef192c07840f59db2467cacc90bb028e427a079d137216e458c2d4863b09064542078c4ad2ca65be2077c39b2a0102ae05590ec816b243c05a40678a32019c48b853681db0a1475a40ebaace561416a40e9a13e4554378916681cb45a485086f122ad038e27e85130936469c8c240df833a05b40fb40db8c76169c24d81d681a7190406940d78a42267cc0796dc81a715a425184d308d2169cb1185fb131e270c24087630c19034623380550b4e266c93d40b78c76169c0e3404d816e00f402640cb923a294a064c3e32d8d031e52995f72b19030e26c84e508fd030628d96311c3d02e624e8122809b1cb402640b7807a015c28d849d2dd20134af384d0816b268cb3b40b38c8218ec81d401f8cca05e4228801f185a5102054d43f0152036200fc66510f6007a044c19b07360222057ca5312425b1a054d42901a1006e332817908a221ecc2881fb12020e3c08c40078036001a053c38b0231028e1ad8118801b22dc73697db29560034216408f830e120a040c08100f6613a025c04b011d0246866929301163f0a046c66d258d00a6014808d08c900a6014927d011b00a40469751020d023e94180951ed10236014808f020d017629380431126145432289a100a21dcc4cf82ad0d4e4efcb6884968097023c0458fc6805300a4980802921ee00a40458fec8053012c01490f08097012c014981e8097012c01492d680970cec00280a71126012c014805d013e02f42869253011a4be47f392470b5e028a046c8b700865d04ae28fb308a65ebc046405d814e00a4054804b017a00a4053833b25ae010c44988b7000a5d04b8c8fb308a622cc046805d21e1023670692e3233202cc6fa808d075a0e0c6e5405d88a60a7ca3d8da9071a017c046973b00b9012e01480a70676012c04880af016a02dc96b850d24a63d7489790af0b5e032205bc33b014e00a40258091016a02bc96b850500aa00a4971850d014e1e54290833b24a64c0c97c8fe7248e3b8c25085af02924aa4135890d29ad02d687880af25c61e5405e92d70a0a148444997412e324dfc229818726063b8cbc492a9248e16bca6d8bfd121a481c4cf8177022261d430840af800a027c96b4091812200a405380a9a5fe169c7f392f901470abc97e4091814600a487880290676012c053809125ae4b8c771919312224bfa051c33b0052029c05e809125ae0286ba0829f1e6902463ca930280974bcc014c0a7067622dc0028799009600a445997db29565ebc0d193bf2d6e131434b8e3f1c8223446fe4029809613e401480a70f32224c19d8005012202a204bc4d321e5024616787990c8a1484021852728120ab4028853709324652028c52700861e643228521112626a44d0877313e2267c3539567092e1354154404b8052025c7f14029814e1e6419d88b7000a0284014804b09f200d4048850d014602bc45998a529565ebc0d18751277e19ec02880b48167) (q (ReplayFast.packedGroup 6 0x268c4c195bb00ea15641fe80330d8658a40324085800a020428b8019089a14dc04286370d8607dc0fd89e106621932042d4c52a1240ea01ac175000a020428b829f089a021488d8593006a3d847a68f5f04e216a4027854d0c961e640a986c310a2198cc2882ca81333ee482698b31f39025e7db904b31663e6a04ad05f00564182042cf3122363d4203bd05f208241840a08f9a80a31e5c7da4009807602d41bc803b0156014403b8009010a244c047cf751ea5021628692530109022e7b1831d20a502162db816f207e012e88d804a801300ec7f0807700a20de401d80ab017a3d4c042984709620c7400481ca810b611c18e808b1f923fc404280051fe502167718085011e3fbc3cb8fed1f161bc47f4408f9dc60a740028177006e02dc14184c719623fbc3548fe48117021418e81c51fe200260048fee810b05247d14009800a00240148ff480ef02ac1bc8077063a00ec7a9407d89f2570c4c08987130a263448f89a52c4a01f203bc05100763fc400283450a1a016cb8b94f704025a0429581ad0856097ca63983880eb143c7a8405d81623d2a028c03b1ea6014401d80ab06f20c747f840539ec20c748254051815602f401d83793086014488d8f5280a3014c0289719024a004c02e8f611eae3d8c7a58f5b02be036a02ecfeb024a02147f4810d0b4e3fb2029c051000a13e45eb819d00a602040e1911b01323d2cadc815f0aa65cd44c28f6b134a116433181f901f202ec18d8d6f223e011c21e8f5e80a75c5c09140519ea63fac02882dd006224b40868fe880a33d4c16e8feb006200140288fb90b52043482140518062446c02892e51f4e16a40864051ae2e597cb4081ad00720aec7f2811d00a23fd4327950910b21e644d1984b1372175c7d74051853a116433189ab30b2466a025c0291ed5011e88d8f64803f007cc10403b8116007c874402b8f3201d200fc395007602ac05e8047012a022c025800500a2041c25984f900a6131c00f812d005604ec89d402b800a012c028810700a612cc263801f025a00ac25984f901ca0ac4322809701e2055437890908057001427c897f00a612cc00f812d0056041402e84750a9201dc31b8537134226340478097095a43ba04bd13713224542047c48922c501de0bb96c52ada56aa02ec981130a26344d28537026612b4062913c803f001443b866508b2007c48088fd2b6601743918077223a30f429a81be80ef21dc4808723000a23f4ad9889121ee43bc04b8077223204cc0df40778f2e01da02ec66502ee605cbb4934680a7001401490ff0013143443b866508b205140118d4f2ab223f40bb88272b56139400485f10e06158418387cf057622d2028c08b009612cc028800509f2014c09680b7219a434c86a90cf00ba0562029c50d000a21dcae282b7048656c43bb875080a3012c002802921fe051c860404b812a16c428680050096041ca7b82010cc25a040d694c70be20aec32f943a80975c5cb254047872a00ec05580bd00960254028808f008e022c89c909d22ca00ac25984f922a6049c0604047811e014408380a900a61c3c09082e127ba061c023813f0f3e03f487940478a2a44dc8988641008d02a6387827f00a602a489d909f005612cc27c80f301d102a602980a904fe1e4438b870f096613e423380eb12260362075c27509f227042d680e5055a03aa054c27f00a612cc387897f005613e4054909f01d244ec079d1550a6a03062a889b281531c3c25984f90e2e1e440548105021201ac31b8665055a14dcc4d80e4811f014408384f908ce03cc04589ef22ca44e485c80c122a6049c2d7808f27b903064f79165227242e48b880590b5e454c26980c081e7014408381770e1e03cc07a80f702420afca8d806f291e003c01f81032a8d048627c812122da44ec8aa879f132104863c880fd22624fa48a840fd8a2a13e4320899101f9041609c8ec881ef458c89a8ed327d2459ca8d806f291e003c01f954681eb1c3c4f7802b096613e433f84771302263407a8515015203dca8d803921e6190459f80fd808e44da07bd13b1c3e4c3207ac4f9096600ac23b8981131a262448190e322c644d48a7825d0f3e144cb5c86f30b12038a079c70f13de12cc27c846704fe43dc06cd0fd0f22036402c85af2fd60112054c4b309f21e4405480d9a162264485640a98f221c5c27c846700b216bcb739657130219049fd90de80a71c3c87b405180a2014c05b808b21a1014602984b309f2022c8b290d12eaa051cae2915322e204c48b982ad00a25bc2029c70f00a602a486080b7aeaa056a054d5c5055a5d54054870f21fa1e4405b90cd0312421a05bc4b3016d02a638790c1006e09d429380432e8205dc0888453065202a41c8979f2e0d014e38784b300a6041cbaa90fd0f22056cae282ad2eaa02de0a384f901ca0ac403ac05105a9014e3878527096613e423381072eaa5a5cba0817702224e4c87e84530e2e1e440fd86370a6e268c4d0898321ee4fecc0490a4809702541ca803b017a022c86081ad0a5616c4b2694f7034a5c5c10086612ef65a040258579317e0a9415d87cf2b5222bc229971f2cba0d1c2f78022809716c4a7b81a52e2e1984bbd81772d0206b4b2f961103ee531c001813d01b100ee04580ab0076001401584b309f202f46d382bf0a5a0254a8d975500e2041c0c381a30332) (ReplayFast.packedGroup 6 0x2f400e8083003e01740a5801500ee0a7c01781290cce0214a7a96c10041007614f80bb02ea11342a6802b0142014400e86370c72597404440bb817a02fc5cb8116805705d422684b7005500562959681034a005415d95988057153400d8057003a18dc31c965d0089000600080278176006a000c0ab004e0494000803b00563b8c3de804b2fc226044c3898d27fa41b406ac045007a5c5c256804680571ef402597e11316245400d805729b600aa039c05b00e5019e387806681a715d4a3f85568153171428483370151014e03f8a5300a5017e40b8d8b00be32d2006c75d0019030e2a78a531242030a068d7cf01b9033e33282648183355c06040198a1a006200bc5fd005100561a68016800f005400340cd8e2e547a062c569132626d42d240c38bb6133c2ea40c1a8d22f8c06a40bb812e0c743de40018002059205cc001025d02de00096d4816b000433a40b38002464a058c001274902b600093a08157000497140a98002451a053c001253102860008f5c813f0004863409d800242ba04dc001229502660008f32812f0004982409580024e62049c001252d023e0009228811700048a14089800240c2042c00126a1020e0008f1c81030004903407f8002489203ec001245501ee000909280f300048fc407780024d5a03ac001273501be00093a880cf0004942406580024a6a031c0011df90176000925a80b300048f840578002491a029c00124c501460008fac809f000492e404d80024bf2025c0011fcd012600092fe808f000497c404580024c0201ec001260500ee0009306807300049b9403580024db2019c001243900c6000912e805b00049ba402b80024aa2006c64311260032010c00126b1007e000912080370004878401990ee19942f84013805e199a005c777036d002607f8c0c8003039c00f8371005600241bc803b015613e405e86970002006c00c800b02163dd40098f5f1e920084045808301721e8408980fb13821b0a010cf751e9200f47af8179089a13e4330802103ee61447b48187034e04d47b586550f42019c07191b301f5002ea6f800a8037002405e80ab00760de4015800102f2131434b81510016022c009802d00360c74018969705c2030c03b401b9ece3d7c7a586f10f42006c7b54031863a3e6c82081430aa215a46558bbd195100b6055803b06f200ac0048697017a00040a890250016004c045806302f2171426281bd0756119c05689ef005a3d9c7af8f4d013619042b480590b5e246402289331ed205a49ee9621195500b64f7817900aa00c418e8fb71d524104016905f2a3601bca479873001e000c8f2402d8c8216bc27c846709a654d4b2b89810f3209a423a40139eb60c74814400b82f2113414f88832ee6002cbcc97368017001414f817902c6027c757804880031a5c27c8013204a00040b6802d001602c47ba810b00a6022c0418f5f1e92015c026402d800205b40099025089a13e42e3819927ba62fc0fb8667005e014c0458033006a3d4c18e8f9b005a40a201ac0ef019d00ce74d8eab1d0e3a84754871701a100be14f812910f20f6c7eb40018026012c34b844d09f2000404780b500ca01ec0178f7e8003004c02584c50d2e113427c846700020014019809900ca00bc823903b1f2a3ec481186f12ae616bc2b480d7130100be34b80950a9a00747d140018026014c045892d005e3d9c7af80010f22044c13f8f68805f0c74017905f01a640a2017c02f1fc900ce0ba844d000a0a7c0948033019a199c8058cad1b0e355c02f80791ed500ce14f844d05160adc15d805d06c6067cacc4013889a00cc0b68bd7033a16f44e680df2e86022400981f30016198cb5f81190716144c36180350216014c7ba87a1012500d6002829f059900ce34b844d09f200cc047807502ea00cc005869709f2001401a8081008e1e5c04289a1131a5d5c1c940338d2e113427c96812cbe06b4b2682bb007240ac027801300ca026418e8097053e00cc02e8051209240ec7ca8fb120461e5c04e814300f9014634b80950a9a01fc00e8050812b40847c9811f1f5d01767498f86806706b42268637006659b405389e0809f5a0415d82b7034a11340ba95992cba3a1c7518ea11d1618dc2a6801c805700241bc80bd015600ec015404b821e02ca019c52f0a6a40f4827804f208900ae01584af2fe6184c18e807b26be02847be402b809600cc015808e804305e4226866103ee069cc28950501be3dd47a485191ebe3d9c010805d023205041c086c310f6510420094e5075100860bc844d0cc207dc0d398510032025436180211346260c9fd80fb05360cac01b919b06de08ba04ac179089a6144a82887b28825ddcb9880fb01da5d82015c4f92e2e5d54ae2815b01160ab40a38095063a3da40158f6a809700cc27c804b011e1134b8c97552e82056c0548097063a0192054c279089a05d419396c502225c3c333404bae2e023a019c29f006605e4a6f81630152012a019c29f000a00cc0b69719016e02c614f8005089a02c205bd71902da113430e919f17ae06741cd80a503e65afc08c838b059900ce019844d09f202a403a80b5853e00142268175016304a414f804b0b2621e41db8fd681530014050815a80675c5c22684f9006601d688d80659ec23d34c318f4a80670014b8b8081053e113427c8175006a011c2668797010a))) (q (ReplayFast.packedGroup 5 0x740b9942d001e00d42938007014a00042db97a328c22ebcb4e844d00d6171c156811907025e8400f4035867600740b9969480671a14058879501c100c619d80bd2d3a09fc00e801b067600c4b4e806b055a5c6400185d9000e0004c0a9461033202f413f801e80630cecb4e969709ce5c4c489401f808e00ec04b86b9008a224c02a878f0a16007c6918e5d13d6182408d402b8002004e025809b010e0192000c0012d390046026804b0202004c08a80110055000619d819908b24f74000816f0cca07da017c2cf013e019c049400f867606ac295800f2a1a0002007c33b2d262734095800e805758d403c400f8676548c0b981ab0b7a04dc295800f2c0a17a426440098aa20022010c05b067500460a78c0e801f00440d4802080070cecb8b8031003a003ca7b8003006214ac0d69583005d003e01882010039000e05e80030a5600c400e85b10a3e00c40d2852b00d200ca001c663034a14ac018801d2a1e227c2d8803500065fdc02d971708b20544084965d035a5c7c2bc944f01564f7c53487d30cbe1c9c15581b70bde0ed2001c0bd000600d4b8b944f034a198cbfb852b2e3d000e01a81a50cc65fdc018852b2cbe003c0018043008200fc00e85790b62197c3e187cf0fa61f5c28f94fd00e660848cd965d2cda1c9c1c0802b2c0617bc036869a806b198c0d2964f00620072019c2c72d0100c6b269820805f22bc0d7842b00e100ae02d823e803b0cfc00e4027ac6a0242010c42300e1007e38b878f2acd002625b8008803b0ce4000c0010091004eb1a809e80036084026801b0096000400940158096004e04396428003000400980a9002a007cb8c816d139a006c02580550042057400e401f8152007cb8b801b0096020401d805500ae025c02385a914a65b4c48d401f8152007c03d80a1013a02d4057808a803f012c0158055016e007c0108027012a00d4029891b2da601d2013c54f2d8e27e44dd80cb009d008603e808f00fe0334019401f816e4dfc0c3801e802700542268027033205b40108012804f0054000801b004e012c14f844d2d020aec0d685fd017a00ec040806300ae3e1c52995fd01a9009e013802b82ba052c02c40278a12009c0c3937f0039009e02580b7003f02040638056802b000405c80152e32008400f807b014200c404580ff0956031470f4021ad02597c15d800f01a1007e28497190039005600080b90156060c00d8015034a06b4ad3804b0c6e198c04080570d7221640614015802a142400ec04b01020114bdf8046802b5c5c9bf8187016e011402b850901920202000c027000205d4226801503322f5c009c01303ed00560008175089a) (q (ReplayFast.packedGroup 4 0x1ae2000c00b2d3a001c0008005003a02f406784590cca006401181771fb6556441385610f9e59d445a80a303f1002e010969d000e0004002801d0a1a02f427284ef0b66002c3a88029039a203401180988017001c002801d0013011443b80170d7100063de800100ae13340038005003a143400580470096001c002804d096e006c2828009008a00740128e1f131e243c4c183670cf65cdc05580b300c100260228007000a0074286804d00360004025800f099a02fc006800900ba016428295c31302263470f800b009d0026026801b00961ef4004808080170cec01085272e0e5fd4ae2937f05e2002a007c33b000e0a74002801d1dc61a54abc80290025003601e833b006e001c14e80050d8e1334ba582832d3a0cec00380050d8e5d2c026804b0982011400e8177001a034c0b1803900de0304103400d8676001c00286c72e96013402584c1008a007400d817701a6058c06084a900be00b2003c01b012e1c3c3de400180360cec003800d002a244c018971905b6000c00080810f7a012435c815700890036b4e833b024a001e00d833b000e0a24003804b010e001401787bc800f0cec0188001003a05cc00780070332007c0158027006601343368643001a02b4053881700220304734401f8676001c0cc801d001e000404640078676) (ReplayFast.packedGroup 0 0x608400080032d3900060038005003a002400080070052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37845 : (runProg 6 (evenMask 217) (s37845,get4 s37845 0) p37845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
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
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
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
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h68 h70 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z2981 121),(R Z6827 u68 68),(R u1 Z4 1)⟩,⟨(R Z878 u85 85),Z3858,Z7209,(R Z878 u85 85)⟩,⟨Z1549,Z4722,Z1549,Z1549⟩,⟨Z2388,(R Z5734 u120 120),Z2388,Z2388⟩⟩,⟨⟨(R u8 Z360 8),Z3203,(R Z6899 u70 70),(R u8 Z360 8)⟩,⟨(R Z1040 u68 68),Z4182,(R (R Z7420 u21 21) u85 85),(R Z1040 u68 68)⟩,⟨Z1786,Z5113,Z1786,Z1786⟩,⟨Z2554,(R Z5871 u120 120),Z2554,Z2554⟩⟩,⟨⟨Z583,(R Z3316 u120 120),(R (R Z6972 u70 70) u98 98),Z583⟩,⟨(R Z1249 u120 120),Z4388,(R (R (R Z7607 u21 21) u85 85) u104 104),(R Z1249 u120 120)⟩,⟨(R u37 Z1910 37),Z5214,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2687,(R (R Z6432 u21 21) u85 85),Z2687,Z2687⟩⟩,⟨⟨(R Z721 u70 70),Z3632,Z7049,(R Z721 u70 70)⟩,⟨(R u91 Z1423 91),Z4572,Z7793,(R u91 Z1423 91)⟩,⟨Z2225,Z5454,Z2225,Z2225⟩,⟨(R Z2853 u120 120),(R Z6744 u68 68),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3077,(R (R Z6849 u68 68) u108 108),(R u65 Z34 65)⟩,⟨Z923,Z3883,(R (R Z7265 u104 104) u108 108),Z923⟩,⟨(R u91 Z1586 91),Z5020,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2420,Z5765,Z2420,Z2420⟩⟩,⟨⟨(R u65 Z437 65),Z3245,(R Z6916 u70 70),(R u65 Z437 65)⟩,⟨Z1139,Z4244,Z7478,Z1139⟩,⟨Z1822,Z5137,Z1822,Z1822⟩,⟨(R Z2591 u98 98),(R (R Z6004 u68 68) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z640,Z3420,(R (R (R Z6993 u70 70) u98 98) u104 104),Z640⟩,⟨Z1330,Z4446,(R Z7646 u98 98),Z1330⟩,⟨(R u37 Z1972 37),(R Z5308 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2734 101),(R Z6564 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z757,Z3689,Z7083,Z757⟩,⟨(R Z1494 u85 85),(R Z4608 u120 120),(R Z7813 u104 104),(R Z1494 u85 85)⟩,⟨Z2242,Z5496,Z2242,Z2242⟩,⟨Z2873,(R Z6764 u68 68),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u121 Z3137 121),(R (R Z6866 u68 68) u108 108),(R u65 Z126 65)⟩,⟨(R u27 Z954 27),Z4104,Z7301,(R u27 Z954 27)⟩,⟨Z1635,Z5072,Z1635,Z1635⟩,⟨Z2440,(R Z5784 u120 120),Z2440,Z2440⟩⟩,⟨⟨Z492,Z3269,(R (R (R Z6933 u21 21) u70 70) u85 85),Z492⟩,⟨Z1193,Z4290,(R (R Z7539 u104 104) u108 108),Z1193⟩,⟨Z1838,Z5162,Z1838,Z1838⟩,⟨Z2644,(R Z6054 u70 70),Z2644,Z2644⟩⟩,⟨⟨Z675,Z3509,(R (R Z7010 u70 70) u104 104),Z675⟩,⟨(R u27 Z1371 27),Z4492,Z7701,(R u27 Z1371 27)⟩,⟨(R u121 Z2102 121),Z5373,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2777,Z6676,Z2777,Z2777⟩⟩,⟨⟨Z780,Z3750,Z7119,Z780⟩,⟨Z1511,Z4656,Z1511,Z1511⟩,⟨(R u101 Z2322 101),Z5610,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2932 121),(R Z6787 u68 68),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨Z272,Z3182,(R Z6882 u68 68),Z272⟩,⟨Z1010,Z4146,(R Z7371 u104 104),Z1010⟩,⟨Z1656,Z5091,Z1656,Z1656⟩,⟨Z2465,(R Z5839 u120 120),Z2465,Z2465⟩⟩,⟨⟨(R u27 Z522 27),Z3289,(R Z6953 u70 70),(R u27 Z522 27)⟩,⟨(R u8 Z1211 8),Z4334,(R (R Z7579 u21 21) u85 85),(R u8 Z1211 8)⟩,⟨(R u101 Z1893 101),Z5182,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2660,(R Z6206 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z691,Z3574,(R Z7026 u70 70),Z691⟩,⟨(R u91 Z1391 91),(R Z4538 u120 120),(R Z7755 u98 98),(R u91 Z1391 91)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5404 u120 120),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2808,(R (R Z6725 u68 68) u70 70),Z2808,Z2808⟩⟩,⟨⟨Z806,Z3810,(R Z7151 u104 104),Z806⟩,⟨Z1533,Z4688,Z1533,Z1533⟩,⟨Z2366,Z5677,Z2366,Z2366⟩,⟨(R u57 Z2949 57),(R (R (R Z6807 u21 21) u68 68) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 (R u27 Z3014 27) 57),(R Z6833 u68 68),(R u65 Z22 65)⟩,⟨Z898,Z3862,(R Z7228 u98 98),Z898⟩,⟨Z1553,Z4730,Z1553,Z1553⟩,⟨Z2395,(R Z5747 u120 120),Z2395,Z2395⟩⟩,⟨⟨(R u8 Z365 8),Z3207,(R Z6903 u70 70),(R u8 Z365 8)⟩,⟨Z1107,Z4192,Z7440,Z1107⟩,⟨Z1801,Z5117,Z1801,Z1801⟩,⟨Z2562,(R Z5960 u68 68),Z2562,Z2562⟩⟩,⟨⟨Z589,Z3341,(R Z6976 u70 70),Z589⟩,⟨(R (R Z1253 u72 72) u120 120),Z4400,(R (R (R Z7611 u21 21) u85 85) u104 104),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z1914 37),Z5221,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2694 u120 120),(R Z6462 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z726,Z3639,Z7057,Z726⟩,⟨(R u91 Z1427 91),Z4580,(R (R Z7800 u104 104) u108 108),(R u91 Z1427 91)⟩,⟨Z2229,(R Z5469 u120 120),Z2229,Z2229⟩,⟨(R Z2857 u120 120),(R Z6748 u68 68),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3099 u108 108),(R Z6853 u68 68),(R u1 Z38 1)⟩,⟨Z927,Z4052,(R Z7269 u104 104),Z927⟩,⟨(R u91 Z1596 91),Z5029,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2427,(R Z5770 u120 120),Z2427,Z2427⟩⟩,⟨⟨(R u65 Z450 65),Z3252,(R Z6920 u70 70),(R u65 Z450 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4256,(R (R (R Z7493 u21 21) u85 85) u104 104),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1826,Z5148,Z1826,Z1826⟩,⟨Z2600,(R Z6020 u68 68),Z2600,Z2600⟩⟩,⟨⟨Z648,Z3437,(R (R Z6997 u70 70) u98 98),Z648⟩,⟨Z1347,Z4460,Z7656,Z1347⟩,⟨(R u101 Z1998 101),Z5317,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2753,(R Z6606 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z764,Z3694,Z7092,Z764⟩,⟨(R Z1499 u85 85),Z4616,(R Z7817 u104 104),(R Z1499 u85 85)⟩,⟨(R u37 Z2285 37),(R Z5505 u120 120),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2878,(R (R Z6769 u68 68) u98 98),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R u121 Z3144 121),(R Z6870 u68 68),(R Z139 u68 68)⟩,⟨(R u91 Z971 91),Z4120,(R (R Z7331 u21 21) u85 85),(R u91 Z971 91)⟩,⟨Z1643,Z5078,Z1643,Z1643⟩,⟨Z2445,Z5789,Z2445,Z2445⟩⟩,⟨⟨Z499,Z3273,(R (R Z6939 u70 70) u108 108),Z499⟩,⟨(R Z1197 u85 85),(R Z4298 u120 120),(R Z7544 u104 104),(R Z1197 u85 85)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5168 u120 120),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2648,(R Z6068 u70 70),Z2648,Z2648⟩⟩,⟨⟨Z679,Z3531,(R (R Z7014 u70 70) u104 104),Z679⟩,⟨(R u91 Z1378 91),Z4506,(R (R Z7733 u98 98) u104 104),(R u91 Z1378 91)⟩,⟨Z2117,(R Z5378 u120 120),Z2117,Z2117⟩,⟨Z2796,(R (R Z6713 u68 68) u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u8 Z786 8),Z3760,Z7127,(R u8 Z786 8)⟩,⟨Z1515,Z4664,Z1515,Z1515⟩,⟨Z2341,Z5636,Z2341,Z2341⟩,⟨(R u121 Z2936 121),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨Z345,Z3188,(R Z6887 u70 70),Z345⟩,⟨Z1014,Z4154,(R Z7376 u104 104),Z1014⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5096,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z5847 u120 120),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z546 91),Z3296,(R (R (R Z6959 u21 21) u70 70) u85 85),(R u91 Z546 91)⟩,⟨(R u8 Z1215 8),Z4344,(R (R Z7584 u21 21) u85 85),(R u8 Z1215 8)⟩,⟨(R u101 Z1897 101),Z5186,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2664,(R Z6262 u104 104),Z2664,Z2664⟩⟩,⟨⟨Z697,Z3579,(R Z7030 u70 70),Z697⟩,⟨(R u27 Z1395 27),Z4546,(R Z7765 u98 98),(R u27 Z1395 27)⟩,⟨Z2175,(R Z5412 u120 120),Z2175,Z2175⟩,⟨Z2817,(R (R Z6729 u68 68) u70 70),Z2817,Z2817⟩⟩,⟨⟨Z813,Z3818,Z7162,Z813⟩,⟨Z1537,(R Z4696 u120 120),Z1537,Z1537⟩,⟨Z2370,Z5691,Z2370,Z2370⟩,⟨(R u57 Z2953 57),(R (R (R (R Z6811 u21 21) u68 68) u85 85) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 (R u91 Z3040 91) 121),(R (R (R Z6840 u68 68) u98 98) u104 104),(R u65 Z26 65)⟩,⟨Z911,Z3868,Z7239,Z911⟩,⟨(R u27 Z1560 27),Z4956,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2406,Z5751,Z2406,Z2406⟩⟩,⟨⟨(R u8 Z369 8),Z3211,(R Z6908 u70 70),(R u8 Z369 8)⟩,⟨Z1111,Z4212,(R Z7462 u104 104),Z1111⟩,⟨Z1813,Z5127,Z1813,Z1813⟩,⟨Z2574,(R (R (R Z5978 u21 21) u68 68) u85 85),Z2574,Z2574⟩⟩,⟨⟨Z603,Z3376,(R (R Z6982 u70 70) u98 98),Z603⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4416,(R (R Z7618 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z1958,(R Z5273 u120 120),Z1958,Z1958⟩,⟨(R Z2698 u120 120),(R Z6496 u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z745,Z3645,Z7065,Z745⟩,⟨Z1446,Z4587,(R Z7804 u104 104),Z1446⟩,⟨Z2233,Z5479,Z2233,Z2233⟩,⟨Z2862,(R (R Z6756 u68 68) u104 104),Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3103 u108 108),(R (R Z6858 u68 68) u104 104),(R u1 Z42 1)⟩,⟨Z931,Z4076,Z7279,Z931⟩,⟨Z1606,Z5057,Z1606,Z1606⟩,⟨Z2432,Z5774,Z2432,Z2432⟩⟩,⟨⟨Z472,Z3260,(R (R Z6925 u70 70) u108 108),Z472⟩,⟨(R Z1170 u21 21),Z4272,(R (R Z7499 u21 21) u85 85),(R Z1170 u21 21)⟩,⟨Z1830,Z5152,Z1830,Z1830⟩,⟨Z2623,(R Z6032 u70 70),Z2623,Z2623⟩⟩,⟨⟨Z666,Z3449,(R (R Z7002 u70 70) u108 108),Z666⟩,⟨Z1354,Z4474,(R Z7665 u104 104),Z1354⟩,⟨(R u8 Z2029 8),Z5328,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2764,(R Z6626 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z771,Z3722,(R (R (R Z7100 u21 21) u85 85) u108 108),Z771⟩,⟨Z1503,Z4628,(R Z7826 u108 108),Z1503⟩,⟨(R u101 Z2304 101),Z5587,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2884,(R Z6773 u68 68),Z2884,Z2884⟩⟩⟩,⟨⟨⟨Z161,Z3158,(R Z6874 u68 68),Z161⟩,⟨(R u91 Z980 91),Z4128,Z7344,(R u91 Z980 91)⟩,⟨Z1648,Z5083,Z1648,Z1648⟩,⟨Z2450,Z5800,Z2450,Z2450⟩⟩,⟨⟨Z506,Z3277,(R Z6943 u70 70),Z506⟩,⟨Z1202,Z4308,(R (R Z7567 u21 21) u85 85),Z1202⟩,⟨(R u37 Z1876 37),(R Z5174 u120 120),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2652,(R Z6080 u70 70),Z2652,Z2652⟩⟩,⟨⟨Z683,Z3543,(R (R Z7018 u70 70) u108 108),Z683⟩,⟨(R u91 Z1382 91),Z4516,(R (R Z7743 u98 98) u104 104),(R u91 Z1382 91)⟩,⟨Z2132,Z5383,Z2132,Z2132⟩,⟨(R Z2800 u120 120),(R (R Z6717 u68 68) u70 70),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u8 Z791 8),Z3776,(R Z7134 u98 98),(R u8 Z791 8)⟩,⟨Z1519,Z4672,Z1519,Z1519⟩,⟨Z2350,Z5665,Z2350,Z2350⟩,⟨(R u121 Z2941 121),(R (R Z6798 u68 68) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3195,(R (R Z6891 u70 70) u98 98),(R Z350 u72 72)⟩,⟨Z1022,Z4164,Z7385,Z1022⟩,⟨Z1726,Z5100,Z1726,Z1726⟩,⟨(R u57 Z2490 57),Z5851,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u91 Z555 91),Z3303,(R (R (R (R Z6963 u21 21) u70 70) u85 85) u104 104),(R u91 Z555 91)⟩,⟨Z1219,Z4358,(R (R (R Z7588 u21 21) u85 85) u98 98),Z1219⟩,⟨(R u101 Z1902 101),Z5190,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2670,Z6296,Z2670,Z2670⟩⟩,⟨⟨Z703,Z3596,(R Z7034 u70 70),Z703⟩,⟨(R u27 Z1399 27),Z4554,(R Z7773 u104 104),(R u27 Z1399 27)⟩,⟨Z2211,Z5433,Z2211,Z2211⟩,⟨Z2830,(R Z6734 u68 68),Z2830,Z2830⟩⟩,⟨⟨Z822,Z3824,(R Z7180 u104 104),Z822⟩,⟨Z1541,Z4708,Z1541,Z1541⟩,⟨Z2376,Z5699,Z2376,Z2376⟩,⟨(R u121 Z2973 121),(R (R (R Z6815 u21 21) u68 68) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3073,(R (R Z6845 u68 68) u98 98),(R u65 Z30 65)⟩,⟨Z918,Z3876,(R (R Z7250 u98 98) u108 108),Z918⟩,⟨(R u27 Z1571 27),Z5013,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2414,Z5758,Z2414,Z2414⟩⟩,⟨⟨(R u8 Z373 8),Z3234,(R Z6912 u70 70),(R u8 Z373 8)⟩,⟨(R Z1116 u21 21),Z4230,(R Z7466 u104 104),(R Z1116 u21 21)⟩,⟨Z1818,Z5132,Z1818,Z1818⟩,⟨Z2585,(R Z5988 u68 68),Z2585,Z2585⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3393,(R Z6988 u70 70),(R (R Z615 u68 68) u108 108)⟩,⟨Z1319,Z4432,Z7639,Z1319⟩,⟨(R u37 Z1962 37),Z5283,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2712 37),Z6528,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z752,Z3663,(R Z7074 u104 104),Z752⟩,⟨Z1470,Z4596,(R Z7809 u104 104),Z1470⟩,⟨Z2238,Z5492,Z2238,Z2238⟩,⟨Z2867,(R Z6760 u68 68),Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z3112 57),(R (R Z6862 u68 68) u104 104),Z88⟩,⟨Z935,Z4088,Z7289,Z935⟩,⟨Z1630,Z5067,Z1630,Z1630⟩,⟨Z2436,(R Z5779 u120 120),Z2436,Z2436⟩⟩,⟨⟨Z484,Z3265,(R Z6929 u70 70),Z484⟩,⟨Z1181,Z4280,Z7506,Z1181⟩,⟨Z1834,Z5156,Z1834,Z1834⟩,⟨Z2632,(R Z6048 u70 70),Z2632,Z2632⟩⟩,⟨⟨Z671,Z3460,(R Z7006 u70 70),Z671⟩,⟨Z1358,Z4484,(R Z7688 u98 98),Z1358⟩,⟨(R u57 Z2067 57),(R Z5359 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2771,(R Z6640 u108 108),Z2771,Z2771⟩⟩,⟨⟨Z775,Z3743,(R Z7110 u104 104),Z775⟩,⟨Z1507,Z4644,Z7849,Z1507⟩,⟨(R u101 Z2313 101),Z5596,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2923 57),(R Z6777 u68 68),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3174,(R Z6878 u68 68),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1001,Z4136,Z7350,Z1001⟩,⟨Z1652,Z5087,Z1652,Z1652⟩,⟨Z2458,Z5820,Z2458,Z2458⟩⟩,⟨⟨Z510,Z3281,(R Z6947 u70 70),Z510⟩,⟨Z1206,Z4322,(R (R (R Z7571 u21 21) u85 85) u108 108),Z1206⟩,⟨(R u101 Z1889 101),Z5178,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2656,(R Z6096 u70 70),Z2656,Z2656⟩⟩,⟨⟨Z687,Z3568,(R Z7022 u70 70),Z687⟩,⟨(R u91 Z1387 91),Z4528,(R (R Z7747 u98 98) u104 104),(R u91 Z1387 91)⟩,⟨Z2162,Z5394,Z2162,Z2162⟩,⟨Z2804,(R (R (R Z6721 u68 68) u70 70) u98 98),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z795 8),Z3786,(R (R Z7145 u104 104) u108 108),(R u8 Z795 8)⟩,⟨Z1529,(R Z4680 u120 120),Z1529,Z1529⟩,⟨Z2354,Z5673,Z2354,Z2354⟩,⟨(R u121 Z2945 121),(R Z6803 u68 68),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3199,(R Z6895 u70 70),(R u8 Z356 8)⟩,⟨Z1033,(R Z4174 u120 120),(R (R Z7411 u21 21) u85 85),Z1033⟩,⟨Z1736,Z5108,Z1736,Z1736⟩,⟨Z2537,Z5860,Z2537,Z2537⟩⟩,⟨⟨Z565,(R Z3312 u120 120),(R (R (R Z6967 u21 21) u70 70) u85 85),Z565⟩,⟨Z1229,Z4368,(R (R (R Z7597 u21 21) u85 85) u104 104),Z1229⟩,⟨(R u37 Z1906 37),Z5201,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2677,(R (R Z6402 u21 21) u85 85),Z2677,Z2677⟩⟩,⟨⟨Z713,Z3616,Z7042,Z713⟩,⟨(R u27 Z1403 27),Z4564,(R Z7778 u108 108),(R u27 Z1403 27)⟩,⟨(R Z2220 u108 108),Z5445,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2847,(R Z6739 u68 68),Z2847,Z2847⟩⟩,⟨⟨(R Z828 u72 72),Z3833,(R Z7194 u104 104),(R Z828 u72 72)⟩,⟨Z1545,(R Z4716 u120 120),Z1545,Z1545⟩,⟨Z2380,Z5708,Z2380,Z2380⟩,⟨(R u121 Z2977 121),(R Z6820 u68 68),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z2982 121),(R (R Z6829 u68 68) u98 98),(R u65 Z19 65)⟩,⟨Z883,Z3859,Z7212,Z883⟩,⟨Z1550,Z4724,Z1550,Z1550⟩,⟨Z2389,Z5735,Z2389,Z2389⟩⟩,⟨⟨(R u8 Z362 8),Z3204,(R Z6900 u70 70),(R u8 Z362 8)⟩,⟨(R Z1041 u68 68),Z4184,(R (R Z7421 u21 21) u85 85),(R Z1041 u68 68)⟩,⟨Z1787,Z5114,Z1787,Z1787⟩,⟨Z2557,Z5872,Z2557,Z2557⟩⟩,⟨⟨Z586,Z3326,(R Z6973 u70 70),Z586⟩,⟨(R (R Z1250 u72 72) u120 120),Z4392,(R (R (R Z7608 u21 21) u85 85) u104 104),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z1911 37),Z5215,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2688,(R (R Z6436 u21 21) u85 85),Z2688,Z2688⟩⟩,⟨⟨(R Z722 u70 70),Z3633,Z7052,(R Z722 u70 70)⟩,⟨(R u91 Z1424 91),(R Z4574 u120 120),(R (R Z7797 u104 104) u108 108),(R u91 Z1424 91)⟩,⟨Z2226,Z5462,Z2226,Z2226⟩,⟨(R Z2854 u120 120),(R Z6745 u68 68),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3089,(R Z6850 u68 68),Z35⟩,⟨Z924,Z3884,(R Z7266 u104 104),Z924⟩,⟨(R u91 Z1590 91),Z5021,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2421,Z5767,Z2421,Z2421⟩⟩,⟨⟨(R u65 Z441 65),Z3246,(R Z6917 u70 70),(R u65 Z441 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4248,Z7482,(R (R Z1142 u70 70) u85 85)⟩,⟨Z1823,Z5138,Z1823,Z1823⟩,⟨(R Z2592 u98 98),(R Z6008 u68 68),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z643,Z3432,(R (R (R Z6994 u70 70) u98 98) u108 108),Z643⟩,⟨Z1331,Z4448,(R Z7650 u98 98),Z1331⟩,⟨(R u101 Z1995 101),(R Z5309 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u101 Z2738 101),(R Z6570 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z758,Z3690,(R Z7085 u98 98),Z758⟩,⟨(R Z1495 u85 85),Z4610,(R Z7814 u104 104),(R Z1495 u85 85)⟩,⟨Z2243,(R Z5499 u120 120),Z2243,Z2243⟩,⟨Z2875,(R (R (R Z6766 u21 21) u68 68) u85 85),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u121 Z3138 121),(R (R Z6867 u68 68) u108 108),(R u65 Z127 65)⟩,⟨(R u91 Z964 91),(R Z4108 u120 120),Z7303,(R u91 Z964 91)⟩,⟨Z1640,Z5073,Z1640,Z1640⟩,⟨Z2441,(R Z5785 u120 120),Z2441,Z2441⟩⟩,⟨⟨Z495,Z3270,(R Z6934 u70 70),Z495⟩,⟨Z1194,Z4292,(R Z7540 u104 104),Z1194⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5163,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2645,(R Z6055 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z676,Z3510,(R (R Z7011 u70 70) u104 104),Z676⟩,⟨(R u27 Z1372 27),Z4496,(R Z7712 u108 108),(R u27 Z1372 27)⟩,⟨(R u121 Z2106 121),Z5375,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2778,Z6692,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z782 8),Z3752,Z7122,(R u8 Z782 8)⟩,⟨Z1512,(R Z4658 u120 120),Z1512,Z1512⟩,⟨Z2325,Z5615,Z2325,Z2325⟩,⟨(R u121 Z2933 121),(R Z6788 u68 68),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨Z300,Z3184,(R Z6884 u70 70),Z300⟩,⟨Z1011,Z4148,(R Z7372 u104 104),Z1011⟩,⟨Z1657,Z5092,Z1657,Z1657⟩,⟨Z2471,Z5841,Z2471,Z2471⟩⟩,⟨⟨(R u27 Z531 27),Z3291,(R Z6954 u70 70),(R u27 Z531 27)⟩,⟨Z1212,Z4336,(R (R (R Z7580 u21 21) u85 85) u104 104),Z1212⟩,⟨(R u101 Z1894 101),(R Z5183 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2661,Z6210,Z2661,Z2661⟩⟩,⟨⟨Z692,Z3575,(R Z7027 u70 70),Z692⟩,⟨(R u91 Z1392 91),(R Z4540 u120 120),(R Z7762 u98 98),(R u91 Z1392 91)⟩,⟨(R Z2168 u98 98),Z5405,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2811,(R (R Z6726 u68 68) u70 70),Z2811,Z2811⟩⟩,⟨⟨Z807,Z3811,(R Z7152 u108 108),Z807⟩,⟨Z1534,Z4690,Z1534,Z1534⟩,⟨Z2367,Z5678,Z2367,Z2367⟩,⟨(R u57 Z2950 57),(R (R (R (R Z6808 u21 21) u68 68) u85 85) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 (R u27 Z3015 27) 57),(R Z6834 u68 68),(R u65 Z23 65)⟩,⟨Z901,Z3863,(R Z7231 u108 108),Z901⟩,⟨(R u27 Z1554 27),Z4732,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2401,(R Z5748 u120 120),Z2401,Z2401⟩⟩,⟨⟨(R u8 Z366 8),Z3208,(R (R (R Z6904 u21 21) u70 70) u85 85),(R u8 Z366 8)⟩,⟨Z1108,Z4204,(R (R Z7445 u98 98) u104 104),Z1108⟩,⟨Z1808,(R Z5123 u120 120),Z1808,Z1808⟩,⟨Z2563,(R Z5968 u68 68),Z2563,Z2563⟩⟩,⟨⟨Z590,Z3359,(R Z6977 u70 70),Z590⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4404,(R (R (R Z7613 u21 21) u85 85) u108 108),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1915 37),Z5251,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2695 u120 120),(R Z6464 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z735,Z3641,(R Z7060 u104 104),Z735⟩,⟨(R u91 Z1428 91),Z4584,(R (R Z7801 u104 104) u108 108),(R u91 Z1428 91)⟩,⟨Z2230,Z5470,Z2230,Z2230⟩,⟨Z2858,(R (R (R Z6751 u21 21) u68 68) u85 85),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3100,(R Z6854 u68 68),(R u1 Z39 1)⟩,⟨Z928,Z4060,(R Z7270 u104 104),Z928⟩,⟨(R u91 Z1597 91),Z5033,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,Z5771,Z2429,Z2429⟩⟩,⟨⟨Z455,Z3257,(R Z6921 u70 70),Z455⟩,⟨(R (R Z1146 u70 70) u85 85),Z4260,(R (R Z7495 u21 21) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1827,Z5149,Z1827,Z1827⟩,⟨Z2616,(R Z6024 u68 68),Z2616,Z2616⟩⟩,⟨⟨Z650,Z3439,(R (R Z6998 u70 70) u98 98),Z650⟩,⟨Z1350,Z4464,(R Z7661 u104 104),Z1350⟩,⟨(R u101 Z1999 101),Z5322,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2754,(R Z6614 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z765,Z3696,(R (R Z7095 u21 21) u85 85),Z765⟩,⟨Z1500,Z4620,(R Z7818 u108 108),Z1500⟩,⟨(R u37 Z2287 37),Z5544,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2879,(R Z6770 u68 68),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R u121 Z3149 121),(R Z6871 u68 68),(R u8 Z158 8)⟩,⟨(R u91 Z973 91),Z4122,(R Z7335 u104 104),(R u91 Z973 91)⟩,⟨Z1644,Z5079,Z1644,Z1644⟩,⟨Z2446,Z5793,Z2446,Z2446⟩⟩,⟨⟨Z501,Z3274,(R Z6940 u70 70),Z501⟩,⟨(R Z1198 u85 85),(R Z4300 u120 120),(R Z7545 u104 104),(R Z1198 u85 85)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5171,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2649,(R (R Z6070 u70 70) u104 104),Z2649,Z2649⟩⟩,⟨⟨Z680,Z3536,(R (R Z7015 u70 70) u104 104),Z680⟩,⟨(R u91 Z1379 91),Z4508,(R Z7737 u98 98),(R u91 Z1379 91)⟩,⟨Z2119,Z5379,Z2119,Z2119⟩,⟨Z2797,(R (R Z6714 u68 68) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z787,Z3762,(R (R Z7129 u98 98) u104 104),Z787⟩,⟨Z1516,Z4666,Z1516,Z1516⟩,⟨Z2342,(R Z5649 u120 120),Z2342,Z2342⟩,⟨(R u121 Z2938 121),(R Z6794 u68 68),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3192,(R (R (R Z6888 u21 21) u70 70) u85 85),(R Z347 u72 72)⟩,⟨Z1015,Z4156,(R Z7377 u108 108),Z1015⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5097,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2485 u104 104),(R Z5848 u120 120),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u91 Z548 91),Z3297,(R (R (R Z6960 u21 21) u70 70) u85 85),(R u91 Z548 91)⟩,⟨Z1216,Z4346,(R (R Z7585 u21 21) u85 85),Z1216⟩,⟨(R u101 Z1898 101),(R Z5187 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2665,(R Z6264 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z698,Z3589,(R Z7031 u70 70),Z698⟩,⟨(R u27 Z1396 27),Z4548,(R (R Z7769 u104 104) u108 108),(R u27 Z1396 27)⟩,⟨Z2193,(R Z5414 u120 120),Z2193,Z2193⟩,⟨Z2824,(R (R Z6730 u68 68) u70 70),Z2824,Z2824⟩⟩,⟨⟨Z815,Z3820,Z7167,Z815⟩,⟨Z1538,Z4698,Z1538,Z1538⟩,⟨Z2371,(R Z5694 u120 120),Z2371,Z2371⟩,⟨(R u57 Z2954 57),(R (R (R Z6812 u21 21) u68 68) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 (R u91 Z3041 91) 121),(R (R (R Z6841 u68 68) u98 98) u108 108),(R u65 Z27 65)⟩,⟨Z913,Z3873,Z7242,Z913⟩,⟨(R u27 Z1564 27),Z4981,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2407,Z5752,Z2407,Z2407⟩⟩,⟨⟨(R u8 Z370 8),Z3219,(R (R Z6909 u70 70) u104 104),(R u8 Z370 8)⟩,⟨Z1112,Z4220,(R Z7463 u104 104),Z1112⟩,⟨Z1814,Z5128,Z1814,Z1814⟩,⟨Z2578,(R (R (R Z5980 u21 21) u68 68) u85 85),Z2578,Z2578⟩⟩,⟨⟨(R Z612 u68 68),Z3378,(R Z6983 u70 70),(R Z612 u68 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4420,(R (R Z7621 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1959 37),Z5276,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2699 u120 120),Z6510,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z748,Z3647,(R (R Z7069 u21 21) u85 85),Z748⟩,⟨Z1450,Z4588,(R Z7806 u104 104),Z1450⟩,⟨Z2234,Z5481,Z2234,Z2234⟩,⟨Z2863,(R (R Z6757 u68 68) u108 108),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3105,(R (R Z6859 u68 68) u104 104),(R u1 Z44 1)⟩,⟨Z932,Z4080,Z7280,Z932⟩,⟨Z1627,Z5058,Z1627,Z1627⟩,⟨Z2433,(R Z5775 u120 120),Z2433,Z2433⟩⟩,⟨⟨Z475,Z3262,(R Z6926 u70 70),Z475⟩,⟨(R Z1172 u21 21),Z4274,(R Z7502 u98 98),(R Z1172 u21 21)⟩,⟨Z1831,(R Z5153 u120 120),Z1831,Z1831⟩,⟨Z2626,(R Z6038 u70 70),Z2626,Z2626⟩⟩,⟨⟨Z668,Z3452,(R Z7003 u70 70),Z668⟩,⟨Z1355,Z4476,(R Z7667 u108 108),Z1355⟩,⟨(R u8 Z2030 8),Z5354,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2765,(R Z6628 u104 104),Z2765,Z2765⟩⟩,⟨⟨Z772,Z3726,(R (R Z7104 u21 21) u85 85),Z772⟩,⟨Z1504,(R Z4636 u120 120),(R Z7829 u108 108),Z1504⟩,⟨(R u101 Z2307 101),Z5588,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2885,(R Z6774 u68 68),Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z165,Z3160,(R Z6875 u68 68),Z165⟩,⟨(R u91 Z982 91),Z4130,(R Z7346 u108 108),(R u91 Z982 91)⟩,⟨Z1649,(R Z5084 u120 120),Z1649,Z1649⟩,⟨Z2451,Z5805,Z2451,Z2451⟩⟩,⟨⟨Z507,Z3278,(R Z6944 u70 70),Z507⟩,⟨Z1203,Z4312,(R (R (R Z7568 u21 21) u85 85) u98 98),Z1203⟩,⟨(R u37 Z1880 37),Z5175,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2653,(R Z6084 u70 70),Z2653,Z2653⟩⟩,⟨⟨Z684,Z3563,(R (R Z7019 u70 70) u108 108),Z684⟩,⟨(R u91 Z1383 91),Z4520,(R (R Z7744 u98 98) u104 104),(R u91 Z1383 91)⟩,⟨Z2135,Z5387,Z2135,Z2135⟩,⟨(R Z2801 u120 120),(R (R (R (R Z6718 u21 21) u68 68) u70 70) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u8 Z792 8),Z3778,(R Z7135 u98 98),(R u8 Z792 8)⟩,⟨Z1520,Z4674,Z1520,Z1520⟩,⟨Z2351,(R Z5668 u120 120),Z2351,Z2351⟩,⟨(R u121 Z2942 121),(R (R Z6799 u68 68) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨Z352,Z3196,(R Z6892 u70 70),Z352⟩,⟨Z1026,Z4166,Z7387,Z1026⟩,⟨Z1733,Z5101,Z1733,Z1733⟩,⟨(R u121 Z2516 121),(R Z5853 u120 120),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3306,(R (R (R (R Z6964 u21 21) u70 70) u85 85) u108 108),(R u91 Z557 91)⟩,⟨(R u8 Z1220 8),Z4360,(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),(R u8 Z1220 8)⟩,⟨(R u101 Z1903 101),Z5191,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2673,(R Z6320 u104 104),Z2673,Z2673⟩⟩,⟨⟨Z707,Z3613,(R Z7035 u70 70),Z707⟩,⟨(R u27 Z1400 27),Z4556,(R Z7774 u104 104),(R u27 Z1400 27)⟩,⟨Z2214,Z5441,Z2214,Z2214⟩,⟨Z2831,(R (R (R Z6735 u21 21) u68 68) u85 85),Z2831,Z2831⟩⟩,⟨⟨(R Z824 u72 72),Z3828,Z7182,(R Z824 u72 72)⟩,⟨Z1542,(R Z4710 u120 120),Z1542,Z1542⟩,⟨Z2377,(R Z5702 u120 120),Z2377,Z2377⟩,⟨(R u121 Z2974 121),(R (R (R Z6816 u21 21) u68 68) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3074,(R (R Z6846 u68 68) u98 98),(R u65 Z31 65)⟩,⟨Z920,Z3879,(R Z7251 u98 98),Z920⟩,⟨(R u91 Z1580 91),Z5014,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2415,Z5760,Z2415,Z2415⟩⟩,⟨⟨(R u8 Z374 8),Z3236,(R Z6913 u70 70),(R u8 Z374 8)⟩,⟨Z1132,Z4232,(R Z7467 u104 104),Z1132⟩,⟨Z1819,(R Z5134 u120 120),Z1819,Z1819⟩,⟨(R Z2588 u98 98),(R Z5996 u68 68),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3412,(R Z6989 u70 70),(R (R Z616 u68 68) u108 108)⟩,⟨Z1324,Z4436,(R Z7643 u98 98),Z1324⟩,⟨(R u37 Z1969 37),Z5292,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2714 37),(R (R Z6538 u98 98) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z753,Z3665,(R Z7075 u108 108),Z753⟩,⟨Z1476,Z4598,(R Z7810 u104 104),Z1476⟩,⟨Z2239,Z5493,Z2239,Z2239⟩,⟨Z2868,(R Z6761 u68 68),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u57 Z3118 57),(R (R Z6863 u68 68) u108 108),(R u1 Z92 1)⟩,⟨Z936,Z4092,(R (R Z7294 u21 21) u85 85),Z936⟩,⟨Z1631,(R Z5069 u120 120),Z1631,Z1631⟩,⟨Z2437,Z5780,Z2437,Z2437⟩⟩,⟨⟨Z485,Z3266,(R Z6930 u70 70),Z485⟩,⟨Z1182,Z4284,Z7510,Z1182⟩,⟨Z1835,Z5158,Z1835,Z1835⟩,⟨Z2639,(R (R (R Z6050 u21 21) u70 70) u85 85),Z2639,Z2639⟩⟩,⟨⟨Z672,Z3463,(R Z7007 u70 70),Z672⟩,⟨(R u27 Z1363 27),Z4486,(R Z7691 u98 98),(R u27 Z1363 27)⟩,⟨(R u121 Z2093 121),Z5360,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2774,(R Z6648 u108 108),Z2774,Z2774⟩⟩,⟨⟨Z776,Z3745,(R Z7111 u108 108),Z776⟩,⟨Z1508,Z4648,Z1508,Z1508⟩,⟨(R u101 Z2316 101),Z5601,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2929 57),(R (R (R Z6780 u21 21) u68 68) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3178,(R Z6879 u68 68),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1002,Z4140,(R (R Z7354 u98 98) u104 104),Z1002⟩,⟨Z1653,Z5088,Z1653,Z1653⟩,⟨Z2460,Z5821,Z2460,Z2460⟩⟩,⟨⟨Z511,Z3282,(R Z6950 u70 70),Z511⟩,⟨(R u8 Z1207 8),Z4328,(R (R Z7572 u21 21) u85 85),(R u8 Z1207 8)⟩,⟨(R u101 Z1890 101),(R Z5179 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2657,(R Z6100 u70 70),Z2657,Z2657⟩⟩,⟨⟨Z688,Z3569,(R Z7023 u70 70),Z688⟩,⟨(R u91 Z1388 91),Z4530,(R (R Z7748 u98 98) u108 108),(R u91 Z1388 91)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5400,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z2805 u120 120),(R (R Z6722 u68 68) u70 70),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z796,Z3787,(R Z7146 u104 104),Z796⟩,⟨Z1530,Z4682,Z1530,Z1530⟩,⟨Z2355,Z5674,Z2355,Z2355⟩,⟨Z2946,(R Z6804 u68 68),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3200,(R Z6896 u70 70),(R u8 Z357 8)⟩,⟨(R Z1036 u68 68),(R Z4176 u120 120),(R (R Z7412 u21 21) u85 85),(R Z1036 u68 68)⟩,⟨Z1737,Z5109,Z1737,Z1737⟩,⟨Z2541,(R Z5863 u120 120),Z2541,Z2541⟩⟩,⟨⟨Z574,Z3313,(R (R (R Z6968 u21 21) u70 70) u85 85),Z574⟩,⟨Z1232,Z4372,(R (R Z7603 u21 21) u85 85),Z1232⟩,⟨(R u37 Z1907 37),Z5205,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2681,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z716,Z3617,(R Z7045 u104 104),Z716⟩,⟨(R u27 Z1404 27),Z4566,(R Z7781 u108 108),(R u27 Z1404 27)⟩,⟨(R Z2221 u108 108),Z5447,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2849,(R (R Z6740 u68 68) u104 104),Z2849,Z2849⟩⟩,⟨⟨(R Z829 u72 72),Z3839,Z7196,(R Z829 u72 72)⟩,⟨Z1546,(R Z4717 u120 120),Z1546,Z1546⟩,⟨Z2381,Z5710,Z2381,Z2381⟩,⟨(R u121 Z2978 121),(R (R Z6821 u68 68) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u57 (R u27 Z3003 27) 57),(R Z6830 u68 68),(R u65 Z20 65)⟩,⟨Z894,Z3860,Z7213,Z894⟩,⟨Z1551,Z4726,Z1551,Z1551⟩,⟨Z2391,Z5736,Z2391,Z2391⟩⟩,⟨⟨(R u8 Z363 8),Z3205,(R Z6901 u70 70),(R u8 Z363 8)⟩,⟨Z1095,Z4186,(R Z7426 u104 104),Z1095⟩,⟨Z1788,Z5115,Z1788,Z1788⟩,⟨Z2558,(R (R Z5954 u68 68) u70 70),Z2558,Z2558⟩⟩,⟨⟨Z587,Z3337,(R (R Z6974 u70 70) u104 104),Z587⟩,⟨(R (R Z1251 u72 72) u120 120),Z4396,(R (R (R Z7609 u21 21) u85 85) u104 104),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z1912 37),Z5219,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2689,(R (R Z6444 u21 21) u85 85),Z2689,Z2689⟩⟩,⟨⟨(R Z723 u70 70),Z3635,Z7053,(R Z723 u70 70)⟩,⟨(R u91 Z1425 91),(R Z4576 u120 120),(R (R Z7798 u104 104) u108 108),(R u91 Z1425 91)⟩,⟨Z2227,Z5464,Z2227,Z2227⟩,⟨(R Z2855 u120 120),(R Z6746 u68 68),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3093,(R Z6851 u68 68),(R u1 Z36 1)⟩,⟨Z925,Z3886,(R Z7267 u104 104),Z925⟩,⟨(R u91 Z1591 91),Z5022,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2424,Z5768,Z2424,Z2424⟩⟩,⟨⟨(R u65 Z443 65),Z3247,(R Z6918 u70 70),(R u65 Z443 65)⟩,⟨(R Z1143 u85 85),Z4250,(R (R Z7489 u21 21) u85 85),(R Z1143 u85 85)⟩,⟨Z1824,(R Z5144 u120 120),Z1824,Z1824⟩,⟨(R Z2593 u98 98),(R Z6012 u68 68),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z645,Z3433,(R (R Z6995 u70 70) u98 98),Z645⟩,⟨Z1344,Z4452,(R Z7652 u104 104),Z1344⟩,⟨(R u101 Z1996 101),Z5310,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2740 101),(R Z6572 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z759,Z3691,(R Z7087 u104 104),Z759⟩,⟨Z1496,Z4612,(R Z7815 u104 104),Z1496⟩,⟨Z2245,Z5500,Z2245,Z2245⟩,⟨Z2876,(R Z6767 u68 68),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u121 Z3142 121),(R (R Z6868 u68 68) u108 108),(R u65 Z129 65)⟩,⟨(R u91 Z967 91),Z4112,(R Z7312 u104 104),(R u91 Z967 91)⟩,⟨Z1641,Z5074,Z1641,Z1641⟩,⟨Z2443,Z5787,Z2443,Z2443⟩⟩,⟨⟨Z497,Z3271,(R Z6935 u70 70),Z497⟩,⟨(R Z1195 u85 85),Z4294,(R Z7541 u104 104),(R Z1195 u85 85)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5164,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2646,(R Z6056 u70 70),Z2646,Z2646⟩⟩,⟨⟨Z677,Z3512,(R (R Z7012 u70 70) u104 104),Z677⟩,⟨(R u27 Z1374 27),(R Z4500 u120 120),Z7719,(R u27 Z1374 27)⟩,⟨(R u121 Z2109 121),Z5376,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2779,Z6696,Z2779,Z2779⟩⟩,⟨⟨Z783,Z3754,Z7124,Z783⟩,⟨Z1513,(R Z4660 u120 120),Z1513,Z1513⟩,⟨Z2329,Z5616,Z2329,Z2329⟩,⟨(R u121 Z2934 121),(R Z6789 u68 68),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3186,(R Z6885 u70 70),(R u8 Z308 8)⟩,⟨Z1012,Z4150,(R Z7373 u104 104),Z1012⟩,⟨Z1658,Z5093,Z1658,Z1658⟩,⟨Z2477,(R Z5843 u120 120),Z2477,Z2477⟩⟩,⟨⟨(R u91 Z541 91),Z3293,(R Z6955 u70 70),(R u91 Z541 91)⟩,⟨(R u8 Z1213 8),Z4340,(R (R (R Z7581 u21 21) u85 85) u108 108),(R u8 Z1213 8)⟩,⟨(R u101 Z1895 101),Z5184,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2662,Z6248,Z2662,Z2662⟩⟩,⟨⟨Z694,Z3577,(R Z7028 u70 70),Z694⟩,⟨(R u91 Z1393 91),Z4542,(R Z7763 u98 98),(R u91 Z1393 91)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5408 u120 120),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2813,(R (R Z6727 u68 68) u70 70),Z2813,Z2813⟩⟩,⟨⟨Z809,Z3813,(R Z7157 u108 108),Z809⟩,⟨Z1535,Z4692,Z1535,Z1535⟩,⟨Z2368,(R Z5683 u120 120),Z2368,Z2368⟩,⟨(R u57 Z2951 57),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 (R u91 Z3029 91) 121),(R Z6835 u68 68),(R u65 Z24 65)⟩,⟨Z902,Z3864,Z7232,Z902⟩,⟨(R u27 Z1558 27),Z4911,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2403,(R Z5749 u120 120),Z2403,Z2403⟩⟩,⟨⟨(R u8 Z367 8),Z3209,(R Z6905 u70 70),(R u8 Z367 8)⟩,⟨Z1109,Z4206,(R Z7453 u104 104),Z1109⟩,⟨Z1811,Z5124,Z1811,Z1811⟩,⟨Z2568,(R Z5974 u68 68),Z2568,Z2568⟩⟩,⟨⟨Z591,Z3372,(R Z6978 u70 70),Z591⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4408 u120 120),(R (R (R Z7616 u21 21) u85 85) u108 108),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1939 101),(R Z5254 u120 120),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2696 u120 120),Z6476,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z737,Z3642,Z7062,Z737⟩,⟨(R u91 Z1429 91),Z4585,(R (R Z7802 u104 104) u108 108),(R u91 Z1429 91)⟩,⟨Z2231,Z5472,Z2231,Z2231⟩,⟨Z2860,(R Z6752 u68 68),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3101 u108 108),(R (R (R Z6856 u68 68) u104 104) u108 108),(R u1 Z40 1)⟩,⟨Z929,Z4068,(R Z7271 u104 104),Z929⟩,⟨(R u91 Z1598 91),Z5039,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,Z5772,Z2430,Z2430⟩⟩,⟨⟨Z459,Z3258,(R Z6923 u70 70),Z459⟩,⟨Z1148,Z4264,(R (R Z7497 u21 21) u85 85),Z1148⟩,⟨Z1828,Z5150,Z1828,Z1828⟩,⟨Z2618,(R Z6026 u68 68),Z2618,Z2618⟩⟩,⟨⟨Z656,Z3441,(R (R Z7000 u70 70) u98 98),Z656⟩,⟨Z1352,Z4468,(R Z7662 u104 104),Z1352⟩,⟨(R u101 Z2000 101),(R Z5323 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2755,(R Z6616 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z768,Z3708,(R (R Z7096 u21 21) u85 85),Z768⟩,⟨Z1501,Z4624,(R Z7822 u108 108),Z1501⟩,⟨(R u37 Z2290 37),Z5550,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2881,(R (R Z6771 u68 68) u104 104),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u121 Z3150 121),(R Z6872 u68 68),(R u8 Z159 8)⟩,⟨(R u91 Z977 91),Z4124,Z7337,(R u91 Z977 91)⟩,⟨Z1646,Z5081,Z1646,Z1646⟩,⟨Z2447,Z5796,Z2447,Z2447⟩⟩,⟨⟨Z504,Z3275,(R Z6941 u70 70),Z504⟩,⟨(R Z1200 u85 85),Z4302,(R Z7550 u108 108),(R Z1200 u85 85)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5172,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2650,(R (R Z6072 u70 70) u104 104),Z2650,Z2650⟩⟩,⟨⟨Z681,Z3538,(R (R Z7016 u70 70) u108 108),Z681⟩,⟨(R u91 Z1380 91),Z4512,(R (R (R Z7741 u98 98) u104 104) u108 108),(R u91 Z1380 91)⟩,⟨Z2128,Z5381,Z2128,Z2128⟩,⟨Z2798,(R (R Z6715 u68 68) u70 70),Z2798,Z2798⟩⟩,⟨⟨(R u8 Z788 8),Z3763,(R Z7131 u98 98),(R u8 Z788 8)⟩,⟨Z1517,Z4668,Z1517,Z1517⟩,⟨Z2345,Z5656,Z2345,Z2345⟩,⟨(R u121 Z2939 121),(R (R Z6796 u68 68) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3193,(R Z6889 u70 70),(R Z348 u72 72)⟩,⟨Z1016,Z4160,Z7383,Z1016⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5098 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z5849 u120 120),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z550 91),Z3300,(R (R (R (R Z6961 u21 21) u70 70) u85 85) u98 98),(R u91 Z550 91)⟩,⟨(R u8 Z1217 8),Z4348,(R (R Z7586 u21 21) u85 85),(R u8 Z1217 8)⟩,⟨(R u101 Z1899 101),(R Z5188 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2666,Z6272,Z2666,Z2666⟩⟩,⟨⟨Z700,Z3591,(R Z7032 u70 70),Z700⟩,⟨(R u27 Z1397 27),Z4550,(R Z7771 u104 104),(R u27 Z1397 27)⟩,⟨Z2194,Z5431,Z2194,Z2194⟩,⟨Z2827,(R Z6731 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z816,Z3822,Z7173,Z816⟩,⟨Z1539,Z4700,Z1539,Z1539⟩,⟨Z2374,Z5695,Z2374,Z2374⟩,⟨(R u57 Z2955 57),(R (R (R Z6813 u21 21) u68 68) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3052,(R (R Z6842 u68 68) u98 98),(R u65 Z28 65)⟩,⟨Z914,Z3874,Z7244,Z914⟩,⟨(R u27 Z1565 27),Z5002,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2409,Z5754,Z2409,Z2409⟩⟩,⟨⟨(R u8 Z371 8),Z3220,(R (R Z6910 u70 70) u108 108),(R u8 Z371 8)⟩,⟨Z1114,Z4226,(R Z7464 u104 104),Z1114⟩,⟨Z1815,Z5129,Z1815,Z1815⟩,⟨Z2580,(R Z5982 u68 68),Z2580,Z2580⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3380,(R (R Z6985 u70 70) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4424,(R (R Z7627 u21 21) u85 85),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z1960 37),Z5278,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2700,Z6512,Z2700,Z2700⟩⟩,⟨⟨Z749,Z3649,Z7070,Z749⟩,⟨(R Z1468 u21 21),Z4592,(R Z7807 u104 104),(R Z1468 u21 21)⟩,⟨Z2235,Z5487,Z2235,Z2235⟩,⟨Z2864,(R Z6758 u68 68),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z3106 57),(R (R Z6860 u68 68) u104 104),(R u1 Z45 1)⟩,⟨Z933,Z4082,Z7282,Z933⟩,⟨Z1628,Z5065,Z1628,Z1628⟩,⟨Z2434,Z5776,Z2434,Z2434⟩⟩,⟨⟨Z478,Z3263,(R Z6927 u70 70),Z478⟩,⟨Z1173,Z4276,(R Z7504 u104 104),Z1173⟩,⟨Z1832,Z5154,Z1832,Z1832⟩,⟨Z2627,(R Z6040 u70 70),Z2627,Z2627⟩⟩,⟨⟨Z669,Z3456,(R Z7004 u70 70),Z669⟩,⟨Z1356,Z4478,Z7673,Z1356⟩,⟨(R u8 Z2031 8),Z5356,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2766,(R Z6630 u108 108),Z2766,Z2766⟩⟩,⟨⟨Z773,Z3729,(R (R Z7105 u21 21) u85 85),Z773⟩,⟨Z1505,Z4638,Z7836,Z1505⟩,⟨(R u101 Z2310 101),Z5591,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2915 57),(R Z6775 u68 68),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3172,(R Z6876 u68 68),(R u37 (R u1 Z201 1) 37)⟩,⟨Z985,Z4132,Z7347,Z985⟩,⟨Z1650,Z5085,Z1650,Z1650⟩,⟨Z2452,(R Z5812 u120 120),Z2452,Z2452⟩⟩,⟨⟨Z508,Z3279,(R Z6945 u70 70),Z508⟩,⟨(R u8 Z1204 8),Z4318,(R (R Z7569 u21 21) u85 85),(R u8 Z1204 8)⟩,⟨(R u37 Z1885 37),Z5176,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2654,(R Z6088 u70 70),Z2654,Z2654⟩⟩,⟨⟨Z685,Z3564,(R (R Z7020 u70 70) u108 108),Z685⟩,⟨(R u91 Z1384 91),Z4524,(R (R Z7745 u98 98) u104 104),(R u91 Z1384 91)⟩,⟨Z2140,Z5388,Z2140,Z2140⟩,⟨(R Z2802 u120 120),(R (R Z6719 u68 68) u70 70),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z793,Z3780,(R Z7137 u104 104),Z793⟩,⟨Z1527,Z4676,Z1527,Z1527⟩,⟨Z2352,Z5670,Z2352,Z2352⟩,⟨(R u121 Z2943 121),(R Z6801 u68 68),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u8 Z354 8),Z3197,(R (R Z6893 u70 70) u104 104),(R u8 Z354 8)⟩,⟨Z1028,Z4168,(R (R Z7398 u21 21) u85 85),Z1028⟩,⟨Z1734,Z5103,Z1734,Z1734⟩,⟨(R u121 Z2525 121),Z5854,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u91 Z558 91),Z3309,(R (R (R Z6965 u21 21) u70 70) u85 85),(R u91 Z558 91)⟩,⟨(R u8 Z1221 8),Z4362,(R (R (R Z7593 u21 21) u85 85) u98 98),(R u8 Z1221 8)⟩,⟨(R u101 Z1904 101),Z5192,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2675,(R Z6370 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z709,Z3614,(R Z7036 u70 70),Z709⟩,⟨(R u27 Z1401 27),Z4560,(R Z7775 u104 104),(R u27 Z1401 27)⟩,⟨(R Z2217 u108 108),Z5443,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2832,(R Z6736 u68 68),Z2832,Z2832⟩⟩,⟨⟨(R Z825 u72 72),Z3829,Z7187,(R Z825 u72 72)⟩,⟨Z1543,(R Z4712 u120 120),Z1543,Z1543⟩,⟨Z2378,(R Z5704 u120 120),Z2378,Z2378⟩,⟨(R u121 Z2975 121),(R (R (R Z6817 u21 21) u68 68) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3075,(R (R Z6847 u68 68) u98 98),(R u65 Z32 65)⟩,⟨Z921,Z3880,(R Z7257 u104 104),Z921⟩,⟨(R u91 Z1584 91),(R Z5017 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2416,Z5761,Z2416,Z2416⟩⟩,⟨⟨(R u1 Z411 1),Z3239,(R Z6914 u70 70),(R u1 Z411 1)⟩,⟨Z1134,Z4236,(R Z7473 u108 108),Z1134⟩,⟨Z1820,Z5135,Z1820,Z1820⟩,⟨Z2589,(R (R Z5998 u68 68) u104 104),Z2589,Z2589⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3415,(R Z6990 u70 70),(R (R Z617 u68 68) u108 108)⟩,⟨Z1328,Z4440,(R (R Z7644 u98 98) u104 104),Z1328⟩,⟨(R u37 Z1970 37),Z5296,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2729 101),(R (R Z6540 u98 98) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z754,Z3666,Z7080,Z754⟩,⟨Z1483,Z4600,(R Z7811 u104 104),Z1483⟩,⟨Z2240,Z5494,Z2240,Z2240⟩,⟨Z2870,(R Z6762 u68 68),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u121 Z3132 121),(R (R Z6864 u68 68) u108 108),(R u1 Z101 1)⟩,⟨(R u27 Z941 27),Z4096,Z7296,(R u27 Z941 27)⟩,⟨Z1632,Z5070,Z1632,Z1632⟩,⟨Z2438,Z5782,Z2438,Z2438⟩⟩,⟨⟨Z488,Z3267,(R Z6931 u70 70),Z488⟩,⟨Z1183,Z4286,(R (R Z7523 u98 98) u104 104),Z1183⟩,⟨Z1836,Z5159,Z1836,Z1836⟩,⟨Z2641,(R (R (R Z6052 u21 21) u70 70) u85 85),Z2641,Z2641⟩⟩,⟨⟨Z673,Z3465,(R Z7008 u70 70),Z673⟩,⟨(R u27 Z1364 27),Z4488,(R Z7693 u98 98),(R u27 Z1364 27)⟩,⟨(R u121 Z2096 121),Z5361,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2775,Z6660,Z2775,Z2775⟩⟩,⟨⟨Z777,Z3746,Z7112,Z777⟩,⟨Z1509,Z4650,Z1509,Z1509⟩,⟨(R u101 Z2317 101),Z5606,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2930 121),(R Z6781 u68 68),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3180,(R Z6880 u68 68),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1005,Z4142,(R Z7362 u104 104),Z1005⟩,⟨Z1654,Z5089,Z1654,Z1654⟩,⟨Z2461,(R Z5834 u120 120),Z2461,Z2461⟩⟩,⟨⟨Z512,Z3283,(R (R Z6951 u70 70) u104 104),Z512⟩,⟨Z1208,Z4330,(R (R Z7575 u21 21) u85 85),Z1208⟩,⟨(R u101 Z1891 101),Z5180,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2658,Z6116,Z2658,Z2658⟩⟩,⟨⟨Z689,Z3570,(R Z7024 u70 70),Z689⟩,⟨(R u91 Z1389 91),Z4532,(R (R Z7750 u98 98) u108 108),(R u91 Z1389 91)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5401,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2806,(R (R (R Z6723 u68 68) u70 70) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u8 Z797 8),Z3792,(R Z7147 u104 104),(R u8 Z797 8)⟩,⟨Z1531,Z4684,Z1531,Z1531⟩,⟨Z2358,Z5675,Z2358,Z2358⟩,⟨(R u57 Z2947 57),(R Z6805 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u8 Z358 8),Z3201,(R Z6897 u70 70),(R u8 Z358 8)⟩,⟨(R Z1038 u68 68),Z4178,(R (R (R Z7415 u21 21) u85 85) u104 104),(R Z1038 u68 68)⟩,⟨Z1765,(R Z5111 u120 120),Z1765,Z1765⟩,⟨Z2547,(R Z5869 u120 120),Z2547,Z2547⟩⟩,⟨⟨Z578,(R Z3314 u120 120),(R (R (R Z6969 u21 21) u70 70) u85 85),Z578⟩,⟨Z1238,Z4380,(R (R (R (R Z7605 u21 21) u85 85) u104 104) u108 108),Z1238⟩,⟨(R u37 Z1908 37),Z5206,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2682,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2682,Z2682⟩⟩,⟨⟨(R Z718 u70 70),Z3619,Z7047,(R Z718 u70 70)⟩,⟨(R u91 Z1421 91),Z4568,Z7783,(R u91 Z1421 91)⟩,⟨Z2222,Z5451,Z2222,Z2222⟩,⟨Z2850,(R (R Z6741 u68 68) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z859 65),Z3841,(R Z7207 u104 104),(R u65 Z859 65)⟩,⟨Z1547,(R Z4718 u120 120),Z1547,Z1547⟩,⟨Z2382,(R Z5713 u120 120),Z2382,Z2382⟩,⟨(R u121 Z2979 121),(R (R Z6822 u68 68) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u27 Z3012 27) 57),(R (R Z6831 u68 68) u104 104),(R u65 Z21 65)⟩,⟨Z896,Z3861,(R (R (R Z7219 u21 21) u85 85) u104 104),Z896⟩,⟨Z1552,Z4728,Z1552,Z1552⟩,⟨Z2392,Z5737,Z2392,Z2392⟩⟩,⟨⟨(R u8 Z364 8),Z3206,(R Z6902 u70 70),(R u8 Z364 8)⟩,⟨Z1106,Z4188,Z7438,Z1106⟩,⟨Z1799,Z5116,Z1799,Z1799⟩,⟨Z2560,(R (R Z5956 u68 68) u70 70),Z2560,Z2560⟩⟩,⟨⟨Z588,Z3339,(R (R Z6975 u70 70) u108 108),Z588⟩,⟨(R (R Z1252 u72 72) u120 120),Z4398,(R (R (R Z7610 u21 21) u85 85) u104 104),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z1913 37),Z5220,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2693,Z6460,Z2693,Z2693⟩⟩,⟨⟨Z724,Z3637,(R (R Z7055 u21 21) u85 85),Z724⟩,⟨(R u91 Z1426 91),Z4578,(R (R Z7799 u104 104) u108 108),(R u91 Z1426 91)⟩,⟨Z2228,Z5466,Z2228,Z2228⟩,⟨(R Z2856 u120 120),(R Z6747 u68 68),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3096,(R Z6852 u68 68),(R u1 Z37 1)⟩,⟨Z926,Z3891,(R Z7268 u104 104),Z926⟩,⟨(R u91 Z1592 91),Z5026,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2425,Z5769,Z2425,Z2425⟩⟩,⟨⟨(R u65 Z447 65),Z3251,(R (R (R Z6919 u21 21) u70 70) u85 85),(R u65 Z447 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4252,(R (R Z7492 u21 21) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1825,Z5146,Z1825,Z1825⟩,⟨Z2594,(R Z6016 u68 68),Z2594,Z2594⟩⟩,⟨⟨Z647,Z3434,(R (R Z6996 u70 70) u98 98),Z647⟩,⟨Z1345,(R Z4456 u120 120),(R Z7653 u108 108),Z1345⟩,⟨(R u101 Z1997 101),Z5315,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2748 u85 85),(R (R Z6602 u104 104) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z760,Z3692,Z7091,Z760⟩,⟨(R Z1498 u85 85),Z4614,(R Z7816 u104 104),(R Z1498 u85 85)⟩,⟨(R u37 Z2278 37),(R Z5503 u120 120),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2877,(R Z6768 u68 68),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u121 Z3143 121),(R Z6869 u68 68),(R u65 Z130 65)⟩,⟨(R u91 Z970 91),Z4116,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u91 Z970 91)⟩,⟨Z1642,Z5077,Z1642,Z1642⟩,⟨Z2444,Z5788,Z2444,Z2444⟩⟩,⟨⟨Z498,Z3272,(R (R Z6938 u70 70) u104 104),Z498⟩,⟨(R Z1196 u85 85),Z4296,(R Z7542 u104 104),(R Z1196 u85 85)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5165,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2647,(R Z6060 u70 70),Z2647,Z2647⟩⟩,⟨⟨Z678,Z3515,(R (R Z7013 u70 70) u104 104),Z678⟩,⟨(R u27 Z1377 27),Z4504,Z7720,(R u27 Z1377 27)⟩,⟨Z2112,Z5377,Z2112,Z2112⟩,⟨Z2784,Z6700,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z785 8),Z3756,Z7126,(R u8 Z785 8)⟩,⟨Z1514,Z4662,Z1514,Z1514⟩,⟨Z2339,(R Z5634 u120 120),Z2339,Z2339⟩,⟨(R u121 Z2935 121),(R Z6791 u68 68),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨Z326,Z3187,(R Z6886 u70 70),Z326⟩,⟨Z1013,Z4152,(R Z7375 u104 104),Z1013⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5095,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5845,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z544 91),Z3294,(R Z6956 u70 70),(R u91 Z544 91)⟩,⟨Z1214,Z4342,(R (R Z7583 u21 21) u85 85),Z1214⟩,⟨(R u101 Z1896 101),Z5185,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2663,Z6252,Z2663,Z2663⟩⟩,⟨⟨Z695,Z3578,(R Z7029 u70 70),Z695⟩,⟨Z1394,Z4544,(R Z7764 u98 98),Z1394⟩,⟨Z2170,Z5409,Z2170,Z2170⟩,⟨Z2815,(R (R Z6728 u68 68) u70 70),Z2815,Z2815⟩⟩,⟨⟨Z810,Z3816,Z7159,Z810⟩,⟨Z1536,(R Z4694 u120 120),Z1536,Z1536⟩,⟨Z2369,(R Z5689 u120 120),Z2369,Z2369⟩,⟨(R u57 Z2952 57),(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 (R u91 Z3038 91) 121),(R (R Z6839 u68 68) u98 98),(R u65 Z25 65)⟩,⟨Z910,Z3866,(R Z7238 u98 98),Z910⟩,⟨(R u27 Z1559 27),Z4914,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2404,Z5750,Z2404,Z2404⟩⟩,⟨⟨(R u8 Z368 8),Z3210,(R Z6906 u70 70),(R u8 Z368 8)⟩,⟨Z1110,Z4208,(R (R Z7461 u104 104) u108 108),Z1110⟩,⟨Z1812,Z5125,Z1812,Z1812⟩,⟨Z2571,(R Z5976 u68 68),Z2571,Z2571⟩⟩,⟨⟨Z592,Z3373,(R Z6979 u70 70),Z592⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4412,(R (R (R Z7617 u21 21) u85 85) u108 108),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),Z5256,(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,⟨Z2697,Z6488,Z2697,Z2697⟩⟩,⟨⟨Z739,Z3644,Z7064,Z739⟩,⟨(R u91 Z1430 91),Z4586,(R Z7803 u104 104),(R u91 Z1430 91)⟩,⟨Z2232,Z5474,Z2232,Z2232⟩,⟨Z2861,(R Z6753 u68 68),Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3102 u108 108),(R (R Z6857 u68 68) u104 104),(R u1 Z41 1)⟩,⟨Z930,Z4072,(R Z7272 u108 108),Z930⟩,⟨Z1603,(R Z5053 u120 120),Z1603,Z1603⟩,⟨Z2431,Z5773,Z2431,Z2431⟩⟩,⟨⟨Z471,Z3259,(R (R Z6924 u70 70) u104 104),Z471⟩,⟨(R Z1169 u21 21),Z4268,(R (R Z7498 u21 21) u85 85),(R Z1169 u21 21)⟩,⟨Z1829,Z5151,Z1829,Z1829⟩,⟨Z2621,(R Z6028 u68 68),Z2621,Z2621⟩⟩,⟨⟨Z665,Z3445,(R (R Z7001 u70 70) u104 104),Z665⟩,⟨Z1353,Z4472,(R Z7663 u104 104),Z1353⟩,⟨(R u8 Z2020 8),Z5324,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2758,(R Z6624 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z770,Z3716,(R (R (R Z7099 u21 21) u85 85) u104 104),Z770⟩,⟨Z1502,Z4626,(R Z7825 u108 108),Z1502⟩,⟨(R u37 Z2291 37),(R Z5583 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2882,(R (R Z6772 u68 68) u108 108),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3155,(R Z6873 u68 68),(R u8 Z160 8)⟩,⟨(R u91 Z979 91),Z4126,(R Z7343 u98 98),(R u91 Z979 91)⟩,⟨Z1647,Z5082,Z1647,Z1647⟩,⟨Z2449,Z5799,Z2449,Z2449⟩⟩,⟨⟨Z505,Z3276,(R Z6942 u70 70),Z505⟩,⟨Z1201,Z4304,Z7554,Z1201⟩,⟨(R u37 Z1875 37),Z5173,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2651,(R (R Z6076 u70 70) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z682,Z3539,(R (R Z7017 u70 70) u108 108),Z682⟩,⟨(R u91 Z1381 91),Z4514,(R (R Z7742 u98 98) u104 104),(R u91 Z1381 91)⟩,⟨Z2130,Z5382,Z2130,Z2130⟩,⟨Z2799,(R (R Z6716 u68 68) u70 70),Z2799,Z2799⟩⟩,⟨⟨Z789,Z3775,(R Z7133 u98 98),Z789⟩,⟨Z1518,Z4670,Z1518,Z1518⟩,⟨Z2348,Z5661,Z2348,Z2348⟩,⟨(R u121 Z2940 121),(R Z6797 u68 68),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3194,(R Z6890 u70 70),(R Z349 u72 72)⟩,⟨Z1019,Z4162,Z7384,Z1019⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5099,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2487 u104 104) u108 108),Z5850,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u91 Z554 91),Z3302,(R (R (R Z6962 u21 21) u70 70) u85 85),(R u91 Z554 91)⟩,⟨(R u8 Z1218 8),(R Z4356 u120 120),(R (R Z7587 u21 21) u85 85),(R u8 Z1218 8)⟩,⟨(R u101 Z1901 101),(R Z5189 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2667,Z6280,Z2667,Z2667⟩⟩,⟨⟨Z701,Z3593,(R Z7033 u70 70),Z701⟩,⟨(R u27 Z1398 27),Z4552,(R Z7772 u104 104),(R u27 Z1398 27)⟩,⟨Z2207,Z5432,Z2207,Z2207⟩,⟨Z2829,(R Z6732 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z819,Z3823,Z7177,Z819⟩,⟨Z1540,Z4704,Z1540,Z1540⟩,⟨Z2375,(R Z5698 u120 120),Z2375,Z2375⟩,⟨(R u57 Z2956 57),(R (R (R Z6814 u21 21) u68 68) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3069,(R (R Z6844 u68 68) u98 98),(R u65 Z29 65)⟩,⟨Z916,Z3875,(R (R Z7249 u98 98) u104 104),Z916⟩,⟨(R u27 Z1566 27),Z5012,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2411,(R Z5757 u120 120),Z2411,Z2411⟩⟩,⟨⟨(R u8 Z372 8),Z3233,(R Z6911 u70 70),(R u8 Z372 8)⟩,⟨Z1115,Z4228,(R Z7465 u104 104),Z1115⟩,⟨Z1817,Z5131,Z1817,Z1817⟩,⟨Z2582,(R Z5984 u68 68),Z2582,Z2582⟩⟩,⟨⟨(R Z614 u108 108),Z3390,(R Z6986 u70 70),(R Z614 u108 108)⟩,⟨Z1307,Z4428,(R (R Z7629 u21 21) u85 85),Z1307⟩,⟨(R u37 Z1961 37),Z5282,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2703 37),Z6520,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z751,Z3661,Z7071,Z751⟩,⟨(R Z1469 u21 21),Z4594,(R Z7808 u104 104),(R Z1469 u21 21)⟩,⟨Z2236,(R Z5490 u120 120),Z2236,Z2236⟩,⟨Z2865,(R Z6759 u68 68),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z3111 57),(R (R Z6861 u68 68) u104 104),(R u65 Z69 65)⟩,⟨Z934,Z4084,Z7286,Z934⟩,⟨Z1629,Z5066,Z1629,Z1629⟩,⟨Z2435,Z5778,Z2435,Z2435⟩⟩,⟨⟨Z481,Z3264,(R Z6928 u70 70),Z481⟩,⟨Z1180,Z4278,(R Z7505 u108 108),Z1180⟩,⟨Z1833,Z5155,Z1833,Z1833⟩,⟨Z2630,(R Z6044 u70 70),Z2630,Z2630⟩⟩,⟨⟨Z670,Z3458,(R Z7005 u70 70),Z670⟩,⟨Z1357,Z4480,Z7683,Z1357⟩,⟨Z2032,Z5358,Z2032,Z2032⟩,⟨Z2768,(R Z6636 u108 108),Z2768,Z2768⟩⟩,⟨⟨Z774,Z3742,Z7109,Z774⟩,⟨Z1506,Z4640,Z7839,Z1506⟩,⟨(R u101 Z2311 101),(R Z5594 u120 120),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2916 57),(R Z6776 u68 68),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3173,(R Z6877 u68 68),(R u37 (R u1 Z207 1) 37)⟩,⟨Z989,Z4134,Z7349,Z989⟩,⟨Z1651,Z5086,Z1651,Z1651⟩,⟨Z2455,Z5814,Z2455,Z2455⟩⟩,⟨⟨Z509,Z3280,(R (R (R Z6946 u21 21) u70 70) u85 85),Z509⟩,⟨Z1205,Z4320,(R (R (R Z7570 u21 21) u85 85) u104 104),Z1205⟩,⟨(R u37 Z1888 37),Z5177,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2655,(R Z6092 u70 70),Z2655,Z2655⟩⟩,⟨⟨Z686,Z3566,(R (R Z7021 u70 70) u108 108),Z686⟩,⟨(R u91 Z1385 91),Z4526,(R (R Z7746 u98 98) u104 104),(R u91 Z1385 91)⟩,⟨Z2150,Z5390,Z2150,Z2150⟩,⟨(R Z2803 u120 120),(R (R Z6720 u68 68) u70 70),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u8 Z794 8),Z3784,Z7144,(R u8 Z794 8)⟩,⟨Z1528,(R Z4678 u120 120),Z1528,Z1528⟩,⟨Z2353,Z5671,Z2353,Z2353⟩,⟨(R u121 Z2944 121),(R Z6802 u68 68),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3198,(R (R Z6894 u70 70) u108 108),(R u8 Z355 8)⟩,⟨Z1030,Z4172,Z7399,Z1030⟩,⟨Z1735,Z5106,Z1735,Z1735⟩,⟨(R u121 Z2529 121),(R Z5857 u120 120),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z560,(R Z3311 u120 120),(R (R (R Z6966 u21 21) u70 70) u85 85),Z560⟩,⟨Z1228,Z4364,(R (R (R Z7594 u21 21) u85 85) u98 98),Z1228⟩,⟨Z1905,Z5199,Z1905,Z1905⟩,⟨Z2676,(R Z6372 u104 104),Z2676,Z2676⟩⟩,⟨⟨Z710,Z3615,Z7038,Z710⟩,⟨(R u27 Z1402 27),Z4562,(R Z7777 u108 108),(R u27 Z1402 27)⟩,⟨(R Z2219 u108 108),Z5444,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2845,(R Z6737 u68 68),Z2845,Z2845⟩⟩,⟨⟨(R Z827 u72 72),Z3830,Z7191,(R Z827 u72 72)⟩,⟨Z1544,(R Z4714 u120 120),Z1544,Z1544⟩,⟨Z2379,Z5705,Z2379,Z2379⟩,⟨(R u121 Z2976 121),(R (R Z6819 u68 68) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3076,(R (R Z6848 u68 68) u104 104),(R u65 Z33 65)⟩,⟨Z922,Z3881,Z7259,Z922⟩,⟨(R u91 Z1585 91),Z5018,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2418,Z5763,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z434 65),Z3240,(R Z6915 u70 70),(R u65 Z434 65)⟩,⟨Z1136,(R Z4240 u120 120),Z7474,Z1136⟩,⟨Z1821,Z5136,Z1821,Z1821⟩,⟨(R Z2590 u98 98),(R (R Z6000 u68 68) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z621,Z3417,(R Z6991 u70 70),Z621⟩,⟨Z1329,Z4444,(R (R Z7645 u98 98) u108 108),Z1329⟩,⟨(R u37 Z1971 37),(R Z5307 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2732 101),(R Z6548 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z755,Z3668,(R (R Z7082 u21 21) u85 85),Z755⟩,⟨Z1489,Z4604,(R Z7812 u104 104),Z1489⟩,⟨Z2241,(R Z5495 u120 120),Z2241,Z2241⟩,⟨Z2871,(R Z6763 u68 68),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u121 Z3136 121),(R (R Z6865 u68 68) u108 108),(R u65 Z125 65)⟩,⟨(R u27 Z945 27),Z4098,(R Z7299 u104 104),(R u27 Z945 27)⟩,⟨Z1634,Z5071,Z1634,Z1634⟩,⟨Z2439,(R Z5783 u120 120),Z2439,Z2439⟩⟩,⟨⟨Z491,Z3268,(R Z6932 u70 70),Z491⟩,⟨Z1184,Z4288,(R Z7531 u104 104),Z1184⟩,⟨Z1837,(R Z5161 u120 120),Z1837,Z1837⟩,⟨Z2642,(R Z6053 u70 70),Z2642,Z2642⟩⟩,⟨⟨Z674,Z3508,(R (R (R Z7009 u70 70) u104 104) u108 108),Z674⟩,⟨(R u27 Z1365 27),Z4490,(R Z7694 u98 98),(R u27 Z1365 27)⟩,⟨(R u121 Z2100 121),Z5363,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2776,Z6668,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z779 8),Z3749,Z7116,(R u8 Z779 8)⟩,⟨Z1510,Z4652,Z1510,Z1510⟩,⟨(R u101 Z2320 101),Z5608,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2931 121),(R (R Z6785 u68 68) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3181,(R Z6881 u68 68),(R u8 Z261 8)⟩,⟨Z1008,Z4144,(R (R Z7370 u104 104) u108 108),Z1008⟩,⟨Z1655,Z5090,Z1655,Z1655⟩,⟨Z2464,Z5838,Z2464,Z2464⟩⟩,⟨⟨(R u27 Z518 27),Z3284,(R (R Z6952 u70 70) u108 108),(R u27 Z518 27)⟩,⟨(R u8 Z1209 8),Z4332,(R (R Z7577 u21 21) u85 85),(R u8 Z1209 8)⟩,⟨(R u101 Z1892 101),Z5181,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2659,(R Z6202 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z690,Z3572,(R Z7025 u70 70),Z690⟩,⟨(R u91 Z1390 91),Z4536,(R (R Z7751 u98 98) u108 108),(R u91 Z1390 91)⟩,⟨(R Z2166 u108 108),Z5403,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2807,(R (R (R Z6724 u68 68) u70 70) u108 108),Z2807,Z2807⟩⟩,⟨⟨Z804,Z3799,(R Z7148 u104 104),Z804⟩,⟨Z1532,Z4686,Z1532,Z1532⟩,⟨Z2365,(R Z5676 u120 120),Z2365,Z2365⟩,⟨(R u57 Z2948 57),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u8 Z359 8),Z3202,(R Z6898 u70 70),(R u8 Z359 8)⟩,⟨(R Z1039 u68 68),Z4180,(R (R Z7418 u21 21) u85 85),(R Z1039 u68 68)⟩,⟨Z1773,Z5112,Z1773,Z1773⟩,⟨Z2553,(R Z5870 u120 120),Z2553,Z2553⟩⟩,⟨⟨Z580,(R Z3315 u120 120),(R (R (R Z6970 u21 21) u70 70) u85 85),Z580⟩,⟨(R Z1248 u72 72),Z4384,(R (R (R Z7606 u21 21) u85 85) u104 104),(R Z1248 u72 72)⟩,⟨(R u37 Z1909 37),Z5213,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2683,(R (R (R Z6424 u21 21) u85 85) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R Z719 u70 70),Z3620,Z7048,(R Z719 u70 70)⟩,⟨(R u91 Z1422 91),Z4570,Z7789,(R u91 Z1422 91)⟩,⟨Z2224,Z5452,Z2224,Z2224⟩,⟨Z2852,(R Z6742 u68 68),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z866 65),Z3854,(R Z7208 u108 108),(R u65 Z866 65)⟩,⟨Z1548,(R Z4720 u120 120),Z1548,Z1548⟩,⟨Z2386,Z5716,Z2386,Z2386⟩,⟨(R u121 Z2980 121),(R Z6823 u68 68),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37845 ok37845)
