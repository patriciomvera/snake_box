import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093889002893577273406) (lf 57349) (lf 57349)) (node (lf 8117288054694580748428) (lf 1135014319085289502) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105016045559963) (lf 7822257249148155150376) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057749) (lf 103364830920736) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 92918464454789) (lf 3326221) (lf 92918464454789) (lf 92918464454789)) (node (lf 88521223381137) (lf 1135017070347386952) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575611) (lf 84671522357256) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 140750642741316) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161240211) (lf 3195205) (lf 14161240211) (lf 14161240211)) (node (lf 128105521225897) (lf 837768496401563700) (lf 128105521225897) (lf 128105521225897)) (node (lf 98531217785703672605851654) (lf 8560172032700990390284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108474212521)) (node (node (lf 6789122479188201341064) (lf 3391869) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318524493969) (lf 7084324429206577840156) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040714383) (lf 87970862596116) (lf 16040714383) (lf 16040714383)) (lf 112434676557187076642734132))) (node (node (node (lf 1597575) (lf 70927023841377) (lf 1597575) (lf 1597575)) (node (lf 52228882882575) (lf 878304193461829676) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064438813) (lf 7084360466799689891884) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053717661) (lf 103365904662576) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 221195) (lf 3473689) (lf 221195) (lf 221195)) (node (lf 319523) (lf 1035953271707844708) (lf 319523) (lf 319523)) (node (lf 96718788228421268288176160) (lf 127552476479496) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 134155989721284) (lf 127558247841886) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 117108257235091) (lf 3342673) (lf 117108257235091) (lf 117108257235091)) (node (lf 128655344107682) (lf 954873081829687368) (lf 128655344107682) (lf 128655344107682)) (node (lf 7047028805) (lf 9445777877827245113356) (lf 7047028805) (lf 7047028805)) (lf 1957999)) (node (node (lf 837756402579759250) (lf 107213927612460) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363716799950966136852) (lf 9371729701549977747484) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327672045589) (lf 130851816718356) (lf 64327672045589) (lf 64327672045589)) (lf 1693419988130267192))) (node (node (node (lf 10000343173) (lf 116061638510497148659564608) (lf 10000343173) (lf 10000343173)) (node (lf 122606218043535) (lf 954870335466537012) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187741) (lf 9371846805035894243374) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664121374) (lf 127555160834096) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 9961593105864873598986) (lf 3227941) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 10773348927599370584068) (lf 810733704497758236) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 141300197630113) (lf 5682263784414951669772) (lf 141300197630113) (lf 141300197630113)) (node (lf 1071984270166999238) (lf 140752387571806) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2080579607) (lf 3342687) (lf 2080579607) (lf 2080579607)) (node (lf 61026049777679) (lf 1135030261064368224) (lf 61026049777679) (lf 61026049777679)) (node (lf 876611) (lf 107761669537806) (lf 876611) (lf 876611)) (lf 1144045712428351662)) (node (node (lf 18143888187405) (lf 878300893584719896) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564839) (lf 8265006121918684200988) (lf 1564839) (lf 1564839)) (node (lf 1098999269653250196) (lf 96767358402586) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16980599003))) (node (node (node (lf 11208351879) (lf 1157563659344150720) (lf 11208351879) (lf 11208351879)) (node (lf 53328528777241) (lf 900827140743299136) (lf 53328528777241) (lf 53328528777241)) (node (lf 7084401006900703232156) (lf 9298185950421209350228) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510338081) (lf 127555966140476) (lf 6510338081) (lf 6510338081))) (node (node (lf 97317584773261) (lf 3408183) (lf 97317584773261) (lf 97317584773261)) (node (lf 1384489) (lf 1144001176435408926) (lf 1384489) (lf 1384489)) (node (lf 11953940565910847266882) (lf 87970325725196) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 7047258153)) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 131403384938639) (lf 9150296715071022415900) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 8781695092272004923406) (lf 1695823) (lf 1695823)) (lf 2007267)) (node (node (lf 103914386186389) (lf 963877533110681628) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416622761) (lf 9150593952646429409308) (lf 12416622761) (lf 12416622761)) (node (lf 8255152219) (lf 1261594) (lf 8255152219) (lf 8255152219)) (lf 141304224768221)))) (node (node (node (node (lf 155655) (lf 141304358985919) (lf 155655) (lf 155655)) (node (lf 1302559) (lf 878304193193394216) (lf 1302559) (lf 1302559)) (node (lf 12819325083) (lf 8265042157312772997160) (lf 12819325083) (lf 12819325083)) (node (lf 12839366271999406669852) (lf 120957017227296) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 92919001391241) (lf 3260687) (lf 92919001391241) (lf 92919001391241)) (node (lf 123708011454621) (lf 1135023667417153620) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 96766150443016) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 1622086) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509587) (lf 3342661) (lf 46731190509587) (lf 46731190509587)) (node (lf 1044936280432255142) (lf 1035926880006225972) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8486466157489772093634) (lf 120955675049996) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1049465172316979368)) (node (node (lf 828750302635278472) (lf 3359103) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751766673) (lf 8412490002516081475612) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 103364025614356) (lf 5839167571) (lf 5839167571)) (lf 16712114357))) (node (node (node (lf 873787397950718084) (lf 70927023808577) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521357615247) (lf 1008913530458210348) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977629) (lf 8265096202707324796972) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811344028) (lf 108863462883376) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 1206988891270258698) (lf 3195163) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1859747) (lf 1117019164512288870) (lf 1859747) (lf 1859747)) (node (lf 106115691421857) (lf 8781641045777941495816) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808365639) (lf 1900648) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 99516071190661) (lf 3408215) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288702989) (lf 1117002668415320136) (lf 3288702989) (lf 3288702989)) (node (lf 128106595147973) (lf 6936669404126758780942) (lf 128106595147973) (lf 128106595147973)) (lf 8523735143)) (node (node (lf 981886983952621714) (lf 107215269789760) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103366442524820) (lf 7822230220953321111580) (lf 103366442524820) (lf 103366442524820)) (node (lf 121510330785989) (lf 122055723565076) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410180968632))) (node (node (node (lf 13221666949) (lf 141304358969569) (lf 13221666949) (lf 13221666949)) (node (lf 8191210140627843104918) (lf 1135014320561684532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399599773) (lf 9150539925943575281722) (lf 103916399599773) (lf 103916399599773)) (node (lf 122610245099679) (lf 8117450201319434911804) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 927828394321764486) (lf 3424553) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 6912548903) (lf 1008892088102420508) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595480224) (lf 81373255860236) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1071983720075411622)) (node (node (lf 5838659603) (lf 3514795) (lf 5838659603) (lf 5838659603)) (node (lf 11879702671) (lf 6641530511643681980440) (lf 11879702671) (lf 11879702671)) (node (lf 1794253) (lf 9445615749340171108366) (lf 1794253) (lf 1794253)) (lf 909361)) (node (node (lf 51129505521677) (lf 1008913529116033048) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515577) (lf 9150485866255372320796) (lf 1515577) (lf 1515577)) (node (lf 1540278906820018198) (lf 103364428267546) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 17114816699))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10625756967207516225564) (lf 1008913531800387648) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298010295745849426076) (lf 9372081019704308629600) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838113) (lf 120959433146436) (lf 8657838113) (lf 8657838113))) (node (node (lf 792721505079378060) (lf 3359035) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3825606697) (lf 900812294115098664) (lf 3825606697) (lf 3825606697)) (node (lf 112713432342661) (lf 87970325725196) (lf 112713432342661) (lf 112713432342661)) (lf 8121032777)) (node (node (lf 31338296188937) (lf 3342709) (lf 31338296188937) (lf 31338296188937)) (node (lf 3288719405) (lf 6420223628153316507676) (lf 3288719405) (lf 3288719405)) (node (lf 647183) (lf 6493947549655459119124) (lf 647183) (lf 647183)) (lf 1859795)) (node (node (lf 121508719730843) (lf 1116999920441557020) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526425) (lf 9150611967044938924060) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 8560280126788628873242) (lf 14832853203) (lf 14832853203)) (lf 141304224719037)))) (node (node (node (node (lf 548883) (lf 140204578824415) (lf 548883) (lf 548883)) (node (lf 18144022421519) (lf 963877533915988008) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 9371846801737359360040) (lf 1548349) (lf 1548349)) (node (lf 139103053766869) (lf 130852622024736) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 6198790635083801870468) (lf 3391763) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 123708011454609) (lf 1117010368419266646) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325167) (lf 107761266884616) (lf 17114325167) (lf 17114325167)) (node (lf 13134604255219359170628) (lf 8781650087062056714310) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (node (lf 1044936280432255112) (lf 900822189719748666) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8486466157489704943750) (lf 130851279847436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1925227)) (node (node (lf 32437673631771) (lf 3473791) (lf 32437673631771) (lf 32437673631771)) (node (lf 797232803100295312) (lf 6862972507520915324956) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698586323) (lf 8560172037099036901396) (lf 14698586323) (lf 14698586323)) (lf 16443547861))) (node (node (node (lf 4630585349) (lf 70926889590881) (lf 4630585349) (lf 4630585349)) (node (lf 122606352326807) (lf 878300895061114926) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311901) (lf 9150611975841031946284) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 1441840) (lf 1826911) (lf 1826911))) (node (node (lf 774704907479523460) (lf 3490077) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3557138473) (lf 1144050657881211000) (lf 3557138473) (lf 3557138473)) (node (lf 141300197744801) (lf 9445777875628221857800) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608643271) (lf 122060555403356) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117110136283269) (lf 3539287) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686285) (lf 1117009265485086804) (lf 11879686285) (lf 11879686285)) (node (lf 127556839325892) (lf 7231844330904412749838) (lf 127556839325892) (lf 127556839325892)) (lf 69826438291503)) (node (node (lf 33537319477275) (lf 123158389719136) (lf 33537319477275) (lf 33537319477275)) (node (lf 134153036538004) (lf 7822257242551085383708) (lf 134153036538004) (lf 134153036538004)) (node (lf 121510330671253) (lf 140747421515796) (lf 121510330671253) (lf 121510330671253)) (lf 2056315))) (node (node (node (lf 4764803079) (lf 141304224751809) (lf 4764803079) (lf 4764803079)) (node (lf 1318945) (lf 954870335869190202) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 9298167925027583557696) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194654) (lf 122058407919676) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 79724190736521) (lf 3457327) (lf 79724190736521) (lf 79724190736521)) (node (lf 11342766215) (lf 1144000076923781148) (lf 11342766215) (lf 11342766215)) (node (lf 581699) (lf 6493947545257412608012) (lf 581699) (lf 581699)) (lf 57731273498665)) (node (node (lf 10268893319) (lf 3457383) (lf 10268893319) (lf 10268893319)) (node (lf 105015240155279) (lf 6346391615862070296604) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925327) (lf 1163278) (lf 1925327) (lf 1925327)) (lf 1657395038999347248)) (node (node (lf 51131384569877) (lf 878294296783290396) (lf 51131384569877) (lf 51131384569877)) (node (lf 8120639541) (lf 8412670146501176623132) (lf 8120639541) (lf 8120639541)) (node (lf 122060220809414) (lf 8560172040397571784730) (lf 122060220809414) (lf 122060220809414)) (lf 68727731888189))) (node (node (node (lf 9740205143286557491204) (lf 3211529) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106113677910173) (lf 1135014321366990912) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592303) (lf 78074452492296) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490593) (lf 120959433146436) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1812111379) (lf 3309885) (lf 1812111379) (lf 1812111379)) (node (lf 7046766601) (lf 1008900884195442732) (lf 7046766601) (lf 7046766601)) (node (lf 8412670172896167502018) (lf 96766418878476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136904835916005)) (node (node (lf 10330428900450345598984) (lf 3424633) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737416605737) (lf 8412471988117571960860) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449862223) (lf 8191048004439824875540) (lf 7449862223) (lf 7449862223)) (lf 8121131109)) (node (node (lf 103914654638221) (lf 878296495940796446) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 16846151899) (lf 127553684439066) (lf 16846151899) (lf 16846151899)) (lf 1153060609606975676)))) (node (node (node (node (lf 1335429) (lf 1148555359906676926) (lf 1335429) (lf 1335429)) (node (lf 17044242358287) (lf 1116999921246863400) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311931) (lf 8486529186987256873000) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890928797) (lf 127554087092256) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 7379454317793767399558) (lf 3277077) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8265006124671624773776) (lf 1035951072684589152) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221944865) (lf 108860778528776) (lf 35738221944865) (lf 35738221944865)) (node (lf 134155989721314) (lf 122060555403356) (lf 134155989721314) (lf 134155989721314))) (node (node (lf 83418980840614172431630340) (lf 3178833) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 15772115117) (lf 1116994971833925690) (lf 15772115117) (lf 15772115117)) (node (lf 40136939708425) (lf 120955675049996) (lf 40136939708425) (lf 40136939708425)) (lf 16846282987)) (node (node (lf 85232590957988797898440714) (lf 107212585435160) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482805) (lf 8412499009715336232988) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 108861583835156) (lf 1744981) (lf 1744981)) (lf 2039929))) (node (node (node (lf 172037) (lf 8658034785) (lf 172037) (lf 172037)) (node (lf 87421577519247) (lf 1135014320159031342) (lf 87421577519247) (lf 87421577519247)) (node (lf 95507501207548606221221916) (lf 7896107279136445759534) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701855) (lf 120958090969136) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 918828892453707908) (lf 3211553) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10773132750418941853700) (lf 711654512695427100) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 141300197728417) (lf 8117206980551277395980) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608413863) (lf 140752253354076) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7822230218758660702340) (lf 3342685) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1433647) (lf 1144031962760986710) (lf 1433647) (lf 1433647)) (node (lf 127556839325832) (lf 96766553096206) (lf 127556839325832) (lf 127556839325832)) (lf 1144045712696983758)) (node (node (lf 51129237069845) (lf 138551552508028) (lf 51129237069845) (lf 51129237069845)) (node (lf 1396149973103722518) (lf 9150422815860589019164) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 990909030104334484) (lf 8117288053041151606810) (lf 990909030104334484) (lf 990909030104334484)) (lf 8523833403))) (node (node (node (lf 10134560903) (lf 1157564759124410560) (lf 10134560903) (lf 10134560903)) (node (lf 35736342749209) (lf 1116999922454822970) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472861) (lf 8486529204579442917448) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 140750105870396) (lf 1843297) (lf 1843297))) (node (node (lf 97316511015049) (lf 3424565) (lf 97316511015049) (lf 97316511015049)) (node (lf 11745419399) (lf 963857191340261406) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 8191048000041778364428) (lf 1728707) (lf 1728707)) (lf 66527500755017)) (node (node (lf 10671546503) (lf 3285391) (lf 10671546503) (lf 10671546503)) (node (lf 16040452263) (lf 7822131141761518780444) (lf 16040452263) (lf 16040452263)) (node (lf 1053962173398220994) (lf 122055320911886) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1007699)) (node (node (lf 88521223397517) (lf 878304192388087836) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825541145) (lf 8265105201110486532124) (lf 3825541145) (lf 3825541145)) (node (lf 999917328870719638) (lf 108861986488346) (lf 999917328870719638) (lf 999917328870719638)) (lf 114852675792889672658288700))) (node (node (node (lf 84122371432583) (lf 3195149) (lf 84122371432583) (lf 84122371432583)) (node (lf 123705863954585) (lf 1008916280780783688) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341883) (lf 6936669400828223897608) (lf 8523341883) (lf 8523341883)) (node (lf 140752589668512) (lf 127556503011396) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 10134659219) (lf 3473729) (lf 10134659219) (lf 10134659219)) (node (lf 97318121824393) (lf 1144008873016803372) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 103363488743436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136904835915945)) (node (node (lf 88520954912905) (lf 3539321) (lf 88520954912905) (lf 88520954912905)) (node (lf 97318524526761) (lf 9371702679952213475356) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040714439) (lf 6936696429023057936404) (lf 16040714439) (lf 16040714439)) (lf 8389566549)) (node (node (lf 121506572181645) (lf 954870333990141982) (lf 121506572181645) (lf 121506572181645)) (node (lf 11585104751533025091610) (lf 7822176178857304195102) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1810525) (lf 96767761055776) (lf 1810525) (lf 1810525)) (lf 1153060609204125884))))) (node (node (node (node (node (lf 155653) (lf 14093889002892771967038) (lf 155653) (lf 155653)) (node (lf 8117414157133615939732) (lf 1144021518340046878) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107355) (lf 7379562412976084877352) (lf 12685107355) (lf 12685107355)) (node (lf 53332555767837) (lf 8117450185926272122912) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 92919001325701) (lf 3162383) (lf 92919001325701) (lf 92919001325701)) (node (lf 106113677893785) (lf 1144024269602144328) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575599) (lf 87970057289736) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 120959567364166) (lf 15369789603) (lf 15369789603))) (node (node (lf 945840594210685075) (lf 3227973) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 128104984289417) (lf 864790094165835828) (lf 128104984289417) (lf 128104984289417)) (node (lf 98531217821735768159698950) (lf 107761535320076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 136904835670185)) (node (node (lf 720660063086346376) (lf 3416479) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106114751783057) (lf 7379472334386467536924) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071978770998018190) (lf 96766955749396) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16980582645))) (node (node (node (lf 1335443) (lf 70927023841345) (lf 1335443) (lf 1335443)) (node (lf 52231030431759) (lf 878307491996762156) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860077) (lf 7084387488397454164012) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053652125) (lf 103365904662576) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 1155085) (lf 3490073) (lf 1155085) (lf 1155085)) (node (lf 811043) (lf 1117018065000661092) (lf 811043) (lf 811043)) (node (lf 96718788228421268019740704) (lf 1114120) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 1818718) (lf 1892455) (lf 1892455))) (node (node (lf 117110136283283) (lf 3391829) (lf 117110136283283) (lf 117110136283283)) (node (lf 128655344124066) (lf 1008916277358231624) (lf 128655344124066) (lf 128655344124066)) (node (lf 4899512329) (lf 81373390077966) (lf 4899512329) (lf 4899512329)) (lf 7449960551)) (node (node (lf 981871590655615122) (lf 107214061830190) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 6862999529118679597084) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544200348022960848916) (lf 140747421515796) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1693423836756508728))) (node (node (node (lf 13221568645) (lf 141304359002361) (lf 13221568645) (lf 13221568645)) (node (lf 122608365592719) (lf 1008913530995081268) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472891) (lf 7084387492795500675124) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862871) (lf 8781695110963702595632) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 87420906365063) (lf 3309861) (lf 87420906365063) (lf 87420906365063)) (node (lf 10773348927599370633220) (lf 837755302262030364) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 7121298999747529801888) (lf 5903624713299868942348) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1071984270166999206) (lf 130857453863016) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1677910023) (lf 3375457) (lf 1677910023) (lf 1677910023)) (node (lf 11142328850567662002214) (lf 1144037460319125600) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12175328519692063621130) (lf 8560172033800502018062) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 9372022478413690945710)) (node (node (lf 33537319477269) (lf 878307490654584856) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564823) (lf 9298023790048298139676) (lf 1564823) (lf 1564823)) (node (lf 1761367) (lf 103364428267546) (lf 1761367) (lf 1761367)) (lf 16980598971))) (node (node (node (lf 13355835527) (lf 3162371) (lf 13355835527) (lf 13355835527)) (node (lf 53330676293661) (lf 954870336271843392) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808194401697964) (lf 9298185957018279116896) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838173) (lf 130854501072956) (lf 8657838173) (lf 8657838173))) (node (node (lf 97317584773257) (lf 3424567) (lf 97317584773257) (lf 97317584773257)) (node (lf 2751782921) (lf 783718703803252776) (lf 2751782921) (lf 2751782921)) (node (lf 11953868501719538221060) (lf 8117288045344570212364) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 66527500738633)) (node (node (lf 18143619768329) (lf 3482023) (lf 18143619768329) (lf 18143619768329)) (node (lf 131404458745999) (lf 9297870667660967264284) (lf 131404458745999) (lf 131404458745999)) (node (lf 647239) (lf 130851414065166) (lf 647239) (lf 647239)) (lf 2007251)) (node (node (lf 121506572230805) (lf 1008913529384468508) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416622745) (lf 9298167905236374257692) (lf 12416622745) (lf 12416622745)) (node (lf 6241869851) (lf 130852219371546) (lf 6241869851) (lf 6241869851)) (lf 141304224768189)))) (node (node (node (node (lf 286727) (lf 141304358887647) (lf 286727) (lf 286727)) (node (lf 18144022454295) (lf 878307491728326696) (lf 18144022454295) (lf 18144022454295)) (node (lf 16845889723) (lf 8412616109902717845544) (lf 16845889723) (lf 16845889723)) (node (lf 12839492374438441861148) (lf 122056528871456) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 110511187435657) (lf 3293455) (lf 110511187435657) (lf 110511187435657)) (node (lf 106113677861009) (lf 1144030866671910996) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819325087) (lf 8117414143935113560072) (lf 12819325087) (lf 12819325087)) (node (lf 6778806341) (lf 130855172161606) (lf 6778806341) (lf 6778806341))) (node (node (lf 29139004497941) (lf 3162439) (lf 29139004497941) (lf 29139004497941)) (node (lf 1044931881915957384) (lf 1135006071808557108) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7896134315035445444742) (lf 122055186694156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9150634525732254580904)) (node (node (lf 828750302635262088) (lf 3383707) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106114751733905) (lf 9150359765465805717532) (lf 106114751733905) (lf 106114751733905)) (node (lf 5704933395) (lf 8117414150532183326740) (lf 5704933395) (lf 5704933395)) (lf 16980549861))) (node (node (node (lf 872488965) (lf 8658083937) (lf 872488965) (lf 872488965)) (node (lf 105014166282395) (lf 1026927928967725100) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311925) (lf 9298113870836938735660) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811278492) (lf 120958090969136) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 9887652997285959254020) (lf 3277083) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3020234787) (lf 1135033563021803622) (lf 3020234787) (lf 3020234787)) (node (lf 141300197744829) (lf 8560289124092278980616) (lf 141300197744829) (lf 141300197744829)) (node (lf 13208364209916567371814) (lf 130857453863016) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 117108257235077) (lf 3424599) (lf 117108257235077) (lf 117108257235077)) (node (lf 33538393350157) (lf 1135017066924834888) (lf 33538393350157) (lf 33538393350157)) (node (lf 110514274869385) (lf 84671925010446) (lf 110514274869385) (lf 110514274869385)) (lf 7449927727)) (node (node (lf 1286173) (lf 109964250185800) (lf 1286173) (lf 1286173)) (node (lf 134153036562613) (lf 8264952078723155656732) (lf 134153036562613) (lf 134153036562613)) (node (lf 121510330785941) (lf 8781650059574266019860) (lf 121510330785941) (lf 121510330785941)) (lf 140754200461496))) (node (node (node (lf 882786900221427845) (lf 141304358969537) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8191210140627843104910) (lf 1144021519816441908) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021037) (lf 8412616123096857378880) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579551) (lf 8560172059089269456956) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 927837190414786694) (lf 3457321) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 6912598055) (lf 1026906486611935260) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933327044768) (lf 8117234002149041668108) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1908841)) (node (node (lf 5838725143) (lf 3391845) (lf 5838725143) (lf 5838725143)) (node (lf 16040468655) (lf 8264843990133075312664) (lf 16040468655) (lf 16040468655)) (node (lf 1925325) (lf 108861181181966) (lf 1925325) (lf 1925325)) (lf 1056873)) (node (node (lf 51131384602653) (lf 1116999920173121560) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543157) (lf 9298059818845317169180) (lf 4362543157) (lf 4362543157)) (node (lf 122609976631495) (lf 8781496940485470027802) (lf 122609976631495) (lf 122609976631495)) (lf 16846119099))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 10625756967207516209176) (lf 1026927930309902400) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808193998979228) (lf 9150621013826612281444) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12987084341976450695200) (lf 127556503011396) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 792721505079378056) (lf 3391803) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 3288670217) (lf 810742500590780460) (lf 3288670217) (lf 3288670217)) (node (lf 125908377215173) (lf 6936768482219049484300) (lf 125908377215173) (lf 125908377215173)) (lf 8121032745)) (node (node (lf 84626873552489231146975240) (lf 3252619) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737416622121) (lf 7379454319987958022172) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989319) (lf 6936669407425293664276) (lf 6375989319) (lf 6375989319)) (lf 137455329886418)) (node (node (lf 88521223348365) (lf 1135014318951071772) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 9298185919634883772444) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 120956614574106) (lf 16846135515) (lf 16846135515)) (lf 141304224522429)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153061709118554302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34636831121423) (lf 1008913530189774888) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026805) (lf 8265096200508301541416) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733455517) (lf 8560280130087163756576) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 7379382255801213173892) (lf 3178773) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7084274890716363292816) (lf 1135024766928781398) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325151) (lf 8191237149027105013768) (lf 17114325151) (lf 17114325151)) (node (lf 128108474425541) (lf 127556637229126) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 83417800140907063963435012) (lf 3162443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745468579) (lf 954865385248292922) (lf 11745468579) (lf 11745468579)) (node (lf 1646665) (lf 140746884644876) (lf 1646665) (lf 1646665)) (lf 8255299691)) (node (node (lf 85231410240267290920763402) (lf 3506559) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864788446912544912) (lf 7379481341585722294300) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698602707) (lf 107762072190996) (lf 14698602707) (lf 14698602707)) (lf 16443547829))) (node (node (node (lf 1409392645) (lf 70926889590849) (lf 1409392645) (lf 1409392645)) (node (lf 105014166282383) (lf 900827139535339566) (lf 105014166282383) (lf 105014166282383)) (node (lf 33538661785629) (lf 9150620983040286703660) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690034775) (lf 130853695766576) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 918820095555379332) (lf 3440927) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 6778363945) (lf 1144052856904466556) (lf 6778363945) (lf 6778363945)) (node (lf 106115557171377) (lf 130851011411976) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 127558113624156) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6641530511650192507012) (lf 3178845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992653) (lf 1135023663994601556) (lf 12684992653) (lf 12684992653)) (node (lf 110514207752328) (lf 87970459942926) (lf 110514207752328) (lf 110514207752328)) (lf 110621361574202983892762670)) (node (node (lf 51129505521691) (lf 125357412974692) (lf 51129505521691) (lf 51129505521691)) (node (lf 516153) (lf 7896044218846057807900) (lf 516153) (lf 516153)) (node (lf 134705007206549) (lf 6936696432321592819738) (lf 134705007206549) (lf 134705007206549)) (lf 8523849851))) (node (node (node (lf 1543626759) (lf 141304224555201) (lf 1543626759) (lf 1543626759)) (node (lf 18144022470681) (lf 963877535123947578) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472885) (lf 9371954901322555981888) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161129118) (lf 127555966140476) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 88520417992845) (lf 3506479) (lf 88520417992845) (lf 88520417992845)) (node (lf 15503532199) (lf 756691608480841758) (lf 15503532199) (lf 15503532199)) (node (lf 811075) (lf 6936669403027247153164) (lf 811075) (lf 811075)) (lf 8121032807)) (node (node (lf 14429659287) (lf 3506535) (lf 14429659287) (lf 14429659287)) (node (lf 131404458762415) (lf 6420178592157042720796) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794243) (lf 130851414065166) (lf 1794243) (lf 1794243)) (lf 1007733)) (node (node (lf 51131384569869) (lf 878296495806578716) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543145) (lf 9150539909450900865052) (lf 4362543145) (lf 4362543145)) (node (lf 122060220809366) (lf 107762474844186) (lf 122060220809366) (lf 122060220809366)) (lf 70926889361469))) (node (node (node (lf 9740205152082650513412) (lf 3227913) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 123705863954589) (lf 1144021520621748288) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592287) (lf 78074452492296) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474209) (lf 8560289157077627813956) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 57727649128457) (lf 1026915282704957484) (lf 57727649128457) (lf 57727649128457)) (node (lf 7822338331541218279556) (lf 103363488743436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 128108608659657)) (node (node (lf 88520954929301) (lf 3449251) (lf 88520954929301) (lf 88520954929301)) (node (lf 3288703017) (lf 8486258964412544385052) (lf 3288703017) (lf 3288703017)) (node (lf 6375989263) (lf 8559982885914686996500) (lf 6375989263) (lf 6375989263)) (lf 8121131093)) (node (node (lf 121506840682637) (lf 878300893987373086) (lf 121506840682637) (lf 121506840682637)) (node (lf 9150449853405299277976) (lf 9372062967922403770396) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070875) (lf 130852219371546) (lf 14967070875) (lf 14967070875)) (lf 9445872513900345000124)))) (node (node (node (node (lf 1597573) (lf 2105473) (lf 1597573) (lf 1597573)) (node (lf 52228882915351) (lf 1135014319756378152) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064504365) (lf 9150611973642008690728) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218701) (lf 9445777888822361391136) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 7379454317793767399556) (lf 3375385) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8265006124671624741008) (lf 1117015865977405536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 70922862567457) (lf 108860778528776) (lf 70922862567457) (lf 70922862567457)) (node (lf 127558718603460) (lf 127558113624156) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 83418980840616371454885892) (lf 3211601) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102266259734690) (lf 1135009370343440442) (lf 102266259734690) (lf 102266259734690)) (node (lf 7047028807) (lf 122055186694156) (lf 7047028807) (lf 7047028807)) (lf 1958123)) (node (node (lf 102815008792731) (lf 107212853870620) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094107701) (lf 8486285986010308657180) (lf 4094107701) (lf 4094107701)) (node (lf 51132995625029) (lf 120956211920916) (lf 51132995625029) (lf 51132995625029)) (lf 1693423836756607080))) (node (node (node (lf 4630683653) (lf 8658034753) (lf 4630683653) (lf 4630683653)) (node (lf 105014032031887) (lf 878304193998700596) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714830349899516968988) (lf 8265042160611307880494) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364418591) (lf 8781641067768174051376) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1171471) (lf 3277089) (lf 1171471) (lf 1171471)) (node (lf 10773348927599370633250) (lf 756690508969213980) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 106115288670369) (lf 8559928838321111941132) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 127558247841886) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230220957683957892) (lf 3162463) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 26941189316623) (lf 1026943870007279712) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839309448) (lf 103363622961166) (lf 127556839309448) (lf 127556839309448)) (lf 1144045712696983726)) (node (node (lf 33537051025421) (lf 139651064135806) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 9297996768450533867548) (lf 1564857) (lf 1564857)) (node (lf 1098999269653364884) (lf 8560009910810986151962) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8255266875))) (node (node (node (lf 11208302727) (lf 9482770506747171569856) (lf 11208302727) (lf 11208302727)) (node (lf 53328528793625) (lf 1135014320964337722) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905971885) (lf 9150611991234194735176) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338141) (lf 8560280145480326545468) (lf 6510338141) (lf 6510338141))) (node (node (lf 97317584773263) (lf 3506485) (lf 97317584773263) (lf 97317584773263)) (node (lf 15503581351) (lf 1008893187614048286) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 8559982881516640485388) (lf 1859779) (lf 1859779)) (lf 66527500754985)) (node (node (lf 14429708439) (lf 3309935) (lf 14429708439) (lf 14429708439)) (node (lf 12819226767) (lf 7895918118056491204636) (lf 12819226767) (lf 12819226767)) (node (lf 14832738501) (lf 8781650056275731136526) (lf 14832738501) (lf 14832738501)) (lf 811091)) (node (node (lf 103914654638235) (lf 878307490923020316) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639529) (lf 9371909845535072895004) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 120956614574106) (lf 1794139) (lf 1794139)) (lf 14020102025499227422780))) (node (node (node (lf 92919001325703) (lf 3244301) (lf 92919001325703) (lf 92919001325703)) (node (lf 106113677910161) (lf 1026930679290298440) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228243487) (lf 7231817306008113594376) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652128) (lf 8781695121958818873412) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 10403094675) (lf 3522881) (lf 10403094675) (lf 10403094675)) (node (lf 128104984289447) (lf 837765197866680366) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 7305793435686459179020) (lf 1630279) (lf 1630279)) (lf 128108608430249)) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783085) (lf 6420241642551826022428) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893165199) (lf 87970862596116) (lf 13893165199) (lf 13893165199)) (lf 8389566517)) (node (node (lf 121508719730837) (lf 963877533244899358) (lf 121508719730837) (lf 121508719730837)) (node (lf 1414197357230645274) (lf 7379481342685233922078) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 53332555817045) (lf 103364830920736) (lf 53332555817045) (lf 53332555817045)) (lf 2089087))))) (node (node (node (node (node (lf 286725) (lf 141304358985967) (lf 286725) (lf 286725)) (node (lf 8117414157133615939724) (lf 878296496611885096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16845873339) (lf 7822320299542938452008) (lf 16845873339) (lf 16845873339)) (node (lf 68725987057693) (lf 8560172043696106668064) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 110511187370117) (lf 3211535) (lf 110511187370117) (lf 110511187370117)) (node (lf 106113677893777) (lf 1008922877850550356) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575583) (lf 87970057289736) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 122059079008326) (lf 15504007331) (lf 15504007331))) (node (node (lf 1220629) (lf 3260741) (lf 1220629) (lf 1220629)) (node (lf 128105521160329) (lf 900818891184865332) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 8117459182130410602508) (lf 127008023060679) (lf 127008023060679)) (lf 1117020816129425608)) (node (node (lf 828750302635278484) (lf 3441021) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751766697) (lf 7822194192156302082076) (lf 106114751766697) (lf 106114751766697)) (node (lf 794697) (lf 8117360107336654782484) (lf 794697) (lf 794697)) (lf 16712114405))) (node (node (node (lf 1597587) (lf 8658083961) (lf 1597587) (lf 1597587)) (node (lf 86441664369572614550798358) (lf 900827139401121836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860061) (lf 8412616112101741101100) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344076) (lf 107763951239216) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 1206980094170578948) (lf 3522841) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1368227) (lf 1135032463510175844) (lf 1368227) (lf 1368227)) (node (lf 96718788228420168508112928) (lf 130851011411976) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 61029942616135) (lf 130856782774366) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516339658901) (lf 3490133) (lf 99516339658901) (lf 99516339658901)) (node (lf 1417261) (lf 1026930675867746376) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 81373390077966) (lf 57729259970569) (lf 57729259970569)) (lf 8523735147)) (node (node (lf 981886983952629915) (lf 107214464483380) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 134702591025301) (lf 7084360458003596869660) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 120956211920916) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141303956283625))) (node (node (node (lf 10000375941) (lf 141304359002337) (lf 10000375941) (lf 10000375941)) (node (lf 7010483411371519295630) (lf 1026927929504596020) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399665325) (lf 8412670162993851039802) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025162911) (lf 130853695766576) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 96217938927759) (lf 3375401) (lf 96217938927759) (lf 96217938927759)) (node (lf 1368103) (lf 900805697045331996) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 6493920523659648335884) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1044962122311188646) (lf 140753058660456) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5838675991) (lf 3440993) (lf 5838675991) (lf 5838675991)) (node (lf 11879702695) (lf 1135032460087623780) (lf 11879702695) (lf 11879702695)) (node (lf 1695949) (lf 107761669537806) (lf 1695949) (lf 1695949)) (lf 909417)) (node (node (lf 51129505521685) (lf 900827138058944536) (lf 51129505521685) (lf 51129505521685)) (node (lf 1368215) (lf 7822320292945868685340) (lf 1368215) (lf 1368215)) (node (lf 52232641470535) (lf 8117414153830718210074) (lf 52232641470535) (lf 52232641470535)) (lf 17114816747))) (node (node (node (lf 13355901063) (lf 3195139) (lf 13355901063) (lf 13355901063)) (node (lf 53330676293657) (lf 963877535526600768) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697948) (lf 9298276029010826690656) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510321697) (lf 8191246189211708604484) (lf 6510321697) (lf 6510321697))) (node (node (lf 720655664502898824) (lf 3473719) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 26940786663433) (lf 837761899331797032) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940559313576148996) (lf 8191075021639542636556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 66527500738601)) (node (node (lf 18143619751945) (lf 3391859) (lf 18143619751945) (lf 18143619751945)) (node (lf 8781505959783715618958) (lf 9371657643955939688476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 778319) (lf 140747018862606) (lf 778319) (lf 778319)) (lf 2056419)) (node (node (lf 103914386186381) (lf 1026927927893983260) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622837) (lf 9371954881531346681884) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 140747824168986) (lf 6376087579) (lf 6376087579)) (lf 139105067049149)))) (node (node (node (node (lf 548871) (lf 141304358887615) (lf 548871) (lf 548871)) (node (lf 18144022454287) (lf 900827139132686376) (lf 18144022454287) (lf 18144022454287)) (node (lf 16845856923) (lf 8486403086197690269736) (lf 16845856923) (lf 16845856923)) (node (lf 12839492372788973043740) (lf 127554087092256) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 110512261177481) (lf 3326223) (lf 110512261177481) (lf 110512261177481)) (node (lf 123705863905425) (lf 1008923977362178134) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325179) (lf 103363220307976) (lf 17114325179) (lf 17114325179)) (node (lf 7047258181) (lf 120959567364166) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190542357) (lf 3211591) (lf 46731190542357) (lf 46731190542357)) (node (lf 1044936279962468488) (lf 1144013271063314484) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8486430125394151096454) (lf 127552744914956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1117020816129196200)) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 7084346957107568115856) (lf 9297933718055750565916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6107619411) (lf 103364025614356) (lf 6107619411) (lf 6107619411)) (lf 16980549845))) (node (node (node (lf 1409359877) (lf 8658083905) (lf 1409359877) (lf 1409359877)) (node (lf 122606352326811) (lf 1116999921515298860) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221912093) (lf 9298167914032467279916) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298154428528259072156) (lf 122057602613296) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 95117487743109) (lf 3326235) (lf 95117487743109) (lf 95117487743109)) (node (lf 6778331171) (lf 1144040762276560998) (lf 6778331171) (lf 6778331171)) (node (lf 106115691323553) (lf 122054918258696) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208364209916567142438) (lf 1949806) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 117110136316053) (lf 3473751) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009357) (lf 1144024266179592264) (lf 4094009357) (lf 4094009357)) (node (lf 128106595147913) (lf 8117261024846317568014) (lf 128106595147913) (lf 128106595147913)) (lf 8523735087)) (node (node (lf 18143888236565) (lf 116561319952468) (lf 18143888236565) (lf 18143888236565)) (node (lf 1098981675520925844) (lf 9297969746852769595420) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 117112149942421) (lf 127553281785876) (lf 117112149942421) (lf 117112149942421)) (lf 136905574121656))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 1105927) (lf 1105927)) (node (lf 8191210140627843072142) (lf 878307492936286266) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021021) (lf 9150485886046581620800) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194702) (lf 107764756545596) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 927837191354318991) (lf 3522857) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11342766243) (lf 1116978479159509020) (lf 11342766243) (lf 11342766243)) (node (lf 9445602263833815416992) (lf 81373255860236) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7047274597)) (node (node (lf 10268893331) (lf 3359079) (lf 10268893331) (lf 10268893331)) (node (lf 97318524477583) (lf 9150395792063801491480) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695939) (lf 120955809267726) (lf 1695939) (lf 1695939)) (lf 860209)) (node (node (lf 33537050976269) (lf 1135014318682636312) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825639465) (lf 9371846795140289593372) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 7305793443383040573466) (lf 118211661586583) (lf 118211661586583)) (lf 9372081034554964132026))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 88521357631641) (lf 1035935129564659776) (lf 88521357631641) (lf 88521357631641)) (node (lf 1564735) (lf 76974940848136) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 1605700) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 792721505079361672) (lf 3522875) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7046832169) (lf 837764098355052588) (lf 7046832169) (lf 7046832169)) (node (lf 125908377247941) (lf 96766418878476) (lf 125908377247941) (lf 125908377247941)) (lf 7047028777)) (node (node (lf 10330428900450345598996) (lf 3375481) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3288719401) (lf 7822176177757792567324) (lf 3288719401) (lf 3288719401)) (node (lf 7449731143) (lf 84672327663636) (lf 7449731143) (lf 7449731143)) (lf 2007157)) (node (node (lf 103914654638229) (lf 1144021518205829148) (lf 103914654638229) (lf 103914654638229)) (node (lf 12416524441) (lf 9371972895929856196636) (lf 12416524441) (lf 12416524441)) (node (lf 14832853147) (lf 8781641055673546145818) (lf 14832853147) (lf 14832853147)) (lf 139104664395965)))) (node (node (node (node (lf 1106053) (lf 1153061709118423230) (lf 1106053) (lf 1106053)) (node (lf 52229017165839) (lf 1026927928699289640) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026797) (lf 9298113868637915480104) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766813) (lf 120957017227296) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 7379454313395251101828) (lf 3195157) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8264866511433774596240) (lf 1144031966183538774) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1581121) (lf 107761266884616) (lf 1581121) (lf 1581121)) (node (lf 134705812644037) (lf 130855172161606) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 83418980732527781374738436) (lf 3195211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550791341) (lf 1008908580776837178) (lf 12550791341) (lf 12550791341)) (node (lf 4899528773) (lf 8191345237617185357836) (lf 4899528773) (lf 4899528773)) (lf 1630370142700265570)) (node (node (lf 85232590831888008332066826) (lf 3539327) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864788446912512144) (lf 7822203199355556839452) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430134419) (lf 8781532965983954173972) (lf 14430134419) (lf 14430134419)) (lf 16443416757))) (node (node (node (lf 106501) (lf 8658067553) (lf 106501) (lf 106501)) (node (lf 122606352326799) (lf 954870335063883822) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570810925) (lf 7379562416274619760686) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701911) (lf 140749300564016) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 918828891648401540) (lf 3490079) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6778429481) (lf 774702708455473176) (lf 6778429481) (lf 6778429481)) (node (lf 106115557105825) (lf 140746616209416) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777095) (lf 9445777921807710224476) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7822122132367603810436) (lf 3195229) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915728511117) (lf 1144030863249358932) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044945627757707400) (lf 87970459942926) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140203773485231)) (node (node (lf 15944730714125) (lf 126456924602470) (lf 15944730714125) (lf 15944730714125)) (node (lf 516135) (lf 8264979100320919928860) (lf 516135) (lf 516135)) (node (lf 134704470204565) (lf 7231844337501482516506) (lf 134704470204565) (lf 134704470204565)) (lf 8389615723))) (node (node (node (lf 4764852231) (lf 141303956119745) (lf 4764852231) (lf 4764852231)) (node (lf 35736342749213) (lf 1008913531397734458) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557073053) (lf 8412679177889687191624) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918370892693662) (lf 1540156) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 97316511015053) (lf 3375413) (lf 97316511015053) (lf 97316511015053)) (node (lf 11745419427) (lf 774706006990356510) (lf 11745419427) (lf 11745419427)) (node (lf 1614019) (lf 84671790792716) (lf 1614019) (lf 1614019)) (lf 7047274569)) (node (node (lf 10671546515) (lf 3539303) (lf 10671546515) (lf 10671546515)) (node (lf 131403519221903) (lf 6641539521041959993372) (lf 131403519221903) (lf 131403519221903)) (node (lf 1925315) (lf 140747018862606) (lf 1925315) (lf 1925315)) (lf 958547)) (node (node (lf 85837127663781805736280084) (lf 878297595318222876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362543129) (lf 9298113862040845713436) (lf 4362543129) (lf 4362543129)) (node (lf 118211594469526) (lf 8781532969282489057306) (lf 118211594469526) (lf 118211594469526)) (lf 14020102025499227619420))) (node (node (node (lf 9740205152083657170950) (lf 3326217) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 88521357598865) (lf 954873085252239432) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523358271) (lf 81372987424776) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095008) (lf 122058944790596) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 5570256915) (lf 3375425) (lf 5570256915) (lf 5570256915)) (node (lf 57728185999369) (lf 1116987275252531244) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412634141899923931268) (lf 8117414146134136815628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108608659625)) (node (node (lf 84122774184073) (lf 3473785) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362477613) (lf 9150341751067296202780) (lf 4362477613) (lf 4362477613)) (node (lf 7449731087) (lf 84672327663636) (lf 7449731087) (lf 7449731087)) (lf 8121131061)) (node (node (lf 121508719763613) (lf 878304192522305566) (lf 121508719763613) (lf 121508719763613)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 140747824168986) (lf 14698569883) (lf 14698569883)) (lf 1153060609606779068)))) (node (node (node (node (lf 1204359) (lf 70927023841401) (lf 1204359) (lf 1204359)) (node (lf 52228882915343) (lf 1144021519011135528) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504349) (lf 9150620980841263448104) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218653) (lf 130852622024736) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 106507) (lf 3408153) (lf 106507) (lf 106507)) (node (lf 8265006124671490523280) (lf 1135030264486920288) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268288241712) (lf 120955406614536) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099005867797004484) (lf 1802332) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 83418980840616371656237060) (lf 3244369) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 128654538801314) (lf 1144016569598197818) (lf 128654538801314) (lf 128654538801314)) (node (lf 4899528713) (lf 9445732841830971326476) (lf 4899528713) (lf 4899528713)) (lf 1925347)) (node (node (lf 102815008776339) (lf 107212988088350) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074901) (lf 9150368772665060474908) (lf 4094074901) (lf 4094074901)) (node (lf 64327672045637) (lf 122055723565076) (lf 64327672045637) (lf 64327672045637)) (lf 13872528070710125199416))) (node (node (node (lf 565253) (lf 70926620958785) (lf 565253) (lf 565253)) (node (lf 122606218076303) (lf 878307492533633076) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187765) (lf 8412616113201252728878) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664186958) (lf 122057602613296) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 9961593097067773902854) (lf 3326241) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 10773348923201055637508) (lf 774704907478728732) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 141300197695665) (lf 78074720927756) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 9445777922907221852254) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7822230220957885309060) (lf 3211615) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34637904994319) (lf 1035951069262037088) (lf 34637904994319) (lf 34637904994319)) (node (lf 745551) (lf 8117414147233648443406) (lf 745551) (lf 745551)) (lf 1076488969238724782)) (node (node (lf 51129237069837) (lf 878287699444989976) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515687) (lf 9371783744745506291740) (lf 1515687) (lf 1515687)) (node (lf 1098995421161226388) (lf 87971265249306) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114833147))) (node (node (node (lf 13355786375) (lf 1157564759124213952) (lf 13355786375) (lf 13355786375)) (node (lf 53330676293663) (lf 1144021520219095098) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971869) (lf 9150620998433449492552) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690051105) (lf 120958896275516) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 88520417976457) (lf 3522869) (lf 88520417976457) (lf 88520417976457)) (node (lf 15503515783) (lf 1116979578671136798) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 84671790792716) (lf 1613893) (lf 1613893)) (lf 8121032805)) (node (node (lf 14429642887) (lf 3375473) (lf 14429642887) (lf 14429642887)) (node (lf 16040583343) (lf 8264852999531353325596) (lf 16040583343) (lf 16040583343)) (node (lf 13758931085) (lf 9445732842930482954254) (lf 13758931085) (lf 13758931085)) (lf 1666398940121808978)) (node (node (lf 121506840682651) (lf 900827138327379996) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639513) (lf 8412724189696705167388) (lf 8120639513) (lf 8120639513)) (node (lf 6376104027) (lf 122056126218266) (lf 6376104027) (lf 6376104027)) (lf 14020088513050675216444))) (node (node (node (lf 110511187370119) (lf 3260685) (lf 110511187370119) (lf 110511187370119)) (node (lf 123705863954577) (lf 1035937878545055816) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341871) (lf 84671522357256) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 9445777908613570691140) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161191059) (lf 3547567) (lf 14161191059) (lf 14161191059)) (node (lf 128104447402121) (lf 864786795630952494) (lf 128104447402121) (lf 128104447402121)) (node (lf 56630687899719) (lf 107761535320076) (lf 56630687899719) (lf 56630687899719)) (lf 136904835899593)) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318524526737) (lf 6641602571436743295004) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040845519) (lf 8117288049742616723476) (lf 16040845519) (lf 16040845519)) (lf 7852564565)) (node (node (lf 121508719730829) (lf 1008913529518686238) (lf 121508719730829) (lf 121508719730829)) (node (lf 1414197357364863002) (lf 9150539910550412492830) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 68725987057755) (lf 8117414157129253093408) (lf 68725987057755) (lf 68725987057755)) (lf 70927023726687))))) (node (node (node (node (node (lf 548869) (lf 141304358985951) (lf 548869) (lf 548869)) (node (lf 8117414157133615890572) (lf 878300894658461736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138001394393243) (lf 7896107275837910876200) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 107762877497376) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 110512261111941) (lf 3244303) (lf 110512261111941) (lf 110512261111941)) (node (lf 123705863938193) (lf 1117009268907638868) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114341567) (lf 8117360100739585015816) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 127556637229126) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 46730922074131) (lf 3293509) (lf 46730922074131) (lf 46730922074131)) (node (lf 828759099802173576) (lf 963869285968166964) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 127008023044231) (lf 108861046964236) (lf 127008023044231) (lf 127008023044231)) (lf 1117020816129425576)) (node (node (lf 828746454143238280) (lf 3539325) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97318390276241) (lf 8264916049926136627228) (lf 97318390276241) (lf 97318390276241)) (node (lf 184724396556360) (lf 96766955749396) (lf 184724396556360) (lf 184724396556360)) (lf 16712114389))) (node (node (node (lf 1597603) (lf 70927023808609) (lf 1597603) (lf 1597603)) (node (lf 88521357615255) (lf 954870334929666092) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977645) (lf 9150485875051465343020) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265136760400524181660) (lf 8117459201921619902512) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1206988890263601156) (lf 3162395) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15235080355) (lf 1144039662764933220) (lf 15235080355) (lf 15235080355)) (node (lf 106115691421873) (lf 120955406614536) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273252903) (lf 140752387571806) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117108525703317) (lf 3359063) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094042157) (lf 1035937875122503752) (lf 4094042157) (lf 4094042157)) (node (lf 7047028745) (lf 8781316789903305113614) (lf 7047028745) (lf 7047028745)) (lf 7449960495)) (node (node (lf 981886983818403986) (lf 107214867136570) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134702859460757) (lf 7379508363183486566428) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509764628) (lf 8781641052375011262484) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 141303956185273))) (node (node (node (lf 13221601413) (lf 141304359002305) (lf 13221601413) (lf 13221601413)) (node (lf 8191075032088930599054) (lf 1116999922052169780) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021045) (lf 8486457139288823463994) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862815) (lf 140749300564016) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 783713206245908614) (lf 3408169) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3154452519) (lf 954848892573876252) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 6936642381429482881036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1071984270166769830) (lf 140753461313646) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 2080563219) (lf 3473761) (lf 2080563219) (lf 2080563219)) (node (lf 12819243183) (lf 1144052853481914492) (lf 12819243183) (lf 12819243183)) (node (lf 1679555) (lf 8781532962685419290638) (lf 1679555) (lf 1679555)) (lf 1056879)) (node (node (lf 33537319477261) (lf 954870333587488792) (lf 33537319477261) (lf 33537319477261)) (node (lf 104465954029718) (lf 8412616103305648078876) (lf 104465954029718) (lf 104465954029718)) (node (lf 1540282755446358038) (lf 8560136011600552755226) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 17114816731))) (node (node (node (lf 13356032135) (lf 3326211) (lf 13356032135) (lf 13356032135)) (node (lf 10625756950164884652056) (lf 1008911876090257472) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401632412) (lf 9372063005305799114848) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010313249) (lf 8781541999571487998020) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 792713258540826760) (lf 3522871) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 57727112241161) (lf 864783497096069160) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 8560009903114404757516) (lf 117111747322053) (lf 117111747322053)) (lf 57731139051561)) (node (node (lf 31338296188949) (lf 3424627) (lf 31338296188949) (lf 31338296188949)) (node (lf 1450033) (lf 6346436651858344083484) (lf 1450033) (lf 1450033)) (node (lf 909391) (lf 5903651739295679725588) (lf 909391) (lf 909391)) (lf 2056403)) (node (node (lf 121506572230797) (lf 1035935127148740636) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526441) (lf 8486529180390187106332) (lf 12953526441) (lf 12953526441)) (node (lf 14967087323) (lf 8191345245313766752282) (lf 14967087323) (lf 14967087323)) (lf 141304224719069)))) (node (node (node (node (lf 286739) (lf 141304358756543) (lf 286739) (lf 286739)) (node (lf 52229017165851) (lf 954870334661230632) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004373065261210) (lf 9150485872852442087464) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12839492374438441811996) (lf 1310752) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 110512261243017) (lf 3358995) (lf 110512261243017) (lf 110512261243017)) (node (lf 123708011454617) (lf 1026938375871692886) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 7305793433487435923464) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 122059079008326) (lf 7852564549) (lf 7852564549))) (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (node (lf 8560118009301034123400) (lf 864793392700719162) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8486466154191170060422) (lf 1146892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1117020815994978472)) (node (node (lf 17044376608787) (lf 3441023) (lf 17044376608787) (lf 17044376608787)) (node (lf 864788446912544936) (lf 9371720694350722990108) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430150867) (lf 7305793440084505690132) (lf 14430150867) (lf 14430150867)) (lf 16980549813))) (node (node (node (lf 73733) (lf 8658067577) (lf 73733) (lf 73733)) (node (lf 88521357582479) (lf 1135014320024813612) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311917) (lf 8486529189186280128556) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976408625308) (lf 127555160834096) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 95118293082253) (lf 3375389) (lf 95118293082253) (lf 95118293082253)) (node (lf 6778363939) (lf 1135043458626453624) (lf 6778363939) (lf 6778363939)) (node (lf 141300197744817) (lf 127552476479496) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777123) (lf 2097280) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685025453) (lf 1008922874427998292) (lf 12685025453) (lf 12685025453)) (node (lf 128106595131529) (lf 84671925010446) (lf 128106595131529) (lf 128106595131529)) (lf 61030076833839)) (node (node (lf 18143888236557) (lf 117660831580246) (lf 18143888236557) (lf 18143888236557)) (node (lf 134152768102548) (lf 7084387479601361141788) (lf 134152768102548) (lf 134152768102548)) (node (lf 134705007206597) (lf 130851816718356) (lf 134705007206597) (lf 134705007206597)) (lf 140754200363192))) (node (node (node (lf 1006706695) (lf 141304224751841) (lf 1006706695) (lf 1006706695)) (node (lf 8191210140077751713934) (lf 900827140340645946) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138605) (lf 9150593972437638709312) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265145767599913156766) (lf 120958896275516) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 927837191354310790) (lf 3440943) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11745435815) (lf 1134992877669023772) (lf 11745435815) (lf 11745435815)) (node (lf 565315) (lf 5903651734897633214476) (lf 565315) (lf 565315)) (lf 66527500755045)) (node (node (lf 10671562903) (lf 3424615) (lf 10671562903) (lf 10671562903)) (node (lf 131403519221927) (lf 9371756720948718764056) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794255) (lf 122055320911886) (lf 1794255) (lf 1794255)) (lf 1056817)) (node (node (lf 51129237020685) (lf 878288799225069596) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825639449) (lf 8265096193911231774748) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 107762474844186) (lf 122609976533143) (lf 122609976533143)) (lf 2072701))) (node (node (node (lf 9740061028098481635332) (lf 3178761) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88521357631633) (lf 1116999922857476160) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362592315) (lf 7231763262812585050120) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 8560280149878373056580) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1204243) (lf 3195197) (lf 1204243) (lf 1204243)) (node (lf 3825541129) (lf 900814493138354220) (lf 3825541129) (lf 3825541129)) (node (lf 125908377182341) (lf 8191147079233580695564) (lf 125908377182341) (lf 125908377182341)) (lf 66527500509225)) (node (node (lf 10330428896601853558792) (lf 3408249) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362477615) (lf 8264898035527627112476) (lf 4362477615) (lf 4362477615)) (node (lf 5302181903) (lf 8117261028144852451348) (lf 5302181903) (lf 5302181903)) (lf 8389599349)) (node (node (lf 121506840682645) (lf 878294296917508126) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622825) (lf 9150620974244193681436) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 122056126218266) (lf 14967070931) (lf 14967070931)) (lf 1153060609606975708)))) (node (node (node (node (lf 1204357) (lf 1153061708313116862) (lf 1204357) (lf 1204357)) (node (lf 52231030448159) (lf 1035935127954047016) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738222026781) (lf 9298167911833444024360) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218709) (lf 122056528871456) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 7379454317793297612932) (lf 3227925) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8265006124671624773784) (lf 1026943873429831776) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738222010401) (lf 8781532959386884407304) (lf 35738222010401) (lf 35738222010401)) (node (lf 1099005867797004484) (lf 140750776959046) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 83418980840616371656237074) (lf 3342667) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12550774947) (lf 1035930178541109306) (lf 12550774947) (lf 12550774947)) (node (lf 57729259987013) (lf 8560280119092047478796) (lf 57729259987013) (lf 57729259987013)) (lf 16040943843)) (node (node (lf 85232590957989897477251082) (lf 3309953) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864788446778294416) (lf 7895990175650529263644) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8043744303020015894674) (lf 108861583835156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9298276040562678857908))) (node (node (node (lf 4630618117) (lf 8658067521) (lf 4630618117) (lf 4630618117)) (node (lf 122608365609119) (lf 1116999921649516590) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810909) (lf 7822320302841473335342) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690001951) (lf 8191345257408394657840) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 918828892453732493) (lf 3178785) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 6778429485) (lf 810731505474502680) (lf 6778429485) (lf 6778429485)) (node (lf 141300197728433) (lf 6493893502061884063756) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407277777063) (lf 130856648556636) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7822230220957885309074) (lf 3277149) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103365905588364) (lf 1008923973939626070) (lf 103365905588364) (lf 103365905588364)) (node (lf 1044945627757707400) (lf 96766553096206) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140203773452463)) (node (node (lf 33537051025429) (lf 136352529252472) (lf 33537051025429) (lf 33537051025429)) (node (lf 516119) (lf 8412553052910864777244) (lf 516119) (lf 516119)) (node (lf 1098999269653364932) (lf 87971265249306) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389615675))) (node (node (node (lf 9597689991) (lf 1157564759124410592) (lf 9597689991) (lf 9597689991)) (node (lf 53328528793629) (lf 1035935129162006586) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472877) (lf 9150548940839411433544) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371950412022486253726) (lf 130854501072956) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 88520417992841) (lf 3391797) (lf 88520417992841) (lf 88520417992841)) (node (lf 15503515811) (lf 954849992085504030) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 8117261023746805940236) (lf 1630403) (lf 1630403)) (lf 7047274537)) (node (node (lf 14429642899) (lf 3441003) (lf 14429642899) (lf 14429642899)) (node (lf 11745419407) (lf 6862900449926877265948) (lf 11745419407) (lf 11745419407)) (node (lf 1925339) (lf 120955809267726) (lf 1925339) (lf 1925339)) (lf 1007715)) (node (node (lf 88521223397525) (lf 878300893853155356) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120705081) (lf 9371900838335818137628) (lf 8120705081) (lf 8120705081)) (node (lf 122060220711062) (lf 108861986488346) (lf 122060220711062) (lf 122060220711062)) (lf 14020102025499227619388))) (node (node (node (lf 9740205152083657170948) (lf 3178765) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 106113677910169) (lf 963880284506996808) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 81372987424776) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564941984) (lf 9445732872617296904260) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10109185061857406386195) (lf 3440961) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 89464347826477860678582280) (lf 1135001673762045996) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8412670170696942895236) (lf 8560136003903971360780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136904835915977)) (node (node (lf 88520954929289) (lf 3506553) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362477609) (lf 9297915703657241051164) (lf 4362477609) (lf 4362477609)) (node (lf 14966972615) (lf 8781343814799604269076) (lf 14966972615) (lf 14966972615)) (lf 8389566565)) (node (node (lf 103914386137229) (lf 900827138461597726) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414197357364871227) (lf 7379454321087469649950) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16846119067) (lf 7231916398394055458848) (lf 16846119067) (lf 16846119067)) (lf 1139548161054572732)))) (node (node (node (node (lf 1335431) (lf 8658083965) (lf 1335431) (lf 1335431)) (node (lf 52231030431771) (lf 878300894926897196) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723570860085) (lf 6862999537914772619308) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053717709) (lf 140748226822176) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 122891) (lf 3424537) (lf 122891) (lf 122891)) (node (lf 1335331) (lf 1144037463741677664) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241696) (lf 122054918258696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134155788370116) (lf 140752253354076) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 99516071190675) (lf 3260753) (lf 99516071190675) (lf 99516071190675)) (node (lf 128655344124076) (lf 1135012668878323776) (lf 128655344124076) (lf 128655344124076)) (node (lf 57729259986953) (lf 127552744914956) (lf 57729259986953) (lf 57729259986953)) (lf 2056427)) (node (node (lf 120409073901723) (lf 107213659177000) (lf 120409073901723) (lf 120409073901723)) (node (lf 7852171285) (lf 9297942725255005323292) (lf 7852171285) (lf 7852171285)) (node (lf 51132995510293) (lf 1212436) (lf 51132995510293) (lf 51132995510293)) (lf 1693423836756607032))) (node (node (node (lf 9463472261) (lf 8657838145) (lf 9463472261) (lf 9463472261)) (node (lf 122608365592731) (lf 900827139937992756) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187757) (lf 9150485876150976970798) (lf 106115557187757) (lf 106115557187757)) (node (lf 105784551419033653416149022) (lf 8781650074967428808752) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 9961593105863866925062) (lf 3195173) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 10773348927599102148612) (lf 783712106733486108) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 141300197695649) (lf 9445372553860781031436) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143297191) (lf 130856782774366) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1677910035) (lf 3318163) (lf 1677910035) (lf 1677910035)) (node (lf 61026184060943) (lf 1117015862554853472) (lf 61026184060943) (lf 61026184060943)) (node (lf 647179) (lf 103363622961166) (lf 647179) (lf 647179)) (lf 1144045712696787118)) (node (node (lf 51131384569883) (lf 878294296514854936) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515671) (lf 7379562406379015110684) (lf 1515671) (lf 1515671)) (node (lf 9003002017000365523092) (lf 96767358402586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599019))) (node (node (node (lf 10134610055) (lf 1157564758855778496) (lf 10134610055) (lf 10134610055)) (node (lf 35736342732825) (lf 900825483422752832) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905906333) (lf 8412724220483030745172) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838175) (lf 122058407919676) (lf 8657838175) (lf 8657838175))) (node (node (lf 97316510998665) (lf 3359031) (lf 97316510998665) (lf 97316510998665)) (node (lf 8486285992611741450374) (lf 1134993977180651550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 6936696424625011425292) (lf 55531042054213) (lf 55531042054213)) (lf 7047258185)) (node (node (lf 7895918115861830975622) (lf 3441009) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452239) (lf 8412426952121298173980) (lf 16040452239) (lf 16040452239)) (node (lf 14832738445) (lf 127552879132686) (lf 14832738445) (lf 14832738445)) (lf 2056437)) (node (node (lf 86322065875085) (lf 954870333855924252) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 8486511165991677591580) (lf 12953526453) (lf 12953526453)) (node (lf 6241869907) (lf 127553684439066) (lf 6241869907) (lf 6241869907)) (lf 14020102025498824769596))) (node (node (node (lf 84122371432581) (lf 3293453) (lf 84122371432581) (lf 84122371432581)) (node (lf 123708011454623) (lf 1117002671837872200) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341855) (lf 8117261021547782684680) (lf 8523341855) (lf 8523341855)) (node (lf 7181492323) (lf 130855037943876) (lf 7181492323) (lf 7181492323))) (node (node (lf 10403111059) (lf 3178821) (lf 10403111059) (lf 10403111059)) (node (lf 101716705222793) (lf 1008901983707070510) (lf 101716705222793) (lf 101716705222793)) (node (lf 98530627489893313900199942) (lf 8117450174931155845132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 136904835899561)) (node (node (lf 101715631349897) (lf 3375485) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783081) (lf 6862963500321660567580) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972559) (lf 8191075026037589147668) (lf 14966972559) (lf 14966972559)) (lf 7852433461)) (node (node (lf 6936696433977169445004) (lf 1116999920575774750) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819341499) (lf 7379481348182792060968) (lf 12819341499) (lf 12819341499)) (node (lf 53332555816989) (lf 8560136014899087638560) (lf 53332555816989) (lf 53332555816989)) (lf 14093889002893577404478))))))
set_option maxRecDepth 524288 in
private def p32549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f480d489590e201de4be889480eb01dc0008074a0cf16bc2d487169e77053c79d506590fa418e45d826a912f25ac44b506192e22512453c8a712f623fa495c9731255417e26d871d0ab1417638f9058a0b70aa401450598e3a1daa82bc8a712f622da82ac05701a2032a829c35f20553f362f38fcca0a3015c01f80d1012922f647988bc8e2f1c6438b876aa09f1264134504d8646007c067504b9fea0f1c3d388609d230f7c26149238ace1594748489d913a248a824c0f10225411e0b08134a08b17cc0d2504385520c8a7fec6711ff94106405873ea07f273c13d89daa07b1e0c3fb503b89b61daa81cc5e720513ed60ec8fb5016523be4be88eea06f0fa42614fb58a92068a29fc53f0a7a3ed281ac179012540ce00b81a6910323cc4405031900a1cfa45dc959117540be38d902d866e0c7a49ac97d126940ae38d873ea0531c6c2ac50278bce202c3368652a04b19bc2af81f30bce194c313862b1022408e3c687f0a043015c06880c8a03f015c06b80c8a03b1c6c191501b81f640662f981a2a02f157c069901583e602ca809c02b014d40462a58357054a0c72807c6b50e794036052887710f225ec4be88a710e206540048072a01707d414e500981b6401e1aa80caa00b00ac039500388060692800c13508a204e27ffc1af1fc603c47d748ab92b222aa7fec80b0ca53fee02180969ff31f8c3f4876a9fef0174295850c9feb12c425f83c69fe73f7c7714ff19d3219947054fef8d6a14a42864fed86be032a7f5c2350c9d3e9e01b8fa69fd3135c77383c70a1a143c1668577005216542e94fe7860a05f404b4fe58092156c2d884f29fc7027401981c101493f8604a809307da06127efc22f04660f1a7eec2c91d9119562ae80b88ca319542a786509fb715442ab864e9fb3055c2e948df891a237a7ebc7b3103e1cb43ff4fd5824a3f4e1f183ac9fa301c4441c88312f621ba7e7c3bf0776093a7e6c66f0c55245e48b85429f97240448d4fc9806e3f1e0538fc58b0e3f0e44088f312413f0624384c49f17029c43d807310e725ac43949899f1626227dfc19107f13ef61df83bb04893eee4c589889f73179410e81949f6f0f0c2654fb581e206527d9cfa5014d3ec6442890192fa24027d7c1951f5b3bbc43b4fa79f4e02922e0c7030b813eae0ad8fa98b1e17527d3c4e31f4b220447989089f47243c4b5888691f723ec47e898691b325cc46c4fa1821e0e82474c98b11d13e7e16986c49f3b052c2c485c88497092c1d04f7187de3dc23d4c6ff0f513e6e248873c924f1dcc77587a11f16249a46ec1d119ad21ae43588dc9f3325bc7cbc98312453e567c6816e9f27114c1ef878f07593e2e4c5896c92c70f6c7c548cb92c6232a7b5c6471ed53e4647b897192e625c27c7c78b0fe53e3643489769f170bdc3d08f899196258c4ba4f8787be0eb2125c8d712dd091e12383c304953e160dc8cce9173099c43c897d117135ae6b581bd1b153e0e3c787f29f0321ac47d4f7f890e132a7becde91a2e06bc709489f92e6227a7bdc92d12a3258c4a84f798f0a3dcc1de87a89eef1e241f287a8913b260c44e4f759eca226a7b9c6810d89235e4c188d691bf1f2440a486d90da237c1dc48c992e623224a6c98b12993be60b683b91df2226a7b8c7830f5125864b189609acf07246b348a187b20bdc0b888cb12c622827b7c7bd0ed53db63c983ae9ed7057c1e348a3837a06bc6be486990d2228a7b4c7c90ed53d9e3db83f69ecb262c4934f638f7a204a7b0c14d030d3d7e482889992b222623fcc5ed03451fd63fc875f0fe93d760a98f5b8b1e174a7acc7851e613d5e3c587f70eca1a627aac78d0fed3d4e23886a189460ee477c88f48d370b5c34286c2899b1d7c3b385ba83171a6c3b086a08307062c1df8182899313341dd84c89ea30fbc3c387ac9e9f08b47a6c0fb03453d2e0f98f49808e02ca7a3c7910d2d3d164268f43890e20527a0c3ed061d3cfe0f58f3d808a02ca79dc3e904ee062279cc4bd095e0f1a481c96b12053cde2af804503f202ca3d7c3eb0f5d3b860238ee08a1b135c2864f35808e157405a45c187de1eba2dcc5b90ec61702799c75f0ece16da468c96311a10c460a9818886170c2c1de83109e630fbc3d64f2f825a16f2796c3f10f593cae06480cb012a024c0ad848f07da3b9a794c51f1e1d3c9e1a5873c9e4b0f7c2634f238c163c8643e8f1f92b224da78ec5910ed53c6e01782f100e53c6648388c3927e230a200c4010456068278bc0551e2b0cfc05f4f138be61562053c09d014d3c4601e82eb0a323c3e02880729e1b1e0c3d540bf813e02fa785c34901953c2600f80191e0f0c0c04a4f0587da0c22781c3e909953c062e38eff8eba24a44c18964921725ec4854efd917e25f44384efb8772235477cc98b11bd3bde02a80be9dd3124c3de8ee89deb21dc779c97b11053bc60bb83c69ddf25ec4534eed915225f444248c190f625ac4604eeb8b12171a774c647108a2052773c2d3078d3b9624687c9081d3b8e2c080ce9dc3157427a4edf87da054c2ea8ecf030e15dc02e808f0a193b76239825d09453b6e1f4828b03113b6639b8ed785b61b2276ac72b05960d0a60ec6cd0dc23072769c2d30d853b4605783369d9f054c2e942fb86020bec1e34ecd80ca1442765c3cb08261272764c67d0d552d361e583d51699) (ReplayFast.packedGroup 6 0x44ca8b6cd15014945ae1948f1122d334548095167839e167c4c05165920221cc8a2d14520251ed610e80bc8ebb1ed43ae8714a2c7145c8ae513f808644fa8b0c0d700ae09b4119822f22bf3b2c048515d8d1a13928adc59f09c54566430885f22af1ef440c5155819609bc0675153891a45463e48818a29f1a0436143b992a20ee28a6c0c900be0f1a885c5752215452e2ee86089de305fc7785149910202928a3c68d0a4a13928a2c0370a32429415984e4a287243443c80a4a283242c437513f8a560174049496592ca202c884513d9016193289dc0f1037206523e5c7cb210144e60aa8159005144de77980bca26b22ac44480bca26703c40ca513185c20e52897c0e1066244ac00c80b0a25b0074049512b8662429a894c6b50a113c4e2be8f12a24f103c82151258f221a62891c0390586046c344859909f144862ab8964a23f3d74285511da19e139288dc13522331e4c88bc3e3075540962be9024a22b058408a51138a8a02ca888c0e12219443e19880b09e9315747a4510d86623cd2885c04f1e2944262ab8738a20f1304071829aa20b1b7c3708072a207038c1818394a203170c28150ff8b5a1daa87ec4c1072943ee0e78033015543e602484f8a1ef14a427950f583ae3ee2879c019063943c62f98964a1df1e1437886810d3143b640690eb82ee3b2a874c04300ba14ac04a41999dde178c0cc801111c1439e2f180f103311a963528500a1cb00ac05250e38ab601242d884f8a1c30bec1ca50df8a523f92807c579201d43762f28972a1b7013c05e50d986aa0332841c17302f60f1a829c5790a1540c635b8706a04f036c1aa858101993ffe02780be9ffb154418e4fef91f61f627f3c57b00c6033a7dcc0fb02690cfe19f8ef69f4f08744ab8f2f801202f2795c6b50a193b7e03188fc9d970be417f83c6932f15ec03180c89317156c86b498380ae3caa4c0c09d1f4d25f60508ffe92f7163c76f497380663eba4b5c581210525a638c903092cf01047f349658afa3ff24abc0a11f71228e0da88a292971e5479744e3899e138a270c4cf09c1139626784e48a07134428141938142064a0ccc0a10331065e05081968a031344280419581420652060c09f018102f604f80bc89ff134427f494988de3b2a052c09d014902a604e80a881570274055493f8b02414a491c563124523f62bc8fee91e715f481348ed91fa23b2466c8fd1199229647e88a48ebb25cc3ae489192e62242433c8f310cd22b647988ac911b23cc446454392fa150a009c97d002522fe4be88be925f2524497492592922492458c949116124ee4c1896490cb260c432491593062602489c983129523ae4c188ea81ef262c07b490f927e265a478c93f11e123964b5890e91c325ec470486392f6218a471c97b12751e064b487808ebb259c3ae471592ae1c522a1c9150a8523864898542877323941dc489191c60ee2447c8e1077103de44780f690cb224407b401390ca004a433c8670025218e43180129def15bc04f8ef6a1af010c27a4fd788fa3f5a7ecc5951fb11ea61f787a89ef31bc47bc451189ae1442284c4d70a113b3626b8ecc969b0f5c5a6459789b2165a279c4d509e5143e26b850e8a17135c285468789b61a1a278c4d509e113e626a84f889ef135427b44f589aa13d2851c58121453f9626a8fe49eb31bfc7ac4ee189aa3b8286ac5990c4d434e06d90d180c615ec7854faf813a06d40788faf0155433e4808870a19b1ac43b550998bd64262860c40d0ed50a4e06d8179210a0bfc17c8fdf21820a4a865c5450a9e189a864c0db04521fe414c801d01fe12b425d80c7218f0d341e3495b927e256a862c6930d2a1daa7f5c57f0bce19bc7f550c386aa1cf2803c581200d43067ef80db095a0dfc1e3805f018d42e6070855f217142c60bc90b0a17f027c438888500e202f40b08209052942de02c90b6a17b12b41a98394a17703842af81f321730cc405b50af81ba42ba85bc05b078d42c68588134a16b038480ac55f20293d2e2ad80e11e9542ce1dc88e312e6233c1a150b1803a0242857c55f03e642b601f80b290eb23cc43a50ab8ab63d2a854c1dd0ff1026e18180998132005404d50a78e360d2c18e50a580a24012851c06106c2032a850c78b0fed427e1ef83e9026542761f08132a13708e41e350998bd21daa84bcee520a5379e6f385630aca3a3a84ac7170e71424e18283c6a1170e7408d48e7877223f4473503d90ba40f442f4de7a11615846f3880b20a522a64be88a8a0871c7482150918e1e1c3434086c8a11f1e94430508b8ac6422a846c5ab0ed5422e3a78e969bcf158c2b38e949b6736cc66f8cd3036633d26d9cdb3035e07246e24db39bfa06f46d94d1590e221e64be887892b33b941914937926e25644824cd99bce34540df8cd89bcf06ec0e98de68f8f1f1c40a500d80564032844c3bb030d421e1ad83c6a10b015c0208090a10720341b1873ea0f7121483d824ca103122c207507f89860efc1244ccf999e071c0d881cb19ad333e83f81d3037e333a83fcce3037636e283ec7650e321b143a1507b877e130a83cc71f0ed540968139024929f25cc4a750778e360c7a83ac58f0ed525964b2875ca0e7202c8155071808a077c07d813aa09b0d7c38d904c916b252445a506f89aa14bc7f2506da0be1daa835c14f1fc141a649a891aa037)) (q (ReplayFast.packedGroup 6 0x4b0c05252db82b2053c04952d9806e496a782c093012a0b3c78247fd8ffa190296bc1fd066a02da96ac349096a0e4a969c05509fd4b462f9822d0c9d4b3e021852b1305457e778915e8c1b439c08d841f0c194b3602384f2a277178c89d48ad915a24e2965c4e3126e1822964c179008212b425a84bb230e42dc07c915ea58f145492452c582fa0e8c099515f81c6457a961c00101794b062a585490806069c95fc02306414af601981cf01494aee02884fea57306f495bc037014914fe0b281ad01e204544498ef31dde14fa95ac093012a053c7655113807e444c82a52b381f6100c0d352b18b024152957c75f0f553cc63818f30a55b1dc43cd52ab8f7a190c7a242d580520b541e347c18282096c0b847bf8f7e1f042ac52a987e20622953c47d0ffd4a963678ec8a5470d8c11980cca54314b402e8f2aa53f14542c3529d89aa156c2ac529b8abe07cc31352998f7a21143f752978902103a94ac7790c0e1f62949c28908a2131a948c0630af6032a947c7b30ffd4a363bc83d508563e827c6c77302da3e343cf449f88e6127a7eac45d1fa949a63b9882924d21e7a945c19b21014a269448c0f181a1b3c6055289a5121b9436d8c58a51331743688c5aa50f1ef440a528581c202da941c5e70afa1562940c001014949fe1a4871b0b0240248138559003e08a493ec7cb203949160e49245249149ee3e78624a4f31d444af875b929e24ac355875b0b8d49de2a88fdb0c9a124c409521780a2177490b5205a40a3d3293ac05122da00c42678871121a246c03884ff0b0e058c3308261014a260443d8f9712061df427250c983ba4322939c1dd24e317b4313526f8aae189a936c05f1e7149ae3ce92699f221272933c66d2279499602281f9017146b601691aca4c716d487f52618be6077c7a6525fa4ba3f0c924525d8056496e0e480a4a4b3223c2c352578bda069a89ec57d227944de89b886e9e9f075c7a75255898208b414c525389820e5a928d1371231493e4468920a49b038479f524b92323bcc86d52498cca161a447c875124121960098865111d48f691e8500a487158c921524180a245b6015916ca313158c01591892481491e472891ca48b3f0c052524180a221c44869240a4870144052887710f6242c43992418a021b5c852523f8bc6150a91ec6d11e5148ee8cc876aa473135c34186810052143c28685771fb148de35c83c6a46b15dc2865233803a025a918c5f3049948be48084e2a45b00c42b7851921b63ec4272511b808e446a915c793075548a627289071212230c43a82bd001601ca913c5391dc148963e1840e9dfb3bf415e4f199e320af290ec0d52439488e1708390a43b0cc490e5221a10e487e12080c8a43b0d2405a80cb0a96007c18e495b8be2256a90dc0550ade02f290cc03109c6486403852178bc2177c018851909fe01c40a29216a4331664823521789c6139427f85010b3a19f4780511b81f6446c83852158a723f92909c63f0b86142a4c1c57b00ba14344c1850aa3db00fc8f64f158aea3c52908c55f03ce02ca907c3d10f39483631586270f1a1efc3b5520b81e2474a904c7c9091a204a903c4950729481624581a6a2b700ec8ad520396462cdc27e8b3ca40324543eb51ff8b1e16ea444c2150cba222286cc0d521b147f6028802d0a3e1a948a091aca3f7452c8dd91f9911a24e24adc71f0ab1222e4ad888a8a7f013c29f51f7805a013c8d6887110de22a4779853ea0d741ac04951f5841a436a8f9c1e723e30cc405c51ef808e15748f6c0df066202d28f5c52b1fc9478602b80d9210e3b2c8f051e9808216c4871813502761e4c0be83aaa3cf031c8f2c23904763b2c8f1c3c723c305f484251df82b6175a785c0571e15424e17e9092a18f15c447050878192431c065435786ae421a8eec24104860f1a863c48f218d16562ca85d4a29719748a54f0b81b23c2a8edc1e301f6069a8ecc87110f243928ebc0fd23ab172c2cb51d3841e17940ca516d838245b48d651d180be01841e346a58ada1a9284dc23b21353e5e2c485c70b4a3e5c49451cf91ce24c42e38eeb0bbe182282bd05704cd44d62f1820d226a06528e6c17d216d472e15283c6a39321b446282f69e271c5c78951c78cae193c8e2c80b0cf5470e0b488e71261470610a8266911346ec13388bb11113ee60f18fb8a37f019c1e351bb8ae646ea29fc20d0a7e02f28dec0f1022946ee10a80bca37301542b7820d035e46de05e8ef5014946d61788f28a36714ac02485b1026a04ec0a791b187c606228d7c04f00e1462e8c580a4a35b059403851ab8e363c4a795c5791e5546a601f80dd0165469e44c887ca34b1ae428751a38652029a8d0c2a90d0d467e3c49178a33b08744b9409b81c6026a8cdc573043a03028ccc1330f2a04d28cbc7c32101465611a857f203d464e06b858121463f7c80f519181ae463e02b8fed8b023fb2804c5812011463634680a723173e94272518990f2029a8c3c133026a1e541d5518581e206d44ab51838a020ce48c0c6a30e7904f609e82b8a2ff1b8c5ba517d8bee10340d3517b8a4a45c23dac5730f6945e61f287aaa2d30ca41759169214945de2808fa31ded04f61cc8137827a005c09b517586520bac8b9d0131a2a40128b8c02b05e2451c8679004a2df036c8138355214608cc1178fdf05f612ec1ca5133836a) (ReplayFast.packedGroup 6 0x4bb62f685e70aa64bb4127815902aa4bac1898028a5eb0c3c7d88c5d0c224bbe977854904f612e426080b3066d31767d88c5d061e17b42f385570a9e416c3e58321063e007c154835d049e056c84c87e725f218a42d7878725fa3b34430827b012214cc3858ea8a0b717b42f3855309721fac23584670c521e54245824f02b2055482d90989f63179c2f6830f1f9e155c00c8fb106421f2c25c87eb08d604c6314813124fb1e541d74fb180320c3c2f68fb1065e0d2c93e4fb19f6212e43f5829d0c524c042f493110b7a4bbe3c388609f630cdc7d892f5061e17b400c8c5d015a0ccc14e87cb108e212c80e92fd0e0e3aa27d8d2f5061e179c2f6801925de093c0ad8fcf0aae153c34492f921324c0c34093070d261cf419c834b062a4c2c19b90af008a02b414e8847260a18a438685990a263ec2985c4b90fd611943148131075d4c1e97c90990d02153c2ab873d0696062c980d301008e010c0735301853a12e426090ab066d4be63f387910c514bd61878c5d0aae153c39c92f90fce4bd297cc5570a9e1ce42f385ed1f9e18a442b878726024262977c48f0916407262ec5e70bda0c3c7e785570aa6153c3658c5d0c521fac3f387cb25de4bb412783c502b2055484c92eb05524c0c1a5802906420c2497c86cb260d250e7dd8942a60f14e40218530a5f31b2c2ab854f260e1eb414e88470e721a046074c5d861e1b2c97c8c5d26153d4e1b582c71ea54c4e2b480c0a623010402280e6a61718442f385ed10c221743d6880d077e093a62ed2f9061e17ac2f685e70aae154c25c84b109824a5c977824f02b2055484c92eb05520c840148c5d008e0cda62ec54f0bce17b4258824f04f6130425f86110bd23172981c6bb1d99323e290851b0a4e323a62ec6cb0f5a16f497e80411d9a0c2c29d930d18ba2ba297cc611061e17b42f3854f0ec216bc3c887871cc21f2c430827b097e12c4260824f078a056c0ac92f9205e4bf40ad83c50d963b34298830901324a2297cc6cb0a9e42bc184853b0a161b14944520f8a764a22730c4b910c1393601d84e296ab36b47308df11d762d546af430f861e18a472687910f0e0a5c2f685eb09724a5c26084b1097e17a42f38857241e1cdc80e902f0046007c15290af078e0c1c0af85d10d6a1414966cc0f1d51370e21281911b85303e9668c0ea41f0c3c3148e4d0f221e1c2d982970972130425f85570a9e1cf41ac920f215e0c1c38392f8a41f0c3c3148e4d0b660a5c25c84c1096212fc90752f98aae153c39e83392335483e2ab854f0e7a0ce414b85ed0bd64a5c14a85e90bce0cdc19092f90ba2039c950919a99d71dd4907486b8ef610dc1d087df10d6261a668c97112bd3316474897e98bb1bac36b8c5c996f334465b8cc501e233aa7d9c0371f66138a944d30d25114bfe01792f1809e01ca867c5570a9202e400c8320a11701942864e4d852e4c0c982830f0bda17ac25c9297096212fc14a85570a9e1cf419c835926164be4845832099df39346e94ceb99de331497f8ceaa1170a5c25c84c1096212fc14a854f066e42bc056908b1d9a3fd2845c55721321a1c183862921320f1c97891872116144c386919aa1171a242cc85ed0bce3ec4349919a9f63422c7d880f11b26366463b8d8709c2433c78852f18d1216642f685e701de03e48cd870d0d26144c845d08b1f6337646e98d2f09c23ec477b508b9c9a138447f89051de622649788ef71a7e349463981b7211539366c98e4d1cea4bfc6a2508b805a422a987c51d19414c3628d852719314c2e2f685eb09724a5c26085e90bce155c2a98fd90ba6057484c82a9064200a4983c0ad066d4c162ab854f10961ce2981c297097212fc2f685eb252e0c3c981909896ab08740db8b54a6074bac97e93018d5e1eb28cdc5ed0bce466c6f8874d1b81466e980930301e24c1498381b723364c263a68d38a60f1d3471153058e9a38f2981c74d1b0d2d565b18b55083e2d5a980cdad1d7639846af80f125ff06dc8cdd19b12af3bb44ab52fd8e6e215a187c2970aae153c3f388470e720c3c35d9098a5e71bcc7b9430f852e12fc25885570a9e211c39c873f061e028c25c84c10bda17ac94b87e725e64be497dc33706414be62a98023003e00640af82d498af35447518d9f233a378262ac5131ee63a1c27885151cd50c3e14b88510c220a5426087e70aae153c42387390e7e0d6425f830f18ae144c62a86cb1ee64b3637486ed0dbe306a62ac549259a46a462a8d0ca59b039c754870f0d5e4b3434f52f7a16e025a187c29710a2184425c84c10bda17ac94b87e70aae153c42387390e7e4bcc1ac84b1097e152418792f598aa3aa262bc30918ab1abc84c430f8d961b147b982a9078e0c8497a84f9061e46a419b430f8d9614dc1878c0f981e1b843758c5a981f303c36e8c0a980f1b2c29b830f18ae31543728c06a5eb005c00a815ea5e717a42f390990d761742978ce8f1bb2466c6a552ef8bda179c0ad824f0f964bb624792eba086426293fc5eb0bda15242a9854f06be49fc97587cb205e407400c9016a5d70a5c94b904ca5d3082432752e7839e4af4790cf210c114b96963851525c7246c480915aa5c30c8418e848906b20f1a96fc5dd0aca150a96ec87b10f2240c48d84e30b0e166432c86288c5f015428046298c52152431751f7835a47da961c8791de6))) (q (q (ReplayFast.packedGroup 6 0x1a346af44ef8abe07f405c44338baa48d42e9442d95e216145774421885a10cc2108c42861f0c3c20e8b7d08262e0220ec30f082e1074610435d809e44dc0394313984a1b74613430f96fe307c2148c2285eb32dc67842759d1205ee28a8e6c82e71f9c847414d83ea119a098ce6d015b3a2428c8ca280d318dc7cb404b82621fac3f380ad009617ac2f68557066e0c3c03440ad8bda155c2a7834b212d01a682d831c809704c43f387eb0096445c0988615225e42bc3f387eb0c2213bc034804b0bd2179c12880ad020a05cc0bd80451e6e3b3c09d828b04ea008c7d885eb0bda152440d87210bf240743a19099081e3b9435e8aeb0d021aec2368ca3029a4c3462a414d8a760c1c0a68ea9180e0c4c17a8c0b17ee30146048c1102961df431c8f9685eb0b1c17a82f309460d0c46888f88627313462586e51805053661a8c3717f6310461e8bff187e30ec61c83d30dca18e40a58926815b42bc09887eb009617ac2f680ad081e0f0c84440ad8262185489790af0fce13bc03480ad21321abc34086bb061614d496640ad8bce17b402581310fce4bac1af835d0c261854867831300d242bc3f584ef0bd2155c2a7909923421a240c58739108e0a640568ca3029a3ec41f6870d0a26154c0818029009a0d7c19c816106b216ca309c14f049d0d66018911d19d904c6277804b0bd215247e881311d9a0a2c79f85bd0a9204c47e8861300963b3414580b3002a179c7ae854f00d217b42f58e2316aa33e462e8019203a4bf42888973215e0d6418384ef0f2214cc9448ee38e1e3aa2766c06910c133e625c8ee296ab04b493e413180d23984025806912e617b42f58c5d10c2153c13b904d0962179c7e88f5d0c2613bc2f4902f06b24bf40988cf91fea420c76685bd0a661e443828f41181e2d52098c12d0f2a04c2771c33308d5388e02580691dc513be034804b1c4618442778ee387d22182277ce23227213bc00a8ee300d218444b985b10b5e184c7e7804b0bd617b42ab8187078a053c84c91a125fa4bac7f98c5d01ce12e414c51399c4616c42d786111f9e01a40258861097e061c187814c9dc7388c308861300d2012c7a4828b10c1388e7e88faf0096152430a87e71dc6388c8978047202e13e434c86810e860ce41ac835d2106466a3a1c5ed0aae153c9758ee50e8505362a98151029a00a2711c7e71dc63ebc2f685570a92153c89c8e2309f13b8e2ab8ee2a2731f9c2f585ed0aae153c00c905b212f4bac772873ea0b70d2c1ae8337081e0c82711c69905521a047114fcf809617a42f685490aa605e40bb804302063f3c27c84f300fa14bc01482a91fa21f9c34c4fd180d2012c314828310c13f3e2f685e9009605e40bb8103008605fc03486110b5e215c2a9880d061e42dc0144ced8a4600c4038496b806e029a35bc569017d02060278fd1017d01a602585570aa6153c1f88081061e33b40f7817902e61eb47e786290256048401486b712d601a435a8fb10e7925ae2ab896b078d1ade2ab854f0d6e0d6439e4fcf8aae153c421873f1f630d641ae83c69f5f07d47d3c7eb0c5133b6040804b07e217a42ab87ad19da07d43f586290b7a3b8e84c8c578d26315a676c08100960fc43d6830f0bd617b42a98ced03e642bc0c38f610786053c0a89099081e00a435790cf260a02b414c4ced87e21eb418785ed0aae153c67686f11c471cf439c834b1dca4bea676c5572132315e35791a0810317b42f3854f0fce1e1c31481f503de07cc0408ced0bb6343c65b8c5699f30d641ae8ef099db012c3f387870c520a0c14087a507e2155c2a7834b21fa217439e82d3101a3bc4186404b9c4633b41b3854f0bda012c0fa8081196e33e2711c04b03e6343a676c54f0aae17b402581f503de07cc04086150bce176c67684c106962174772831f064a343c67cc1ef0bda179c2ed8c5699df3bbc77985731f4d33b669b8cef19d922ae455891e99df32dc7168d83233a36fa62ecee5252e216a4b9c4c110c116ce6778d9301e2374a18bc03723150c3e154909882633e1c1d683e510c102061af9155003e425c80e404b810249fc04081310bd217b42a984b90fd60ccc14e82970c52035c0618209045e0c3c3ca85b30b5e1194081804b062e00a2187c7eb065e0ccc1af83252132343c314854f0bd2179c2e9886b15d616641878aeb19424c347d985390bda176c6488c7d1fca25cc63a430f8a9e17a42f385d310d60c3c7544aeb8aae153c55ac6af0e7921ae35d8510861f1b2c31485990bda176c29c930d1f6605647f2802b0e9a361c7d78dc082b31d34712413186be17b42ab854f063a0c7c00f82a901963b8c13d87cb0fd611ac3148795213102062f685e7061e3f3c04081590f9612e43f5846b0262416a0acc08118ba179c2f6830f1f9e155c40d85f906420c7c867802300320a9415483390696416c1849187075242643f387a510c209ec0ac8af7157a2ad45758af507a2042c435415982b232de194832d1c45056665b832719f1020662e85e70bda0c3c0ac808125da1f9c97786288103179c2f6830f18ba05647e78549003240741ac834b060e46a4040829d09720cda0accfcf0aa61f2c245843f062e0cbc127829d078a05640aa8307010200a262ec30f0bda179c2a98fb118ba4bd424583172272093a97cc15500514bd662e8fb1061e4bb43f392f50c51) (ReplayFast.packedGroup 6 0x10063968640844f03ec20084b503ae244c201832f0aae4ddc1908461063e089c00f801907460b52959c20925654eee25a834b07254ee63018bfaa76f0d2c8b850f5808205e487a4f9b9f361ce29dac6810dea3b4a959c0fb25654136894904d256d4ece26789808cab011c32a53b182ca044a9d7c52b21ad469e8d38112a75b014467652e3a5c649229d5c5630a3a416a200c1db080143ae9d5809321d602529d5c05b00b23bc47658098a5f70cbc1ff834706354b9e2ee92e6a06b010481a4f1780aa15bc97d8f16a7533e9487d53a787e21eaa9d2c0430a5e3c1a455d37f1156482a9d1c02706394e862bb8558a73f00fc19880df01614e760d1854f01914e6e19c8ffea17f013c85f5399823e00a29cbc5650cb6161a9bfc56526fd4e562ac903b89b240ea9c9c55f03f2011407d85ed20e204d431693918f1e445a905c1ad24154e3e0ef80fb24314e3606a9006a37b06b48de52238672488a793c71b1e4d430e38d90c28ad713442ee856b11c14e2e39e873b09261c6432388149e9f17cc7a753898ff61ce248fc6090aca3c7c48f4fcf81b63f3a9c3c57321a94e16021852b09e5492e2b4924b2491315647f89091de621d405f836d00e51f2e2af8c54833f067c3e55383821601d278ccf1909c94e068ad816ca6ff19842c352d38a324b4a4a0c2150ae619742ee8940a6fb15a492450c78bba431a352c51b0d494dee02b80d9200d4de683e840e8e8309dc602473b8e82154439d537781f606829bac15303094dce3db87d89b671ddc3db87d6999f333c6d953718c6e3f127e9c795025a3f4a9b7c2cb0e563b229b6c7710dca4dae1ed879ca6d30f74357536787b61bac3d15365828a05b27b3c8e91ecd4d8e30e8460a4d70f4c3758775107649aa9b0cfbb1fad3cc63c38f30a6bf1dbc375879ca6bb1dec1d0535b91f61f5a9acc3df26af1e3c1d54f0d90a20fac78653558c3a19ea0ffc12503fd3be63ba8ef8a6a71ecc4005351906e12929a7c91512dd230646082c0a69b19bc14b534b8fd618aa9a4c7b910014766015804f23b201ca9a3c3e11ed906563c48194a68b1214263534387ca0eb20cac3e50f59050e0a18194a68315bc8aa533f88b618b20cac141032a14f405e4f878f2a04bc7c3533ba6764cf66db81bd1c114cee0d781c91bb5382e7058d33041e353a705c21d041a382a99cc1b919a94cde26b84d918054cd64d880289f830fac4258fc0a66708a40ec8fb5016600742a280c8a5b7123c049809525b641ac0be82cf078d4cc604a92db21253cb63c38f2c846f203c11b8652a5f73e8c3524941a5f618fa446c88d12814cbe1f683c6a65b115426440a9839202a2958c35f2561064e10681af0182221443c88a9014a000c0c95259807e037492c532b866613ba994c1e70171468e01a91a2a64f1fb43b550038bda07a48015325878e0d5c1ff831aa567100c0d0419581e605040ca491383c24aca348c9130d2148d63f59234a64718ac31385590fda1f942d5903a95d715cc575503989ae40e2812ce7f041208748128e74a6430ccc05b531f866602e298ec7e10ed54c6e1e28306a6330f8c1d4531780ba025298ac40906354c4602a86a4a61b015c889826d018d4c2e2a58320a0d341a430553078aaa00a2879c33121e5014e0298211017944de89b8070a60b08240b08296a60746642db8134a603082424a8268a5fb007c34d850ca36b00bc8da46c78d821b1c3b2904320be0f042f9840ea5f7250444680bca5eb0c6c01181a68537058432c829aa5df151405a52ed8352008c18d52eb80a2147c79491410d494b3602b82ff05f23f7c063500b896a402a944c1f1066a02c293fc55f03ce42b293ec0ff044e068a93ac3e1075149c6199925983e202c291ec0631e5548d60f684b908d5487607c81750271484e2b19274a37f010c27b51a588ee239a8cdc47f1005462e10a835ca187160486151838062246c48c891d1202242c439923d09c945c6201831ea12f15bc84b515580aa3bcc4859183017d43ce06a834921e602d400a80191ffa032a879c3490a8a152c879921ca293178c0d98194a27300c429184e2a25300dc271511d8a5e435a86ac5dd11c63bcc32e91bb042a0134909509792163bcc02a92d3017a170c974508f809e0acc80250898a4a013c8b8505b80a21402826c1ab21a940be0ad85d29fe7182c8a489389fa3058414e4fcf846a265a790cfad0149169e79080a88b47169c3aa85a29f8b052c7754ef987a21e7a766c0672349388e03291be99f31e2465bc3e5075531762ae84f298ab079c9384c4d81120fb40c04c4b8a2a3a4a621c1cd03823802620c28b0116060a61fc523009e15a443b887b1de621cc05f80bd00e633b40a0847b058e0f6477c4bab976a2f042098baa987b011c27c4c3b809e15a461cd25900e130de2c485a4923f247c2c34c3587060c72613cfc50149308e6038e6c9843013c2b490db110633b260fc1af256d3046031857b0a1530262bc9128980f148c6514c0587d2131a601c1530ba92ffe1e183bb0311244e3d0891312dd2fee291858697ef0e242644b818cc24a7a5bfc55b008613e25bec56f25a52cee2b485869647002c15c4aeb843a436a4b9c1cd014923e619680aa902f156c27847438fce3aba35ecac5158e137c56546bb96462cbc26f8b3a8d5f1dcc3cf46118c8e124c40b45b39a8a)) (q (ReplayFast.packedGroup 6 0x1cdc383413d827a343c31184dd115a00fc61148ad81a613742898c23130609d239ad423115a44ea311c13d1a1e40447188623002a4e04a074623a81e463c318933300d6034c26e85812546428ca14865b272e246c3118de1126a240474494232272018c8c08d9f0b321cd2a14d0171d391cd67ec81eb0e69463ea07918f1d45509e0f580b0926f456c49b9422a84b170c10493bca73b005400b80d3045207649ce54238bc6167c0dc8608a02304f48088d0ea7bb175432b5011a022503c7185395a15e3a72808d01119454e060698feca31f034c1af93d0a023034c8c74c37a1264f72492c931114a4e0239ad08302690d8e02883628c4724744398f1086c700c41b180728c2b30dc4928fdc86c74aec28093ad028a40421b0c36106c6160411780c51fea412c14e885f02e6188c3f086150e6a4e52a10c8471ec5507e11490a8a83b11ac18a8464a8373f4c1d6878f0c5150663f58860a8270b3c18453d789061312824c1b102ca0e74824533f8cb21f2a780c4cf1216485c470459d8b3a166c7804c07925e171a09ed413180e04f4687532586721cea93dc6651c5504f609e8e30a303142c28886b50a75413e4478bfaa08f167c70450398a761432477c0fb049104f67078ca3027a23ba808ceeb1ef63f72477c8ef127f4dfc49f8ea29bcf1d3c99f8eae91df246c48e8921120221cc45e91390b320bac03a816102ca24fc75186611b3e011482388ee927f1d243a78eaf267e3ab2477ce55008a0ccc0fb80b9026e04d480883a3004603e499244998b020d7c49f93d7019d0c467ec813b026a0f8c188413d994604f424c855f26fe1d242bd8ea320723ab224cc49911de166489c890910ea3c4474448efa6fe3a8c2f38de7209e2fea24cc74902ca5064438886f11de240448591390b323ab49bf858109323a3c1af871b0ac6460482d44998e9e157c2f3941b1bce39545fd849903860e74193865924f610eaa0dc5e70abe07f431687eb1d5d04f6018891b123a22fc480887322721664a0d82eb00ea01cc0b0800b1b3e49940fc83250279506e48e887302ca50661758074a09f157c32c862703f2367a823c4991d3a413c0e581df01f6411c135504f9bc23a8c330904e820f041c4314925924a254aa0bc91d26fd505624284550985504e7188d0f2562503aa08d2491d39503e3a48eaca81b456c74e540b807a4572a04c7451c89501e0fb80b0a80b01040ba80f90269500e0f081a6a80324bc77553ff82ea03e40af419d819615342a8857f00520c8c063815582aa0672827c20f209d4ff63a68ea8a7f71d243a68ec2a7f319847f852378a5a259c91b850ca09f06c4827539386c63f9a810cfd90051030e2f180c2980f301c26e82750a2615ec8108d0ea67f202c49f5071a0e2077c2af85ed24ca4cfc9c953f7801e046a061c1b30c11007600e855f03ce1fe406180b2a653157c99440ff81fe06a2867c5ed0c5918fe10785e50c7d40ce199840303ca4b04867903301714fd607d81df02694fce2f681a4a7bf02849ef514d8be6453296dc1e90c51476e2908c4aa0ab1214261419d89160674124502180ae034401f902125b641526dcc521195d359e2f691da8ccf199c24d82689147228c6b381c1039e36e26b3c8a31ace35ba90fc207229a081202fc05f243d4fc62f181bd0c1537f626b8535135535f603090869af335f40e981cf1af135f66fe81cd1af93e960558fa509c508ce06d83510466031a97cd2f90131229e8ad88a722754fbe06d929106a20d3497c852d27bb3bc404c4397872e4f7414e53ed896a130472c53eb82f242129d4d3a922b54f3697c80d925220d442bd92cd23c14be606c929106a2265c2bd805705fe4be4043850d0a16056c77352f985fe0c0c06c929106a20d344cb857b09ae4dec02b8983279a144434d92f8a7d314c404a53e78392452a9f2c56d25754f8e9e2937ea7c315949efc5e511c14f760b082e100e948862bf805701b248829edc5e5041e065a783c05701b2010478353d98c16183c29e84df0b0d4f5e10487fb0c814f562f68912a7a7035c81a53d18afe08d4066514d81f606a27efcfdf22994f3e48e9396a79b056c1e3534587be4d129e5c86310dd4be602b8ecb010e4be29afc78b0d394b360ba90849f973f2c9cb50eb81c643aa78cc03d1e3149ae06b92cc9ea70f4c7a9526987ae49a289ac1b3226946ce8d98fe4833302840cc518b86ee49aa210c57323151076210841ca58f158c96343598a460d628cec5e52339490e01592429f1b0f747c6511ba23630f24b2c57d12c94b4e2b792d2846f19c411b530f905e4d7a4b9c03b12e54b1628d930e8a7f00b429f518980824b12025c6730095147e28f9188a5270f7c9495163807a458a8a3c02f228d459e26791668e8312143a0536f8d9a4dba90ec04124394cce0699332a5130384944462f8ade18ba9a4c479269121ae2bc886a98af1c7462b4faf8ce63eba889c0d122254b5e2af92d6a553054c95452a38b024a8a86cc58121b143c611690f0a1cf06e48734fdd8da23f72932c55f24c93e1e2288f86a6b3114c9ac4c5d808e317261ec55d1879468638e91a096ab0f8c5aa4fd58f1e3f527d4c1531f511ea63c287a8a793038c25a8396a78f218c4378072a78b3f2c27253c38a5a1b248cf8706a78317b40ee862a845708ac80153bf89060d929dec5dd0c7d) (ReplayFast.packedGroup 6 0x159c5fd4231806e139405180e5062e08c4481891d121221d447f832520961ff6481891d167619642b481ed096a242443a88ff1de600dc3fe838f22e20b849788ca7037a3202825c3250b572cec32c856903da12d477980370ffa0e3c17092f1209632d47d787eb02e621742d5846710c23da437f86f92341412e59d86590e8e197c6598cad232615f42f3909719351ff619c8345068e03041049083052d08c618b80a301ca00dc272890910ea241c461832518e6518411882e100e642940058d4b057e464c1cc8d63246a162e3a38d64846307b425a9439071e358c1a283470e8e420c6b286730fd60a5c42e8467209608c48a84147828e35442c58325006e029443c891b16760acc32c91d9190a07b425a92db15760e4c1a382fa8b17051c6a881ab006e133c04e82af0566162c642856927960d749598dbc8b170acc15784b5006e133c2b4858b28ca1ff4457c22719011ff60d5804f06ba01cc104887305322474a19458b8ad2041401b809d0bf203dc6514147814603940a38d51115e0c9415982af0a9e15142b08105006e133c113858b277251946f58c811be6464c2be8c3f1bb237bc8b293968b1707b425a8105006e02742fc87fd01ee32cc1a590a720ee008c00c82a5055210141ff9083211903de267804f01ee01cc43889010026162c27147fd83da00dc267809d228232043fe85870e8e19649a58cb48ffb246c48c88791202238c82686590ce619bc65a87fd195945060f693cb06ba517c10492351f5e19cc0968296828f051c457cd510566476465144479de63ffa0a3d435088e028c072822728c200dc267809d0ad20abc1599465028e3202223c325014603940f684b5006e133c04e822722820abc1598569028e32cc8c9871b0696429c64d9077054a0aa48aa83ff11fe420c2718599088d051e02793cb00e637cc43791930e3645546ec40f7809e01cc438801306ba4f2c0a381d501ee22baa31c86f214945066b18c7323263c9c1598d4b0d4642942b1914120b550d605180e5286a518c11393b98aea00dc26782af056651946f58c81009e01cc43a890912424ee42715465813a06f49e58ca6a8c7028c07294619aae089c0de8d2ea86b028c07284b503da1a241928037099e02749ea8d510aea0abc159946111fe3bcc3a39463246a3ebc33987eb02e616ac096885d08ce0a5c7b48209286a0d7490d8c9aa8c715d4a2f93cb1969518604e84cf006e15d49ea84e30b323ebca2f93cb1945517e3a38df48ffb15d42f2821d0ff94f2e027835d00e6063c9e54447826e0e9c84c844708ce18b4202854b0ed6517c18e4447826e0e9c3f284470ed60c6ca2fc0fd003204d2a2ec215243547360208095239a0262a2dc04109ae0174048802902ea05f48e553719e723012992c6a326493dee3178b7d24363bdc1658ec91ef64dc2a2cc3c7069e0e54a2bc4870e7d51563f0885c86a733e4383434f869e0d4a0bfc1fb02fd514e2bf823d019151461a384a70719513e104833901810d4e1a983c69f873f0c96c544d9dee1cac317544b828a3e5aa24c80b2055511e0538879123621dc77985691a2a436ca22c25b167540ae1a5902aa2e3244c2ab9170a8870d247f35441896e467aa1fc84f233d50f625b838ea7a315a448d8919123a21e4779887321ca436c12991aea5f309dc88152918982440a743c0570466036c94892f9069a3bc264cc0db06924f4228bce87287a145c64c543d99423a1e29285191d0d46661979198a8771ad4604908b0e723e6c2e98767102950e61a5832f071d50de19790a68a1f017428754358d6246828ccc345071944de0279136a11b46648468134844f244c2a98226a867196459d5401a802254aa18c32f071907be0f790b0a85705e404d500b82c2402a68ad0131a2a46baa14c6b90e0d4ffe11681db0806411296dd2db053948be1a5922ea5b7053c14c4397864a06ac1cb40678af21ad4033908b25b60bea9e9c20905314c5e2969316a45f0cbc1c94f2b8b3248ba033c5790d6a3cac386908b00ce1e9c1e392db86a6203439d523d8e1e1c34340869ea43b082414b51938af21ad4793518185b20b528b5c0630a153e9601b86250c5616640d58fa4a0f317b40f4862aa03f0c8c821907881af035c718493f836a02921b0c68d062d08d69ff85d10ec6163ca02921d03da0eaa0bfc5450a9e15fc86594290c5904f63f592da81af04f426e893f01ae144c13a8c2300c615ec8ca901f27a60ca475182090452367c86e8de081af50ac49f813d281e00dc8d1832910fe21ec43c8fb3118621cc48d85990e9e3abc11a8ea30aca4e5c7e48e9d0cb2035c65182eb00ea40140b0800b05720e6408791811b3d035e2c0805701ae464c80f80cb02fe1e9c1b04235a32a08d44b28ca30d6a45ac744493f927e144ca1588ef247a503a49fc13d0652383c09e8037014e21e448d893e9bcf379c751542b827a0ca4a15813d006e029c43d8903285f50b427241e383c6406aa16c68d1d5150ae2908ea8a8531fac33c539d837606bc7004fa783f63e9a477c4dd04e903e607c88eea3a714648524107820e01c2790c1af1e4206bc8e953818f161a7a4a1c9890ffd200640089430cd5459648d916512394cce366886f12164eaa8c7c1f50c5146060f781368e3f1c7c18e501187be0f1a78cc68d1e31260e75d86611f9122b69ce93328c47)))) (q (q (q (ReplayFast.packedGroup 6 0x2c1cb83608977310c6c081c71b19002e02686cb001650b418b400b9aa2002c09e804d0356367c0e681b522ce038c19287ed1cba3724a0587450bda15d4731927d095a12ec8e590a68fdb038c3658037096a50bc2bac8ff12063bcc48e904b06720e4a1cbcd9f0382383a0f6c575226d002e09e804d001607b4844836118ee070464241ed83da0d8425a9089064a31dc3f6839680171b2c01b84dd1a4a31cc2d982f1281645ec18b89071212002c461887527060afa2d5c347262914b61068f2f22910a6e14d81c703a6385214dce010392397209ec13d021109861968e00827b01346a8813d2816240c48e890911021a3418b82610d961d1459d874b053614b495c92d9272e36f469f8e168a5b06ac19290b11c290a6e32c85ab064a387470f834b1f4e12dc3f5838f1ea22182130d0890d1a321472f8316827b04f408441eda1120cb4646413d9aa2013401b813d01c605e40f6865922ba240c48e8b3a827b01341b08d51009a04f40de9089115d04f66a8804d027a4224653413d809a354419290892816241c461868d096a00dc3a28cb30e96429ca1c8cb5053e0b8491a8399057d04568ad89051e3e22642cf88a701e2508c104829b022901360268ea881ef158c94f404d809a03dc6a882611b3e04f418180370ad2029c7e4916510f6196448184e50d12383c33486611d123a8c757852d00ba15dc38787090a161e9435886b90b9e172c3b58f39100e21743f0940c827b01346cf916702123a7402680f71aa215a41928261060600dc267904d130202942cc887710f23bcc48d8b3b0cb2383c3348eaf287a04f419c8de1041a0302826cd511b3e15a419281ab038206d46de904d20b223fa826c5ed064a423c43b891916761964960904ca11f15a419290599de617b4801944f187f100c97a4261809a03dc6a88d9f04c24ea40718303006e029c7d9916510f63a742cc8e8912064a8429684e51d5a2ba43448747056a1c3c7578b050f4a3ebc1d84261864a0c0c9e48109865a395207bcca3009a03dc6a8804f1b3e45b470740f781ee35441288ca3006e029c7d9887b120613944398877099e027402792f1187e0ab408340f7809a354407b83970212098418b4109821212d482c9167039a397282ccd8d03a636921cbcc7722ce329a084c1ab006e133c04e804f072e13942719059021a04248d78871055e004a82ccda50c06423c4478b3a81ef03dc01b90591b3e073472a40f781ee00dc82cc0a510f621cc18b908f19450e5e02788ff1212240c7798875123a0e5a07bc325096a03dc63b87ed829a06d464040f7864a12d407b81b5029a378207bc569064a12d401b809d029a03dc6ba414d8bda07d4201814d034e1f943f68023020241641904f0199f204e25d3c42b174d356e45f82b883db07b425a829c86c7158c9d583630e463c0244ec5570c5907be2b38d5a809b013444e8d511d5200dc0538fb310f207bc48d915122aa3a248b2c037014e21ec48184e510f2246c43b890b1de63ecc6fd8b3aa2ab14b4a158e0e83df0c0c2cc81ef1c1e00dc053887b120613943be868910f2246c43b890b1de617e4082856916764dfc02986590cd23e5c5be8e8906060104296805d0e1e1c2404b89670d621ae47518eaf02ea0f1c2bb880f1e721e94285885d0b964c720f7c04101c607ba44ecd51009a328c08280372026511c61f45a58b4a22740b6508d8ad23ffa0c7c7d30c1d0136196804c81ef013c26780f709ca23fc4848ef310ea02f4978818f0556219a07bc2b3055e4f2a026c0f71aa2013472a8037211a06ac0fd80a510f2246c8a8c56928214506296850aa11b15a41928037211a42c4052887912365042858c041035e07246f580fb122645c4201917d2312155c2fa8347068a0c841e382a902ea48ea846c569006e16ac052887925ba246c3f58b3b0cd23aba2d5d3d5035e3782026cd5101ee01342d58e529bf751347bd4d3f8be6244a2d5c041064a00dc70c81ed01c605e425a93c9053a196459d891b1202138c2cc9405026a3b2c01192fa809b0c9418185ab0ad237ec020803701c605e41c880910672013405f888510f2240405284e30356166485845ab86060c949e48e0e81ef03dc84680a304a2039469f85ab19194236051825101ca354401b84cf0b56397c052898110f2166448d937d1676329c32c86691f4e32d272fc1af039232049ea8ca68b5715a4192803727a22cec2d584e5028e098615991d8828f095c130913681ef051c07b8e008b5723fc4848ef310ea420a07bc1471a7615a4192803706ce323402780f709ca0d6447f89091de621d47ff80bd25e20ce4163847b02820b841778891071e233c9f68747068503de2b48105006e133c04e82af0566476497893cb01ee21cc6e4891d1e9e4e5c72f42318cb2161a0a3c5ab028e137470c8d5f031608c429d8b248b57051c01b80a301ca07b425a8d5f0462139447f890912063bcc43a891d195e013c1cbd1af0ad22cec05e81610cb24872118c037099e02746578569055e0acc8ec8227279637c20a3c147046216ac1cb5083a5e2488c7ff504b8ad22cec060865927a516ae01b84e5121221d447f8ef3064a16ac64287fd809e4bc42b49223017d16ae01b84e512062474484887511fe0c942d587fd062d0e5e01b84e51212220443a8903123a34d463984b521ca48bc1cb8d630cb2) (ReplayFast.packedGroup 6 0x247443c887321ca01c40d781611f7237826e6c7470b0e3abc32c8fa69b930d246c7426d84da246c43c90e5038e3952136c56d0a3a4dfc2c38e551d46196484c81c70afe189487287bf10ee09b43b54b3d967a39b26c8c4fb00be48526c7c04903f63f942d890e30ab61a4c34a870121320e3c31684530fca35ce07e813a99fb153c3164b3da1e62cf4687426d81fa09b267dc0451b9132360188519014e21e49094c4b8b32317257fd0f315fd310e1f1941a987f0b843834c27896e506259ec561013a145401e84d100a2490490988791202029c8a2913909ca21bc439868f055e242c48e886327ca4dfc0a4c1491f2d2bfe2b88e0f1a1e14749208d9e924742642ad866d0c4a21742d488070ed5241e33082348ae3017c65142ff8a3a4902136c5971216170c9f24233805e03620bfc0fb2805036617892ea810f17b40f48c3e80bf017c0bf80d926f6021c9678e8a810f021c06c937b21a2399a02fc17f00be0bfa117c1df1e91017e117805f02fe4dec752826d01b2015c72e822f26f613ec02f892304664e940bf80351c22378c7558661035e146c613426d9cba09b4117c22f02fe0bfe9bd90f31a2108be72e80d900ae4e94117817f05fe4dec785857f1d7d0bfe0bf937b1b5e05fc72e82ff02fe4dec70e42ff81b2015c9d2937b1fc621e448d937f0a363aaa0bfd0f302fd0a4e7a480410126049c62e426d80ae135459e417f920e08cc0bf42358bca083c0d7809d0ae23c84052801110ee238c9f087250c8108ce02f8041279a015c06c823327d60a4c76582ff22c208d20bfc90700be036402b826d274a05fc3a28ea082ff09b40bf874501b2015c9d28d0c80bf03642bf805f24420eec8f0417f84da036402b93a5120e05fc47cc7451c1905fe02b80d906924e949bd8041033a1a6c011817f1e150d4601a88f882ff18c40bf86750cc20d443958afe82ff3f940bf851323d206ac9bf891b10f200d4052417f8b6205fa59ec04101f600a402b80d906920a948f343518cc22cf2136ccfd120e015c06c8349018e01040ce82a518863c2c2bf855106a2122c18f83250e8a00d41364c4381b24792136c0871886312c181826c989739cc7024c43810e144c7838e6a86a3036402b8351019615fc0638041279a4ad4124853106064b321a8c041279a015c06c834d06a2310c1818ecb0a62312a483c05701b2241c1198cfb007e3234797809099f7241c8ca8e63010e015c06c8d7321a60d2411785311cca031c9358d8f19f63804104822921ba37326b9c9071cc6036427d8349045e49ac2988e5f013108be06c92cf0086135402b823326f60d24063926b045e08a40488ef1054a00a416f81030ed21b02483d0f3120e398c7d249078e8a364406c80571cc60c941a480cb0afe031c01a8fc30086241c83582ff05f2144c84d8e0d1ba23f8c05281af1ae53f0e0438e789b23398c6c88fa58e8a34326c8ce631b220d243a2804300ae036406380cb0afe00d483585131c1a39ce0538dd190f2246c9bf8ea09b23398c0438d910e8a34026c8ce6306921d1402b80d9018e0824065857f010e36447028e7303823f8c33090dd10fa374445d823b047209a47659206920f0244483838c9ea3287c15a8a2a9e5f3bc41a6930c9e3300e40e1839d02253a1e0a985d699fb021c67e4e5f80ae08cc778834d1cbd398e06c8057274a39760438e6c91830e7416040ab839a0e7446080aa9b930cd4a034c8d85f20bfc01f8057046603649358fdf06f24bba043d0f3010d26062bf805e810f021c68748ef8cca196c6724361a632026213cccf70362339a136c05701b20d4472e80c6821306d46e24087810e042406c93eb279a137474389808213021c4c084dd1cc603640848087096a0c0c1a49430821323bc136810906c109b6043898109ba398c043830300ae137406c8dc90122015c06c8f0b0692031c948827904da323486587670ebe16f26e4c0191e320c946e44f19810e005ca0f801900ae08cc47784dd01b23c2c1a485450a9e15440638323081e1d9c3af87c30b7a3e94139862c9d0f0c0c2984e63a1a614c272fc05701b2031c13b83949ad735ac0dd81d31add310e96691e2970306bc0e08d749307411c6bd45619f864b1a043c8ef00ae03649bd8f0b069215442bf80c7010e0c946e4831f054a0fd42b082ff06062e0401b89830d1a1d149f18ebe93073aec84d937f130637c25c0ce190e8a38724c1c91b035e22a49ed4561864a0e42043cf0b0692015c06c857f0ac226044778b8105c20c0c043819d053e3c644c18e1897033c2c2bf85510ac203648688349006e015c62190850122006469f84bb015621e448d8e0f1d462e047444c4381b2260402b8349018e02140a7819d054a310c0be83c71cbb12141ca4e01864a015c06c80950032372678583491ff936363018d9a989705d4049498181b2260447784dd031650b459249818692260406c83030132015c97c80c693030d2406c830301323c1c4c048ef8a42036447790d118951f963f293269a7f0cbc18e4c8d8a9e151486590230c5523be06c85130606026478388ef18870d244c0c05701b2031c1ca8907829e0fa40c248ef8a42241c9f788ee920f144c7438c4a915f441427247eda73a37240e38dbc8aeb013c8d64397a462069a1b0cd9f27523a72005c04d001600dc8c6413d8b3e3a72005c13d009a)) (q (ReplayFast.packedGroup 6 0x49a690d924f01ed494648d80f6a28700ac8a1862ea48745f48624c1f835e33bc43b8c1ea30b03742994eed80aa488a575d1851dda2baa920c05106bd48ee84b92398aae4d028f0c87712163bcc8f08dfaa46f17dc2fa90c4a2af4bc44388901228d331641b8419093a23ec6d947df998a0fe23edc3e126ad1d4e3ed87530fbd1a861e982c90d4112962489156894312941d984a0a46b0a4426145518a9e15443e6424b8eea092c6755231893a3e44675522f80ba14ac021913f012a3d749da850ea4474dfc92791baa11f010c847505789a2014428e93c69e1f00bc1758f0e9cbb010c295805d012d362e0e481c11b1530c61079056905320a46184baf883e39721eac3d5175d24fe019893e9b730344986426184c236e2136c25104d94886197945084e309c4a0a521f84a24fe290ec5272485446e0ef911aa3d319bc8f44f0781ba3c1a902c0fb240911e623c8ffca3af17bc8eb401d802a007289dc71b227516561ed930e82af055c2ca521383f64c8a7f4ce231fd14036050900ca30714948c1520d8ac2484a903c55724191f163e28558a1ab43544a088772501265e11480db132d47fe07193a4a3d3179c94d51e79de6242c7bd4bfb8ad2013c9288bfaa3cb03840f58045221d45de31b8e50a27b0154405857d0e7e1ce419c86a322ed4426405913d0afa44228f1c573013e3bcc470800d2375461e8969186a0af482c33081ad02ca415a8a6c05d246d08fe11f84092299478643b887b1216240c31786cd09c9459628a9164a23f4ebc8df8545223d459e48d9167123132367dc8c8ca397035406b500785d64bfa033c52900cd3bf60178efd25e103362c080cc9873401c851926c86bf158c28e8c38833f1da43b085ba819b3fb438d835f003e00842ac80cd033e4072845d08b1eb544ee19793b6822b00ec08a512d802e44b2791c1cf1e4643ea628c4410641184e2478612986320744138c50985f11d49344c258d1a347a36ccc2f184a1b646184889838a2222838c5b120e124e610e913b1dda486a000d3e7039247ec49c80011102496a899c3330ca936d62fb8db4a11f4ebc295805d2472423a7d6c03322663eb449f50ab81a642aa45cc1c111723f8a8d0c0d124fd24ce10a865b0bba182449989391de622f4060836f04d1464e0ec91a8820f00b4083518d81ae039a8c4c57d0e7945ee90f9044a2d717cc26b93a0a2cf22a4779852ca2c315dc02e850d276a02528acc885121a51328aac71d0d3145460fe9320a29307dc79e50a9845a42a2892c01509e543762be9448a1633174833d0672045423e9d79125270942260de90e4a10b0b5c34286c4a107083490d505983d64162835c05f0099416606e8f4891631e1c8ff41d58742075445888daa09b1bac675504b85ae00a2823c3eb0f0a21543d55043851e3014264848317fe022c1c84baf84b2127a20ec28f07d24dd2187c30f083a2ebc5d1841517492ebe213841b175d05460a781510191334e67a8cc70372334a820c65f0cb63a7a753cea70cc63a627d5c3c5077a061a479c5e7227a3eac479502389aa156c94150218196123c0644ffd8f720fda7efc1eb23513f0e0de80a4828f00ac28e8147064a511a7dcc51d0ac6497a7d3c0e125ad3e96198928495cf1e1c3d54ae395ce0dbc5714f8b890e12043e64f2f80c615ec2864f218aba3cfa78dc57d20813c2e02f80d69e0f15740ec90ac9d57149c78d4ea58cb64b9a739c08300f600a2733c515062d3996332803b25c6167c29e92ca9cc7179c3164b1f8ac64b92587c51d23592c0e5818b0f083e2c7a72fc91b2586246211ac5150015051e051856900d600ac28e80e527a208d42c3814721c9230601c88c092570cd4101463f8abe47b211ac02b0ad221dc43d8ef310e6420a07ac879120221d48a240f38bca083c3308565005608d479081af002203d407990e510ee21f443c8eef11c64f7c45d891b27b618fc32087bb04d24dfc237882d0ffe14744c7892b0b912f0e5e1841f175d39763bd93729c3f04d41f1813a84c3148c1304db99b7232426e8c0630af6135c6e84e018782410c3614dd1a2d64bf48104b3d8b9e172c35886b91679373645b82669b6b03ec20394029b231914a214d8f9ff2320e430885d0f4e203c1e34b3d9e7219b40b9c1730ed6201ca2a4aff8f261daa319c3bb22b109862938e6a810f0d241978086846343cc02f826d190609b447c823104da2bfc082856d09a22cf404e858d064a18cc13083491c2a45c499e8dbd21ca178c6c84633864a0d246c78260846309b457f856d09a208c43198dcd064a33a404e834922e237447018db50bc606f48728d919b2221da6e8c325069245c428e8e151b7a4cf495c831710f60acc43991d29b9b04142c68ce89b23242c470872327552cf61368ce084631474028826d15fe04143198ce9005616341928e07069208c4484887500e61d1c170943d1c3d08c6082858d005614742b6913909ca166415991d30e8e21cc70f891d04623e9a319c26d15fe041467482610b1b00ac04e851d00a215b42688f8b014e21dc43d8879121621cc48d93ab27ca01c42c38723028a0f64470816d0b1a18cc44d8f650b8d09b62b890f315fe15b428e8b3d1a1e497c3a2826d1b223a6a136c56d1a1e147492f8e9d0ada343c0158aff167a012426a851d00a216c4871855b0d261a541368dcd1236) (ReplayFast.packedGroup 6 0x2dac1c48abb158e1af45668acf0b2a3e642d14b6b8e1e2daa737c629051e09e438783030311394e31d8fc49a033cdc1c4926484c3445c3c98fd3263204a427b8125023e1e243c7830d033a0984145838b07120e0c3878b6b1bd2069c2ab831e96d72dac6808c1d1ca934066808cb1170934061598b6d1963137c73c4b6b96d62f1c1598b8284c3445c3c98fd3263204a427b81250f120c340ce8cb1095a09dc96493771c9634041308ac49c970bec3874d019d36377c0df8e529963340498c8125023e04a488b87930f121e3c186819d1fa60f8c65884af1bfe0622702c5450a1932c627b8c051c0a0e143878331180a121c24a816118b2386c73e920f1961381624384f701623812680d1170f263f4c98c812909ee04943c4819d1a021c3c1c282fb0162121c2578e0598b21af475a4d01a6320494094910f061a0a3c32c91170f263f4c98c812909ee12540b0927f1cde392c6808e0503a641941a8527f861a0a3c88b87931fa64c64092811f033a0f8c0c4920f80be3d349bb82790d7937fe76591cc966f2d0c59b863b15b5371e3d58dbb9e1a215431442799b7609e466d4dbb9bfe371c0e38dba9bff06ec0d78dfe9d6b1fd47408e5b1caa1f4c7384e5b97e220945fa4e1b9c2620d440f8be49c272fc441c8be29bd337a46ff8dc70366396a6f4cde91b7606fc7094cb19c363ad46588d210cca4b2a6f4c1cb036237a26bec54f1af93d362428c5a9c9301f46194e038c5a19ea2cbc5970f9a1daa686c487202131ae24182db2021316e1cb824498b312142569377199d30ce147818897df14ac0c44b5d81163b6a185c6890dba0c2a593c3e30309237666e81b119d11b7e36f88dd198206fc66548dd836e237236fc1cd1ad51b665b586e51791040e1d6876302050c4e0bc853a861b0f8c1d5876119f248ac365819d16ba40442438313064a0c3460690770d851b5640e8e58861b0f8c1d5876119f248ac365838b061a2fbc04786d90dbe1b543748c6a8dbf316c3698c588db31b3436f8b268627121c1f183ab0ec233e491586cb1a1a0e14186808f06262fbc36c86cd0dc630ca5f7ced317de1b12686c48707c60eac3b08cf924561b2c60686c50d862fbe2bc902a96bb0f8c98c811f025233e4915819d16ba461c60d8c0c8da32fbc3688b7499ff2ed45dc882717790e5e1cb81a0983b2fac5db84231711306e16b92e696bb009c2aa8b5d17b70dfc1914b5d981a0b6c2aa86c7804e0c8a185ca190dc22a8a0cec3e309024c6491583ab19f204a4092875f20224a5c1528bdb16ba1b2c18583451836153401085470aa615547a6831d0e8209dc1c48385033a0b7c1268f1b0d8d306e152811f025247848c382dd181b49fc60e8c1b18d50c2e365931907c62f6c0928cf924563f4c261827702f23d3418585530a92478487c82dd241d2d76240931907c60eac808875f054a2f6c94b8125023e04a45ae84c3051609dc7da8f4d0aa6155c8f082d9066e0c725edc3e309ae388c8f04b5d89020f8c1d590110ebe0a941a28367058a4a5c98c812526b233e49158fd31a1a3d3c80d85f3031201ac17c90b7273e478426a85470aaa2d745ed862d063a0e248e68513181a181c9728a86981b303467f8e49038e380a96bc6070c0a2a12686d011054a0d14092811f02520584975828b04ee4b247da8f4d25ae154c2a4855723c2461c87c831d05ba0c9438385071942343460c800b1a854bae09283e3031242dc02f91e1049a154c7a652e785ba47820cec2a500c2067260cc02b1a2930360058d189817181c3028b2e8ddb303460586d70dda3162605cc0d18161b5460c4c0d8d9a1b8436f8c0ca5cb1dbc4b1899e97b72a2450d8aaf0ee6258a5aec9d113be27ac4f4877912c52d6e8f085531e9a376a1a6c34d16b62f6431d8be496b718e431b8bda869b2d745ad863516c9031e030834d018d4b8e08f81291fa6478499a89ad1336393e3018e4ea5bb4b645648601158d4b665678b330c062d0296bc061018d4b3e28285d4a5730f6c493522f970e2e343008b849f570f8c1e38ecb1f560b4416691e182524e628c3c2d1257131361f68c4d01124c6a625c51318953c860698f20a25b491c5be509d837a47827d6c5e51f59373604c912d213a461a677c20d19de37328b0d161245d462638d9188880308542ee85690cca221449e840101814b362e7823f229946ee07c91b2a1ab15cc86a4ef59dea46ea492c72320b50d7e2b180310a32014407b835f1236246448e8901121621cc27192bb00e6166c0a283d9124a171a794c6d71e514b2e92e81c920c9408600c912a82a3160402b90a3012602548108151265d4b0e2b488ff12063bcc485891d24364b065be86370b0d138630084e0a0ef0d2c83b52b9859a00a27b0c6170b7104860908f60a4df1dc436e879c88fb1cb4412847d0f3a26244014365859e0d9208ac1b9022948062a5926e8e3b152c38e92069c17382c95a8db68587187422c87f485771dd4675920112dd0016161800505754ad66f782151a5d4ace26b84d50a6d4a7e2da8c3ca3bf19148ef527da4fa3862940c6470491306e36b8c1aa4ff1bac36986dd183149f63468e068baf1be47cf45178e423b5a283c5171cd505767ec80290a0e05742eb526d92c22642935c3c107760c1a928c21d06b9459e2b4916726f9478601b8fc327660c5c43c91e124a1))) (q (q (ReplayFast.packedGroup 6 0x1b6636c8bc695af067480884851d350c368088485033a06ac74d83e31fa606740638261061a0a3c264885315ae21540d59011245617d472a855f17fe42b45ae80890e1e303c70c81b11be12b5e0d58ccf0b4640b244ec54519f91fb63f68e548beb17d472a81cb037e36f23dfd21f1c11186e30d86030c0a318230dcc5f0c0e318a2face551c2a06c46f54537a45630f2186d391061a343406384c919f2215a186c30d263113a60d58c0b25b10d4e6098607182d0c360ce8d0d2022121414584b1061a467c0d593771fa613a432893370a6e17d41a9861b0fe63e0c3b387bf0aee17523f9c1ab16364b643b0c1911bb5186e302861b084a2c6436ac8311d3d186e3028e591b8a20c40c88b188beb19448cf8b15167e2d0c2fa86530be23e0c5a084250da917d61f185770c36300a29bc5450a92194a274c1ab26ee13a472887f50e822c542128b4089d309e476787630ece1fcc2748b15165e2b6c5a081910c0e10946e244e986a618e458e8dc3168d0d4e56b8add15c2180c4138e9e84f32cdc13c8ae10c6a2b621a6ccd91ca10c360d58fd307c639ba13cc6370c722ce2130c4832021040e24182d92021031e063854b033a040c00f8bdb04c20d3408183e300fa0624260919f095a48ac8088e2305ba14da081c3e3075609845ae8c7902060cc444e4103a6320f8c2fa81030252067413c8be5031109e698c819d18f217d408183e3018e15141308b5d210e2f541a9878f0f121d8c094834d0a9209e4289830d011e13a476783131a1a3ce470d876089d3193c32985d5090e516a1a6c5f5020613a41a6410387c6047c08144e9818e152c130819d07c6007c03e8189095a404416c8322869b031c13084e9033a0f8c1a68be517dd0d360ce80c704c213a41a68be5895a0c4c8084741a0823a9a1a6c0c70a920984274874106a615140ce8c7907c62d748438bd50c9e156c13c830d031214bc0ca83131a1a3ce41a687f51c363af25eac2771e991d061f185d50c371d8c1d5435386a60f8c1308e49051e061408f819d186602141898f3886a7031c2a383e304c20a3c0c2922b18f230cc0478b5d0a96151413c8513061a467c602867b090e3404871861b20862f5465f835315991b7e2118b86868b20745f240c787c64c6408f812904c2067406384c11e72062403e8313868a0a949838322818f1d041f183ab0ec64c647e9922b21f24d6467c812918f21b7c13c82610a260c345ae8c8b018e02ec1898353197612b45ff808f197e4c5c60187610cf2398c33d4cbf9cfa41ac6904cbb84f231e467c9359191609841898353018e02ec3a083e307561d8c98c8fd3245643e408f81290dbe144c1868c0520220a3c0bc8761266e4b3c29d91870e0d1d861a686511a3a013473b431387c60eac3af93191fa648ac87c8cf904c2121c6868813180a0c4c17d903086a720bc72d40c7991609845ae874107c60eac3b0876326323f4c91590f926b233e40948c790dbe09e4289830d018e343480884ad17fe017c047835319764c5c9e18e1b0cf2300c2be94590aae195a063c7410782031c602828f197620bc7094cbb9a92013465f4c8b84c22d7467c8c7904f22b3229bc7070a6d31fe4a786aa98f3049498c46df9afa0e2498c8129017117d60ce83e32632047c092937704ee3d3402f818886a7017c65d906b1a8509e698c827906a606ac130819d1fa60f8c08f9377034e09dc7a6854f0aa615242f985f500be426c7678c1b00c248ac28890f90a6909e61a986df0356098418683e304f22274145808b1bd234040c0427986a61b7c130830d04f20a3c256828b18f204a408f817925660f8c8088fab23020e4263cc1ab1886042262cc28f03092276058812926310d4e44e83e324560d4a46ec5470aa6189a3f6c7ed11b9227636f81ab033a3f4c1f1838b0fb60c0c98c8c33025218a40588c5905f50d4e1a986df04c231ac5ae83908dbf06ac1308fd307c60e241c2889d051e12b49158c7f0dbe310c31490e3062605e47868c7898ff12b41308f49263233e40bc831318f314cca1490108dbf0f8c915819d061a098444e84ad04ee130475a8385021205e48cf86df191631e40df8c7f1a2d31e61f18cdb18f20f1a645c261061a33dc63fd01118f31c1c60d86b909aa14ca36fc89d033a09842898389095a09dc75a810902f20c940b086df03a606f463c90110056031c68a8d288dbf22740ce82610a260e2425682771d6a04240bc832507c6058436f81bb18fe404401580c71a2a34b236fc513078e322c063802b1a2a34f2084c6df19a635ac0e7810899a71b7c6694eb583563a6e9bb9318913b06ac0ce83e3113a152474d81a7023e061274dce9b0662333a74dc89d0a96151c2a281ab061a3f4c1f1855f04f22f54737d3570c512f561c2838904c20f8c6198e49030a010498b91e124560eac67c87610e0e0a94a2c86c8913b0e240d58fd3272222746be8ccf17aa18b26becf3d26312f562a98389272222741c281ab061a3f4c1f186290bce30cc0c290ad04f248ac67c867917aa1c1a44ec1ab1fa6433c1f18185035606741f1811f1e7a316444e901097ab306c79c489da6ee069c13b8d7d1e99168e2a5889c84c30c340ce8fd307c6445c3c787890f264c64094812509ee09846b38d011cde39542d1838b070a2af45618423159d2dae5c28bb108462f522d1c5f9020a) (ReplayFast.packedGroup 6 0x130c145819d04362b92282c7b30c7211fc400421b818e0f8c09283c1098a181c3bc881b043625b44b7894d122a38ac1f180c7024a0f04262881b09860a2c162819d0dd60db43a487d515f61d5c63586ab162d12c618683e3018e04941e084c30416131440d8277051614143038779084a1edc258898512fe25c447486d10d5e031c1f181250782130c13b828b15b91b4623b8fbe8d5f086c35783b307f20644569450587c6031c09283c1098609dc1458adf0416067406383e3024a0f04261828b04ee0a0c1478fd30c524c649bb87f2861b0f8c06381250782130c1458fd316660f8c06381250782130c141828f1fa618a41458b2f04160f8c06381250782131440d84c3050609dc0ce8fd30c0a0c345fe8c4908ee064421287b707f237144769377130e0eb43b684b0861b082c30283e3018e04941e084c51036130c13b819d1fa61dbc18683db0a0a1b9436d86d10962261436cc9710f3d1b467e983e314a23114623879318360eb2282c28b103618143b7936b12de245458984b1884a4dca186cbf9180211dc0c884250f6e1f7c9b9420b87c6031c09283c109860a0c1458fd3158e0f8c06381250782130c141828f061a1f3c67c820b098a206c145819d131a2b2456686010f3625bc48a8ac30f6e1f521a2d0610cd50c3667c820b018e04940ce83e30782130c1458277098a0a0c1478fd3159e211c56483450a09082e365819522320f8c06381250782130c141828b0ddd049610586cb032a082c06381250d960f8c18441ff93ba00a2092c20b15ae04940ff830d018e446437386d90dde022c25845378a6e1b445f445378a6e2dc43678b728a6f1b6c3728be689630a2c076420b87c64d5c1054345958e1dcc56642618e5a4a9a105cfd3033a34348088485061a2b5c09281ff07c648ac1308cf904162edc5af8bed17a22fa45ee8639131a2622105ccf904c22b5c09281ff061a40442428d0d033a3f4c36f84b119fe14dc105834517c11b7e3b8877d17a514165618ab9159a262456844b199f2343413080c70a0a12c40bc8857099114de4c88bf489632b5c09281ff1fa609843148537064a0c3480883e302c20e640c284b10dbd26465778be313122fc236fcde51a26368c74f80f10066469c87d450595ae04940ff8fd30c520c3480883e303123b6c25892dd1d3d09861f1922b15ae04940ff830d2022121423682611a1a031c0ce8fd3051e132440d88550dbe26445ca8b5317422e745cc877d132a2da49b5896d1f764d4c94786310c761c843948b9717363b3c74387690a0a1c3c3614995a4d6022455f499187c63f4c236922b0dbe26445f68bd117d23f5c4c68b3693230f8c236922b0dbe1ddc1f1899117e626545bc82c707b64dac1b6897511960bdc0358188932b49ac0448ad093231cb47eb898f132225c44b0875106da4ab45668ad916e91b7e5dd8bf5173e2fac5f887b90e5a1ffc4c78971255914de56b812503fe0c34808848504c23434063819d162a39544ca85370dbe0a3c264881b167e0bd45c64b3f85ea2e3c3968fd7167349b43a846df9fa62dac3be86290dbe2ce43008e3896732eec5fa8aef131233e45f84537833a09841868ad7024a07fc72a899506d214da56cc08901d9262641389888a6f2c547e9819d061a2b5c09281ff1a1a098472a8b6b0efa2654808848508da0f8c5a88cf915b214dc5c3828f06da2d9c55e8b1d8112062229bcb8d171e207431c8536962b2b5c09281ff061a09840638b151c420f8c9158b9906d22e2258acad7024a07fc186819d07c648ac60e4ae18dfa065256ccbb917e2108c5c5499597222e7c2118b7a931b1dcc3bc8bf08a6f2e345c78b39171507fe14181fe824b31e40928537051e0a2c79b8c428a6f04940638fd3099236ec1f18125164e48ac79b818916ba02246078ee284370f6c357412587c64d5c1868d0d018e0494264828305163f4c56384c905060a2c1478acf233e2b243008e9f041720c44108bf2824b2b5c1869011090a09846868fd310363fd40928ad904162d645a98b630ef2086c3cd8cf916c1086e5b2936112d9082e56b8ff5024a2c5413083e31fa614dc186820b172a2afc0458b9324562e6426f8e6c841734341868ad720223fd40928ad9162a0674236848510362c741f18fd30a6e082c915821b011e0ba635e8e6c8437049440d83e3075633e43b68acf15762b4456687b7058e0f6c9b5896d11d23eec43683fd04364d4a105cd0d061a2b5c8088ff5024a2b6458a819d018e0984236848510362c7488983e31fa614dc044808b245604947e983e3075633e43b1876d04160ba4318863b0c7219d47678bd884172fcc5f68b7915c24db41638dcf041625e2174c7b9269226344c7899511d625c41fe82e90f362dd2174c2c726d62f245f4820b09be2f4a105c20b11ce351410682e91bed082e10582191a612c765ab8bbb1fa62ec43bc8bbd07c60eac67c876317722c7459cd353166f263c4b8879a963b18c431d8ecf17652c567fa91b095df2f8c5b1863917e92b865eb8bcd09be2fb236fcbb50dbe2f8a56cc3e31fea2b640c44adb8dce1b6256cc6cb07c62b5c7fa8125061a031c0ca922b06121b9c36c808b0ddf2b2c56686e515751b9e37786e722fd1bbe5f486ef16e1049609282028dc72bbc57a86e315e52b5e63c8ad695732b2455c863915a126263cd89892691)) (q (ReplayFast.packedGroup 6 0x418c70342e9810a46fc034845106260684147807900fe10f41f18129023e10745ea937705d2186e0e4933c883b017c02b80950cf612ac3858f050612032c2a6918686270684147806908a20c4c565818180fe01a4228843d1c2a06040d781c1090a37ac9bb8da4862701a421e844f010a01e403f841d16520c4c598441d80d21044229843d089e021403f841d0dba1dc434292ac883b02140d0828f00d2114c21e844f0d5e01fc228861b0d7a107426f8181103a121c59a46af80d211442298b2b158a20740c0848716591a164b789150d5e0c4c595868516211abe5898b330d0b1edc3ee431389be186a0d0c079010a01a42278451087a114c20881a1074e1b8c57a8af315ee2bc4418868506250686034845108a612c40d04685a69e4ab20d0c08500fe01a4227843d0342186e73884f709e20c3600c930a834301e4042807f00d2114422986bb0d7a10740d08277090a060603f8069089e10f470a90110382369409481808343113c228843d061a06940d08557257d0c360518451087a37ac0d7830d1c2a20c435784b5043712e47234079810a01e476d821a80f3021403c85978516086a0ced44100d101e63c4808500d20f8c0ca87ab04360614255884b011201e40ce870884371e2403483e3032a1eac25c84ab030a062480882fd23990216034844f087a0f8c10d87890f5612e42558185010a14de0c09010872f0b648084181823e0b62042c3e3025202140c0425781ae389210dc2570436186c2cb839700fe01a41f18189096a38e21cbc21b04ae186c2cb807f1c722d74034844f08a20214058807d0436186c2cb851300fe017c1cb8eb3274a1a14684439780d21144227807f16ba086c30d8597010a02c468486cb07c601a4228807f0436186c2cb808f00fa12d42538185023e10f402f83970a261a1426a8bef23c2421499d85368d0b002c734461b80fe0a3c33d459796ba01a422884530961031e30d80c685b3165c15282d906350b4618382d10b2d095e10d8b5d00fe01a4227845108a60f8c12b828f0d0a061c09480b10d650e9e91786d5074e30b236ac6070c0a30a2342c069089e095c92c8179095209dc147825104362d7403f8451087a114c1f183af0ebe1a12359c6b30da90d4e37283530c0a18045b646e5982a305c3018b768dab2bdc57a84b10daa2bc2342c6b30d0a205482284b115da2af43b08ad48d6712c4357468589622bdc57a8af915aa2bc440e850484af0d9c10d8b5d00fe01a4227845108a60f8c0c284cb0252121405882570d0a1abe1948d1884af095c342c67b0961095e33d8e0915e22af412b8ad484372d74034844f087a0f8c25c8185031204a408f808f00fa086c34285971a191a1622988568b2f0a94274d30706410d4e1a98b6e874f180c615431395ee2bb457a876f26e5086e034844f08a20f8c25c8185025202c408f84ab00fe10f44268313033a30341d3854f0aa60b54065839704350e9e034844f07c60614189819d181a114409480b100fe10f40bf821a833b01a41d3811f025210f4229901105ae067498387cd2076306a189c069074e047c094843d08a61c1c80886b305ae06749838597266e306a0cec553005101fe0348451087a114c1f184e9051e04b42d186e500fe06742a985e90bd6179c7678f45062604a408f83a71b8e1bbc255870b011e392438380290d0a1aba385c70f1dce1c12377c4e9051e06742f38678883b2ccc5a284df16550c4e1f18c5909d10a9e153870a833b01a422984e9051e04b4228862d0a8e1b942d1844f087a0f8c0c28129023e067403d841c833b01a41f184e9051e06740c2811f025219b48cf8453025a1144316854700fe113c2d1843d06261c2c724841d863e120c16a431380d2113c21e82a798d60c7a0cec06908a613a4147812d08a201fc372889d0b460f8c0c28679109a12ac03483a7023e04a421e845307c60a9c8a68e870b2d01fe034844f09d20a3c096845308a2168c21e92bf07c601a4229845109d20a3c096807f266e1074094843d089e1b942d183130dde3a1c33c805d09560672377c28f0cda1f7a189c3e300d213a403f841d025210f437284a7202242dc189407f80d210f4274828f0dde121c22886e507c621342658ecb216e3434229812d16fe227403f83e3216e06148e6853109ae306c28846ef80d213a414783e30efa1bba3efc6e709951df61d3818480ff01fc18946ef80d2114c22884e9051e04b437285a3089e10f41f186af075e04a415386e789060c7a153c4db202242dc15380288dcb13a436fc28f23611abe84c859689d301a4228845316aa18a2166c0e900f2033a10dc21b059904b61f1812d0309086e7be8ddf036606f4673406180c2086a258c4e925b90c365668b1903222b72166cabb15960acc55e421b8782086a13cccc92672342210dc2d5019504963a08279024a2b220cec2d5063d04962748e98818f2fac5e8860117b901a606383e3024a0f04261828f051609dc141819d272201a498c41bb8a8e461a034cfd30c520b3416881050252047c67c806909d200a42a38f3d1a122d6c0dd92e280d3461c99b89df139e27ac4f189e1131a18040a58068833b0f8c9ab819c8417268c1b6899e833b33e41f180c7024a0f042618283051e3f4c314828b033a0c342588b1b07c6031c09283c109860a2c0ce8b1904160f8c06381250782) (q (ReplayFast.packedGroup 6 0xc491445c985d600bc2e4460d81e2178c2cf915b11fe241477788991e3e1832385c5630a3a4922377c1e5066a1952324c649205d0bce16587311d910b9e242824c823f047c43688f512da128c17987a2823f0b94173811f09451b9e2b480bd249e4df2372c90910ea23fc77987fc8dc700c402880730dae4eaa36fc65b0bba247a36ac57d11fe48e430d46bd8606038c85e80588d77156c84746b380864582357c51d22d11a9600a900e8d33013c2b480310a4631521b1c523272e242c1b146859096204a341c7b70da119761f382cf060d18a622a84c687f7107c1fd461b8a2a23fc4819097123a196407b45c9809e4bc44418f148b2f037c2cb45bf896e21622d1c3d92165165e79a892b1e9114ee29d8c108a0b180412d88210a0914fe24088530886131a24fc255093d14de1f5885515cd141e3c393a682e305140b844e988a24d12258c287095702bc103444d8c7611fc7299353125e264a219c84708a6131220ec78926850e9e0cd8397818a091a1c8c78907ca0eba19fc45310a2131217ec14502dd0be60a28589021e17247ba816e85d3163c21942d9889a489202dc303262d016616c805b00b230da16cc093012a0bf477842d58c3216da166c6170b6d06ee2ee865b1fe506ce1ce8ab6833b47dc625853e80ff013c03f417f80c615ec81c412d80aa1a92094c65d27790496466897926d5047e47b89710f45040e0f88f4880ff3bcc35b407b9616104c58d401591fa00542948c090a961c6427984f50b1e4312034c04f06b1018603083e3031201a42548061089e10f41f1819d030d018603083e300f605e47b6407b80c20f8c7b6811f025204b4034807b00fe113c21e845310ae0b64686408389b213542a3862b0b7d01f63e6903a80f70f8c0308f6d023e04a45aa807b00fe1e4c034844f08a210f404184a7024a01f43869011018e42dc825407d80d210f41f18451089e01843c9807f00f63db45aa8129023e020c03e808b072213a40138102824b01a421e845107c601847b6811f089e1e4c03f807b16aa04a4041812500fa05fc341869882ff113c21e84e8824b129c7b687932022016c6ff82a70d321a0434182de8107132c24284870906031c04191550dcd020e1e0808300fa14bc01486830d3d020e386868102fe1a7c27985450a960b3439f9317212101ee030879300d2113c21e83e3268e020c044808f00f60be45aa811f036613cc0c586f50606132c34f848500d21144229812d16aa18a468687690866194409241b380f6020c2a3854b00521b9c34184cb06061a62096c0610f2601a42278451087a114c1f1828f025a06cc16a9347037604a408f82e90dbe022403d8e030a961b9c2a3802909961a0c784869885f30f0417c84ca85d3018416a9347023e04a41f181bb051e04b43c980690aa615248c384f30d3e1a0c8088e73094e49aa16ac3e3051e06140d9828f025a01843c9806908a2114c1f182d5186601f433d86790b4622742f3929d0d3e136c34191e085ab0a3c0d980610f2601fc33d8fe5247a062a153c4830706132a0ddc08f186506ce03484ab051e113c21e83e3030a0676094853683034d3c3a9407f80d201fc08f8129089e10f40d9919e82ff195434f41038906040c16a40c789aa136c34f40b1890e212c265408591460c3466b8ccb035a338a03fc06115c20f8c2cb818480c32d540304079867e3bcc449406180d2113c228843d07c602141748129023e018405880b90a9601fc06381bb00f20a9a063c07f00d2113c22882e9025202c405c85470c36018203fc069087a0ba42278451025202c405c854902fe0184145808509ee058403f84b70716037c7bb818080ff031c034844f08a20ba409480b101720184342811f08a60f8c03f819d037702240dd830680ff0184145806900fe113c1748129074e10f429b40c780d2113c22882e9025201841458685023e01fc21e8453018e0e5c1d3c4ab0cf50d4e6478506830303546078e191cf2357c6f88caf007a083418940b180c21a140428069030201fc228845307c6107405880c706a6031c2558855181e1c2c68f40b185d204a404284f7030202c46814353851619ea0d9c4ab072d02c60c080b1184906761d382b306a502c61f18061083a0a2c04282d1033a1c3a030c2e9025201a4227845101621a140c0845300c233a414784b080c30f8c034843d08a2113c042818105d204a427b86850162047c0308d030d7a06cc66e4061a6ee05fc5ea909b0a9e154c030468580fe3a7230dc2e9010a01a4253838b2022306c38443138ad2148c89b42e987c60ba40c2430d861a3e14661430d838a06cc66042e9862601a42288453051e12c40348313030201fc2278451087a3424058830d016d068601f80b083030f8c0d0828b030a06040d08079010a01fc034844f08a210f41f18129023e107438784f70516186c174933a8c372e0c5c48b8515b632c220ec28b16390b460768f0b01d106060d08079010a01a4227843d07c6060420e8129023e186c044838b05a1186e2288adb0c361c3c1948e408c37113c21e84a7072d10760d0831385162c9a0c0c28b03020a2c0e481cf1b020a2c03f8069089e114421e811f0c360ba69bb817f17aa155c062831e83430f8c0d0828f031201a4228831303420a3c32c8085092a05848df82e9006a10740e481cf1b01107635e80a510fa) (ReplayFast.packedGroup 6 0xa0e757886d17a612b446283eb05064abc34242838aaa2e641bd86c71d5e21b45e984b5118a2ec42a984d5004e006c010854d004a135c77288df241242a41168f27214e068c1c48385050602445db8b590dee14d25e9c835153d2ede72a87d3194e14647464b87850e26a2462c8c5105e3aba5abc2cb13452d465a882890522266a5a8c0270036008401289e3050a4cd2462ceaf106e29bc5a88b5a90db3abc43688c496a30a444db4b478aaa154c240807c9297135426c894a965b0a4426548c5904a207c557486d97623abc43688c511a62d1c8cf8b51208e2a9426f8b2d15012d4640f8eae965b17045964b47903e2a22596ceaf103e2e1a462c81f10562a72436c8371d5e207c53848379d5e20dc3fd8b56906f12547578b47176e2acc75784db09b2135c59687a90f0a3de450d8f69155620dc1e983770592296c36b8b6d274e11bc54989cd028a21b446282f716a21bf458d4b2d976e2ec47578aa5106e234c54484df1502170450d919f1659234e26a801b09b20094283878715ce234c1f28ba0976b2a0c55384df1515234e26a84d90c322ed245ac8b511a52f4626f8a968223290c0888a8493232644520810b138d2eee5dd882b14e52f365dd8a6897731e0c5b44837906e2ee25e4cb531d5d2f1e26d84d90fc92e262a98025034e2e240d1428d851a26a25e1c78d177b135426c85b6977720fc4168a9e968b20fc5a24bb9907e2a725b6c4d909ae2db25dbc8371d5d2ed63c385b69767136c26a87850d3d2ec626a8e6c974304cc2de40838aa61e1c0414b9f9d5e006c012813302760a3c2838b5a973b1554013844288a7114c7924b9b8aaa153424194569733009c8534b97856a2a8a5cac2b515492e4e2a3801b01660e2405c4b91945e20bc5164b8f9452284c1588a42971b06441298db6971715549d14b798a8e006c5bc4b898c8e237a5c3ca1b17072a94596c2b514910c2e1858b2c86a7135400d802109ae4fa41a94b7f887a0c825bdc4d509ae14ca5bcc0b9050a02d25bbcb471d5d2dd67a882b105662912536ca711d5e136426b8b471ef220d440f8a6d14d229cc27e8b6d14c92d465a88a80859b1e341664b73898a110e221845706412dbe5b78a1a96e3155401393d7098a12041914b6f905e28625b6c6430ba12dae55486dd15412da63de903a96cf18044f14b6589aa135c04685348d3b136c26a869c96c728dc4178a3896c329fc3758a0c96bf15542a983eb1f16131a5adcb5b153620bc54e4b5d93d620bc4f44b5b906a20e45574b5994f220d45404b5396a620b441d8ab096af20b441b8ab296a729cc4128a6e96a301b44e64b47968e29c44178a6e968f20ec41b8aae968b20ec54d4b43936e20bc4dc4b4180a2460a1dcc3b90d552cfe779890b289902060158080966f1b4c36b8a188d3b1e1434e4b3585a61b22599c9b50e5226ea598ca3d083e2932597c619024e16e2596ca150dd62a8a20dcb2b1446106c51e4b2b882a104c50f44239656287c524842314752cae5958a21086a296a595c41b083e28ba594c547003602d422a80b2964f151c00d931e963b269420989a68573003c15c4b1b89ae13542984b1989aa135c1a9c3531bf92c5e5388a490826296a306c1b700761832292c4d500361364012817926050966178852522ad05ae0a0825902d52c560a283dd1f2a1e7a589c3bf1f6d2c4602e914095f715f48394af99786104c2158bba95c307341a845eb8bce13542d785a911190d2e1a585ea831f198c0c7412f8c4a04bc315489d95c222740e381cb0386332a371c5270dc52bde77a8fe295eb14a46044af387a63fbc5674af1821e265240ec81d0f664a52577c3d724de3e4455b483189060e0c57641818c0a06044184aed851640da572c49506ee2b8a570cd79113a330c0e88ce295bf1f0c3fb4add87760ef41df915e913b2b746c5889d19e92b766bc8cde8f430f747ca87a095b738c456cc5711aa12b5e220928a8f431dcc3d04ad5828a2282418c76f10621e7a569c41119f119761bf865c95a321549d34acf906e0ddc24e48fb86ea4d4447d8752959b3d9c4b64ac388b64d5a55fc6211ea92af60cd848b05b12aee22d87da84cb01046e6411f907a3be44bb886904ca0f442398141023e1f0255cc283206d2ade238849c94a30f7c22784c293cb0f5c2518f9124dd229616482f68eab0f74413814526ca226c4528f6512f2171c3aa879e8fbb35bc0da8cd684f309e40da87dc93bb47440674995879e4d724c9c6071add2646088810d138126364e889d7056a27924c2c023203924ae0868d9a923f0a2c78148f382824692466c3df089e1312451cfbd20a90b6e39c82db0e7d22760e281cb198d226601a832d014d22364ad906c8e4b421436284db005119062ee8569013e199420092df0e4e1c94060888d0c81224e23882c707a64722419c55d01a24522410c88325e120063db82ba8d0f0d2c69f45eb8e36407469f8ee526f117a6339934a8a9f156c021852f223a13cc34986950b5242643f2862a89e3156c2f485eb218a13c42d7854f0aae42643588687003e14320dac1b51bc11ff698280bc8fe7319c634883318a51f7e84c85a90e2e4a723eecd9b037a35b23bec3bf077609323b4c11107410756088860303a909ce1dd83bf04e6066c124476191e61892398c48109060c8a199c3330169092e1e8824a8e33)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56c2ec479f87ba1e7a495c547003602cc5948ab887ef1edc237841907ed23564db89a707ae1e742378419159920de41b806d14e121b6036886d1565233646688d50606232246fc6cb00da206c26d84d70e0a1b24390875091ab2c6426b84db119a3e7c4da88d50da61b344db869d1365235602f88cd09ae136c7cf854709aa006c46a8379016a39e468f91db009923564da85550a9a268c469c73d0e563b0a466c367133e26e446688c5936e1654375896d1f762314363806b11912316036881b09b6135c1da82c7059223144d189b513763b5c390928e919b0d9c1a98445888a232626a84d70a6604c44d54445933e006c01080950dfa26cc15982b51342269467c844f088a26a44d383d3118f11bc66248c589b6135c16382c913463b644da483589b613543b687770ede1a7c551481380da206c53f8a4f147e107c12547dd93ea107c4f947af829e0b9a3d4c63715291b1e1ed86c68f0b1cac556476992be25744b88fbb0b2a28dc7eb8ab08da31e943b546878856106451d468587a61a1447b86830d0e2964363c2f71f121652341c3d30d051a1e1e983b505922b3c20c8a568d0b25c4464859505ee0b24554468388de106456746778d9601b440d84db09ae3b5c3908b390ffd199e2378419093911de3758476828f09440a340ab807202aa324c55724ed146628c920c8c53121c5a346118cb22eea2f4c1f50bd10e9e3bf876884df09bc1d34433890e10ca19fc3e5067d0f3e1e78fa08baf00dc27245c18abe45422c9c4250d0502c61f580b08a0f01149fa42c390a60b0a274c5930c91132e243942080db1f3c03644c78a7a485a254c56f227911462bc943a828f02ec0a340ab865a02aa1c2c54b240d0dee0e28e6485f300b49d8428d805e4122088c1cb0ccd020e26d84d70bad01b6757882f00da3abc4368083051a121c088837b16c6114426583bd07ce11dc1c282f888ef136c26b86cb166e1b145544385810604445d883851d5d114604189b706f601b41e6c555004e0d3a1bdc08300da0dec1c189b6870b01ac5a180ed81da472c075437b810601b4757886d051a121c08884cb07be291c1f38b6f07d2272c2648411162600941588b91265a10fc4f48a5902161edc4ca88d511d21b444ff8b43018a3d3217cc08300da3abc436828d090e044426583df148e0fa44e583e716de0f24264841106da0b1c15882f71722231c99688d705f227a21a7c38906390be60858994851b20bc558427f83222ec2041c08311a601b41f5811110da2ec413f8b5f098e121c81d919f0f0a2ed42e0828c84ff01b41f5811110da1554013827f1636170437e919f0f561d7c146848701621a1c342428f96ea285450382b714090a3650e8aa7056a292a13fc08311a601b44368bb104fe411c5da427f8106234c03683eb02222ec424380b104fe0a3c5c98b29015e4a4c5d9828c851f0444036808307d602c45d8827f051e234c17c8bb303210be6088806d07d602c404188d31762154c2a380210a9a135c15380e50712033c3088647271619dc7bc862d09d20a32147c8d31762006c0108097012a2b448cf83890f0a0a36146828f09be28941598a0c851f285451582b114890a365078a270562290213fc8d317621ea41c58191936626ac26f89ac810701b41f5811110da3abc013801b004200945e980b101060e2c1bd408380da064408883eb1d5e21b45e98487098e09fc14680830c5220d45c7428d9d5e0444036886d17a60fac24384c70322141c3c3827f09b2136c7b48555004e006c01281330c520c8213fc4d909b61e1c7b48555004e113c19041919d5e06445ac8bb317623abc41a8bd115090646088806d07d63abc4368bd30162121c2aa855309b2153426b81910f5e300c3d586f70ebe3d0c409864f0e7a053c1a7419180da0fac57381111d5e21b45e98487098e006c012819104fe114409a839084ff20d452141918732044403683eb1d5e21b45e984870aa6151c00d80250c4a04e441a8a851392043c6d292d713c618a43638bb3056e2a5a036c8371d5e09fc5bb8837032228f40368a611636170437e8a0b056a29aa036c83710da29cc5b68a6511a6298c5d884df14d61ea43c28a6d14164e9c1e689c300da0be2141c21d1b6d06468cf8b76822320dc7578111032209fe41a8a68832320dc0888b87022220dc46288d314c6154c2a389db0c5a181c14689db14c6006c01289c3026a24aa088c8c50aa6151c08888d305120a443168283032221b44dd419189521044144802511a60a3c148827f07d600845b6815f078e0b141c289a7233e06421c2c555004e10fc97092088323009400d81350aa6068c1c289f31382275c5208191021a264a1c2c025003604d42a380b30aa6068c1c289910fba181c4e389f9079e05044ca84771df51f763ee819113390e164ef89cf137a11dc1e781411df62bc2141c289004a006c14781350a8e0a44059855304fe068c32c810916a10446462886d0aa613642a684d702220f0c243848509022d1c2548a9f14ba280c32987890bb2292c54a841f22ed044614188c507d613142aa85530a8e009c1c28321088218ac08846c7906a28a2088c555004e2dfc75788c5173e020c0884385850623141f584c51d5e154c2a38455119a18ac5cf80830709044641a89e302224b5c6d24385906a278c08892d70e9e36121bdc8352669) (ReplayFast.packedGroup 6 0x32604784db004e006c26c8021004a09fc75783330f7a032499a88390ed61e0c4db40c9811e0ccc774899d255626bc0a5848704fe4a1c31887bd01920b8426d84d90ed61e2c3c1830b257226da199c27f05133abc04789bb104a3c344db427f81920b8404784db004e006c26c8021004a211c429885113764cd44db86eb0ee606444c489a70f861dac3c5878f0619064614484788193166404784db09aa009c00d8021004a267c13f84cb094626ec4da8b330322206c4298851266a26dc3b986d30f3625b44a68fbb019226cc3c583330e021a5a199c08f004e009400d802110a6237c99a40c9894626d404784cb137600842a682f3254a268c1da837f09060d944018289019106460478eaf176220944db8f710e061bfc0c8427f933e16642aa854d06660fdc13f873886672e6c19983e7011e1554013884716e50cce2aa84db0a9a135c1bf873d1f3e09fe37a86fb04fd0bde396878485cb4fec720412587b60b2436d812505ed0a263188635132626ba047c08f0511082e4a687291fb9023e19981950416023c22289b88513082c374427189aa13643ca85b68417023c4cf89b900da206c199808f07de0f7c46685530a8e006c010820b06e6120c4d08a51089e48ac4d983151caa1ddc4d384250f6e266c5a88f8704e22ae414489ad133a02444cc86250c020f6465387d505ca23cc4c34333811e267c19989b70e4a26e44d283530d9601b440d841f06e6268410583151002269a20fc725011e267c1b989a1041626944dc841f062a269a392c3330dd3023c4cf88c513711b6676c832286a7023c1a946c5966e285c3758aa88d0f1a1c58b447788ee2cdc50b44798c7226721fbc555003600842a6802509ae0b6c392873887df267c1bb89a88667023c26a801b0042135c46480950a621bf4186c99f134a0ad44d943099f3e1ab215dc4db09b22bfa0c9c9c3147a29bc53289c914c5023e23c854700360ccc23c82bb03260f84047941d09ae136c4dc806d07de216476c883506120c544db89b50da60c32184c1ab0576064c1f088cd061226a2139c64704e50c2626a84d7134226941ba82b71c5238947338cf0832711e420889b900da0aec40d808f059e0ce446685550a8e136c26a80270036136426b830907ee02d44d489a106ea0c8420284031c5238946788dc107ea1dac06b85150ac61e9469c89b7032642741eb88fa87ef11e420882bb137201b440d808f062a26a44d387b707ee23b44c38db30fae26cc065883488f3023c16788cd0d8a11e418446c59caa0aec4dc808f119a151c00d83e10d0e0c5405a82f50cbb288c2158a1e88f3395415d89b9011e23342a3801b0cba0cdc059831508f21b1467c86878d0e2cc2362c54d0042032404782cf119a0c1c4dc806d0576216424883c706ca202c01285530352136401084d70ba2057c63c8ef11c161f72186c06d10360c3223cc8cd011e0b3c32e83070d9626e415d801b0042123c998870308f119762a3801b016a0bd44d04479906a1b12186c8d513510aee04788cd13720b3c1f383090cba120c2a384d50036008415d8b291256130c72a8093202a3cfc8c985131d3a367c736860d1bc10aee365806d10360c3419b8411089e10fc4d289a70ef61edc3eb82bb12fe26dc474884b08f226ea186c6cb00da155426d802709b2268419082f5080a10f44d2830d0da226da17ace55064e0bd2186c06d103610d46758e55049625bc25c8e0f0882100c082891513361d4c0e4830c8d8b26a4036881b062a2352356cb6b0d9a1b4c551469d8f7213864a18cea869b18ec1a6408f8a9a1554047873f094626e44dd89a3136a207c7eb898f129e25c49b789b3019626dc3698ceb134a09563c980c681971bfc34e408f811e121c41b880f019621244dc82551351032e04784db09b2121c41b88090ed620344dc86d91345023e4dc806d011e2134425806d1036153401080cb0aa61354013801b004a268c99a89b70ede1b1425186e9136a1cac16586d30f3625b44b7894d122a4dbc35586ad13661d5c2c289ab0e02358473d861b09c21f52362c55509b6153426b873d05a61b1437d88df8b0a26aa374c76f00da206c26d84d510321d7c25189b50da61e6c4b6894d26de1a7c4d944a389b6135c59a408f937201b44668555004e006c010854d004a26a44d1836f0946023c12a808310921cf44da93350e56198471f425593460dbc238806d1036155426d854d09ae26dc3b783d704aa1cf416986c50d961bec37a879d19a2237a12ac3d70ede01b440d9153134e1064662849d136623dc9da8971136a1b4c3ce408f89aa26a403684db0036136401086311016201c3b586d91092191c32189b7133a26bc04788c907ae09540a580931356266c59786e9124e26b2251c8cd134626a41b789b900da136c26c84a31016201c3b586d90ce237e236cc9a906de01b446685530a8e009c00d8021004a218499a80830f0e26d431289ad0e56180471d44a3934626a41b7847100da153401088cd0aaa154c2a38027003600944fa84a310c24cd4041873d136a454c39589a71c7e106432d8e210bd238ea251c06d103621244db876f07ae128c36c88f693eb23346fc408f89aa008401284d70a6214cc4fa9093011e191c321815e93eb135426b88610e0614c24f9c55309b2153426b85d10baa056c32949c9821e2c524c9c4d909ae)) (q (ReplayFast.packedGroup 6 0x21149b68a8304fe25b41058a7c867f29ec375865909ae01b4417859512ea3a4c4b0833f109a29841bb82b30ea23904512856d1f920cc468f433f950609fc1fb8a7d0e523b0a15dc2bb1d5e01b44128a8115060c263c58b688577283440d82bb14c2214c4268a8115061dbc2ca87b312da25bc7dd89151fae0c24519430d88fe18ec9a943098906023c1c18a810fae023c148801b00421044576809701d90aee40d8a0d07b61bac26d84d906ee0aec540878b108a2a0c23a82d512f23e0424e876b0fc20c2412a8a3e861310443c5841315be293a16ac79d0ee60b3453a42bb892a0f6c3cc84db004e006c26c8021004a1f3c2ca885912de25e446b8f810d06293c3e48f6905761e4451f8a750856462c15883a708e628940ff89f708924a2a131c4d509b21e4416a40c993d210a452340918d96136c26b878b06120d4a047c0911d5e032404789a904c620ec5dc89b684c7024475780c9135220b44dd40918122023c26d84d9103621141da82630d460c341eb833f0f1e26ec59984750ed61ec43ff898f12e20dfc250433f8122023c42289bb061a098c35183b50122023c422881b08ea0cfc23c84330f72269459986d309c10cfe186826310360cfc4d28379131e25c43698cea86f30ed423a830d07ae098c3518091011e211440d8b33134e1b4c3ff8ceb24621d5c4b68427129a2684355831516ad0cfe1da8475061a098c3518091011e213c40d89a507ae136c26a841324621b2c9af86ac861b0244047884f136d098e048808f109e26dc19f8263136a110c1bc83b50122023c42284db09b226ec4d2899f08ea462c58e87c30ed61e2c186437988860fbc048808f108a155426d84d90a9a128c37a873f1ff20de44d2842513650de61da831506f22c7471043ef876a02440478845103603241f78479094610cc4dd89a50e4211bc34e44438122023c42283b50f1e136c26c876b0f8618843d8881b09ae110c4b68fbb137609843ff85171345110e047878f09b613643b587e1076a0f5c40d84d50f3a1dcc79989ac84c70244047884504c50cfe048808f108a1b2c131c27f13690246013801b0042009499a833f01223aba0eaceaf0fc240ea05ac4271441024604780910fc202ce3f3903a812307542218027004a006c01093350a8e02d4059808f04c626947ea8abb01222322131c0c91352023c00d8547016a02cc22f86c104c61e0c30846c1811e006c2a380b50166117c34b84328c2303244d4808f09b61364710876b08261f0c4d34443819226a4047801b0a8e075405a80b308be110c67c8783134a2b7c34b89a683ab032404784db09b207544d484430f061844757876b1ff21f0c4d38697196e2692250c2551365110e01380250036008499a80c913520d9c04789b7107a3abc13189a50f1e110a131c0c9135226dc1eb883d011e3be44bc8f811dba25244ce89a7157a266c131842909411a5e2098e5483ab03240ea89a8889f2b7c1904433934e0c541b789a283ab023c0ea843308be0cda219c6111d5e023c26d84d908f23fe4219878f15be113a219c47909b21844757808f09b63fe4710843304a2075459586970f062b7c17a8a208d2f11e426c80c91d5e023c26d8ff91c422cac42f8b690f161a5c17a8a2b0d8211cc4f246c194422af44f84697948e109c516462188ea11bc52e4617968a29a441c8a6e886710cc308c33f136113163088bcc8867023c26d84d91d5e3fe4219808f09b6136426287c30ed5131619b83b5089e11e61ba89a0889f38844d08415134d110e5b4885e8867023c3c18433136e26c475780c9107a26a2219c1d50866023c3c789a48867023c3f482070f0626dc082808f0fd2206c3c5876d01923be41e8896f11ae0cdc1d084251456109c5354425856e268220bc4db09b23fe421243b5819226a21bfc7710d9e1e720eac1d5004e009400d8021266a0cfc757808f069b136c26c8ff8867f032441f89a883ab0324047802700360084012833f031a45f44d4899b266a098c1a689a5079610a481d876d0f1a07544d6434d811e0d1626d84d90f1e1daa19fc33f0192023c013801b0042009414c9197134e26a44cd9335082e2f0c72789ac867f333c4cd4289803600944ef81350211064600d8025213d032614480c9011e009c00d8021004a26b42218251089e0d147e98f9307be10cc4cc810513760d3419f84c5136e214c99a81910eaa27cc4d7434d8512023c1a283df086626ec7c9844f019226b47e98443076a266c2a3801b0166154c26c854d09ae0f0c242920527ba0a544ce85d90c2e0d344d74345889e023c06489ad0f1a0a2400d8027004200945de8617266a0d1423c83bb16e10d1601380250036008404780c9135a1e342218bbd0c2e4cd42fc89a504a2206c42389bb03220d141bf4479889e023c06489ad0f1a0a2475784c507d62da44db88271375113e5ce808e8887023c06489ad0f1a0ed44cd82890a8e006c0598555004e110c26d84d9084a1322144c54700360ed405980c9011e136c26c8289098212dc4d6899b0f1a10963b58553004a1f0c3f081a7199d0a2604784250f1a2da414444459056209454d42cd89aa13641664425819226b220fc78d16d10ed604780c909aa13644d6878d0c4216da1bfc08f1d5e3be442889b686a7136c26c86c5061609fc3c58f6e8667209441c8a9e84ff136c26b83f70d81) (ReplayFast.packedGroup 6 0x1841058a7910563abc4288089011e136c00d84d900420aea0c0c0611506082c53c882b1d5e2144044808f09b6006c26c802103020a9c13f82bb96c23fe406b883104e6025c25f80ea854f136c26b87210e523b5c53e427f90563abc4288a7f06f20f9c26d84d91ff209ce2418a7f011e20c426189c504f60f743d189f712da18e47dd919a83032a0c2a680890aaa28cc39f872d1c890226044808e82a70e0c1a7414f908e2da47578783107229fa030c08f00c202261c182a680c3053c540806d04e6136426b806110161742030ca8100da09cc0308a33109629fc26b84db1db229f43698089059e1c34754408981ae4efa030c14f150201b4139884b14fe1dbc243881b011e15542a6833900c22bb44e2879f12da23a40a984c3077a0f9c0448477141a1c3453e873d06da0dfa0a9c08f0aa6009c00d8021004a09ec14289f703fe068c2c98ee5149d022626d84d909ae0efc1de85d910161b22030ca8100da09cc4258a7f0ede082c40d8a79082212e403089c50f3e25bc48a818080c3053c540806d04e6212c53f820b0a8e29e42a984d702c23ea40a9808914ea18940308a0d16c2180451f836d058e389c15a86c700a20d620a7ca8100da09cc4258a7f0416023c26d84d7029e29f476c8a3304fe0a2c0448a0d16c20db416386c700d603b4153c3cd011d09fe26b84db1db228cc540806d109629dc243808f0aaa009c4e282a7141a0db415d834f16c22a0453f876f00da206c3cf896f122a151c53c855309ae38bc13f8df9077a198493d90910ec238b215dca7714f2023c2a9854d04f6130432789f70c6e38b2153ca8100da212c53f876f10361e7c4b789150a8e121c53c808f0aa6009c00d8021004a0e2c1f384a304fe202c13d8285054d053e540806d04e6212c1058a7914ee29fc3b7854d0a8e121c40d808f0aa6009c00d8021004a1b4c3cd896f122a053c1c583e704fe09ec142864f054f27dc31581ff0c6e181474c427f950201b440d84c30822060670786650ea50226047838b01120a2c076414f950201b4139884b14fe1b4c351820b14f229dc047870d029e18dc4fb827b0cc238320a7c6a3150201b4139884b0e1a283453f876f1036082c53c86d30f3625bc48a896d1eca29dc2a6808f0aa63a84327880704f6053c4e28e0d028a19942e387590fa9053e540806d04e6212c53f83db0ede206c369879b12de24544b688e9041629e4013801b004200940a78061147e09fc3db8a4f15ae07fc21b818084ff28fc1048a8100da09cc4258a7f0ede206c1058a79004e006c010802504fe2b5c0ff8605086e1f6213fca3f00da206c5278813175e229c1fd427384162a0c53c89f314ee18d42a9854d0c9a3a8a105c20b04fe29fc1398a83104a3abc15383d707ba0f4453089c5147e214c4a58061150229d40a9814f14ee11344fb42a794fe2a0c4128eaf06f2023c1538a6107160a4442983e715021dbc3d9879d12da25bc7dd89151fae28cc24184c308221f5a153ca7f150620947578379092a216416a896d12f225344748f81054e104415d87db147d0aee15d8a4f0f8610445418555004e006c010854d004a10a421381ff144a187418a90a10e7e28cc53d84a305e629f215dc413082a28fc55d8a24854f11d4412849d06de0dd45198a25062a3ff45274273841609fc53f8379004e006c0108025054e206c422884d150229843b783d70f3a25b44b7897911d2235c7c083a1074e0aec1df83bb07c20fb451f89c5085626541ea810b13ee07fc32382730492293c0c687b708de0fe21d3c08f004e006c0108025050e09f40ff89f70862127a1d0c08f06ce0e1c1c08a25146610bc55b437989b6135c36586d31f3e29f215dc20b04fe29fc153884d14c2023c2aa84db0a9a135c1bc808905763e7c7a08a7d059e1b4c39e8a3306de0dfe3958e4285770de4105827f14fe0a9c4228a81109a29843b783d710361b2c3ce896f11ae0aec0478255189a28fc082842b07410aee53f876f07ae1b2c3ce897512c20aea1bcc27f14fe082c153884d14c20f5c4228a810ede206c4e2837914ea0dfc365879d12ea258415d827f14fe082c153884515021dbc4268a6107ae206c365879d12f23e044b7891512da23a432c84db09b21e447b48a4f0f6e10649b9846f07f20f5439a825510250dfe540876f09b6135426b8f9f14fa1b4c3ce896d129a0dfc7a38a7a86ff135c26d8f9f14fa4dbca098a3286f327145308a81103629fc9b4897512de258446b928d147e095453d82bb0dba3aa215dc4db09ae1b2c3828ed9094628cc390836f0ea10a9e0478eaf107629841c5829107ce3dfa13fc27f150621240368bb9150109fe2a685550416020c3fd873914fa1ca4756420b941a082c53f82a7150201b440d885510922984541837708ea0aec13f8a7d0e521b5c19fcb39251d0aee1058a7f054e2a04036885514c2212454184750f6628341bb83d310360aec56788f51f763f5c3ff8a330e5219dc53e42bb941a0a9c540820b14fe01b442a8a6110922a0c3d984750f4a0aec5698a3e85770f4c036881b09aa13643bd842b159e2bcc47b85f911b216dc1d0859f14e90a9e1058a7f011e1554013884f1d5e2ee4541882d14c20a441f582a70a7e0c8a105ca0d011e1e6415d870f14f60cfc540820b1d5e20ec4128a6115060a44243845306a70ad451f420b9036))) (q (q (ReplayFast.packedGroup 6 0x40ec7fc878d0f161f9c09d85330106024413f80251e16075c62d83530ce9075e047808d01ba04244c6418189b6135c364814f09aa4e040c9827e8167020c048827f0aaa136c013854d09ae053c0598eaf03021cfc18e844b081e0f0481d86c90f16064e04784d509ae14c4299808d0e0d060626d84d909123fe420740c9811e135426b80e30a6502ce0a780cf01222d4a041c0cf0122154c01281a70f86053c04180b31791020e012827f011e154c0d1827d0122033c0d387c301060c542258181029e03b4045808d00d6031c7aa8adf06161db44c68b53011e09f426b91df0cea064c3188b4d1caa03242148a4b08fa28c20c0c14f011e151c00d838723e22d4c0638eaf131a02cc00d80251eaa04ec44e40838aa600940d387c3011e068c13e85550a8e136c013801b09b202e40c0808320763fe43c6878b0fce04ec18e889d07022632041c547003602e42a980250346023c2aa8027010506062a98025034e1f0c0a780cf01222f22041c08301d1053e3c1903a819f023c1488853019e115c5fb40cf811e0a442a3801b01720b441c580b5818e0a3a048c08f0a8e006c3de8345019e053c0488291058602e418482d107160a3a048c14f1dd2211406787bd068a00940488411016a1fd4772861d0ff1024613f814f177221143de80cf07420d14047855509aa009c26b8e5503021e2c048846124120c74299808d0c4502460a78845012106063de834509b613647b493632531053e06787bd068a09fc04785470036060404681d7029e0d9c06b918d01d649ac05c81d916f20b6405a8e54829f075c00d80cf0f7a0d1413f8181011e02342a3814f01ae38848c680eb24d602e40ec8b7905b202d20a7c08f0aaa009c0a740b58836293405a8a3a83af09fc1d081810e06023c04680cf09b613640eb838b0c2e3fe475741d7811e151c00d80d7231a03ac0f880b883032ee406780c70742155426d802709ae0604383411f811e117c76840cf87421b2c3de834504fe144c3e7808f0aaa009c010854d07aa211c42183d7069e06ac55f80af07b646341c3837d20760c243f387070d460c8c7728abd019e0394026828103ae333426b83f911fe24144858f1f07f6167c3078a41138e2a1c53189f9023e283a1fdcd050c5e32e21fcd15b1a310f6e047834f07ae1ef455f83d507420d1413f801b004a022c046813916d2023c057884309b6135c3c587e70e0e0cdc1038ed925210d3e1eb83d51086211c1d087bd068a09fc04784db09aa006c01284d707b61e343c587e7027614cc045808d0e0e3b6411a8367069e0cdc06e8983131a0fbe4c88d890396366a11acf0b0036009409d808f09ae26344c88d971b0608d406f8cc887db10a420989d88193032453743db908a1ef41a2827f0aa6151c26a801b09b200943fb8627076a2e821ebc34d07ab2ee41d087bd04fe023c2aa84db004e135c1ea83cd011a0f5c2258bc70fde1e2c36c870687af1ef4047855509b6009c26b87f10fea1e343c58707066e3b64057832311ba2e2477243d59d5e09fc04783890c2e023c1be855509b6135401384d909ae14cc071867b0fca18745c48958879b2dec13f43b5811e0e9e26a84d7011614ca1d0c7bd068a09fc04784d509ae14d40458b651772107c184830b051e0c94012801b0272023c26b8f0b1d2636b46af899122ca26340578d1e8733284c508863713dd0dfe538837714350de60478555004e1f0c168837586fa0c8a0ffc37514e207fc51e437586ea29242138a2e86eb10bc32e42b7887e0ada1b7c9d106ee276a1b2c08f10b2215c314923486a7154c26c854d09ae4f721a7ca0f14c60dac51a43338aa6009418a81a685e70ef41e09234810b006c012813b0aa6151c31689e9164e021216ac44506662ac2167c61710be3aba163c2c7153e1ea450142c7858e27f431a89fa858f18e431d8a8c856f110405c42b39432092c50342a795662a4c31d8a0084ff0184139c4d509ae09d2105c08f165a20da063c78b018d07fe1cc84350cb9060676c831c829f0e0418e40cb909a01b40478291090e0e24996843f123e2c4c4f58b8914b627345c6928114010246047828726a9020e062831c80c3082c53c806114c220fc757808310ba217c3c184db09b23fe43b587c3149e1a5c51f83e526ad020e030820b14f2298441f8eaf012221845d980cb012201841058a7914c220fc75788611502136c26c84d714f6020c50683d31c62053c53e8ed9146611c46628a4f1ed21e241a9414f94f62834370808f0aaa15343518709056628941be88d31465020e04880cb00c2082c53c8a61107e3abc430808f010629f43668e31070228cc9b7872b129a25743a840cb812201841058a7914c220fc757886109b613641b3837706de283451980830196124453e8a7b0d9a035c1b288050ed61e94754409180c229841058a79107e3abc4218a7f07ae136c013801b09b200840128b691ff21e2c3c7809114f628fc67589791f020adc5128697149e0c54519836f15de3b7421489f7157a07fa030c20b14f201840a780611506082c53c882b1d5e214453f85550a9a06041398a330e7e1cb41b68369141a28941bc84a3157629f451f82cb19d625b44a68fbb0d561d5c130427380c202241058a7910563abc15d885114fe0a9c13f83e706f209ca15dc08f0a8e006c22c8457097202e4168427f854e) (ReplayFast.packedGroup 6 0x2cc0924109811201f4243808f0aaa009c00d802505162bb4084811f029e2dfc09d414f811e0a2c044855500fa121c5768109023e009c628411f8036009452884550275042613f8c41011d032622a84aa816301f4041808f0aaa009c0a9884b00da2a241f58487011e02c47e0820b123e0a148c7811f0191032e0658a8913d6180c54e40cba5ae2d9c4ef40c9939a27ac54e810d1b19021642680cb099101f626a84d704fe14c403e827f011e0a4404480ed011a035c1688085076a15542a680c9090604240578125026a033c0fe82f309864efc1ef87390de60a3a09aca27141e0dcc71841258036009409c811f1d21042604185530a8e006c01281350c5a033c4ef40c9810621b403e885504fe023c148808901da023416880850d96206c5c580af13a227b44f589d502e20322067c13d1b3d03263b4872d0ea1021603e808f010621b413f83b50522154c2a3801b004a06ac09a862d010a12dc5c9889c810b154c0418547035618b403e808f0522006c16880b90cea021452883c3090a0d4a042c07d011e020c436885504fe0a442a98547035618b433a82d1010a1bcc3cb8b27010618a4047886d10aa0a4406b802506ca40ec1df917d048a0d4a042c07d011e020c436885504fe0ed44c881ab0a8e006c14882d1017203b404685530c5a009409a86cb0aaa136c26a854d03261ce434f80c90eda033c03e808f010621b442a827f076a26440d582911036154c0128411087e0acc0d3808526d6092c4b78a4b1492290448a881c819f023c03e8291010615542a6873905e6227406893bf1b420bdc51c860714690326012801b0272020c2a98547035626443168d850e92369a03ec27f011e0e9c041886d0aa6151c3128857010621b426a801b004a135c5bd80cf0272032403e87a50a6101f60418b7b011e0234067810907d615542a9862909860b4403e854700360ada084c08f07122ecc14740c990da12540478553004a037425c828504f6068c084828916a240fc06489bc819f15542a9878920761f3421e80cf0839047e00d80252001033e00d80251e0103264f6850513d502ce14281348123383c0b28d9e811729a41bb8a128107020c04880b3059e03240458555004e0c840478555004e0dd408f40c98f86053a059c0b30116023c142827f011a0e2c07640b38116023c142808905a202bc05940c79902329c642916718e502ce0639359051d022e0418091011e155401380cf059e054c0418091019e0b3c064881b016609fc04785470036135c16880ed057602e4035808d011606042618a5102d60ef44eb89e913a21dd44c6812525e6279a0c0c2cf0aa613642a684d70786121432985d9058e38b2045c0830122033c1678555004e1cc4045417193a20db44ea408b84fe023c05980ed011a022c035854700360b4405c80c90106024406782cf0576035c40d84c314a20f240b589e313d2275c4de89d1209a0db44bb89d510d20ccc3e088a3139d05ae0418091019e0b3c06482bb0166130c0c883bd077e151c00d808f05a202e4528827f01da023404580d70aaa136c2a684d702d61f0c18a903b0e7e1e343c586c913220c2c3838dac82d7154c26c854d004a135c0d38c5b0ca617641638e5102d636dc0db8d7e82d7070c0d88d70819f0324059855309b61364012814f1ff21f0c3f081a70bea03240a787c309b2136c7fc885113b6276434b8cf913ad032604180911d5e0b5478684c4816709fc04784d509ae461405940b582c24eb2059c08304fe135400d84d9004a02cc46e878d076a02d42de8133068a1f848cf40b58166020c46e878d01220b540ea40b38106024413f80b5019202ca05ac08f0aa600940d381a30f8609ec0a782ce816709fc048808304a2023c8c680b30a4a09e2059c08f0116023403589bd13a20f644f189ed178627cc4ef89e10c6a05140b88f751dd5020e13f801b004a0ed4041878f059a50fc059845b016a020ca1f80b3011e0a1c0578379068902d609a83b0816709fc0488083016602d401283b500360b3409a8f930a8e02e43c7855316a63abc06783ad07c20d143e187e1034e0a2408489ed13a60dbc4f489d9082a30ba067c083004a02cc13f83b500360b3409a8f9301222d4c1a68eae816b020c01280b304fe0ed400d82cd026a3e4c2a380b90f1e024405a8eaf22f22d4a05ac025076a006c16681351f261e3c26d84d909ae213c53780b514ca17547fc83bf075902d64e1814513b6206c531810d1f1a094420b40b381061e3c30e845d0aaa009c227408384fe135426b853301061874047827f076a006c012808d178604e405984b1016902ce22f80b4810709fc1da84d50036009426b80cf016604cc04187c31ec2277c4eb89db137a1dfc1f683cb079e043c46d886916f601ac0b582fd139e477c4f040838166020c2a384d5003600940998f61132206040eb8eaf0fc61f8408480b9066235a471081bf1b09075e13f8025003604cc067809109aa3d844c885550a9a2d4c3a38b1b0dee1ce46d7418189aa009400d81331ec2264405980830e9e3abc3f187e11aea39540df8da48167033c048814f1792020c067809104fe023c2aa84db003613642a6802509ae02cc16d83f70e7240ec7fc86fb25e61e343f3813b16f6022c11a836f021226441f780dd1af502ce059827f09b6135400d84d9004a135c0c083c50782)) (q (ReplayFast.packedGroup 6 0x3ecc2db85bd0c6e18ac0fc8d1a804f0f4c065814b09b6020c0368837010a01f43d284d9015e21747b4827f0dee206c81d87b10216047c20c80270cce1ddc9ad402788e6009c041806d106e206c54b81091541047e239808300da20dc40d8aab02122a72085c4730296020c03688371036295452b810984ba1a82065c085010601b441b807d09b2135c06485d109b61e94057885d1ed2009c5328a9314222a3c529837708e60f4c66240c980da020c41b80af10ba021403e87a5100e40ea057c08300da20dc03e8849004a082404287a50aa6135426c854d0192170c32b8ea30c762a2c2db8673021209fa012c025015e032632c84d71d1209fc1398b7b1e16354489680f6815f00942cc80830aa6151c312806d106e2174042807d0f4a136426b8e9d2076201c2e88a930c022a32012c209010a020c036883700fa1e9440d855309b613642a680250b86052c057827f10ba193c37b8f691d4606a41cc86371bc229a40458a99041e087c35040af819217e42e18209010601b441b807d011e154c2a688490cae3a8c31d82a70c0e02bc4f640c98b861664104808300da20dc03e808f0aa6153406580c91092195c13f828702132dec78580e99c1e3a8c10a8d508197166404185470aa618b474e40c5876a09fa03ec085004e1c1c351827f010601b441b88610cb2144c03e808900aa09fc26a84d70a6602e67858d508113158c07b92470a0101f626b8e88804f136c013879109b202e47b484d50b7a041404286cb010601b441b881b09ae09fc1da85330e021bf4379806b10c2098c5b680c50112032c50c8a1100fa26fa044c08300da20dc40d808914dd032e1bb8684818b01b40418a7114362a4c555837f139a27ac164825f15a902e6042808300da20dc42c86fd04fd02ce1bb8a62804f095401340af850e19d2013c08304fe01b441b80850dfa218442c8b6d076a1bcc38083f3015e009c05c80b3062a07fc72a40b9810601b441b808504fe1c0437986fd10c221641da8b6d07e602bc013848d004a006c09c86cb09aa008426b866d0c8e14cc0af806b078e0b1418a80cf15122a1c5078a2706e61b1a013c48d0aaa009c010854d004a1cf416f8f6b22a502ce24687c901062db4036808f0aaa153440c873d016609bca0e40b384fe0ed4010802502be3ec2057c0b1010601b441b808504fe1bf4430808f0aaa009c72a846308ca02bc14382d106fa34fa058c06d01061a1a044c76f14ca2c544e1408589aa135c298827e80fb1dbc58a406d8106021413f807d0aa6151c26a801b004a0224036862b0b720ed4099406d8aaa020c03e80b90f22021404480b100da02cc42b8487011e009c0628c35004e031404782850aaa314426183e7051d0316047838908aa3b4205cc08300fa021404480b100da09fc0598857090e144c2cc808f0aa6151c26d84d509b23da42db85bd1ace18ac0fd81f903560a149d9903b100e33cc6708d0b19aa108c107838920fe1f72059c08500fa020c04785550aa6151c26a802709b21e1c1f586290b6e16f431581fb050a054c26140b1810a01f404180b1155e1e1c1f5827f1e621eb40448a1b0dfa2e0a058c08300fa021454e879904fe2d6c7578857011229241e88775011e135426c84d70a620ed429986cb139a01ac0468ceb143625dc43487c1140202c45498b15020a16f43c88b948163136426b864b0ba102262a985471f0e18ac138408580fa14dc13f84d509ae023c299808d00d60ed4041808510da02245588a1913960f6405880b90166291c1318b96817314dc0588aaf1036023c148801b09b2135c3ca82710c5219b42e88a91028a05bc44d8fbb1fae0c3451b89ff0706031412380e914a24ca2058c4d509b204142de85b90f2a1864523810b13d10226041807d04fe023c1da84d509ae14c4365808510da206c299808d00d60a4400d84d9004a02243b7879b12da25bc4bb8fbb11ae245443480b1017204cc05985bd0b721e442fc87531c1e070c4c640b9810601f413f83b509aa135c29886cb010a0224436881b0ede1e6c4b789150f2a09c42fc886d103640ec3d887d48167006c01281331b3d02c6436881b011e0a4426a8f870c32098c2dc8675020a18c405883b307ba0f449a98b4e8163023c058935d08220a3c1c48ed08163292c4e09353076e05ba044c08300fa09fc04784d509ae14cc0468a1b01123e1c1318b828113020c03e827f011e0ed426a84d7010a21b440d8533011a286c9b3896d1f76273455982910aa600944f58089034e296c9a487b9171a18c41308a01072e28e2044c08300fa14dc13f808f076a135426b85310d960214436881b0a66023450d936712ea232c4e683dd00d6006c26c80250902022405886f30f222aac2de88a5032204cc1b3843d246902c650d86cb09b6135c3838aa51dae1b243b88a39058a0db44b14089811e0a442aa85470036153439f838305a20c5405c4085811e0a4429b884d1d5e01b433d8679139a18643238b5d1402094c707407d8106023c03e8487016202240598291109a02145968eaf00da28bc1ef83e716de0ac452440b3810602cc06580c98106154c2a386251d3902ce03e84870112042405980830aa6151c312808f0aaa009c14280c918a20224041808f050a151c2a9862500fa121c08480b30192130c1f380830a8e154c31280cf026902ce047801b004a) (q (ReplayFast.packedGroup 6 0x6a2064c0c91a1d068606f81a081933a741478e0f0192079416e830a861b037c718430b8aba0c268f68e3085fb03ec80c8e3c85ef47b46c342dd9d52158c2978c5d0b320bf416e893303960bda16ec52f0aba447417e8c5d0b321a243a48309281e0b7405d921b0aba09cc07442dd910a01dc45f82dc8613157488e86950a5e31741848d9f0b5a098c75143099b5e16b40ef80fb24850bf63328c5d0b32378484191f901850b7604582f68527246c490893500ee22f43078003085609aa0f2ce0f1d3a03241498e6c83430cd40f281a085270154332851505a200f496392690112488c48d891904222404779890b09c63bdc5be940126dd098602a86651cfe145458f92692446459c6d782091d7e49846f940c99d3a0a3c16e80c91abe034402f80571c823fb49fd40c99c1e19946a8852f18ba157488e803f01a2015c82880930526032413092030cea26047f042f7a0663952179c5ad1b6a431216ec28f017239b216dc57d04f209bc78e408b80720c9c045428f9c1e3a74147825319450b0e37781e501d63d22129c70b12323bcc77b890b27560b2c28e856325762474439891b126a492c108821300aa488c332802f25e246bc1778253239d0a3e707828f1d3a0b0c65142cf8b32030a161c0510a3a1c2c48e8873124222f433282c3005e01cc1708e311cda354411880d51d5a3d241aa90d903564c041ca408b8386022a163c13910dd0aee8628c3d253e43fa147c5631c1e145415d8665163e4b1c48d891912023bcc485828f0176015491186e71dee014c3178b7d0412084c16582c718ee031c9308cac851f383c167828e85b343cc63942d798e608c465942cfa1e6354215dce0f051e0d9c15d82b680d348b412d80688577145402a9223057603dc334803d0ac6329c167886f11fe46b49d684e309ca058c12d868f05ab486c7cb888711ca4b4a15bd0f31a990a3e15b828e858f00c4920913923863f1215bd2c71232242c779891b1202035c28a856309a20b4401e868b09c60adc04f805524463bdc029862f16fa3bac165859d125a17844a885430e261aaa15bcc73058634e2147c515051e0b5402a922305763ac407b82d5007a1c8428a86d5194e38e4148d13909ca01848f3886e851f145416a80552446158c15b82bb01ee0a4414782c710e221bc12d89011de6242c59f83591ef644e215dc2cd194d0ade28a82d500aa488c2b18105057603dc14882c7056e3ac2163c03d06ba0bac71c42b784b60adc16393ac85ab035c6ab42d3802e48ca168c515258e00f49e242cf9de6242c59f8ef700a618bc5be82cb24f10b3601880510a2a158c48d8919123a240448588732272139495d93ad235a1a3ca2542c7967e21ba162c16524810b0e385888f00c10aee28a8055244600f42b1891b12322404779890b09ca138c0298b7d0d1e3e5a0a8c03f01a2054215bc209041a49846f642b38fa2182a153c0a1247d0a466548749190d05260a48862851f014478891ad1b090a2e290915c851315f413742878bba1262142c5571fb6471432b42818afa158c0538fc710ee196491d427f8afa09e213dc3390d46462200dc01b1119057600d815c84f3006c8144273803646aa138c01b250509be00d895a84c7006c7894261803625ea12fc01b0ab100a600d802884bb0ffc1ad831e84ab1d14026424ba4ea0d82123c9570f6908d62d786951879087e28a8936841f1f4c33190691675082e2548e3483ff087401341d783a21b7a0eac077117e448a0c8c19124c906c619a84ee81eb243407a8910834f202c09c41938a7231720c8c3350abe07e479b90e31fca16c41be86950d261bcc39d8191213218b43de88450fe10646313920121962ad484c4181805e246c48c891d120221cc27284e300e60ab4083417183f247c20b7c637257505ae28e8b3f1231057e04f856309a2246c48c891d12023bcc48588731dee4eac263872f11c1054e04f802f00a2158c28e84d11236246448e8ef3121621cc77b921b27564aec03982cb08f6052c177889111ce22cc4aa86ab0cfe150c96f85e30449047e08f915a829f246448e890b10e63ca49d5413980a23bcc48586b7264a4eaa09ac6cd275504c68ee89dc825f179c933412589ca047e59f88fe823b223c9cb41178afa40aa085c01b01f6012401441098e6e1292065c79507c20eba064c2d30dea3dca062c05f1a8102ce44b93f6816308742b981bd236d02be3c89074811f178c4be408d81a6040a045c39d27ee2302042c49b03622f02001c11d0006045a041c01b05ae0b74014407d90863d8a036c01b0f8e1f1440a40618a3a3c3a012c56f00a6486c77b82132165008610a864080372ec4047801b079a023413f401b80da020c41b801b10ba09fc012808500fa1e942a3855309ae2dec785903b100e00843128e891d3a3a8c6a880278cb649a2010c4db010601b441b808500fa1e9426c801b10ba3da42a385550aa613542a685b70b7a04bc90980b11ca9006e06284d50036008426b802700c2025c098402789ae3a2432c802516f63c2c9348d50804b0214041806d106e01f43d285470aaa154c26d84d509b2153401280af10ba3da404580271436282450784190b6e16f49098e548117032c06480af00da29a431b8ea2804f032c06480af04fe144c0128085010601b441b807d0f4a151c2a984d509b2009c1b880b30116) (ReplayFast.packedGroup 6 0xd7415182a1117e3bcc48580051dee4aec9d5839b067a052c1dc41799ba64cac01782eb0b9240941ae40d18e9a0322062c0271e6e472c93283250e9a02e478882eb0e3221c443788730e92240448e913901ee479c6a840b9804e13ec051874d011642bc6514069841e03da013c0a309f602e401385150a36032496290591cd5009e06890f301a2009c03481791aae069c06f910d0189069e0ac90f30ac615749268e0f2492247443981a683d70cd40fb8654834f46d46394159a1e63512068c0d106f20a42068c17900d2009c0ac855d03d6069c69c80d110660334a0441eb8ac61d3469c8f211c1e07ac92441a78e9a05e2061c0c30b32064a0bcc069004e02e405184fb019239e47908d5e818f47b465340699d3a031c034802702f2031c06f8cfb00aa01a43a280270ac63954736855d20b23d241178e0f0356492491186e722ce24646f782091be63bcc485857d1dee2df419c85c3050a15f478d825f041637d20bcc0550e8a158c73690591c1e492491186e722ce2464779890b0c5e1a8c77b8339041202ec0bc81df256a46246f941798e9a0bf46e040c782f2015405d802723ca383c91186e722ce094c10481a704ca077c06342658aba01148f841a79926498463d417980aa01a43a2817903d64e5c3a58c891c7a38d4755886f034e39120f5c91d10e646d464441798e9a01a605c80a309f6032403481eb01ba41640bc804509f649c41324069814613ec06481eb008a0d8405184fb019202e471782e504a21c84034827b1676198c7628caf1d76202c163806084f71c8448c81531de6242c6558ef704f618ba034c251272e054c6504027804e01a47858d5700d20b44199837d8e8a3adc8b192c30daa3ac2199c027014613ec1bf80c885a301a4199916325860b42199c06905210b463a2874d22c638dc36a8e3a80d3009c05c806906663c2c26e85b306fe0b447074333866601a40138f0b26110cce03480271e1602e46af4069804e158c034833306fa0dfe0f5939e866701a4013856306660df6707835fa492246c480916286670ccc7ef42658a620992199c5490a8a1d348b18139a586186c71e406981723aa2013c33306be028c27d80270192383c05c8563194e2d043a2874b26fe03dc75b8eb91d6219642be880b00d2355c8e58355214633ec61c907d207901a62b18b4101ee00c40288069027221bc882433386be009c1994365868623444964333814613ec0648e0f0ac649245a082d90ac6028c27d80c91c1e49245a084dd01760cca1afc0270ac6028c27d80c91c1e0de49248b4101ae13746398333866601549118cac804f02e426e84fb0a6a009c1b2835f06f31d3471c4365804e0a4605c8eb2804f02e426e84fb0a6a009c148835f81c2062c3468b248523009c06b9309004e06fc12cc03104b106fe3a68c88804f07ac05c84dd09f614d4022829101c233ec5628e55037e37c407d88ad1e9e3ed46af8ebb0412009a148c0b901ae357c05c8caf05ca094405c872102a603dc720820f80621a64148420b8bb6083a05cc045014613ec36580c903d6082c0bc80dd06be028c27d86cb0192082c82c8e6d014613ec36580c904163f7c2a5854506ca02e49a0891901ee3a741b8d3970cc63a8c2548eae8417028c27d86cb0192082c1b281eb225d082e105836f8a3a328a105c37106de0d9405184fb0d96032474e8ca30e4209443658153272e3a8c36582510e42054c07b85630062015404f81eb008a134436a913909ca17ec8f3886f24324bc40778f11055a082c4338711122d0dc674e836f19460d9405184fb0d9603241288e6d0e421b2c1b88ea306ef054c9cb436f868a028c27d86cb019235447908e6c86bf144c1b7420b8c620d7c331820a86eb035c638437198ae15742be826f04f217bc15d436fa4e209921b2cead014613ec36580c903d601143a48e3106c30384887434d80a200b40b2834d161d0d6e06b8e6c86a732546c98dd3186239d21a7c57d0be6471a1a6c89523790cce3328c73192a49a428a8b1f0412031c9308c7684c309846b1430b8cf6192216ac7fb0e750b362f381b38b0209e2092c5810ab60b52064cd0f0117032404581248323079c5a441518bda09e2045c2cd0666054473680550abe383c7518ea928ba08d4442888700ee22a445f88730322328c297906f223a31746cf86890d2616642d4920b21321dac38b8de104be079c1908e31011639542a787e5080e19e44028550832301845878e310322367a0a8ce0f06660b347548e6d03663544651852f02a106ce7368235008e01ac18581910362367c0c18d511caa0ec40b280d503650c2e28e8ea31c620c2c03043339c1e0ccc166851500aa488c75143339c1e0b341998ad9068b035c6a843338e4217e404486611d450c8606f90ac861721cca0b4309803a4e3216ac5e704f10b362af81638e3609c2092c0c90abe383c18581251d5a0b748f68ca30abe14742e48e311cda011c0b1825b9b3e47dc8f98de082c7157c0b841258616157c2fc8e0f1d5a1d24092830919450496092868f0a2a015491182cd01ee2cfc43788ff235a4eb489c816304b60b52092c03d0a2a0492185cd511d5a08c416ec7491c61022601780510a3a158c920808901ee059448d8919123a0b34480890b10e64f8c89c92bb00e61a3c30a428f865e100c97641e5a4363bdc1048339130a))))) (q (q (q (ReplayFast.packedGroup 6 0xec2a285490a9602347368039004e022a046cd871c72389409c915a81171d3c9a088ff1232503403ccda51b624e5c8788da8807700e48c980c5192a40cc1398ca71caa32b42cf81d6807300e410d803b21e634ba01cc4fb0206383c10d80a100a201ac01d808d004e028c04586cb007201e40168b0f02ca04d48fe88711baa01dc45f8047244e0bc40d886891b960e7478c800f057d01e61198d768073040c27d80a301161b2c70780a100d600ec04680271aea00e417881350842374c03c8dee8207086c85d808c8143086c050863f01190286640803b811a157c10d91ed0076086c050810304a20234096817905ae47f48798d6282f3023408180a1007604b410d86cb004e158c27d82d900a22c3c1a6813510de166448592bb0e96170c0c98e81025e0d4a096c1ad01e2420c8fb8179110e32b4472812d16fa1d2c65985c3025e32d201dc21b0142040c01d808d0abe009c0ff82f718ed07fe01381ff2106221c43991b4843f47f46a341b78e8a349a050c10304a20282081ce0f011a040c7a5821a8207383c0468103036e086e01d8e30836f3e9c72a4103811a383c0f9855f020606dc7d2803b0373095c69c41b7836e03c404681f30abe05e47d2808d215e00ec6448e3d1c4a00b48f4839d0b32046c7af8e4c8207383c04681f30076157c0138fa51b0d028627d80a3019101e629c90b08077045401d8de080d30604034403b8e9a023401d80470abe009c6cf80f1017239540db80c3036e03c485590af18e600e41ce8179195a47a42cc9067023601e4659403b86ce0d6c081808d1cda0284857855f0372014401d84d100c20604438874901ee24043a78659041e138c6b18d6503ab1664025929a837300ec0788c730e9232cc38d8271195a08740bc92c324d206dc271865f1caa16647d78cb482070d9c013810301ae364a081c0271a4a02348578027020631dc0bbc5c91b5d040e04690af0abe009c2b1871b04e231dc6c98da900620bac928408d811a3a72061c2eb00c20c9c0ea408d804e02340dc81031c1e165c0618d7501a63202061c027011a06e4081856309f6383c924891b126a028c06486cb0cca165c061410383724444046c08d1c61034e0168665058902363a6808c819b00e40e88327073a0ae4193839d224502360468e30817307c4899408d8206028c27d80c901720234736409380ae0374023852f20a2024c182817706ae36e2046c55d1aa2034c04680cd281d07561ce81d510e1040e6f08749014613ec064820b004e06e4023821f01ba040c72a821b1d860e742978059160a0eec1d4421b8e3608bc48d821a845f1d242b184d111520a9c87387bb03f2246410d421f8e9208bc438891b043e1c6c10d422f8e92158c26888a9054e439c38887bb03f221bc48c821b043f401c659421b86e22cea0fccef312163bdc317833b0cfe1aac4a78714837302e47364115814613ec06840b9814613ec05c80c91c1e009c08a81b903f2369409a8ca700be355a09ac051161e05944378359121604d20fcc115014613ec05c8379019106e608a80a309f602e41be80c8822b028c27d80b90192383c2b1835e821b486c77b862f16fa11ec165814b044a1d6c459407391fe242c9d5803100a2242443a8073059233b42b192bb028a1b8c34c8b3f24f102e608a8deb021a038408a80b9004e02846d280f1056e134402880271b4a060407b803106fa0cc4372913909ca07e4009829f055a01cc895886f167e3ada086c1151bb602e402881150372094426880a101e2035c71c8d5706fa04340c080f7006201442b18f1105d61d243a7886f20ae19ac48582a30542251463f8500821b03c401881792586087489c810d062506e60138d9a822b02e4018805103720384105915b1212240c43a891d00e603dc1708663022a3794198925283ff43cc69241f9910a24346fd41b9817201ac26e802709f607e42dc85330416167c0dc860d178a07c472a41f983f2456c484887501ae34bc8038dc083f3009c6ba40b9804e13ec05c8e9d09ba16e407081f9007e4a2472a8de10c1a367a0fcc4dd0a662c842cf8c7482f3015412341158c1a4fb408a40b9817232246df80dd03f238e205cc17903fe009c10d9195017234aa10dcddb1ada456c48193cf1bb907fe01384dd0b7207fc74e919501ba082c0dc860d22b6167c56381f10e9234ec36a8e568417009c6cf41ff9d3a03740ff821f0c1a045432d8741097239420ffc02703fe035c69141ff83fe36720bcc20b02f20dd2105cc8101ae31c465681ff193907e60fb821f0c1a0454331821b1c4107de0138d8681731d240138df30daa02e20bccca70e9203148ad86d5196503160138c76817335d48ad8dea804f028c27d80270172144c28a851d0a36022c7f290af192102e601381f90abe01148f880c503ee009c10580b91c4a3f9427d806b02f1082e028806b004e499479b80a309f613740768031070e0324365853503161bb435193ab121a24444808875115d07de0228027017242d47184179814603243658538818b02e40138f37061a328a05cc027017241c40628e6c817313ec0bc80b900d6031401380a301921b2c90a8e6c82f305e40138045202e35420bcc0b900d6009c79b8367017603ac0629265064a01142b184fb02f23f9487186892656395429c86cb034f17242b1802f200e0bac77e887110de) (ReplayFast.packedGroup 6 0x1d145a081b726fe035400e94531b55024e046806909f6028c0458073019200ec012855f06421d1412c8ca4811b00942af803b01160232034c08b00e601a401d80b5012608c473f4093816a009c012803b00d2022c27d80731c1e028c064851b0abe0c8401c809318de087c0db40b5804e009401d8069011613ec0398e0f0146032428d803901260c246a240938bda157c1908093016a221c90d82090346005c8f840b590e623949888d950aea325a049c55f011b40848f8408b804a028c27d81f303ce032428d803880e700ec85c802480d3009401d804709f63d2c051855f0192146c8f98038807700ec28d8025014613ec03490af019101a61b7803b804a00e4046808b007606e401280732156024c034808b014613ec0648c891c8a00b406c4093811607da046d1a100e501a6045803b0072009403491a11a6d01a6034808b007606e2034c039011600ec03488ad1a6d022e01c80a309f601cc45680d080e700ec6a84069804a00e42f6855f03ce3d240d980ea807738c4012803b215e045201dc03b00c31d34718403b8116009c0308e3109f6028c0648039004a157c0348749196600ec0398cac80d30234049874900d1024e2e48e7e811b1c840348e6c80c3158c6c98c771b0e01842e4820f209d022e012803903ce02ec7a480eb0caa009c04580931c620234012803903ce157c27d802d016a42a43378fcd23d208b482280ef02ae19442cc844b099639549a68161235e21c403b839d023102d605d80250072079c2f6855f09f6160c12f85ed20be0c649f9925704fa04041c2409398ee05dc6c3408b804a00e40f380bb1e9203ac0138d9f1c6202e472a8ca3004a00e40f38655064a011c2f6855f0ac600b4754823518ae0bac0d3835d0d12082427c81a50b524302039c5631946018401682eb10de21cc1ae890b123a4b0201dd0a904e219bc11681571fb5009674e802502f601cc012851b00763aa405184fb004a146c06480931aa101ce012851b1d520094289851b014613ec064803b041603740138c5d1dc21e442ae91a903e20ec478380470d2639546f089390b763a8c1ce805905b6163c1e086c9160e13f4584403b86de009674e80250ac601cc01d80b50116383c924891b1202458c0ac408b807601cc012808b007102d601d8073004a00e405184fb0192022e0ec939f0072076407088ad004e35146398d2522b624244818875123a4eb407b939702c219643318295053a08b42608d5c807701cc012803b0e9a06e2039c0250072158c01d807306ce022c7079249123a21cc8da8ada811707640708f4880e700ec2ae80250072158c03991931c1e492448d8077117e009c04592b10185022e023855d1a72022c6924073807600e4013856300e6383c924891b123a01dc45f8873236a011c2ae8c771912022e176808a80e700ec0128039115a4c2201dc039004a028c27d80c9115a3542012c0a309f600ec70780c9004a01cc1be8e7080e71d1405d82610ac6492448c890b0c5e1a8c7798ef70672246c48080552446458c8c48e74804b028c27d803b0192383c2ae802500e6009c75b8da51e2e47f40638e3880e700e401280730aba09cc758407380763bb47074025814613ec01d80c91c1e015401c80270ac61b9c92492230e8a082448c890b0c5e2df4353807306ce1bbc05a80251b5d02d6377836709f6383c05180c90412170c3a28027016a009672a89191de63bdc109802506ca3f1205ac34f1b5101ce27d80a301921d14039874d1c6501ce27d80a30192170c3a68072804b24640e28ef30cca0a4c0b3802480e70d3c71e403b8072009c0ec803b01c23d2403986cb0e8a062c05a80c506fa03346d7868d19662b2c0d081d11ca903160ec80e11e92040a05ac6cb031613ec0358535164a01549998eaa80e700e40ec803b01c23d2401380c500e63adc7388da5016a4e7c65340b580aa027c2b184d103021d1c2c38eb9167e1964260886f016a0a72039c03903b203847a48251031a009c03981031b3e456c47f92c3167e0282081d39f192901ce128810300e6047c2b1815f0e8e161c9cb8db10cb249546d440738ac601cc6d741038ac639fc0b587470b0e4e5c740865924aa39d2062ce9d0e4200e401d8251031a009c0818d9f018a456a081c03903b203847a48e6c819b00e40ec912f0075031647f92c3014101e620681e4807700ec03c80c38e9a502203cc03b00f238c41288039031a1d2475b806102a621bc9cb80a19de6242c0864079807600e403c8f07191202363a48cb280f300e401380791912464c2a28549011901e601d8039004e1d246598daf1d6e39fc8c9915b0a8a1524961861b1d7d00ee01c802700f200ec3a68d871c7200b43a5814f1c6a4e5c8788e3c807701e401c803b1e0e06fa045d033019a395203cc72100720764128808b00f2157432a8325206609cc72a80a11c7a0ddc71c40a19d3a011c2ae802701420744016806105d60e740618871001e356a050c3771b5101e604587210072009c05080791ce201a46d240799cda1c84128869902a61d3c8ad80788143022c3908251004e158c7128d871c7201ce0a9915b0b0e4e5c331807280d3015404f84d100d1022e01c803b1e0e322401c803b1e0e1574390809f004e158c268903304e639546568ca718ee074432d93970bba246c48c88e1126a0acc0fc403b804e)) (q (ReplayFast.packedGroup 6 0x46e474e81c90cca496c8db887710fa21e410482151de622ec48d8ef726fa0ce4289803b064a0cb405c403b802600940a38ca3004a004c74e8055028e00d48dc8563039246dc104821524b621dc7798ef70672378475185f310fa3c7c45d809d121621fc48788f10422084c1478e5501023ab404581171d5e1fec01d40819216015426883410e4e1cac47085030bc2177c2e38929126223ac47383fd092e0e6c21c401380aa00d404e802506ce158c2688e0f1d3a030c192832d0192147404693970b0e395433180a5096a1d44050895f05c20bbc155889f071e0ce477b8081110a21e400992bd027e05b2064c325065a328c181852f01c650ac72a84b5071a0ce477b888510f24af46cf40c39c1e0d9c0618035014e21dc7798ef70672328c29780bb2522031a061c51d018502e605c8e55190232b42f9828e81730c0c0218e55071e125425384b304d6058497b40a1a3b242940de80a110dd029628e809d0ac613448ac8879014a17fc2a187270e463bdc7d1905a811b05ac0a94071804e009456c8d511d3a3ee470780db00e20c94196807d81b64b5472a40719f72014428e8035013a00941b38563014e45cc7e3887710f6220417082ef05c6198c32d890b10e6416c95d80710d46051493c87210b1a02343548729020a17842ef85fd0bf6171c4948931125e24ec4738977073e11b43d187810d121c1c1c88b0b00fa2c3205acf191ca900ee332818f0fa6126c088884104d610ec0a0810f0f41009e75480271c1e00d4012803b065a02d40a38e6d237201542b18e551946378483790031b3e08240e091b6816b0094013803b065a0c947078e6d1caa2b6417f8d511b92367a01dc027004a00d470780a710ee3bcc73680b5028e02e46518ef70672156c021852f131613cc34a85a9218a1c5c01d857d10221cfa01dd45d006a46e401d8ddc817300d405388771de6486c104945d028e39b427d8ca31d4602e4063cead018b1d1c75740b98a5e262c021855b09e616a486286930d2a0c0c33687e1100e248c32884bd095e3ea497b40b58ab600d470780a710ee242c2b180b9016a0314063851d20b64aec7e386a30b8619a48618d4f025e3552063cc71059a327a062c035014e21dc7778879123602d42ad937f0a2614747f28c7118ea1604905815118f902e66a882311d5902d61b3806b15b5016687e90ed220d009e75480b5004a00d42b180591cda156c0138325065a395405c8ca3018a12d40a6871b2872378481182e124a23a8a062c325065a395425a8ead22b2053443c8de1127e1d1c6cf8eaf0b623eba05cc0e30606010c2978ae9013213cc1588b551609009e0128367006a158c0538fc70172030c43b8b3f1de6242c90d8b7d0c6e009c65240c380aa00d40538c1922e621dc59f82ef05c63bcc77b921b08f6050485940b9804a00d41b380a710fe21dc59f88c31de6242c77b921b0c5e2df419c847b0596052c88184b51caa0d0c467894f11223b24355839b05460b0202cc5130a3a39b405c832d1946395407183030086488402c40b98a2614747368035014e21dc7798ef7067202e205dc0430d7902e6651855b223a010c27985a90d2a010c0718f0900b24314205901e816b02d40128d5115b245bc02880db013a158c75687471d5e19cc8648de10172242c04692bb0bca170c7f58ea2817300d443b886f113201c48058e54816b147456c8024811b134404640259c6201a4012832922ca0d12049cc891f7238e2012c0251c610236470890b124900963a48ead004a38c202bc87924b5009603480251cda015c0468ea9008614bc2ad858109e613d42d786930fbd015e3578563194646447078de700ae468c43b88e30cc20a1c74e40259aa23aa4012809300d239b42ad80430a5e41bc88e84f30b5202d42ad81631d4502d67188d9f23460ca4862919d10ee3784779803a812738c4034808d8d5e328a012c0251d39022e2be880b12d21cec01c86a32202195a012ce31004a01a404583391dee221443c91a281171d3c7518afb1d5d01e68908f1a807717dc03c40259d5201a40128e6d00aa158c01d8e0f0392085401a91b6807714bc32d85dd00aa027c3908563234600d4194887f10ee21e405888c31de615ac6f080bf24360ce41b682090076315c2e2808b0b323a942d38d9f03564ddc2069262811700d432d85dd237e43d43448d9f057a3c8c75285a105461d72039d09305a501a600e8d0e8077243449e85030c7a1a8c16a40398a9217bc862911c804b009465140278502327a012c0550e42158c28e80250056009c0d590e523b2450c8db887710f60b24779890b10e602fc95d807108f60db40a585a2804f009400e80bb01ce1c8401386af1c71009e015851d00aa158c7dc8e0f004e00e49cb85870cb2198c85f8e3510f23f0c05280a103a621bc710807109723f4201ccfb902a5009e7dc8e0f0056147402a8563004e00e42c38659217e21e47e1901301420dcca3140399236247443c887320260dcc8024027a72e196c48c8fc71de60da405f4025803a33c400e8d090e4213ec06482510a3a01542b184d1200e00bc175815310e221bc1ae93971de6242c05080bf20b64aec10c82a7067619fc0fc86ab0eb2301c4a9401d807600942af808b064201cc046809305ae024c046806909f6028c04580730192146c01c8e0f007600940138563026a) (ReplayFast.packedGroup 6 0x16642da85ad23f6098c747410f9aa2013c0908e1d0dde15746c0911b0b6a16b408782631c32028470b41219aa23ab408f804f0a4e4df448e88731d55047e754810f8a523b843498c5d0aba2bd40878289015d04662ee91e281871ad4061873a806719940b292cb092a4af443d887310ee3bcc019804f211a01bc19c913081bb15dc9668b1081af17cc8bd40c98a5601747fb850f05d204ba05bcadf0d2a1e3427b40b38aee09ba046c565011902b60a58e30814f1ac4368409f80263a2a046c56903dd020e00e8e3080e307ec8dd401d816639b41a2814b011a02cc751801d01da01c405b8f3700da020c08d8bfa810732146408c77184622aa038c14b003a02340598ea3010632146368c1f190217b46118c1f19020854330856526fe3f2472f832b038201c2041c523009e488c707401d8296004c751808d014e020c2af809f1d2e1d2400e8ec6813f3a8c046814b01061d2433981f3014e004c2b280ad019200c42918699227216643e5920105d60d7404f821d0672403c6f940c98abe012c65940ad8ce6326c74a869903aa44e2041cea3011a052c0538eaf0ce6463406b8013015a03240fa8faf0fd612e408f80dd045641e496d829d0f4e3d6c08c8e230a8a0f1c09085110256020a064c2f5066e10b42898ca30192343a056c0ad1936032468340a78aca029c0a1855f029a1d243a6804b1d85029e0a1918d026a39543a68caf1a3e00c4291804f0656029c8b9887706da111a0a6c0130e9a3a4a0a5d3fd0e9205060a392a11d5900762bc86b50e36007206ec1f50ce612e414c92db053a093c309926b01b902de06b80ed0abe48440f38017016e495c3fc877d02960f1418385c120f605020a5c24d05ce49ac24780dc82830c5406e408d816639b40468e9c814b360492d8ccc811b3a8c059808d01ae354461180a519450236751814702820234754414990c2121c42b40b38166051e0098e88816702cc9fe852918ba043ca0741459d52149c651411b8cc2383a059c0b327fa1d24294855b02363ab20a0d2a1281d02ce9fe81411a1e3a8c74e85dd0e923ab42bc86b5002a4e2405941438e9a3b120a0cea30cb63a7209fc0131d0504ee00a845082733044a128fe682132184084885e826b19cc0fa84b9023e3ebc796829c825f15149c2412da2a6119208ecfd9023a04ea08fc6730fd6398208ecf5d0265046e47e810f2249046633981f509721fac96d829d10c20fc40c3407d839a01f208ac52f022a397408b8f5d1622143c2a286f12239045e021938509ee15148778ff6822b01742978f590df2381488e40cb96aa032c04b41119012217a087c5290d6a15e48458af4821b4bf40ae404b8af2012c13c41078ee219f43678690800b0cb41ce81cd113221ec44b88771dde3bcc43f88c3007a03c4089811b0286137c00280ab05422282081c09d1de623843938ffe81bb2b8c57280dc807317c401c4101835e33ba013d0d3004d02ee29780ba81ff17bc8ea40f784ee1eba07ac55b0bd503be1b5889281d714a427840e789d61aca06ec36d15f9036e245939281b3170c86a40d597962e9c5df40d195f22e8c5d68419174902fe3f9882918ca208c627407b960601ec20c842b1601027e027857325e2220c05f402f813e00ba066cff10cb61efa03fd01322e621dc1b6807e8193013c8ba408b8ad2022a059c565006a468c19488771f8e144c47180b31811030e3258510817306f42f1900c8167170c31e40a5823a401a04fc21d0cb62fea017c523099e00bc027809f0cb64e5c5fd891b123a06041108223120221cc89c84e525e2166c17782e3055a2192050ceab0a4e0472049c513272d023601e808080ab010402a408ba4b6491443b8513270d02062908fcb051501f61ce8ae1015602cc43d40739de2026a036c2150505018607f8073035101667e1925b1b6d015607d802880a303e40144025840a04ea00ecf9b00da1ce2009c01d1a1e004c28d8563006a1d3402a921d236a0bc443788731de6242c48e905b257600947dc81bd272e0144030835d1dee052c23d80591da901862b1851b236a21bc485905b0d461d14030405180aa004c28f832d236a21cc48e80251caa146c2fc887110f21d3402840258026015417885630a3646d44378873123a161c3a587450e9a38c42b1890b20b61a8c779803500c2051c012835d1dee19ac23d8ed511a2251a030cd5121863ab202cc8b50449015603080130a361d2c03e808100aa328c02c8e0f2446022675190dd1d5d0166009851b006a038c02c8325065a4eec72a405981c6158c0538fc7050221dc32c8ef312163bdc90d862f16fa0ce410486370d463b0402c873a8103004c3a68ada80fb004c034c7451d590186030801280a301ac71c809321124e5c7078dc127fe38f2013c0db004d00ee89d8e54804f409c80492a321461604114801f06950096779890b02de486a009c069004a004c28a804d006e02742b184d100761584136802700a2323407a851901120bfc27f88791202198489485d7228a1a3c157814910dd01c663b89131ca900ee0098e0f004e00ec44c802500261454026896b064a01f201dc0f50a2a158c02884ff013a134443b887b10f221cc481891b23a64eb489485d705de0ab40a283630b121a3c08385a4804f004c28a80250ae20132009cea9004e00d4012856300e201547368013028e))) (q (q (ReplayFast.packedGroup 6 0x3bcc02787fd235d01be866870880cb37846a88d9f15d63a8a028c11b1d4500b668781cd1b3d00a63a380828037006c718401f9de6007a00dc01b1945007e10a801f0231001e04580070041007e3939312803739b4016801f21e639b4016801f028e00a400d4033a1a6383a014c147003e00a486985671c1e343c92f87470a2605147978c111d5e1ac435c85cb0b9e12dc6c88d8e8053051c00f90d30ace1c8401494430412343c6cf806f1c1d00a60199443009215ec031832f0052304428885290d364bec0284029841201242fc80cd0af6018c0ad8fd90492174c04e802904ba163c0d5854b21ee0192019d44303c208e42bd80632036042c04e8c110a2214a434d401ba1a6006c01994430412343c7078d9f011e3782037c66502ca22e2019d0d3030617e4103889d0bf2510c11e80cd0cea02445a5401b8bf2434c0198ccf040a01242bd834921a2510c03785291e5e304472a86b90d62056c04e82430b96191432591dd0036027c2da9263203e1c7c05b83891906383c6f08eaf0cca021204fc5f909e613dc2a586f1063a0c8c1c480b7013d006e0ad809d0c9613a402480231c3e16d4931905d003613b405087cd0fea1e9c72540a18046056c04e864b0c8a012405b80a102664aa479d809e81430f94808809f9c36216c757409d80920c442d685d280df510c86883490bf2434c0198ccf040a01242bd80630ace1c8403782430482027c0148e55028a03f4053809d031202842da812324c6407c56f871f04de0e2427380d4814304dc91583ab21f21d7c2a5840f064502761a494430486029c03180490e42027c01480fd21a215ec1de86c31e5e1444274809d0141029e3b291268143395402485f90c8a192c050901f06460c6c3af83a50a960e2481e80d11f1e13e2050d0810f861c7c1c4885d0e8e1d14762409f848601242bd806300460a9434d92fd0262144427485cb1c3e02762da84e7003501be024857b00c601bc0148fd901f2055470085108067434c2b38721006501be2fc8675019a01242bd80631ba21a6c289851117be161c188811d123616642758fd3032a21e436f8bdd16962f848728ce502d2041a019c0630216510c15282a9047a08e484d823b0066066c0d585f90cea0334a21820921a20d24024857b00c601942948f2f1822174c3b187670b5a20643fb84f309ee152c378831f10ae0e2405f8eae80cb1a6c0a285110b0e170c48d891910f2238c87293bd1a3500ce07d804922fa498c70f401f9aa2051c019855d2222027419a82c303d619540d5806f0a523b8462e86950d26166402785670e4217e470784cd0b7647ec05785911d463b342bb825f0a12142c38886a3276a007c03292fb048a0f1c32b84b30ff60e3c19c86b711161cca037c09d22220b0c0a2806e813b027488887210a5231742cc8ee10d261a542ae804f008e17e419891f10356383c8fd8ea30aee09bc04f80af03060ec41018ecd0a1614248b5801f00ca43bc9da85ab078e0fcc25e830a813f16b415d409da222011c2ae91f1028a02742b388f92492247443985750e8a36b204ec1df00df23e48b380a0806735440a3809f00de343c07285f9014a0a6c027802b0ace43948db88771de63ffc3a38339041214a42fc80e91c1e3abc2bb8033041a367c6f080d70be608fc206809d0a16195c3278065109a438204ec5290b9e172c17d90c50e120e5435c8f3880df343c04f8147014a354472a8899065a21dc43e8f1f0e8e3abc26085671de63ffc027802b03a646dc294825109f61cb4393809d1d4601bc3388de10bc608640cc8103023e16149f8841914cd027647181d3013a159c32d85dd037618f486386090ef21f442c48f9d09a63bfa037c22d00dd027e687809f01ca029a058c7451abd029e6a88567065e029c7798fff06721d1c1c984b71d5d029e43b925d1c1d027e04f80a58e8a3aa2050c7451be1027e0a38d0f1aa214a404f80a11d460cbc2bb8747009e00ac2b38eaf1bc219c42f181bd211246dc43b82091de6040c7ff854106720664a1e83f506020c7c18d85571fb6006411b85cf1fd102869ff8ea2813f00ac02780b11bc200ac25a81db065e100c23387cf0376073c1138d9e805b00b47564079a4ba21e448d887711c60724332802b0aca17749bf81bb025218f42938217103e0cfa016ce6d005a051c031938d1a1e0d5403c814700c64e3404f80931fce082476f80a1028a378405c82f11d5102867f3823d1d45024e32d856510ee21e4471891b012604e204fc02b0bf2439480992bd00b2029414d832522e101e601390d3013d009e8b78026805b39b46a8802d1d5901be33885770a5217cc96882370ca6173c2e582fb100e431438780a70e11019e128829702c201bc7a98585178100b6069802d028e0054754810f00f2013c0508ea2802b0054033411f94be3d4c8b94079a1e23784015804f0ad206f484491b710ee0824779939b00f1043e3a58eae805b00b468740158afa14a457a86b50b9e172c00a87391f36204417d90c50e11019e29480670275034e0168d511c1e3ab42b480131a1e497492f8877028a3a24779939b0d4900b6888802d1c1e19946a8856922ce47d4289888518ba24d4167402d9bc2043c0168e0f01a63a22016cd511c1e00b433281651876149c08f8eac821f1bbc009810f1c1e352c0278e950aba39546cc81cb2236) (ReplayFast.packedGroup 6 0x51c6518019002a4ff400d8027008e15742948ee10032005400e86950d2614a427982db281d006e00c801527fa006400a801b1cda343c194901310ee3bcc846910b06721a947564027803239b200dc019003639b476f8d50803b006400e80148037009c75640199946009c00c83670066006c076802f00563cdc00e85e70abe0112017c0330032006c018801d0d3244e429180cf005e00ee7078e9d22ce3782018c019006600ae0158d0e8037006400d801c8057013c291802b00fd006e0098e8900321d347548027003200cc75686b50062148c34c84e50d1215a43a78eaf101619c44b291090412006c1ae87a5187d00761b3874f003900ce0198018804f009c651403386ce0d12015c0310a4615a41b4837310423ffa013c7490031006e2be85cb0d6a425200cce31004e43cc00a801b004e00640158d0f0a463a8c9bf891b10f24adc0e38e5501e6021c6f0402b8066051a00cc03b00260054291801900563664683916d1fc605940e0800910f60c5c4398897009500ae00a8019007600ac013404b809a0be2015c523288608f46878b81062e012c0158eac8097510c11e8b81256e21ec44b88730a460c5c01887470e8a012c6d68df102ca03c4089804d856a01d2025d443047a012c6cf8de1065e0a3472a4019828e009c00d81e30076094400a852306924344a21824300320c941978389014e1fb468793b3062e00ac756859923ae148c2b387451f9219647548173018d006601394430486006c0f1801509ba01340fd801900c60164756406382fe1a6c034853a80b3510c120824306920beca1e80c4803307ec1a4857f0bce50dc13c802300320a9409883a30966387c30f846a809b009c01d8251002a148c3f68d0f062e0134015c02b2859013675687470e8a3aa4025d4430482090c1a4806305f63abc1c78f39054a1ae416f403b804e32647074027804e0cc400a801b004e00ec02692651a4a012c0b285231ab24dfc618891b123a01dc43991ad001202d48198d2e80970cc40258d32809b00ec013801b002a01341989265009e148c911803100b205942ba91f7187621c432c890109c616643e58dee80b3013c29192231b51013600d80270662383c025c55f03e64a1201dcd51004e0cc400a801b004e00ec85d801b24ca179c2af8015008b09fc0188523008a138c2cc8e111b4205948fb8c3b267e378a022c56911fe24244818ef310ea247486d91af288a384201dc331217600c42919265007621c404891ae807742ec018852300ee24042718599018a49942f3855f103619b431386250f9607f43a18e550026179c2af803b0aee097c048905d03da172c974403b9c1e36641468dd8804f0054291800b1a1d006e00d90f3004d00be2b480310a4649841048c2121b605844428f2b0a0d009e6a88e9d0036005401d8027002a013c291802f22ce4df49118def123624744808873008a0dec6d44045808a4e3a017c02f1c2d009e00a801b1d3a00ec0258523004e240c48e937d1c1d009e2918031004d012e00a801b1d3a00ec2918e0f22ce492c10492611bc100ee07080310a460cc401d86e5004f033c271401b802a148c00d8d0f00160d5474e8027009601640268e0f24ba21ec0498903228e3aea02cc0131c1e3a3c2b2925e809b160439080630d6a14442e18e0f00f23a8a025c0131d12005400d8d0f1d3a148c005802700960d5401884dd1fce05fc104823d0d7e4cec02c91dd062e21dc43e887907923bbc45d8f1f123649f4332925f04d24f6429e88c7032e3782025c5230016004c744802b8b020d5403180c31fcd006e00d80151a1e3a7475685230ace497c70780131d12148c7e789970056246c43c90891bc100ae9cb8ea28037005400d802b1aa6148c12c804c8057344400dc0150a46095468740159c62328c00a90f3002a006c0158e6c80770114070942680573a746a88047216a00ec01581830096051401580470aba096a025c047036242d411a8e5501220ec46cf819d03860e740c88de08077011c85a8e0e8057011c2ae8170802b39b403280151a1e006c013802b0076012c041813e8097383c0098e8501e6375a01dc125027d00ae00d80651a1e0054013804b00561594751402b86aa3f9c76f8145009601440158fc70b0e0c9448d887921ca01c404e81c7007502760418e1480e306ac99d87ed036a01c45c08d8080e3018c02485b100e246cc18880db090a03f443587e508cd012e0928e9c802b39b4032801b028e354400a804b009e05147548e0f2446023e3a5808880973a7400a8ea90ab6012c08740838ab617b40d940698b960d24a21831d0c8a1c72032ce6d028e019400d8e9d00d2005c68790d32886082486f80510122383c45c8d9e80cb051c00d80651d3a3ab405280178a52156c2bb80f504de13cc40b801701fe4312032c1470036019474e80c70ab6343c03490df01d617a402880911b3e03a445c8e0e80cf162c6b140659d3a156c0468d0f1caa01a486f8067011e1964028889910ee3bcc6a8804f0106019405e84c124e607749e082090b5e1fc43e193f28107226402886590056020c0ee806480cf00ac0468ead1aa23a8c6cf802d00ca1d1c0278af721ca46dc7578e0f10ee21ec1048221098219cc0ee8ef310e6019c846408f80560cb47e3406980d23aa2045c0b11ac5021656483891755020e43d887310ee)) (q (ReplayFast.packedGroup 6 0x3f8c0e0887710f61d1c77988971d5e50f419c83470d6e03040048209041a03a46f08011080617cc09e911500c1000600b80151e16004c744800b0a423aa49508ead060615a402e85131caa071c44c874710ee21f47578ef31dde22ec0008d9f0082025c0b080030022037474e852d1bc1000e1288015002e3c2c02880e904cd000600b80151e16002c2908ea900263a249508ead1caa1d1c757889910f6225c19681c70606017428980a304a20004082839d0006058404c800d002215dc09e8e9d0b72081c2858665170a2f3c5d4864307120e441d8878f10b100362b48017113221dc779805310fa22ec43f88c3065a071c00a8f0b0016148401b825100d601440748269236e4c4c0778b22800f38c40028015002e3c2c00780071caa0064006801b22ce37840d08d0e803732f469280df19f50066007801706f6003600a8d0f001a3a72003c00f000a094400b8001002a01ac0038d0f15b6367c01f80df1e6e051c74e803b00b6072c0ef818b285a2b2a003c00f000a005c1bd8006801f005c00080150a26148413a8ea91a1e0174181803f01be0252003c0151a1e18fc74e4005800a383a001c39d006e000c08984df001e02aa002c01d002a005c7858019001614840718513014601ac00d8adb1d52010404d8d9f02c2001c72a824b005a25cc002839d158221ec6f0889703ba033c00140198026007400b80151a1e00fc06f80191d1200f402d8ea90e8a02043a580891d59007605680148037005c00080150a4209d402d8ea88033383c9ca8d0e802f000473640118aee143459e850a800f12d418180e3000d003601f81b0800f48848cc807280030054056801500be354400a814700ba14ac00090530b8615e4950800d002e001c0e48010800f001c7074011a1aa3aa40478000800f005c2fc80150002010c05d80e3028e14ac02e8579227e43ac56e9035095a00441d48e55000e01ec246902a802f000400a814725421aec74e4011865e0ffc83b400d802a47bc68740079eae1fd486e802a80033ab400980071d12005400086bb002e00a2003ce89002a00042ad9385275e00c407380e3001a1aec00a855b275e1a249c285a90b3214ac02e91eb00be010c34990c5019634d46748d81006a01f472a8017000e385c6db806d1f59003600a80010d760054000855b270a4ebc07380e30d1216648f5805f060639740b087470072005c028800d0976395401a835100fa21f46928da911764702006c0150002156c9c293af01ce038c295805d002e01441818e5d02c247ac02180cb0b524314349805f000e0034760801f00cd00362ad93af270a16a4295805d218a1f848f5804301961a4c2d784b71246045461385bf0c3204b2003c7e5065e07a420384688003051c75682dd0066000470a80390002005400d80331d6e00bc00a805f1aae3ac410a87bf0a56017402183031ff600d40b0802b120e22e46f58da500aa259c0ba82a50cea0454064874700323ae2000c01b006600340038e1d002a017c0e4805d0a56358c75f80010b324e142a280d90a15001e00e800d002a017c00d800701161d1475d803500ae1002003c00d0392199400a805f003600cc02e852b06063fec0b080071ab200d492d81bb10fa019c3e788bb1e3e09ac8a584950b32045c33a8860800f005400d852b00ba0c0c7fd802b02c219940068033008600444b381750cea045406486b90e8e001c00c8ec1003f04046fa4019878e1a543498f3902920424088838f1586498c86287f708be35ca003c01500be1d1c295805d12ce0c0c7fd817501921ae41e3802b022a48dc07d9205081200640d48545092603dc003885f1d8100460198015003600343a3852b00ba0c0c7fd8675002200ac34a8ecf0b7604bc5884011802a14ac02e83031ff6045438686b9002215149c2859900023a8a008c01500ba142c00385cd1d823ce43198184801b00540188d11002a00c40198ce900360054018803311de017c046801500be14ac02e8d1b197a007c10a88b70e8a008468f800d00220c0c4a091351ff6170c66e816100562c4413388890a8a072c666938505e6395200dcead1d3a006c00ec0331c1d006e01c8567002a14ac02e85770a16173c7fb805f00661d1402293b51ff6006c97e914f006a0ef492d818510ee01547798eef011614b46f8401b802a14ac02e85771fee00e43a28045276a3fec340850b0b96173c018803300861a5486286f100364174013817d01ba45342058347003a0c8c197922b00460092013c0150a5601747fd86650aee142c2e78031006606141f483e3018e201c013885904021f3c3f18adf1caa0c3c19280a910fa3c7c9f88de0808b19940e480151d5214ac86b854b0a9246fc02e85770a16172c2e78ff706061ae43878ffb0f0e0fc445887ab16aa01bc1e38127100e102c1a3831f0f9a0cbc42780851ca900e600a80311a1d00ce00a852b00ba010c05691ff01c643ac81a90e907860f04064914f1da6067c8df40318a56037c77080e718b900be02e852b0086423c2a28ff7021a142a015c05d0a56447a013c52b00ba3fec01c85770a16172c2e780dd030a1e9c3878695218a417420688070f9a217c3f1864501ad0076295805d0aee142c2e585cf1fee4ed43408ffb00364e142a5831d063e0a9434d90c5071e10142059370803713b405980ae8033012409384f2802b) (q (ReplayFast.packedGroup 2 0x4c01b84cf00d63a2456d8ea90ad24a8475680010006367c0048e9d24b621dc0108ef31dde3a8c29680dd1bc1002600b80151e16000c6cf80131d12002c2908ea925423ab402e851327aa378460f8ea30e8e00447574003865e005c00a8f0b00263a2400585211d524a8475683030ad20174289803704a2) (ReplayFast.packedGroup 0 0x43a4800302820052001d3fd000338c400b80151e16001c0058521000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32549 : (runProg 6 (evenMask 217) (s32549,get4 s32549 0) p32549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h54 h56 h82 h85 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6641 u44 44) u54 54) u108 108) u118 118)
  have u89 := (R (R (R (R Z6642 u44 44) u54 54) u108 108) u118 118)
  have u59 := (R (R (R (R Z6643 u44 44) u54 54) u108 108) u118 118)
  have u123 := (R (R (R (R Z6644 u44 44) u54 54) u108 108) u118 118)
  have u18 := (R (R (R (R (R Z7549 u44 44) u54 54) u82 82) u108 108) u118 118)
  have u40 := (R (R (R (R (R Z7800 u44 44) u54 54) u104 104) u108 108) u118 118)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3234 u59 59),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z719,Z4248,Z719,Z719⟩,⟨Z1476,Z5354,Z1476,Z1476⟩,⟨Z2341,(R (R Z7441 u54 54) u118 118),Z2341,Z2341⟩⟩,⟨⟨Z179,Z3380,Z179,Z179⟩,⟨Z814,Z4584,Z814,Z814⟩,⟨(R u91 Z1580 91),(R (R Z6776 u54 54) u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),(R (R Z7767 u54 54) u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3633,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1033,(R Z4826 u8 8),Z1033,Z1033⟩,⟨Z1788,Z6997,Z1788,Z1788⟩,Z2689⟩,⟨⟨Z612,Z3874,Z612,Z612⟩,⟨Z1233,Z5091,Z1233,Z1233⟩,⟨(R u101 Z2000 101),(R (R Z7199 u54 54) u118 118),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2972⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3267,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z742,Z4324,Z742,Z742⟩,⟨Z1508,Z5432,Z1508,Z1508⟩,⟨Z2374,(R (R Z7636 u44 44) u108 108),Z2374,Z2374⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3436,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u18 (R u1 Z833 1) 18),Z4676,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1630,(R (R Z6865 u44 44) u108 108),Z1630,Z1630⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7823 u44 44) u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨Z489,Z3696,Z489,Z489⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4859 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u40 Z1830 40),Z7033,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2806⟩,⟨⟨(R Z665 u69 69),(R Z3992 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1330 u25 25),Z5114,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2136,(R (R Z7276 u44 44) u108 108),Z2136,Z2136⟩,(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3287,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z768,Z4436,Z768,Z768⟩,⟨Z1529,Z5550,Z1529,Z1529⟩,⟨Z2406,(R (R Z7682 u54 54) u118 118),Z2406,Z2406⟩⟩,⟨⟨(R Z324 u8 8),Z3491,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u18 Z908 18),(R Z4755 u8 8),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1652,Z6901,Z1652,Z1652⟩,⟨(R Z2641 u123 123),(R (R Z7847 u54 54) u118 118),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u27 Z518 27),Z3757,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1167,(R Z4887 u8 8),Z1167,Z1167⟩,⟨(R u37 Z1883 37),(R (R Z7130 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2857 u120 120)⟩,⟨⟨Z682,Z4072,Z682,Z682⟩,⟨(R u91 Z1387 91),Z5141,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2169 u108 108),(R (R Z7340 u54 54) u118 118),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3316 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z790,Z4516,Z790,Z790⟩,⟨Z1547,Z5805,Z1547,Z1547⟩,⟨(R u40 Z2444 40),(R (R Z7727 u54 54) u118 118),(R u40 Z2444 40),(R u40 Z2444 40)⟩⟩,⟨⟨Z393,Z3574,Z393,Z393⟩,⟨Z989,(R Z4783 u8 8),Z989,Z989⟩,⟨(R Z1733 u38 38),(R (R Z6939 u44 44) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u56 Z2660 56)⟩,⟨⟨Z565,Z3829,Z565,Z565⟩,⟨Z1193,Z5070,Z1193,Z1193⟩,⟨Z1958,Z7168,Z1958,Z1958⟩,(R u121 Z2932 121)⟩,⟨⟨Z703,Z4160,Z703,Z703⟩,⟨(R u91 Z1422 91),Z5175,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2284 37),(R (R (R (R Z7380 u44 44) u54 54) u108 108) u118 118),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3241,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z724,Z4268,Z724,Z724⟩,⟨(R u85 Z1487 85),Z5375,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2351 u38 38),(R (R Z7468 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨Z184,Z3386,Z184,Z184⟩,⟨Z819,Z4616,Z819,Z819⟩,⟨(R u91 Z1590 91),(R (R Z6826 u54 54) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,(R (R (R (R Z7779 u44 44) u54 54) u108 108) u118 118),Z2541,Z2541⟩⟩,⟨⟨Z466,Z3641,Z466,Z466⟩,⟨(R Z1037 u82 82),(R Z4833 u8 8),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1812,(R (R Z7016 u44 44) u108 108),Z1812,Z1812⟩,(R Z2696 u120 120)⟩,⟨⟨(R Z616 u108 108),Z3880,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1241,Z5096,Z1241,Z1241⟩,⟨(R u57 Z2067 57),(R (R Z7241 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3271,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z752,Z4344,Z752,Z752⟩,⟨Z1512,Z5474,Z1512,Z1512⟩,⟨Z2378,(R (R Z7657 u54 54) u118 118),Z2378,Z2378⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3443,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4700,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1635,Z6872,Z1635,Z1635⟩,⟨Z2606,(R (R (R (R Z7827 u44 44) u54 54) u108 108) u118 118),Z2606,Z2606⟩⟩,⟨⟨Z499,Z3718,Z499,Z499⟩,⟨(R u18 Z1107 18),(R Z4865 u8 8),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z1847,Z7057,Z1847,Z1847⟩,(R u56 Z2811 56)⟩,⟨⟨(R Z670 u69 69),(R Z4008 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5118,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2148,(R (R Z7284 u54 54) u118 118),Z2148,Z2148⟩,(R Z3100 u123 123)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3296,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z773,Z4464,Z773,Z773⟩,⟨Z1534,Z5677,Z1534,Z1534⟩,⟨Z2421,Z7691,Z2421,Z2421⟩⟩,⟨⟨(R Z348 u69 69),Z3510,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u27 Z945 27),(R Z4761 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1656,(R (R Z6910 u44 44) u108 108),Z1656,Z1656⟩,(R Z2646 u123 123)⟩,⟨⟨(R u27 Z528 27),Z3763,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u85 Z1177 85),Z4908,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1891 101),Z7136,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u56 (R u40 Z2869 40) 56)⟩,⟨⟨Z686,Z4096,Z686,Z686⟩,⟨Z1394,Z5154,Z1394,Z1394⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7350 u54 54) u118 118),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z139,Z3337,Z139,Z139⟩,⟨(R Z801 u8 8),Z4528,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1551,Z5852,Z1551,Z1551⟩,⟨(R u40 Z2455 40),(R (R Z7748 u44 44) u108 108),(R u40 Z2455 40),(R u40 Z2455 40)⟩⟩,⟨⟨(R Z403 u104 104),Z3589,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u18 Z1000 18),(R Z4789 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1751,(R (R Z6943 u54 54) u118 118),Z1751,Z1751⟩,(R u56 Z2664 56)⟩,⟨⟨Z582,Z3849,Z582,Z582⟩,⟨(R u56 Z1205 56),Z5074,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u40 (R u37 Z1962 37) 40),Z7176,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,(R u121 Z2942 121)⟩,⟨⟨Z707,Z4180,Z707,Z707⟩,⟨(R u91 Z1426 91),Z5180,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),Z7384,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3251,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z729,Z4284,Z729,Z729⟩,⟨Z1500,Z5381,Z1500,Z1500⟩,⟨Z2361,(R (R Z7472 u44 44) u108 108),Z2361,Z2361⟩⟩,⟨⟨Z188,Z3403,Z188,Z188⟩,⟨Z823,Z4640,Z823,Z823⟩,⟨(R u91 Z1597 91),(R (R Z6841 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2562 u54 54),Z7789,(R Z2562 u54 54),(R Z2562 u54 54)⟩⟩,⟨⟨Z478,Z3651,Z478,Z478⟩,⟨(R Z1041 u82 82),(R Z4839 u8 8),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1817,(R (R Z7020 u44 44) u108 108),Z1817,Z1817⟩,Z2700⟩,⟨⟨Z621,Z3884,Z621,Z621⟩,⟨(R Z1250 u120 120),Z5103,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u121 Z2096 121),Z7253,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3276,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z757,Z4372,Z757,Z757⟩,⟨Z1516,Z5496,Z1516,Z1516⟩,⟨Z2382,(R (R (R (R Z7670 u44 44) u54 54) u108 108) u118 118),Z2382,Z2382⟩⟩,⟨⟨(R Z294 u69 69),Z3456,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u18 Z894 18),Z4728,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1642,Z6880,Z1642,Z1642⟩,⟨Z2623,(R (R Z7834 u54 54) u118 118),Z2623,Z2623⟩⟩,⟨⟨Z505,Z3724,Z505,Z505⟩,⟨(R u85 Z1124 85),(R Z4873 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7072,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2824⟩,⟨⟨Z674,(R Z4024 u8 8),Z674,Z674⟩,⟨(R (R Z1358 u82 82) u89 89),Z5129,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2161,(R (R Z7291 u54 54) u118 118),Z2161,Z2161⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3303,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z777,Z4480,Z777,Z777⟩,⟨Z1538,Z5736,Z1538,Z1538⟩,⟨Z2431,(R (R Z7713 u44 44) u108 108),Z2431,Z2431⟩⟩,⟨⟨Z380,Z3540,Z380,Z380⟩,⟨(R u91 Z970 91),(R Z4767 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6920,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2651⟩,⟨⟨(R u91 Z546 91),Z3789,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1182,Z5058,Z1182,Z1182⟩,⟨(R u101 Z1896 101),(R (R (R (R Z7155 u44 44) u54 54) u108 108) u118 118),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u56 (R Z2881 u54 54) 56)⟩,⟨⟨Z690,Z4128,Z690,Z690⟩,⟨(R u27 Z1398 27),Z5159,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7358,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3168⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3352,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z806,Z4548,Z806,Z806⟩,⟨(R u27 Z1558 27),(R (R Z6741 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2471,(R (R Z7756 u54 54) u118 118),Z2471,Z2471⟩⟩,⟨⟨(R u1 Z411 1),Z3603,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u18 Z1005 18),(R Z4806 u8 8),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1759,(R (R Z6979 u54 54) u118 118),Z1759,Z1759⟩,Z2675⟩,⟨⟨(R Z590 u44 44),Z3860,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1212,Z5082,Z1212,Z1212⟩,⟨(R u37 Z1972 37),Z7183,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z711,Z4196,Z711,Z711⟩,⟨(R u91 Z1430 91),Z5190,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2316 101),(R (R Z7392 u54 54) u118 118),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3263 u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z735,Z4304,Z735,Z735⟩,⟨Z1504,Z5403,Z1504,Z1504⟩,⟨Z2368,(R (R Z7483 u54 54) u118 118),Z2368,Z2368⟩⟩,⟨⟨Z192,Z3417,Z192,Z192⟩,⟨Z827,Z4656,Z827,Z827⟩,⟨Z1620,(R (R Z6849 u44 44) u108 108),Z1620,Z1620⟩,⟨(R (R Z2589 u82 82) u118 118),(R (R Z7818 u44 44) u108 108),(R (R Z2589 u82 82) u118 118),(R (R Z2589 u82 82) u118 118)⟩⟩,⟨⟨Z483,Z3689,Z483,Z483⟩,⟨(R u85 Z1077 85),(R Z4846 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1822,(R (R Z7024 u54 54) u118 118),Z1822,Z1822⟩,(R u101 Z2740 101)⟩,⟨⟨Z643,(R Z3976 u8 8),Z643,Z643⟩,⟨Z1307,Z5109,Z1307,Z1307⟩,⟨Z2117,(R (R Z7262 u54 54) u118 118),Z2117,Z2117⟩,Z3052⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R u56 Z3281 56),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z761,Z4416,Z761,Z761⟩,⟨Z1521,Z5543,Z1521,Z1521⟩,⟨Z2392,(R (R Z7675 u54 54) u118 118),Z2392,Z2392⟩⟩,⟨⟨(R Z298 u69 69),Z3470,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u18 Z904 18),(R Z4751 u8 8),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1648,Z6895,Z1648,Z1648⟩,⟨Z2630,(R (R Z7841 u54 54) u118 118),Z2630,Z2630⟩⟩,⟨⟨Z509,Z3749,Z509,Z509⟩,⟨Z1148,(R Z4882 u8 8),Z1148,Z1148⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7115 u54 54) u118 118),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2853 u120 120)⟩,⟨⟨Z678,(R Z4044 u8 8),Z678,Z678⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5135,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2165 u108 108),Z7301,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3312 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z783,Z4504,Z783,Z783⟩,⟨Z1542,Z5774,Z1542,Z1542⟩,⟨Z2435,(R (R Z7717 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨Z385,Z3566,Z385,Z385⟩,⟨(R u91 Z979 91),(R Z4776 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6927,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2655⟩,⟨⟨(R u91 Z555 91),Z3823,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1187 85),Z5064,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7164 u54 54) u118 118),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2924 57)⟩,⟨⟨Z699,Z4144,Z699,Z699⟩,⟨(R u27 Z1402 27),Z5165,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2222 u123 123),(R (R Z7367 u54 54) u118 118),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3181⟩⟩,⟨⟨⟨Z172,Z3373,Z172,Z172⟩,⟨Z810,Z4564,Z810,Z810⟩,⟨(R u27 Z1566 27),Z6768,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7763 u54 54) u118 118),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z3617,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1021,(R Z4812 u8 8),Z1021,Z1021⟩,⟨Z1763,(R (R Z6989 u54 54) u118 118),Z1763,Z1763⟩,Z2682⟩,⟨⟨Z602,Z3864,Z602,Z602⟩,⟨Z1228,Z5087,Z1228,Z1228⟩,⟨(R u101 Z1996 101),Z7191,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z715,Z4220,Z715,Z715⟩,⟨(R Z1470 u25 25),Z5199,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2329,(R (R Z7427 u44 44) u108 108),Z2329,Z2329⟩,(R Z3210 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3236 u59 59),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z720,Z4252,Z720,Z720⟩,⟨(R u85 Z1481 85),Z5363,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2342,Z7447,Z2342,Z2342⟩⟩,⟨⟨Z181,Z3382,Z181,Z181⟩,⟨Z815,Z4588,Z815,Z815⟩,⟨(R u91 Z1584 91),(R (R Z6786 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),(R (R Z7776 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z455 u89 89),Z3635,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1034,(R Z4827 u8 8),Z1034,Z1034⟩,⟨Z1791,(R (R Z6998 u54 54) u118 118),Z1791,Z1791⟩,Z2693⟩,⟨⟨(R Z613 u108 108),Z3875,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1235,Z5092,Z1235,Z1235⟩,⟨(R Z2009 u104 104),(R (R Z7231 u44 44) u108 108),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3268,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z744,Z4328,Z744,Z744⟩,⟨Z1509,Z5443,Z1509,Z1509⟩,⟨Z2375,(R (R Z7640 u54 54) u118 118),Z2375,Z2375⟩⟩,⟨⟨Z247,Z3437,Z247,Z247⟩,⟨(R u18 (R u1 Z840 1) 18),Z4684,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1631,(R (R (R (R Z6866 u44 44) u54 54) u108 108) u118 118),Z1631,Z1631⟩,⟨Z2594,(R (R (R (R Z7824 u44 44) u54 54) u108 108) u118 118),Z2594,Z2594⟩⟩,⟨⟨Z495,Z3708,Z495,Z495⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4861 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u40 Z1831 40),(R (R Z7046 u44 44) u108 108),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u56 Z2807 56)⟩,⟨⟨(R Z666 u69 69),(R Z3996 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1345,Z5115,Z1345,Z1345⟩,⟨(R Z2139 u44 44),(R (R Z7277 u44 44) u108 108),(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3291,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z770,Z4444,Z770,Z770⟩,⟨Z1530,Z5587,Z1530,Z1530⟩,⟨Z2414,Z7683,Z2414,Z2414⟩⟩,⟨⟨Z331,Z3495,Z331,Z331⟩,⟨(R u18 Z909 18),(R Z4756 u8 8),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1653,Z6902,Z1653,Z1653⟩,⟨(R Z2642 u123 123),(R (R Z7849 u54 54) u118 118),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u27 Z520 27),Z3758,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R Z1170 u21 21),(R Z4888 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7133,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2858⟩,⟨⟨Z683,Z4080,Z683,Z683⟩,⟨(R u91 Z1388 91),Z5146,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2170,(R (R Z7346 u44 44) u108 108),Z2170,Z2170⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3317,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z793,Z4520,Z793,Z793⟩,⟨Z1548,Z5841,Z1548,Z1548⟩,⟨(R u40 Z2449 40),(R (R Z7730 u54 54) u118 118),(R u40 Z2449 40),(R u40 Z2449 40)⟩⟩,⟨⟨Z396,Z3575,Z396,Z396⟩,⟨(R u18 Z992 18),(R Z4785 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R Z1734 u38 38),Z6940,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2661⟩,⟨⟨Z570,Z3830,Z570,Z570⟩,⟨Z1194,Z5071,Z1194,Z1194⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z7170 u54 54) u118 118),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,(R u121 Z2933 121)⟩,⟨⟨Z704,Z4164,Z704,Z704⟩,⟨(R u91 Z1423 91),Z5176,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2285 37),(R (R Z7381 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3245,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z725,Z4272,Z725,Z725⟩,⟨(R u85 Z1488 85),Z5376,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2353 u38 38),(R (R Z7469 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z185,Z3388,Z185,Z185⟩,⟨Z820,Z4620,Z820,Z820⟩,⟨(R u91 Z1591 91),Z6833,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u18 Z2551 18),(R (R Z7780 u44 44) u108 108),(R u18 Z2551 18),(R u18 Z2551 18)⟩⟩,⟨⟨Z471,Z3642,Z471,Z471⟩,⟨(R Z1038 u82 82),(R Z4836 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1813,(R (R Z7017 u44 44) u108 108),Z1813,Z1813⟩,Z2697⟩,⟨⟨(R Z617 u108 108),Z3881,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1244,Z5099,Z1244,Z1244⟩,⟨(R u57 Z2074 57),Z7242,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z3272 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z753,Z4348,Z753,Z753⟩,⟨Z1513,Z5479,Z1513,Z1513⟩,⟨Z2379,(R (R Z7667 u44 44) u108 108),Z2379,Z2379⟩⟩,⟨⟨(R Z272 u38 38),Z3446,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u18 Z884 18),Z4704,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1636,Z6874,Z1636,Z1636⟩,⟨(R Z2616 u59 59),(R (R Z7828 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨Z500,Z3719,Z500,Z500⟩,⟨Z1109,(R Z4866 u8 8),Z1109,Z1109⟩,⟨Z1848,(R (R Z7061 u44 44) u108 108),Z1848,Z1848⟩,(R u56 Z2813 56)⟩,⟨⟨Z671,(R Z4012 u8 8),Z671,Z671⟩,⟨(R (R Z1355 u82 82) u89 89),Z5120,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2150,Z7285,Z2150,Z2150⟩,(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3297,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z774,Z4468,Z774,Z774⟩,⟨Z1535,Z5711,Z1535,Z1535⟩,⟨Z2427,Z7693,Z2427,Z2427⟩⟩,⟨⟨(R Z349 u69 69),Z3512,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u27 Z954 27),(R Z4762 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1657,Z6911,Z1657,Z1657⟩,Z2647⟩,⟨⟨(R u27 Z531 27),Z3776,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1178 85),Z4914,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1892 101),(R (R Z7142 u54 54) u118 118),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u56 (R u40 Z2876 40) 56)⟩,⟨⟨Z687,Z4112,Z687,Z687⟩,⟨(R u27 Z1395 27),Z5155,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2207,Z7351,Z2207,Z2207⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z141,Z3339,Z141,Z141⟩,⟨(R Z803 u8 8),Z4532,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1552,Z5854,Z1552,Z1552⟩,⟨(R Z2458 u44 44),(R (R Z7750 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R Z404 u104 104),Z3591,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u18 Z1001 18),(R Z4800 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1752,Z6971,Z1752,Z1752⟩,(R u56 Z2665 56)⟩,⟨⟨Z586,Z3854,Z586,Z586⟩,⟨Z1206,Z5078,Z1206,Z1206⟩,⟨(R u37 Z1969 37),Z7177,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z708,Z4184,Z708,Z708⟩,⟨(R u91 Z1427 91),Z5181,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),(R (R Z7385 u54 54) u118 118),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3259 u123 123),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z732,Z4288,Z732,Z732⟩,⟨Z1501,Z5383,Z1501,Z1501⟩,⟨Z2362,Z7475,Z2362,Z2362⟩⟩,⟨⟨Z189,Z3412,Z189,Z189⟩,⟨Z824,Z4644,Z824,Z824⟩,⟨(R u91 Z1598 91),Z6843,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2570,(R (R Z7791 u54 54) u118 118),Z2570,Z2570⟩⟩,⟨⟨Z480,Z3661,Z480,Z480⟩,⟨(R u85 Z1069 85),(R Z4840 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1818,(R (R Z7021 u44 44) u108 108),Z1818,Z1818⟩,(R u37 Z2714 37)⟩,⟨⟨Z639,Z3885,Z639,Z639⟩,⟨(R Z1251 u120 120),Z5105,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u121 Z2102 121),(R (R Z7254 u54 54) u118 118),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3277,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z758,Z4384,Z758,Z758⟩,⟨Z1517,Z5500,Z1517,Z1517⟩,⟨Z2383,(R (R Z7671 u44 44) u108 108),Z2383,Z2383⟩⟩,⟨⟨(R Z295 u69 69),Z3463,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u18 Z896 18),Z4732,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1643,(R (R Z6881 u54 54) u118 118),Z1643,Z1643⟩,⟨Z2624,(R (R Z7837 u54 54) u118 118),Z2624,Z2624⟩⟩,⟨⟨Z506,Z3742,Z506,Z506⟩,⟨(R u85 Z1129 85),(R Z4874 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7075 u44 44) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2832⟩,⟨⟨Z675,(R Z4028 u8 8),Z675,Z675⟩,⟨(R u27 Z1363 27),Z5130,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2162,Z7296,Z2162,Z2162⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3306,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z778,Z4484,Z778,Z778⟩,⟨Z1539,Z5737,Z1539,Z1539⟩,⟨Z2432,(R (R Z7714 u44 44) u108 108),Z2432,Z2432⟩⟩,⟨⟨Z381,Z3542,Z381,Z381⟩,⟨(R u91 Z971 91),(R Z4768 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6921,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u56 Z2652 56)⟩,⟨⟨(R u91 Z548 91),Z3791,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1183,Z5059,Z1183,Z1183⟩,⟨(R u101 Z1898 101),(R (R Z7156 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2915 57)⟩,⟨⟨Z691,Z4132,Z691,Z691⟩,⟨(R u27 Z1399 27),Z5162,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7359 u54 54) u118 118),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3174⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3353,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z807,Z4552,Z807,Z807⟩,⟨(R u27 Z1559 27),(R (R Z6745 u54 54) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2477,Z7759,Z2477,Z2477⟩⟩,⟨⟨(R u1 Z417 1),Z3613,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1008,(R Z4807 u8 8),Z1008,Z1008⟩,⟨Z1760,(R (R Z6985 u44 44) u108 108),Z1760,Z1760⟩,Z2676⟩,⟨⟨Z592,Z3861,Z592,Z592⟩,⟨(R u56 Z1214 56),Z5083,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1973 37),Z7184,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z712,Z4204,Z712,Z712⟩,⟨Z1446,Z5191,Z1446,Z1446⟩,⟨(R u101 Z2317 101),(R (R Z7395 u54 54) u118 118),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3264,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z737,Z4308,Z737,Z737⟩,⟨Z1505,Z5405,Z1505,Z1505⟩,⟨Z2369,Z7485,Z2369,Z2369⟩⟩,⟨⟨Z193,Z3432,Z193,Z193⟩,⟨Z828,Z4664,Z828,Z828⟩,⟨Z1622,(R (R Z6853 u54 54) u118 118),Z1622,Z1622⟩,⟨(R (R Z2590 u82 82) u118 118),(R (R Z7819 u44 44) u108 108),(R (R Z2590 u82 82) u118 118),(R (R Z2590 u82 82) u118 118)⟩⟩,⟨⟨Z484,Z3690,Z484,Z484⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4847 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u40 Z1824 40),(R (R Z7028 u54 54) u118 118),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z647,(R Z3980 u8 8),Z647,Z647⟩,⟨(R u18 Z1318 18),Z5110,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨Z2122,(R (R Z7272 u44 44) u108 108),Z2122,Z2122⟩,(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z3282 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z764,Z4424,Z764,Z764⟩,⟨Z1526,Z5544,Z1526,Z1526⟩,⟨Z2401,Z7676,Z2401,Z2401⟩⟩,⟨⟨Z300,Z3472,Z300,Z300⟩,⟨(R u18 Z905 18),(R Z4752 u8 8),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1649,Z6897,Z1649,Z1649⟩,⟨Z2632,(R (R Z7843 u54 54) u118 118),Z2632,Z2632⟩⟩,⟨⟨Z510,Z3750,Z510,Z510⟩,⟨Z1154,(R Z4883 u8 8),Z1154,Z1154⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7121 u44 44) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R Z2854 u120 120)⟩,⟨⟨Z679,(R Z4048 u8 8),Z679,Z679⟩,⟨(R u91 Z1379 91),Z5136,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2166 u108 108),Z7303,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3313,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z784,Z4508,Z784,Z784⟩,⟨Z1544,Z5776,Z1544,Z1544⟩,⟨(R u40 Z2437 40),Z7719,(R u40 Z2437 40),(R u40 Z2437 40)⟩⟩,⟨⟨Z387,Z3569,Z387,Z387⟩,⟨(R u91 Z980 91),(R Z4777 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6928,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2656⟩,⟨⟨(R u91 Z557 91),Z3824,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1188 85),Z5065,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1936 101),Z7165,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2926 57)⟩,⟨⟨Z700,Z4148,Z700,Z700⟩,⟨(R u27 Z1403 27),Z5171,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2276,(R (R Z7377 u44 44) u108 108),Z2276,Z2276⟩,(R Z3182 u54 54)⟩⟩,⟨⟨⟨Z175,Z3375,Z175,Z175⟩,⟨Z811,Z4568,Z811,Z811⟩,⟨(R u27 Z1570 27),Z6769,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7764,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z3619,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1022,(R Z4814 u8 8),Z1022,Z1022⟩,⟨Z1765,Z6992,Z1765,Z1765⟩,Z2683⟩,⟨⟨Z603,Z3866,Z603,Z603⟩,⟨Z1229,Z5088,Z1229,Z1229⟩,⟨(R u101 Z1997 101),(R (R Z7195 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z716,Z4224,Z716,Z716⟩,⟨(R (R Z1472 u21 21) u25 25),Z5225,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨Z2330,(R (R Z7437 u44 44) u108 108),Z2330,Z2330⟩,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3239,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z721,Z4256,Z721,Z721⟩,⟨(R u85 Z1482 85),Z5373,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2345,Z7449,Z2345,Z2345⟩⟩,⟨⟨Z182,Z3384,Z182,Z182⟩,⟨Z817,Z4596,Z817,Z817⟩,⟨(R u91 Z1585 91),(R (R Z6790 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),(R (R Z7777 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z459,Z3637,Z459,Z459⟩,⟨Z1035,(R Z4828 u8 8),Z1035,Z1035⟩,⟨Z1799,Z7003,Z1799,Z1799⟩,(R Z2694 u120 120)⟩,⟨⟨(R Z614 u108 108),Z3876,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1238,Z5093,Z1238,Z1238⟩,⟨(R u56 (R u40 Z2028 40) 56),Z7232,(R u56 (R u40 Z2028 40) 56),(R u56 (R u40 Z2028 40) 56)⟩,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z3269 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z747,Z4332,Z747,Z747⟩,⟨Z1510,Z5467,Z1510,Z1510⟩,⟨Z2376,(R (R Z7649 u54 54) u118 118),Z2376,Z2376⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3439,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4688,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1632,(R (R Z6867 u44 44) u108 108),Z1632,Z1632⟩,⟨Z2600,(R (R Z7825 u44 44) u108 108),Z2600,Z2600⟩⟩,⟨⟨Z497,Z3713,Z497,Z497⟩,⟨Z1095,(R Z4862 u8 8),Z1095,Z1095⟩,⟨Z1834,(R (R Z7050 u54 54) u118 118),Z1834,Z1834⟩,(R u56 Z2808 56)⟩,⟨⟨(R Z668 u69 69),(R Z4000 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1349,Z5116,Z1349,Z1349⟩,⟨(R Z2140 u44 44),(R (R Z7280 u54 54) u118 118),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3089⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3293,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z771,Z4448,Z771,Z771⟩,⟨Z1531,Z5674,Z1531,Z1531⟩,⟨Z2415,(R (R Z7685 u54 54) u118 118),Z2415,Z2415⟩⟩,⟨⟨Z334,Z3508,Z334,Z334⟩,⟨Z936,(R Z4758 u8 8),Z936,Z936⟩,⟨Z1654,Z6905,Z1654,Z1654⟩,⟨(R Z2644 u123 123),(R (R Z7850 u54 54) u118 118),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u27 Z522 27),Z3760,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1175 85),(R Z4892 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1889 101),(R (R Z7134 u54 54) u118 118),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 (R u40 Z2865 40) 56)⟩,⟨⟨Z684,Z4084,Z684,Z684⟩,⟨(R u91 Z1390 91),Z5148,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2181,Z7347,Z2181,Z2181⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3319,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z796,Z4524,Z796,Z796⟩,⟨Z1549,Z5850,Z1549,Z1549⟩,⟨(R u40 Z2450 40),Z7736,(R u40 Z2450 40),(R u40 Z2450 40)⟩⟩,⟨⟨(R Z401 u104 104),Z3577,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z995,(R Z4787 u8 8),Z995,Z995⟩,⟨(R Z1735 u38 38),Z6941,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2662⟩,⟨⟨Z576,Z3835,Z576,Z576⟩,⟨Z1199,Z5072,Z1199,Z1199⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7171 u54 54) u118 118),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,(R u121 Z2939 121)⟩,⟨⟨Z705,Z4168,Z705,Z705⟩,⟨(R u91 Z1424 91),Z5177,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2291 37),(R (R Z7382 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3246,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z726,Z4276,Z726,Z726⟩,⟨(R u85 Z1493 85),Z5377,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2354 u38 38),(R (R Z7470 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z186,Z3390,Z186,Z186⟩,⟨Z821,Z4624,Z821,Z821⟩,⟨(R u91 Z1592 91),(R (R Z6836 u54 54) u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u18 Z2557 18),(R (R Z7784 u54 54) u118 118),(R u18 Z2557 18),(R u18 Z2557 18)⟩⟩,⟨⟨Z472,Z3644,Z472,Z472⟩,⟨(R Z1039 u82 82),(R Z4837 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1814,(R (R Z7018 u44 44) u108 108),Z1814,Z1814⟩,(R Z2698 u120 120)⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,⟨Z1248,Z5100,Z1248,Z1248⟩,⟨(R u57 Z2076 57),(R (R Z7245 u54 54) u118 118),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z3273 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z754,Z4360,Z754,Z754⟩,⟨Z1514,Z5492,Z1514,Z1514⟩,⟨Z2380,(R (R Z7668 u44 44) u108 108),Z2380,Z2380⟩⟩,⟨⟨Z285,Z3449,Z285,Z285⟩,⟨(R u18 Z887 18),Z4708,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1640,(R (R Z6875 u54 54) u118 118),Z1640,Z1640⟩,⟨(R Z2619 u59 59),(R (R (R (R Z7830 u44 44) u54 54) u108 108) u118 118),(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨Z501,Z3721,Z501,Z501⟩,⟨(R u18 Z1112 18),(R Z4867 u8 8),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z1854,Z7062,Z1854,Z1854⟩,(R u56 Z2815 56)⟩,⟨⟨Z672,(R Z4016 u8 8),Z672,Z672⟩,⟨(R Z1356 u89 89),Z5125,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2152,(R (R Z7287 u54 54) u118 118),Z2152,Z2152⟩,(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨⟨Z88,Z3300,Z88,Z88⟩,⟨Z775,Z4472,Z775,Z775⟩,⟨Z1536,Z5714,Z1536,Z1536⟩,⟨Z2429,(R (R Z7694 u54 54) u118 118),Z2429,Z2429⟩⟩,⟨⟨(R Z350 u69 69),Z3515,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z964 91),(R Z4765 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1658,(R (R Z6914 u54 54) u118 118),Z1658,Z1658⟩,(R u56 Z2648 56)⟩,⟨⟨(R u91 Z541 91),Z3784,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1180,Z4988,Z1180,Z1180⟩,⟨(R u101 Z1894 101),(R (R Z7152 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u56 (R u40 Z2878 40) 56)⟩,⟨⟨Z688,Z4116,Z688,Z688⟩,⟨(R u27 Z1396 27),Z5156,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2211,Z7353,Z2211,Z2211⟩,Z3155⟩⟩,⟨⟨⟨Z161,Z3341,Z161,Z161⟩,⟨Z804,Z4536,Z804,Z804⟩,⟨Z1553,(R (R Z6728 u54 54) u118 118),Z1553,Z1553⟩,⟨Z2464,(R (R (R (R Z7751 u44 44) u54 54) u108 108) u118 118),Z2464,Z2464⟩⟩,⟨⟨(R Z405 u104 104),Z3596,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u18 Z1002 18),(R Z4801 u8 8),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1755,(R (R Z6975 u44 44) u108 108),Z1755,Z1755⟩,(R u56 Z2666 56)⟩,⟨⟨(R Z588 u44 44),Z3858,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u56 Z1208 56),Z5079,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1970 37),(R (R Z7181 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2946⟩,⟨⟨Z709,Z4188,Z709,Z709⟩,⟨(R u91 Z1428 91),Z5182,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2311 101),Z7386,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3260 u123 123),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z733,Z4292,Z733,Z733⟩,⟨Z1502,Z5388,Z1502,Z1502⟩,⟨Z2365,(R (R Z7476 u54 54) u118 118),Z2365,Z2365⟩⟩,⟨⟨Z190,Z3413,Z190,Z190⟩,⟨Z825,Z4648,Z825,Z825⟩,⟨Z1606,(R (R Z6845 u54 54) u118 118),Z1606,Z1606⟩,⟨Z2581,(R (R Z7794 u54 54) u118 118),Z2581,Z2581⟩⟩,⟨⟨Z481,Z3663,Z481,Z481⟩,⟨(R u85 Z1070 85),(R Z4842 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u40 Z1819 40),Z7022,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R (R Z2722 u21 21) u54 54)⟩,⟨⟨Z640,Z3886,Z640,Z640⟩,⟨(R Z1252 u120 120),Z5106,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u121 Z2106 121),Z7255,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R u56 Z3278 56),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z759,Z4388,Z759,Z759⟩,⟨Z1518,Z5532,Z1518,Z1518⟩,⟨Z2388,(R (R Z7672 u44 44) u108 108),Z2388,Z2388⟩⟩,⟨⟨(R Z296 u69 69),Z3465,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u18 Z898 18),(R Z4736 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1646,(R (R Z6882 u54 54) u118 118),Z1646,Z1646⟩,⟨Z2626,Z7839,Z2626,Z2626⟩⟩,⟨⟨Z507,Z3743,Z507,Z507⟩,⟨Z1135,(R Z4875 u8 8),Z1135,Z1135⟩,⟨(R Z1867 u104 104),(R (R Z7079 u54 54) u118 118),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2847⟩,⟨⟨Z676,(R Z4032 u8 8),Z676,Z676⟩,⟨(R u27 Z1371 27),Z5131,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2163,Z7297,Z2163,Z2163⟩,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3309,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z780,Z4488,Z780,Z780⟩,⟨Z1540,Z5762,Z1540,Z1540⟩,⟨Z2433,(R (R (R (R Z7715 u44 44) u54 54) u108 108) u118 118),Z2433,Z2433⟩⟩,⟨⟨Z382,Z3563,Z382,Z382⟩,⟨(R u91 Z973 91),(R Z4769 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6925 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u56 Z2653 56)⟩,⟨⟨(R u91 Z550 91),Z3792,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1184,Z5060,Z1184,Z1184⟩,⟨(R u101 Z1899 101),(R (R Z7157 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2917 57)⟩,⟨⟨Z694,Z4136,Z694,Z694⟩,⟨(R u27 Z1400 27),Z5163,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7360,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R Z3179 u54 54)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3359,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z808,Z4556,Z808,Z808⟩,⟨(R u27 Z1560 27),(R (R Z6757 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7760 u54 54) u118 118),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z424 1),Z3614,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1009,(R Z4810 u8 8),Z1009,Z1009⟩,⟨Z1761,Z6986,Z1761,Z1761⟩,Z2677⟩,⟨⟨Z593,Z3862,Z593,Z593⟩,⟨(R u56 Z1216 56),Z5085,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1974 37),(R (R Z7185 u54 54) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z713,Z4208,Z713,Z713⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u101 Z2320 101),(R (R Z7396 u54 54) u118 118),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3265,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z739,Z4312,Z739,Z739⟩,⟨Z1506,Z5409,Z1506,Z1506⟩,⟨Z2371,(R (R Z7486 u54 54) u118 118),Z2371,Z2371⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3433,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z829,Z4668,Z829,Z829⟩,⟨Z1628,(R (R Z6863 u44 44) u108 108),Z1628,Z1628⟩,⟨(R Z2591 u82 82),(R (R (R (R Z7820 u44 44) u54 54) u108 108) u118 118),(R Z2591 u82 82),(R Z2591 u82 82)⟩⟩,⟨⟨Z485,Z3691,Z485,Z485⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4848 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u40 Z1825 40),Z7030,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z656,(R Z3984 u8 8),Z656,Z656⟩,⟨(R u18 Z1324 18),Z5112,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2134,(R (R Z7273 u44 44) u108 108),Z2134,Z2134⟩,(R Z3074 u59 59)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3283,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z765,Z4428,Z765,Z765⟩,⟨Z1527,Z5545,Z1527,Z1527⟩,⟨Z2403,(R (R Z7679 u54 54) u118 118),Z2403,Z2403⟩⟩,⟨⟨(R Z322 u8 8),Z3475,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u18 Z906 18),(R Z4753 u8 8),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1650,(R (R Z6898 u54 54) u118 118),Z1650,Z1650⟩,⟨Z2633,Z7845,Z2633,Z2633⟩⟩,⟨⟨Z511,Z3752,Z511,Z511⟩,⟨Z1156,(R Z4884 u8 8),Z1156,Z1156⟩,⟨(R u37 Z1879 37),Z7122,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2855 u120 120)⟩,⟨⟨Z680,Z4052,Z680,Z680⟩,⟨(R u91 Z1380 91),Z5137,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2167 u108 108),(R (R Z7304 u54 54) u118 118),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3314 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z787,Z4512,Z787,Z787⟩,⟨Z1545,Z5780,Z1545,Z1545⟩,⟨Z2439,(R (R Z7720 u54 54) u118 118),Z2439,Z2439⟩⟩,⟨⟨Z390,Z3570,Z390,Z390⟩,⟨(R u91 Z982 91),(R Z4781 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,(R (R Z6929 u54 54) u118 118),Z1712,Z1712⟩,(R u56 Z2658 56)⟩,⟨⟨(R u91 Z558 91),Z3826,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1189 85),Z5066,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1938 101),Z7166,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z701,Z4152,Z701,Z701⟩,⟨(R u27 Z1404 27),Z5172,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2278 37),(R (R Z7378 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3183 u54 54)⟩⟩,⟨⟨⟨Z176,Z3376,Z176,Z176⟩,⟨Z812,Z4572,Z812,Z812⟩,⟨(R u27 Z1571 27),(R (R Z6772 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),Z7765,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u65 Z441 65),Z3620,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1025,(R Z4815 u8 8),Z1025,Z1025⟩,⟨Z1773,(R (R Z6994 u44 44) u108 108),Z1773,Z1773⟩,Z2687⟩,⟨⟨Z605,Z3868,Z605,Z605⟩,⟨Z1230,Z5089,Z1230,Z1230⟩,⟨(R u101 Z1998 101),Z7196,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z717,Z4228,Z717,Z717⟩,⟨(R (R Z1473 u21 21) u25 25),Z5282,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,⟨Z2332,Z7438,Z2332,Z2332⟩,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3240,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z723,Z4264,Z723,Z723⟩,⟨Z1483,Z5374,Z1483,Z1483⟩,⟨Z2348,(R (R Z7450 u54 54) u118 118),Z2348,Z2348⟩⟩,⟨⟨Z183,Z3385,Z183,Z183⟩,⟨Z818,Z4612,Z818,Z818⟩,⟨(R u91 Z1586 91),Z6823,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,(R (R Z7778 u44 44) u108 108),Z2537,Z2537⟩⟩,⟨⟨Z463,Z3639,Z463,Z463⟩,⟨(R Z1036 u82 82),(R Z4830 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1811,(R (R Z7006 u54 54) u118 118),Z1811,Z1811⟩,(R Z2695 u120 120)⟩,⟨⟨(R Z615 u108 108),Z3879,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1239,Z5095,Z1239,Z1239⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),(R (R Z7235 u54 54) u118 118),(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,(R u121 Z2975 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3270,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z751,Z4336,Z751,Z751⟩,⟨Z1511,Z5470,Z1511,Z1511⟩,⟨Z2377,Z7654,Z2377,Z2377⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3441,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u65 Z872 65),Z4692,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1634,(R (R Z6871 u54 54) u118 118),Z1634,Z1634⟩,⟨Z2604,(R (R Z7826 u44 44) u108 108),Z2604,Z2604⟩⟩,⟨⟨Z498,Z3716,Z498,Z498⟩,⟨(R u18 Z1106 18),(R Z4863 u8 8),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u40 Z1837 40),Z7051,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u56 Z2810 56)⟩,⟨⟨(R Z669 u69 69),(R Z4004 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1352,Z5117,Z1352,Z1352⟩,⟨(R Z2143 u44 44),Z7281,(R Z2143 u44 44),(R Z2143 u44 44)⟩,Z3096⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3294,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z772,Z4460,Z772,Z772⟩,⟨Z1533,Z5675,Z1533,Z1533⟩,⟨Z2418,(R (R Z7686 u54 54) u118 118),Z2418,Z2418⟩⟩,⟨⟨(R Z347 u69 69),Z3509,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u27 Z941 27),(R Z4759 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1655,Z6906,Z1655,Z1655⟩,⟨(R Z2645 u123 123),(R (R Z7852 u54 54) u118 118),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u27 Z524 27),Z3761,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1176 85),(R Z4903 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1890 101),Z7135,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u56 (R u40 Z2867 40) 56)⟩,⟨⟨Z685,Z4088,Z685,Z685⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5151,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7349,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3327,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z799 u8 8),Z4527,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1550,Z5851,Z1550,Z1550⟩,⟨Z2451,Z7739,Z2451,Z2451⟩⟩,⟨⟨(R Z402 u104 104),Z3579,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z999,(R Z4788 u8 8),Z999,Z999⟩,⟨Z1749,Z6942,Z1749,Z1749⟩,Z2663⟩,⟨⟨Z577,Z3837,Z577,Z577⟩,⟨Z1201,Z5073,Z1201,Z1201⟩,⟨(R u40 (R u37 Z1961 37) 40),Z7173,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,(R u121 Z2940 121)⟩,⟨⟨Z706,Z4172,Z706,Z706⟩,⟨(R u91 Z1425 91),Z5178,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2304 101),Z7383,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3247,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z728,Z4280,Z728,Z728⟩,⟨(R Z1496 u89 89),Z5379,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2355 u38 38),(R (R (R (R Z7471 u44 44) u54 54) u108 108) u118 118),(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z187,Z3401,Z187,Z187⟩,⟨Z822,Z4628,Z822,Z822⟩,⟨(R u91 Z1596 91),Z6839,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u18 Z2561 18),(R (R Z7788 u54 54) u118 118),(R u18 Z2561 18),(R u18 Z2561 18)⟩⟩,⟨⟨Z475,Z3645,Z475,Z475⟩,⟨Z1040,(R Z4838 u8 8),Z1040,Z1040⟩,⟨Z1815,(R (R (R (R Z7019 u44 44) u54 54) u108 108) u118 118),Z1815,Z1815⟩,(R Z2699 u120 120)⟩,⟨⟨Z619,Z3883,Z619,Z619⟩,⟨(R Z1249 u120 120),Z5101,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2093 121),Z7248,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u56 Z3275 56),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z755,Z4364,Z755,Z755⟩,⟨Z1515,Z5494,Z1515,Z1515⟩,⟨Z2381,(R (R Z7669 u44 44) u108 108),Z2381,Z2381⟩⟩,⟨⟨Z287,Z3451,Z287,Z287⟩,⟨(R u18 Z890 18),Z4724,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨Z1641,(R (R Z6878 u54 54) u118 118),Z1641,Z1641⟩,⟨Z2621,(R (R (R (R Z7831 u44 44) u54 54) u108 108) u118 118),Z2621,Z2621⟩⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,⟨(R u85 Z1123 85),(R Z4869 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1860,(R (R Z7065 u54 54) u118 118),Z1860,Z1860⟩,Z2819⟩,⟨⟨Z673,(R Z4020 u8 8),Z673,Z673⟩,⟨(R (R Z1357 u82 82) u89 89),Z5127,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2160,(R (R Z7290 u54 54) u118 118),Z2160,Z2160⟩,(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3302,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z776,Z4476,Z776,Z776⟩,⟨Z1537,Z5735,Z1537,Z1537⟩,⟨Z2430,(R (R Z7712 u44 44) u108 108),Z2430,Z2430⟩⟩,⟨⟨(R Z352 u69 69),Z3539,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z967 91),(R Z4766 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6917,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2649⟩,⟨⟨(R u91 Z544 91),Z3787,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1181,Z4990,Z1181,Z1181⟩,⟨(R u101 Z1895 101),(R (R Z7153 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u56 (R u40 Z2879 40) 56)⟩,⟨⟨Z689,Z4124,Z689,Z689⟩,⟨(R u27 Z1397 27),Z5158,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2214,(R (R Z7355 u44 44) u108 108),Z2214,Z2214⟩,Z3158⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3351,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z805,Z4544,Z805,Z805⟩,⟨(R u27 Z1554 27),Z6738,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,Z7755,Z2465,Z2465⟩⟩,⟨⟨Z406,Z3599,Z406,Z406⟩,⟨(R u18 Z1003 18),(R Z4803 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1758,Z6977,Z1758,Z1758⟩,Z2667⟩,⟨⟨(R Z589 u44 44),Z3859,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u56 Z1210 56),Z5081,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1971 37),Z7182,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z710,Z4192,Z710,Z710⟩,⟨(R u91 Z1429 91),Z5184,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2313 101),(R (R Z7389 u54 54) u118 118),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3262 u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z734,Z4296,Z734,Z734⟩,⟨Z1503,Z5401,Z1503,Z1503⟩,⟨Z2367,(R (R Z7480 u54 54) u118 118),Z2367,Z2367⟩⟩,⟨⟨Z191,Z3415,Z191,Z191⟩,⟨Z826,Z4652,Z826,Z826⟩,⟨Z1618,Z6846,Z1618,Z1618⟩,⟨(R Z2588 u118 118),(R (R Z7795 u54 54) u118 118),(R Z2588 u118 118),(R Z2588 u118 118)⟩⟩,⟨⟨Z482,Z3670,Z482,Z482⟩,⟨(R u85 Z1073 85),(R Z4844 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1821,Z7023,Z1821,Z1821⟩,(R u101 Z2738 101)⟩,⟨⟨Z642,Z3891,Z642,Z642⟩,⟨(R Z1253 u120 120),Z5107,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2112,(R (R Z7258 u44 44) u108 108),Z2112,Z2112⟩,Z2998⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u56 Z3279 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z760,Z4412,Z760,Z760⟩,⟨Z1519,Z5542,Z1519,Z1519⟩,⟨Z2389,Z7673,Z2389,Z2389⟩⟩,⟨⟨(R Z297 u69 69),Z3469,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u18 Z901 18),(R Z4738 u8 8),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1647,Z6889,Z1647,Z1647⟩,⟨Z2627,(R (R Z7840 u54 54) u118 118),Z2627,Z2627⟩⟩,⟨⟨Z508,Z3746,Z508,Z508⟩,⟨(R (R Z1147 u82 82) u118 118),(R Z4876 u8 8),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R Z1868 u108 108),(R (R Z7111 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2850⟩,⟨⟨Z677,(R Z4040 u8 8),Z677,Z677⟩,⟨(R u27 Z1372 27),Z5132,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2164 u108 108),(R (R Z7300 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3311 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z781,Z4496,Z781,Z781⟩,⟨Z1541,Z5765,Z1541,Z1541⟩,⟨Z2434,(R (R Z7716 u44 44) u108 108),Z2434,Z2434⟩⟩,⟨⟨Z384,Z3564,Z384,Z384⟩,⟨(R u91 Z977 91),(R Z4775 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6926,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u56 Z2654 56)⟩,⟨⟨(R u91 Z554 91),Z3805,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1186 85),Z5061,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1901 101),(R (R Z7160 u54 54) u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2923 57)⟩,⟨⟨Z698,Z4140,Z698,Z698⟩,⟨(R u27 Z1401 27),Z5164,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7363 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R Z3180 u54 54)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3372,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z809,Z4560,Z809,Z809⟩,⟨(R u27 Z1565 27),(R (R Z6761 u54 54) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2485 u104 104),Z7762,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R Z429 u25 25),Z3616,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1014,(R Z4811 u8 8),Z1014,Z1014⟩,⟨Z1762,Z6988,Z1762,Z1762⟩,Z2681⟩,⟨⟨Z596,Z3863,Z596,Z596⟩,⟨(R u56 Z1219 56),Z5086,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z1995 101),Z7186,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z714,Z4216,Z714,Z714⟩,⟨(R (R Z1469 u21 21) u25 25),Z5198,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u101 Z2322 101),Z7424,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u56 Z3266 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z740,Z4320,Z740,Z740⟩,⟨Z1507,Z5431,Z1507,Z1507⟩,⟨Z2372,(R (R Z7487 u54 54) u118 118),Z2372,Z2372⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3434,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z830,Z4672,Z830,Z830⟩,⟨Z1629,(R (R Z6864 u44 44) u108 108),Z1629,Z1629⟩,⟨(R (R Z2592 u82 82) u118 118),(R (R Z7822 u44 44) u108 108),(R (R Z2592 u82 82) u118 118),(R (R Z2592 u82 82) u118 118)⟩⟩,⟨⟨Z488,Z3692,Z488,Z488⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4857 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1828,(R (R Z7031 u54 54) u118 118),Z1828,Z1828⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z660,(R Z3988 u8 8),Z660,Z660⟩,⟨(R u18 Z1327 18),Z5113,(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2135,(R (R (R (R Z7275 u44 44) u54 54) u108 108) u118 118),Z2135,Z2135⟩,(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 Z3284 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z766,Z4432,Z766,Z766⟩,⟨Z1528,Z5548,Z1528,Z1528⟩,⟨Z2404,Z7680,Z2404,Z2404⟩⟩,⟨⟨(R Z323 u8 8),Z3489,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u18 Z907 18),(R Z4754 u8 8),(R u18 Z907 18),(R u18 Z907 18)⟩,⟨Z1651,Z6900,Z1651,Z1651⟩,⟨Z2639,(R (R Z7846 u54 54) u118 118),Z2639,Z2639⟩⟩,⟨⟨(R u27 Z515 27),Z3756,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1158,(R Z4886 u8 8),Z1158,Z1158⟩,⟨(R u37 Z1881 37),(R (R Z7125 u54 54) u118 118),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2856 u120 120)⟩,⟨⟨Z681,Z4060,Z681,Z681⟩,⟨(R u91 Z1381 91),Z5138,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2168,(R (R Z7336 u44 44) u108 108),Z2168,Z2168⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3315 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z789,Z4515,Z789,Z789⟩,⟨Z1546,Z5796,Z1546,Z1546⟩,⟨(R u40 Z2443 40),(R (R Z7724 u54 54) u118 118),(R u40 Z2443 40),(R u40 Z2443 40)⟩⟩,⟨⟨Z391,Z3572,Z391,Z391⟩,⟨Z985,(R Z4782 u8 8),Z985,Z985⟩,⟨Z1726,Z6935,Z1726,Z1726⟩,(R u56 Z2659 56)⟩,⟨⟨Z560,Z3828,Z560,Z560⟩,⟨(R u85 Z1190 85),Z5067,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1940 101),(R (R Z7167 u54 54) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z702,Z4156,Z702,Z702⟩,⟨(R u91 Z1421 91),Z5173,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2281 37),(R (R Z7379 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3184 u54 54)⟩⟩,⟨⟨⟨Z178,Z3378,Z178,Z178⟩,⟨Z813,Z4580,Z813,Z813⟩,⟨(R u27 Z1572 27),Z6773,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2499 57),(R (R Z7766 u54 54) u118 118),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u65 Z443 65),Z3632,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1032,(R Z4819 u8 8),Z1032,Z1032⟩,⟨Z1787,Z6995,Z1787,Z1787⟩,Z2688⟩,⟨⟨Z608,Z3873,Z608,Z608⟩,⟨Z1232,Z5090,Z1232,Z1232⟩,⟨(R u101 Z1999 101),Z7197,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z718,Z4244,Z718,Z718⟩,⟨(R u85 Z1475 85),Z5330,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2333,Z7440,Z2333,Z2333⟩,(R Z3233 u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32549 ok32549)
